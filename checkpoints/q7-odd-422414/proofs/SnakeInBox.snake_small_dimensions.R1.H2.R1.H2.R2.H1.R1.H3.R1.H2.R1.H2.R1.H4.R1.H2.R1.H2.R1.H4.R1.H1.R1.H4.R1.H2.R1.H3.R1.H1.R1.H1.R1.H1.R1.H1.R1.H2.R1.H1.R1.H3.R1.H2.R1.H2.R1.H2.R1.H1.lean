import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def s2456446 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 126454038577176) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 127005875298439) (lf 120410416455883) (lf 62129454063665)) (node (node (lf 43431850270727) (lf 15369420854) (lf 43431850270727) (lf 43431850270727)) (lf 7583703085) (lf 123709085573265) (lf 16242131130)) (node (node (lf 3691192343) (lf 133056342933606) (lf 3691192343) (lf 3691192343)) (lf 100617327796375) (lf 48934106505241) (lf 3506491)) (node (lf 2214780943) (lf 103915929829532) (lf 1876195) (lf 3441009))) (node (node (node (lf 9597689991) (lf 126454307012636) (lf 9597689991) (lf 9597689991)) (lf 12416589993) (lf 15906480331) (lf 64329148555315)) (node (node (lf 82209907429036952849072140) (lf 13825065027) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 32439284424723) (lf 12470512450370236071954) (lf 3449251)) (node (lf 118209782145159) (lf 8120639541) (lf 990912328639266970) (lf 3162439)) (node (lf 270353) (lf 1679561) (lf 127558852591782) (lf 3539321))) (node (node (node (lf 900812294652502150) (lf 1786019) (lf 900812294652502150) (lf 900812294652502150)) (lf 837764100167843978) (lf 114912858300615) (lf 8121131123)) (node (node (lf 1812127763) (lf 133054732320846) (lf 1812127763) (lf 1812127763)) (lf 8929043885775664726162) (lf 6241820755) (lf 3490079)) (node (lf 828750302635278472) (lf 1531963) (lf 1008927827197329564) (lf 3342675)) (node (lf 319523) (lf 98531217785703672605851654) (lf 136904835915977) (lf 3539327))) (node (node (node (lf 13624369291) (lf 14362722390) (lf 13624369291) (lf 13624369291)) (lf 12684992653) (lf 53331750412305) (lf 66528305946681)) (node (node (lf 86321931657363) (lf 16644784248) (lf 86321931657363) (lf 86321931657363)) (lf 16443187381) (lf 12617996333166656897094) (lf 3244337)) (node (lf 981870491076804746) (lf 4094124085) (lf 123709890896033) (lf 3309923)) (node (lf 1482925) (lf 7047028807) (lf 199018181902378) (lf 131951059927056)))) (node (node (node (node (lf 1204363) (lf 10469269532) (lf 1204363) (lf 1204363)) (lf 8486322024707295297670) (lf 113263389532298) (lf 1657386792259289136)) (node (node (lf 9961593089371192508422) (lf 136351656640566) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 11216124826914660876304) (lf 132505178579089) (lf 208914994790492)) (node (node (lf 5838659603) (lf 136355683172466) (lf 5838659603) (lf 5838659603)) (lf 828762948696850582) (lf 66526426865689) (lf 3408193)) (node (lf 1288081172622163990) (lf 3825606689) (lf 1892455) (lf 3539313))) (node (node (node (lf 13355835527) (lf 1425443) (lf 13355835527) (lf 13355835527)) (lf 15637749897) (lf 14027432077) (lf 1666395641519816754)) (node (node (lf 114908697043081) (lf 1876035) (lf 114908697043081) (lf 114908697043081)) (lf 92484965266054652776169490) (lf 120410819158163) (lf 3383707)) (node (lf 963870386017198214) (lf 8120639513) (lf 6510321741) (lf 3162443)) (node (lf 6509830173) (lf 1876173) (lf 62129454243913) (lf 3391869))) (node (node (node (lf 2885804043) (lf 15435874339) (lf 2885804043) (lf 2885804043)) (lf 7315234859) (lf 114363102478534) (lf 7852679221)) (node (node (lf 5570256915) (lf 14362124374) (lf 5570256915) (lf 5570256915)) (lf 3825639475) (lf 5973385237) (lf 3227941)) (node (lf 1946378251) (lf 32439015923739) (lf 6510338127) (lf 3539287)) (node (lf 1368227) (lf 127008023060679) (lf 132506789159081) (lf 10939924496))) (node (node (node (lf 95117487743115) (lf 1876142) (lf 95117487743115) (lf 95117487743115)) (lf 97318524510375) (lf 62128917192777) (lf 1693419988130136120)) (node (node (lf 117108525670547) (lf 131956428636256) (lf 117108525670547) (lf 117108525670547)) (lf 9002857885867424759956) (lf 118211661586583) (lf 3326259)) (node (lf 1286173) (lf 33539064504349) (lf 15101198496) (lf 3457383)) (node (lf 1368103) (lf 99135754527527676485877768) (lf 7584194605) (lf 10200834072)))) (node (node (node (node (lf 1105927) (lf 102265050841116) (lf 1105927) (lf 1105927)) (lf 7046766631) (lf 5436448843) (lf 132506990739664)) (node (node (lf 113809185431687) (lf 14631256122) (lf 113809185431687) (lf 113809185431687)) (lf 132503030849705) (lf 132506252353681) (lf 3129438)) (node (lf 47832446984199) (lf 3825655861) (lf 66526426767385) (lf 3522881)) (node (lf 1318945) (lf 175925618933792) (lf 1612345298024710182) (lf 3539315))) (node (node (node (lf 9740061028098951421958) (lf 12482723875) (lf 9740061028098951421958) (lf 9740061028098951421958)) (lf 3959775243) (lf 8707854109071898132620) (lf 16443662547)) (node (node (lf 114910844690577) (lf 16643981379) (lf 114910844690577) (lf 114910844690577)) (lf 100617462112403) (lf 133605092909203) (lf 3211543)) (node (lf 101715094462613) (lf 136901614297269) (lf 123709890978005) (lf 3457359)) (node (lf 123705863938201) (lf 47834058006599) (lf 66528037642313) (lf 3506557))) (node (node (node (lf 5033517067) (lf 16241279011) (lf 5033517067) (lf 5033517067)) (lf 7315365933) (lf 113813011087502) (lf 136905641320661)) (node (node (lf 14161191059) (lf 133055269191766) (lf 14161191059) (lf 14161191059)) (lf 7852236853) (lf 14295916693) (lf 3162407)) (node (lf 10404224881745549475850) (lf 1414162721943142426) (lf 778319) (lf 3342685)) (node (lf 368681) (lf 127007486173319) (lf 9150666052578913616040) (lf 9664225296))) (node (node (node (lf 95118293082253) (lf 16644423800) (lf 95118293082253) (lf 95118293082253)) (lf 792729753094504590) (lf 101553901350691461164236816) (lf 136905574121656)) (node (node (lf 117110136348821) (lf 15436914790) (lf 117110136348821) (lf 117110136348821)) (lf 31339772698647) (lf 14430027926) (lf 3424567)) (node (lf 121506572181645) (lf 499765) (lf 106994141352965631956762658) (lf 3309929)) (node (lf 10847144904496058220550) (lf 15638077641) (lf 7584194605) (lf 102264782405656)))) (node (node (node (node (lf 4764852231) (lf 14631010332) (lf 4764852231) (lf 4764852231)) (lf 11879653543) (lf 5436448781) (lf 132506722107568)) (node (node (lf 783705509597364358) (lf 126456320278586) (lf 783705509597364358) (lf 783705509597364358)) (lf 1080961228892078224) (lf 1728595) (lf 3227907)) (node (lf 100615582834823) (lf 8120639543) (lf 121510733439131) (lf 3227973)) (node (lf 6509830173) (lf 811075) (lf 127558852821190) (lf 3375481))) (node (node (node (lf 110511187435657) (lf 13825761358) (lf 110511187435657) (lf 110511187435657)) (lf 102815948431499) (lf 12322848423588720623686) (lf 16309313715)) (node (node (lf 7674638256168252850316) (lf 13825253454) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 133603213631667) (lf 1089990970819895442) (lf 3359007)) (node (lf 6789122479188201341064) (lf 136901614280857) (lf 121510733389981) (lf 3342673)) (node (lf 123156108116120) (lf 47834057990151) (lf 108807751488355205353373736) (lf 3408255))) (node (node (node (lf 10403045515) (lf 12215238710) (lf 10403045515) (lf 10403045515)) (lf 15906218155) (lf 53331750412361) (lf 1117027414004498644)) (node (node (lf 14161240211) (lf 1876186) (lf 14161240211) (lf 14161240211)) (lf 12148170901) (lf 1098999269653364884) (lf 3244331)) (node (lf 120407060603019) (lf 12550824091) (lf 12986944728738600517712) (lf 3440993)) (node (lf 1482915) (lf 1035945575462789254) (lf 6644391979) (lf 123154966773776))) (node (node (node (lf 918828892453732493) (lf 117659958689846) (lf 918828892453732493) (lf 918828892453732493)) (lf 96768768655502) (lf 123709085573321) (lf 136905574121656)) (node (node (lf 954862087519273109) (lf 16242221170) (lf 954862087519273109) (lf 954862087519273109)) (lf 1396146124410372118) (lf 53332287348809) (lf 3211577)) (node (lf 8117414157133615939732) (lf 103916399599773) (lf 827491) (lf 3457387)) (node (lf 127005875314855) (lf 1663051) (lf 1974385) (lf 14630977560))))) (node (node (node (node (node (lf 1138823) (lf 131951596797976) (lf 1138823) (lf 1138823)) (lf 6715398561535624495238) (lf 113813212455051) (lf 1657386792527921232)) (node (node (lf 5301739535) (lf 126456051843126) (lf 5301739535) (lf 5301739535)) (lf 3288670225) (lf 132505178595473) (lf 7852630109)) (node (node (lf 5838675991) (lf 136354877866086) (lf 5838675991) (lf 5838675991)) (lf 828762948696850582) (lf 66526426882073) (lf 3522875)) (node (lf 1812127759) (lf 4094107697) (lf 1908965) (lf 3457393))) (node (node (node (lf 13355786375) (lf 131951865233436) (lf 13355786375) (lf 13355786375)) (lf 15637815465) (lf 13758980237) (lf 64329148424243)) (node (node (lf 88520417992841) (lf 14362001475) (lf 88520417992841) (lf 88520417992841)) (lf 63225878470707) (lf 120410953392339) (lf 3482023)) (node (lf 819738705199775878) (lf 66524279119897) (lf 1810525) (lf 3211591)) (node (lf 6509830161) (lf 1745097) (lf 127008761233574) (lf 3187075))) (node (node (node (lf 1138699) (lf 15033172003) (lf 1138699) (lf 1138699)) (lf 1417261) (lf 114912858300559) (lf 66528306159701)) (node (node (lf 3422740499) (lf 136353267253326) (lf 3422740499) (lf 3422740499)) (lf 8929061900174174208146) (lf 7852433491) (lf 3522847)) (node (lf 828750302635262088) (lf 33539064487979) (lf 1008927827197264028) (lf 3359063)) (node (lf 352291) (lf 98531217821732469624815622) (lf 136904835915945) (lf 83572547584016))) (node (node (node (lf 13624500363) (lf 1786030) (lf 13624500363) (lf 13624500363)) (lf 15906349229) (lf 62127843434513) (lf 66527500640313)) (node (node (lf 99516071190675) (lf 15033213024) (lf 99516071190675) (lf 99516071190675)) (lf 12685058197) (lf 12617996333166656897046) (lf 3162419)) (node (lf 981886983818403986) (lf 4094124077) (lf 15101296848) (lf 3359079)) (node (lf 1876141) (lf 5973352521) (lf 1941613) (lf 133050571571216)))) (node (node (node (node (lf 1335435) (lf 10940022812) (lf 1335435) (lf 1335435)) (lf 3288670247) (lf 119860459298954) (lf 132507057856721)) (node (node (lf 96216999387275) (lf 12482797626) (lf 96216999387275) (lf 96216999387275)) (lf 97318524526737) (lf 132506252353737) (lf 208914994790460)) (node (lf 3691175943) (lf 101167352037526) (lf 66526963769417) (lf 3440961)) (node (lf 1288081172622163982) (lf 175925887434800) (lf 1612345848116297798) (lf 3359091))) (node (node (node (lf 11208417415) (lf 1425571) (lf 11208417415) (lf 11208417415)) (lf 8560118009301034123400) (lf 15906611405) (lf 1666395641519685682)) (node (node (lf 114910844559501) (lf 15435874371) (lf 114910844559501) (lf 114910844559501)) (lf 92487031301390908245950482) (lf 133604958691475) (lf 3178761)) (node (lf 963870385950048390) (lf 66524279021593) (lf 53332555702301) (lf 3244363)) (node (lf 6509830169) (lf 1876181) (lf 62129454243881) (lf 3416479))) (node (node (node (lf 5033287691) (lf 15436374118) (lf 5033287691) (lf 5033287691)) (lf 4094042157) (lf 936862535504150670) (lf 8121131093)) (node (node (lf 5570453523) (lf 15369683030) (lf 5570453523) (lf 5570453523)) (lf 4094107701) (lf 7852499029) (lf 3260709)) (node (lf 3959660571) (lf 1414163272303001642) (lf 794719) (lf 3211609)) (node (lf 1400995) (lf 118210990497927) (lf 136904835670185) (lf 11678122000))) (node (node (node (lf 112709673787531) (lf 15436464230) (lf 112709673787531) (lf 112709673787531)) (lf 97318524510351) (lf 53331750363153) (lf 1693419987324829752)) (node (node (lf 99516339658901) (lf 133055940280416) (lf 99516339658901) (lf 99516339658901)) (lf 1499191) (lf 14430126278) (lf 3375413)) (node (lf 33537051025421) (lf 4094124085) (lf 123709823778976) (lf 3539303)) (node (lf 56628540153895) (lf 14027399367) (lf 893005) (lf 10939990040)))) (node (node (node (node (lf 1006706695) (lf 10469531676) (lf 1006706695) (lf 1006706695)) (lf 3825606697) (lf 6241755211) (lf 132506990739632)) (node (node (lf 113811198713999) (lf 123157785346106) (lf 113811198713999) (lf 113811198713999)) (lf 132503030849681) (lf 8265082710607389065360) (lf 3162371)) (node (lf 84023517546404981246148614) (lf 66524279136309) (lf 103972048106303450790821912) (lf 3547567)) (node (lf 2214830105) (lf 581699) (lf 128108608643271) (lf 3309941))) (node (node (node (lf 84122371432583) (lf 12483584058) (lf 84122371432583) (lf 84122371432583)) (lf 10994520700901422022666) (lf 1695823) (lf 134706483716307)) (node (node (lf 6493974569610265067656) (lf 117661569302606) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 133602945179827) (lf 1089990970954121427) (lf 3244315)) (node (lf 101715631349911) (lf 101717107875993) (lf 123709890977997) (lf 3490127)) (node (lf 123705863938193) (lf 56630151028807) (lf 66528037642281) (lf 3539325))) (node (node (node (lf 9597722763) (lf 16241680498) (lf 9597722763) (lf 9597722763)) (lf 11879686315) (lf 1712209) (lf 136905641320629)) (node (node (lf 10403111059) (lf 136353804124246) (lf 10403111059) (lf 10403111059)) (lf 93091568025198314593337364) (lf 16443482325) (lf 3260711)) (node (lf 102814874558611) (lf 12685107379) (lf 1843297) (lf 3318163)) (node (lf 10773348927599370633250) (lf 127008023044231) (lf 7315677259) (lf 113259361976336))) (node (node (node (lf 112710479126669) (lf 102266795671606) (lf 112710479126669) (lf 112710479126669)) (lf 96768768688294) (lf 123709085573325) (lf 16712106168)) (node (node (lf 810733705035423890) (lf 16107044965) (lf 810733705035423890) (lf 810733705035423890)) (lf 1396146674501828646) (lf 118211594469526) (lf 3473719)) (node (lf 121508719730837) (lf 499757) (lf 126459139874978) (lf 3342697)) (node (lf 100617059377319) (lf 14027399305) (lf 132507057627309) (lf 10201096216)))) (node (node (node (node (lf 2617434119) (lf 123155772080156) (lf 2617434119) (lf 2617434119)) (lf 12416524455) (lf 7315628109) (lf 1085497268139327664)) (node (node (lf 927820697673220230) (lf 131953878499386) (lf 927820697673220230) (lf 927820697673220230)) (lf 1466419) (lf 63227757764691) (lf 3293443)) (node (lf 118207768879239) (lf 66524279136297) (lf 14832853195) (lf 3260741)) (node (lf 2214797329) (lf 630857) (lf 127558852821158) (lf 3408249))) (node (node (node (lf 110512261177481) (lf 14362001443) (lf 110512261177481) (lf 110512261177481)) (lf 102816082649227) (lf 12322848423588720623630) (lf 16309182643)) (node (node (lf 7674638256168252850312) (lf 15369617486) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 133602945163411) (lf 1089990970954113170) (lf 3408159)) (node (lf 720660063086346376) (lf 136901614182553) (lf 123709890928797) (lf 3162451)) (node (lf 123156108116112) (lf 56630151012359) (lf 136905372803303) (lf 3441023))) (node (node (node (lf 11476787339) (lf 12483674170) (lf 11476787339) (lf 11476787339)) (lf 12685025453) (lf 62127843434569) (lf 1103514964915290292)) (node (node (lf 14161436819) (lf 15436824678) (lf 14161436819) (lf 14161436819)) (lf 16443154611) (lf 1761367) (lf 3326251)) (node (lf 120409073885339) (lf 12550758555) (lf 12986944728738600517664) (lf 3490145)) (node (lf 1417385) (lf 1646665) (lf 199018853187658) (lf 9664503824))) (node (node (node (lf 1171471) (lf 14631223350) (lf 1171471) (lf 1171471)) (lf 96218677297294) (lf 132505178595529) (lf 1990875)) (node (node (lf 1237015) (lf 16643981413) (lf 1237015) (lf 1237015)) (lf 101717107957927) (lf 66526963769431) (lf 3359035)) (node (lf 8117414157133615939724) (lf 103916332548268) (lf 860261) (lf 3285391)) (node (lf 100617059360903) (lf 5302231115) (lf 62129722695761) (lf 123155503644696))))) (node (node (node (node (node (lf 1204359) (lf 133051108442136) (lf 1204359) (lf 1204359)) (lf 8486285992611741450374) (lf 120410282221707) (lf 1657386792527921200)) (node (node (lf 5301723147) (lf 131953610063926) (lf 5301723147) (lf 5301723147)) (lf 7583703081) (lf 132506252353741) (lf 7852630077)) (node (node (lf 47832447000599) (lf 133057014022256) (lf 47832447000599) (lf 47832447000599)) (lf 101167352135846) (lf 66526963769429) (lf 3350935)) (node (lf 6375563287) (lf 4094107681) (lf 1941733) (lf 3482023))) (node (node (node (lf 10134610055) (lf 133051376877596) (lf 10134610055) (lf 10134610055)) (lf 12416524425) (lf 14832771277) (lf 63228563054643)) (node (node (lf 97317584773263) (lf 1785923) (lf 97317584773263) (lf 97317584773263)) (lf 63225610002451) (lf 133605092925651) (lf 3514795)) (node (lf 963853893275631750) (lf 3825541145) (lf 6510321749) (lf 3342663)) (node (lf 794657) (lf 1876169) (lf 1908841) (lf 3219847))) (node (node (node (lf 1812045835) (lf 15033720928) (lf 1812045835) (lf 1812045835)) (lf 3288703019) (lf 114912858267791) (lf 66528306159669)) (node (node (lf 5570224147) (lf 14631485526) (lf 5570224147) (lf 5570224147)) (lf 8929061901273685835922) (lf 6241853525) (lf 3178789)) (node (lf 1269787) (lf 33539064487963) (lf 995415378645057692) (lf 3424599)) (node (lf 417827) (lf 118211393167559) (lf 136905372803273) (lf 85771570872336))) (node (node (node (lf 7453250302387237781643) (lf 15033811040) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 15906218125) (lf 62128917192781) (lf 1693419988130267224)) (node (node (lf 117108257235091) (lf 15369764960) (lf 117108257235091) (lf 117108257235091)) (lf 16443220149) (lf 12617996333166656798742) (lf 3277107)) (node (lf 981886983818403978) (lf 4094124061) (lf 15101296800) (lf 3408231)) (node (lf 1876149) (lf 7047094345) (lf 925805) (lf 136349106503696)))) (node (node (node (node (lf 1335443) (lf 11678220316) (lf 1335443) (lf 1335443)) (lf 3825541159) (lf 119860593516682) (lf 132507057856689)) (node (node (lf 113809185431691) (lf 113262180548666) (lf 113809185431691) (lf 113809185431691)) (lf 132503030849709) (lf 123709085524113) (lf 208914994659388)) (node (lf 5838659591) (lf 100617260679318) (lf 53332287234073) (lf 3473729)) (node (lf 1288081172622131214) (lf 175925887434784) (lf 1612345848116297766) (lf 3391859))) (node (node (node (lf 13355901063) (lf 12214255651) (lf 13355901063) (lf 13355901063)) (lf 1400875) (lf 14832738445) (lf 1666395090623021106)) (node (node (lf 114909770817673) (lf 16107044931) (lf 114909770817673) (lf 114909770817673)) (lf 92487031319405306755432466) (lf 133605361377491) (lf 3244303)) (node (lf 1253401) (lf 94300641405253634983526424) (lf 6510321693) (lf 3342667)) (node (lf 6509830161) (lf 125358554317000) (lf 66527500755017) (lf 3441021))) (node (node (node (lf 2885902347) (lf 16107044899) (lf 2885902347) (lf 2885902347)) (lf 3288702989) (lf 114363102478478) (lf 8121131061)) (node (node (lf 10134659219) (lf 126458199326806) (lf 10134659219) (lf 10134659219)) (lf 3825639445) (lf 14832804051) (lf 3309861)) (node (lf 3959644179) (lf 1414163272303001626) (lf 6376054863) (lf 3244381)) (node (lf 1466531) (lf 127008023109831) (lf 8855486620552901755048) (lf 100065222246416))) (node (node (node (lf 95118293049483) (lf 16107552880) (lf 95118293049483) (lf 95118293049483)) (lf 97318524477583) (lf 62128917192721) (lf 136905641238713)) (node (node (lf 117108525703317) (lf 136354475212896) (lf 117108525703317) (lf 117108525703317)) (lf 31339772796967) (lf 118211594469526) (lf 3359031)) (node (lf 85837127663781805736280084) (lf 4094124077) (lf 1859683) (lf 3178857)) (node (lf 56628540137479) (lf 15638012103) (lf 892973) (lf 11678187544)))) (node (node (node (node (lf 1543626759) (lf 113260167282716) (lf 1543626759) (lf 1543626759)) (lf 7046832169) (lf 6241787981) (lf 1085497268139327664)) (node (node (lf 113811198697611) (lf 12483076154) (lf 113811198697611) (lf 113811198697611)) (lf 132503030833297) (lf 8855378520966094717072) (lf 3187075)) (node (lf 100615582834835) (lf 3825655849) (lf 121510733439179) (lf 3178821)) (node (lf 2214830097) (lf 614467) (lf 128108608413863) (lf 3342709))) (node (node (node (lf 110511187370119) (lf 1335363) (lf 110511187370119) (lf 110511187370119)) (lf 102816082665643) (lf 44535523106831) (lf 134706483585203)) (node (node (lf 7674566190327676371080) (lf 14631419982) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 102816485367955) (lf 981902380739747986) (lf 3326235)) (node (lf 101715094446217) (lf 136901614297257) (lf 123709890977949) (lf 3539279)) (node (lf 123705863905425) (lf 56630687899719) (lf 108807456308923179341512744) (lf 3359103))) (node (node (node (lf 11476770955) (lf 16643981347) (lf 11476770955) (lf 11476770955)) (lf 12684992683) (lf 53331750412365) (lf 134706483601589)) (node (node (lf 12013723795) (lf 15034171488) (lf 12013723795) (lf 12013723795)) (lf 12416622771) (lf 14832803989) (lf 3309863)) (node (lf 120407060603027) (lf 12685107371) (lf 53332555800657) (lf 3375457)) (node (lf 1384611) (lf 963883583378350214) (lf 7315677227) (lf 117657408552976))) (node (node (node (lf 112711552868493) (lf 12214362166) (lf 112711552868493) (lf 112711552868493)) (lf 792729753094504590) (lf 132505178595533) (lf 136905574121656)) (node (node (lf 954862087250813074) (lf 16108003440) (lf 954862087250813074) (lf 954862087250813074)) (lf 1396146674501828630) (lf 53332287348821) (lf 3506487)) (node (lf 6936696433977169445004) (lf 499741) (lf 133056209641634) (lf 3359083)) (node (lf 127005338443943) (lf 15638012041) (lf 131957302001836) (lf 113259898847256)))) (node (node (node (node (lf 4764917767) (lf 10469810204) (lf 4764917767) (lf 4764917767)) (lf 11342766217) (lf 14027432139) (lf 1990771)) (node (node (lf 1187857) (lf 133053390143546) (lf 1187857) (lf 1187857)) (lf 32439284441139) (lf 63227757748243) (lf 3326211)) (node (lf 118209782161559) (lf 66524279136281) (lf 14698569931) (lf 3293509)) (node (lf 270361) (lf 696393) (lf 1044962122311188646) (lf 3424633))) (node (node (node (lf 756688309946753158) (lf 14362632278) (lf 756688309946753158) (lf 756688309946753158)) (lf 837765199746654370) (lf 12322848423588720590862) (lf 1099011914909499570)) (node (node (lf 7674638256168252833928) (lf 126457662455886) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 6863008549520194945170) (lf 1744981) (lf 3440927)) (node (lf 828750302635278484) (lf 833265998702641304) (lf 123709890863261) (lf 3277139)) (node (lf 123156108083344) (lf 56630687883271) (lf 132506789404873) (lf 3473791))) (node (node (node (lf 13624270987) (lf 1425475) (lf 13624270987) (lf 13624270987)) (lf 11879686285) (lf 44535523123217) (lf 2039929)) (node (node (lf 7748434236364146507923) (lf 16107913328) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12685090997) (lf 48934106587207) (lf 3178801)) (node (lf 120409073868947) (lf 846779546229620890) (lf 12986944728738600452128) (lf 3514795)) (node (lf 1482921) (lf 5436416071) (lf 199018853187626) (lf 15369109520))) (node (node (node (lf 1140973579) (lf 123157516910646) (lf 1140973579) (lf 1140973579)) (lf 1450033) (lf 114912858284177) (lf 1990843)) (node (node (lf 1677910035) (lf 16644874360) (lf 1677910035) (lf 1677910035)) (lf 101717107957911) (lf 53332287348761) (lf 3391803)) (node (lf 8117414155484147122316) (lf 103916332548252) (lf 893029) (lf 3375473)) (node (lf 127005875364007) (lf 5302214667) (lf 62129722695729) (lf 10201374744))))) (node (node (node (node (node (lf 1335431) (lf 136349643374616) (lf 1335431) (lf 1335431)) (lf 8486322021408760414342) (lf 120410416439435) (lf 1657386792527724592)) (node (node (lf 5301723143) (lf 133053121708086) (lf 5301723143) (lf 5301723143)) (lf 7583703057) (lf 123709085556881) (lf 7315628093)) (node (node (lf 3691175955) (lf 136355548954736) (lf 3691175955) (lf 3691175955)) (lf 101167352135830) (lf 53332287332377) (lf 3375425)) (node (lf 1288047087359016974) (lf 4094042145) (lf 2007269) (lf 3506545))) (node (node (node (lf 11208351879) (lf 136349911810076) (lf 11208351879) (lf 11208351879)) (lf 15637881001) (lf 15906513101) (lf 1666395641519816786)) (node (node (lf 114909770817679) (lf 15033172035) (lf 114909770817679) (lf 114909770817679)) (lf 63225878437907) (lf 118211795902611) (lf 3547567)) (node (lf 963870386017198226) (lf 8120639529) (lf 53332555767837) (lf 3424585)) (node (lf 2214830097) (lf 1745101) (lf 66528037642343) (lf 3375485))) (node (node (node (lf 1812062219) (lf 1876003) (lf 1812062219) (lf 1812062219)) (lf 4094009387) (lf 113813078204559) (lf 7852679253)) (node (node (lf 3422773267) (lf 123159664394326) (lf 3422773267) (lf 3422773267)) (lf 1482805) (lf 7852466261) (lf 3195173)) (node (lf 1946378259) (lf 33539064422427) (lf 6510338135) (lf 3490135)) (node (lf 811043) (lf 127007486189767) (lf 136905372803241) (lf 9663963152))) (node (node (node (lf 86321394720907) (lf 1425509) (lf 86321394720907) (lf 86321394720907)) (lf 8707709976289488486540) (lf 53331750395921) (lf 1693419988130267192)) (node (node (lf 99516339626131) (lf 126458870415456) (lf 99516339626131) (lf 99516339626131)) (lf 16443154581) (lf 12617996332616565440534) (lf 3309875)) (node (lf 981886983751221386) (lf 499771) (lf 123709823778976) (lf 3424615)) (node (lf 1026919682631073954) (lf 7047159881) (lf 7584194637) (lf 85772107743256)))) (node (node (node (node (lf 89070240874630) (lf 100066027552796) (lf 89070240874630) (lf 89070240874630)) (lf 2751782921) (lf 1679437) (lf 132506789224625)) (node (node (lf 96216999387271) (lf 117660227125306) (lf 96216999387271) (lf 96216999387271)) (lf 97318524493969) (lf 132505178546321) (lf 208914457788476)) (node (lf 5838921751) (lf 1515577) (lf 66526963769369) (lf 3506497)) (node (lf 1288081172219478030) (lf 175925887369248) (lf 1612345848116068390) (lf 3424627))) (node (node (node (lf 13356032135) (lf 12215148598) (lf 13356032135) (lf 13356032135)) (lf 3959791659) (lf 15906480269) (lf 16443662563)) (node (node (lf 114910844559497) (lf 16241279043) (lf 114910844559497) (lf 114910844559497)) (lf 102816619602099) (lf 120410953375891) (lf 3457297)) (node (lf 84122774184073) (lf 101717107974297) (lf 12839366271999003951132) (lf 3359055)) (node (lf 88521223381137) (lf 1630279) (lf 66527500754985) (lf 3473789))) (node (node (node (lf 5033385995) (lf 16107462768) (lf 5033385995) (lf 5033385995)) (lf 7315267629) (lf 114363102445710) (lf 112434528969722038816768052)) (node (node (lf 12013707411) (lf 131955757547606) (lf 12013707411) (lf 12013707411)) (lf 7852204085) (lf 16443416787) (lf 3326245)) (node (lf 3959644171) (lf 1414163272302936090) (lf 778327) (lf 3293533)) (node (lf 1859747) (lf 118211393151111) (lf 9150634525732254580904) (lf 102264245534736))) (node (node (node (lf 112710479093899) (lf 16241770610) (lf 112710479093899) (lf 112710479093899)) (lf 96218744414351) (lf 101553901283135817486237712) (lf 16712106216)) (node (node (lf 117110136316053) (lf 15435874405) (lf 117110136316053) (lf 117110136316053)) (lf 31339772796951) (lf 14430126230) (lf 3408183)) (node (lf 85837127663781805736280076) (lf 4094124061) (lf 7718363235) (lf 3211625)) (node (lf 10846928731713944436742) (lf 13490512009) (lf 7584194637) (lf 100065759117336)))) (node (node (node (node (lf 2617368583) (lf 117658213859356) (lf 2617368583) (lf 2617368583)) (lf 7046897705) (lf 7315529805) (lf 132506990543024)) (node (node (lf 113811198697607) (lf 15369453626) (lf 113811198697607) (lf 113811198697607)) (lf 132503030800529) (lf 8855446076609772716176) (lf 3195139)) (node (lf 118207768879251) (lf 3825655833) (lf 14832853203) (lf 3195205)) (node (lf 270365) (lf 680003) (lf 127008828350631) (lf 3252619))) (node (node (node (lf 92919001391241) (lf 13825064995) (lf 92919001391241) (lf 92919001391241)) (lf 96218878664843) (lf 43435743043599) (lf 16309313747)) (node (node (lf 7674638247921714299016) (lf 123159127523406) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 102816619585683) (lf 1089988771796639890) (lf 3391773)) (node (lf 101715631349897) (lf 136901614297241) (lf 121510733455517) (lf 3260753)) (node (lf 88521156264080) (lf 56630687948871) (lf 108807751456828358694338600) (lf 3383707))) (node (node (node (lf 13624254603) (lf 16644333688) (lf 13624254603) (lf 13624254603)) (lf 11611234445) (lf 62127843434573) (lf 136905641074869)) (node (node (lf 14161207443) (lf 1785957) (lf 14161207443) (lf 14161207443)) (lf 12685058227) (lf 16443416725) (lf 3162411)) (node (lf 102814874558603) (lf 12550824107) (lf 53332555800609) (lf 3408225)) (node (lf 1417379) (lf 1035941177416278150) (lf 7315480619) (lf 14630912016))) (node (node (node (lf 918828891648401546) (lf 113261912113206) (lf 918828891648401546) (lf 918828891648401546)) (lf 96768768688270) (lf 114912858316945) (lf 16712007864)) (node (node (lf 954862087519248530) (lf 16241279077) (lf 954862087519248530) (lf 954862087519248530)) (lf 1396146674501730326) (lf 66526426882133) (lf 3522871)) (node (lf 8117288054694580748428) (lf 103916399665309) (lf 1876069) (lf 3391851)) (node (lf 100616656707719) (lf 1044949476249747592) (lf 130307430383788) (lf 117657945423896)))) (node (node (node (node (lf 4765048839) (lf 15369207836) (lf 4765048839) (lf 4765048839)) (lf 15637749927) (lf 14832738507) (lf 64329148555347)) (node (node (lf 44532435656719) (lf 136351925076026) (lf 44532435656719) (lf 44532435656719)) (lf 63225878454323) (lf 12470386349580669698066) (lf 3350935)) (node (lf 118209782145171) (lf 3825639449) (lf 14698504347) (lf 3342661)) (node (lf 6509830169) (lf 11953940565911115726914) (lf 1044962122311188646) (lf 3449251))) (node (node (node (lf 900812294115631238) (lf 1785891) (lf 900812294115631238) (lf 900812294115631238)) (lf 783720904639398026) (lf 12322848423038629232654) (lf 2007157)) (node (node (lf 1204243) (lf 131955220676686) (lf 1204243) (lf 1204243)) (lf 8929061901273753084066) (lf 5973385299) (lf 3473695)) (node (lf 828746454143238280) (lf 1116994424494424216) (lf 1008927827197329612) (lf 3293523)) (node (lf 1335331) (lf 98530627489893313900199942) (lf 132506789404841) (lf 3506559))) (node (node (node (lf 11476885643) (lf 13825851470) (lf 11476885643) (lf 11476885643)) (lf 15906250925) (lf 62128917192783) (lf 66528306077785)) (node (node (lf 29139004497941) (lf 16242131058) (lf 29139004497941) (lf 29139004497941)) (lf 12416622741) (lf 48934106488855) (lf 3211569)) (node (lf 120409073868939) (lf 1548349) (lf 12986944728738332016672) (lf 3539297)) (node (lf 1876137) (lf 5973286983) (lf 199018852991018) (lf 126453501706256))) (node (node (node (lf 1140973575) (lf 12214640694) (lf 1140973575) (lf 1140973575)) (lf 3288702993) (lf 132506252353743) (lf 1794235)) (node (node (lf 1677910023) (lf 131956831289446) (lf 1677910023) (lf 1677910023)) (lf 101717107859607) (lf 66526426882121) (lf 3473723)) (node (lf 2214813719) (lf 103916332482716) (lf 958565) (lf 3408241)) (node (lf 127005338427527) (lf 12175202411205714526218) (lf 62129722499121) (lf 15369175064))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1f2a485c4ad09d5 0x152421c490d850e 0xe642c5490f88be 0x71c2c649118726) (w 0xfac22649138382 0x1edc3b1491588a2 0x1ae63db86b8922f 0x169c47649198e0e)) (q (w 0x143c400491b91ce 0x1c1a48fc5a7123b 0x143c40149218f6e 0x1132491c90711d2) (w 0x1c42492c09308ee 0x249e1c887118d4e 0x2476481891d11cd 0x1b041c886a50e1d))) (q (q (w 0x1e763cf879c9253 0x694495c54b0abd 0x24be2d38664925b 0x1a42498c6b90ea9) (w 0x1d52499c6a90f6a 0x1edc3da49358f6e 0x24e63488755126f 0x1edc37d493b8abe)) (q (w 0x23fc23687de8df7 0x1c743a986cc927b 0x25061cf893f83a6 0x16444a1c6a30ed1) (w 0x24de49b8798928b 0x252649789478d22 0xc1a4a5c7990ccd 0x87c2e8494d861e)))) (q (q (q (w 0x2546012844e929f 0x1ed44a9c7b70ef9 0x11dc23e83ac92ab 0x45415d830688ef) (w 0x256635386c292af 0x1f024adc7bf0d21 0x1b0c4aec6910d4e 0x257e1b288228d87)) (q (w 0xc1a4b0c3651031 0x46c278496381f6 0x259e2a588d492cb 0x25a60d281a10fb1) (w 0x157c4b5c6630c11 0x1c1c3aa877d0722 0x25be240844e92db 0x1b14371c7a30dc5))) (q (q (w 0xbca155c1d30556 0x16542e749718632 0xd9c1c5497387da 0x19341b5868a92eb) (w 0x25e61f584f092ef 0x180c4bdc9530ec5 0xf5c23a83ac92fb 0xb5415e497f87d6)) (q (w 0x260637d8706857b 0x1c624c1c5bb0c25 0x14bc1cf874d0f2e 0x26160fe859a8e9b) (w 0x15a24c3c5bb0ced 0x20f4007498988fe 0x263635487a69317 0x1c3c4c7c75d0eb5))))) (q (q (q (q (w 0x1cc63c287309323 0x1cca4c9c48b0ad1 0x1a8437847338eba 0x1bc6498855c8d43) (w 0x26563d487ab0e11 0x265e0aa8159001d 0x1aec37ec7ab0df9 0x20cc4cb88909333)) (q (w 0x2106420800e932f 0x265c0ad815302ae 0x266e422800e932f 0xeb2419c833001d) (w 0xf34224499d88f2 0x2676299899c933f 0x1bda3ddc7bb0d21 0x1534462495d92ba))) (q (q (w 0x59400481629343 0x59623983ac82c7 0x268e2a8854f1165 0x1c1c376c7b70dd9) (w 0x1bd24d3c2f7134b 0x1e7c3a246f58d4a 0x1d0e3db87428e8b 0x3a4d4c6a10d79)) (q (w 0xc64469482f905e 0x7f418649ab90f2 0x21e427d8888935b 0x1d0c3aa49af90fa) (w 0x26ce3d587a89363 0x23b2352c6a50d81 0x1b1a360c87d0632 0x1be60e986f90f4a)))) (q (q (q (w 0x20f6465883d03cd 0x1b3a4dac715073d 0x24fa34fc1d30d3e 0xe3a166c39f059a) (w 0x12bc27746cf9322 0x7240e6830c927f 0x26e63db872e936f 0x26ee21e87310d7d)) (q (w 0x26f646785bb1199 0xb8c26a817301ed 0x26fe2a7886082e7 0x1924e0c54f1195) (w 0x270e20f853302c6 0x23124e2c55110bd 0x7f42d049c78a9e 0x272e0fe827a9393))) (q (q (w 0x113c22683d900c6 0x24843da49cd812a 0xdd4490c691071e 0x185c12c8272939f) (w 0x163a4e8c47f051a 0x154446149d38b4e 0x275e494818c93ab 0xcb647d86f90659)) (q (w 0x3a37cc82b001d 0x20e400749b7936e 0x153c2a588c69073 0x276e2a588e693b3) (w 0x27762a5856f11d5 0x23924efc2d901ed 0x152c42249e18a96 0x278e11d8276908b)))))) (q (q (q (q (q (w 0x25fc30c49e5812a 0x27a625384ee93cf 0x173a102c1c90409 0x27ae30b861307e2) (w 0x27b644c814b1041 0x6323dfc75d0f7d 0x161c33849ef8d86 0xadc18349f18b06)) (q (w 0x1a8c3c149f3822a 0x218427d887093eb 0xe8c1d3849693ef 0x1dd63db877493f3) (w 0x102a3c7c79f0f1d 0x27ee2278451083a 0x27f602a805b0165 0xe323dbc7b70f15))) (q (q (w 0x1e9a4ffc68d132a 0x1df2500c5db0eea 0x1eac3774a038f6e 0x26343c546ef8f1a) (w 0x263611383f68f17 0x17da502c453089d 0x26cc3cd4a078b0a 0xd32504c6670d12)) (q (w 0x28361c68a0b9302 0x1b14507c7a30d25 0x1e32508c1d30002 0x1bbc17a4a138f56) (w 0x9f430b46ef8c52 0x1e343d58764942b 0x16943b1858c8f1b 0xa6c18146a98d52)))) (q (q (q (w 0x1a5434980008607 0x1a561f583d88d27 0x1a2a3b1c9b30efd 0x19043154a178c7e) (w 0x114434a844c9433 0x9e412982408d2b 0x72c13d4a1b84f6 0x286e50d8a1d8392)) (q (w 0x287e18b8319100d 0xeb24c0c981069d 0x1a9c3814a2188f6 0x1c0e320868c8d4f) (w 0x22da511c6a30de5 0x254c3974a258aa2 0x1a8e351870c8e5f 0x9ea4a9c54b1449))) (q (q (w 0x1a8c3c14a25845a 0x1e0e2a587fa8d47 0x3a513c54b10f9 0x152c4324845908a) (w 0xe344d282f49453 0x1cec3d186c49457 0x2545144a2d83a6 0x1de63c28778945f)) (q (w 0x96c13b46ff8dfe 0x86413b4a3184aa 0x1da651187689467 0x28760078a1d1055) (w 0x1dda511c2a30699 0x1bfc2ee47778f56 0x15bc2f046ff869e 0x28de353834a946b))))) (q (q (q (q (w 0x1cea51cc5e30c21 0x127c38a873b8f46 0x16942c54a3b873e 0x1ca63d18728947b) (w 0x28fe1cf83ff0e2a 0x15a44cec5311339 0x11fc2b14a418aca 0x2916486886c9487)) (q (w 0x13c2523c5e50d1d 0x11042784a49878a 0x13bc1d684cd0ac6 0x17943034a4b9492) (w 0x1d9e3cf8766949b 0xeb2527c3cd08a1 0xf142244a518a66 0x29560f0829894a7))) (q (q (w 0x184430b82230b9d 0x296623f861694af 0xc3250ac5e31429 0x14542764a5b8536) (w 0x297e26683ac94bb 0x19bc33b82e10cb5 0x29462988a5094c3 0x19da531c44109d5)) (q (w 0x89c2e64a658b4a 0x163a533c66f0ce6 0x1a3a534c60912f6 0x11e40b24a019402) (w 0x29ae23f844882cb 0xc34183821b0409 0x1fae3f5800e94db 0xe7c0008a0f0e29)))) (q (q (q (w 0xa741508a108e2b 0x7560ea800e8543 0x2982507c48b0759 0x1592537c66f0b0e) (w 0x22d2538c569084a 0x16042b949a19342 0x77c01d83ac8ae7 0x1b3e367855a8077)) (q (w 0x15062a083a70a85 0x19ca2a1c75d0f0d 0x6223c3c66f044e 0xc1a539c54f0206) (w 0x24dc3344a758562 0x29de32089378d22 0x63253cc9390ab5 0xe324d4c2f51352))) (q (q (w 0x6cc24a4a7b86ea 0xe9c1d185630aca 0x17de21585f694fb 0x29fe2f083490c59) (w 0x102540c5e50bb5 0x8e112802307de 0x157a112c5bb0c31 0x283a1f7c4e51362)) (q (w 0x97c2fb49b1890a 0x79a507c6190c22 0x7fc0fa800f046e 0x62c498855e9507) (w 0x622542c08308c2 0x6543f34a878296 0xf342794a898f86 0x28ce519827a9517))))))) (q (q (q (q (q (q (w 0x2a3603080590899 0x180a2a1c5430eb5 0xbd2547c5a908d2 0x1bd43a3495d92ba) (w 0x1ef63de86908deb 0x27ba548c6c30311 0x117c3014a938106 0x2a5e0338064952b)) (q (w 0x2a660fc85bf0b35 0x1fb254dc4590abd 0x1efc3a34a9d833e 0x1a423dfc4e50d22) (w 0x14b453c4a9f8f72 0x1ea43d587b89543 0x1a243dcc6910f53 0x1c7e38f839e9547))) (q (q (w 0x1a3a3dfc10f0f7d 0x1ec0c64aa5932a 0x2aa6229855c954f 0x216a4bec97d0b15) (w 0x24d42ac4aab86ce 0x1d743a347b58f6a 0x1a443d4868e8e8f 0x24d60da85688f53)) (q (w 0xd44556c6a70f81 0x1c4c37b43518d22 0x1c4e1b7880c8def 0x2abe275802d09dd) (w 0x2ac622680290891 0x1142559c3370ce5 0x1ec43474ab5804a 0x13aa3adc75b0eba)))) (q (q (q (w 0xf623aecaaf07ae 0xc2a3d8c4491562 0x19da55bc02f005a 0xac1024ab9866a) (w 0x1f2a55dc305060e 0x43c0c44abd8346 0x10ac2138562957f 0x25564aa86909583)) (q (w 0xc1a561c5a70b15 0x86c33b4ac581ae 0x166a563c5c30b36 0x2b2e2e18ac983f2) (w 0xf5238cc719073d 0x2b362cc859b005e 0x168a1e8c3d10b45 0x19ba4a7c599129e))) (q (q (w 0x45c54e4acf8b76 0x1572415c82b001e 0x87c2e64ad1834a 0x1a3256ac67715a7) (w 0x1c741cf4ad78c7e 0x162c3a983b30e3b 0x2b6e244861695b3 0x162c2c882110b71)) (q (w 0x13bc08b87ec8423 0x1ed43484add8a1e 0x2ab655686908f6b 0x21b256fc10f05e9) (w 0xd32570c86b1292 0x24e42ae4ae3955a 0x243e1db890e9273 0x1842572c3cd09d5))))) (q (q (q (q (w 0x7a42c64ae78b76 0x2bae041818a95d3 0x26ee04189bb0315 0x15ca4efc0cf13bd) (w 0x7341614573839e 0x80e0e482028587 0x1962104c1c90411 0x161c32d46598b0e)) (q (w 0x15d60e785748cb7 0x8f2160c1cd0581 0x72c120423d8396 0x8fe0e5823e8483) (w 0xb12103c1c9040d 0x160c4b942c5839a 0xafe0e682be92e7 0x17422e6c5830b99))) (q (q (w 0x16142fa45d18b06 0x173e2c185ce8beb 0x16d215ec1cd0579 0xe4c1e145b58af6) (w 0xffe1ca83fe8787 0x16e22dbc57b0b6d 0x15fc32745b98af6 0xab60e282ac8c9f)) (q (w 0x7ba154c1c50551 0xe5c25041ef8382 0x127e1cb849e8943 0x7c2119c1c30465) (w 0xe4c1e041f18382 0xefe1c983be8783 0x27a22b8c1c70ae1 0x7141554aed822e)))) (q (q (q (w 0xcb642a832c8557 0x2a0a53ec53b14f9 0x14f44e14a838396 0xfbe2a383ee9387) (w 0x26ea542c5511509 0x1a6c00049bb8aa2 0x1a7634e80008d37 0x234bc6970001)) (q (w 0x1b140e940018d32 0x1b1636381d28d33 0x74a363c6c903a5 0x1b340e946c98d96) (w 0xb4e37582d283a7 0xe7a365c717073d 0x1c9c1f4439f8e36 0x1a463e0869087d3))) (q (q (w 0xfa235bc7ab0d6d 0x1e1435743e98f3e 0x1b363d187208d5f 0x1b5a368c7a30da1) (w 0x1e9434b46d78f46 0x1b163d286c48d2f 0x2365c7a50d95 0x1e5c36340018f2e)) (q (w 0x1bae3cb87188d8f 0x1cda369c77b0da5 0x1dec36447178ef6 0xe7e3bd839e8d93) (w 0x1d3a38cc7530e7d 0x1d4c34d471b8ea6 0x1c763a9871c8d37 0x1b6a35ac7050d69)))))) (q (q (q (q (q (w 0x1c1437446db8e0a 0x1a76382869c8dd3 0x3a0e4c1c9001d 0x73c00741d983b2) (w 0x6fe0df800e839f 0x3a0e5c1cb001d 0x75c00741cd839a 0x1c1641a800e83af)) (q (w 0x3a390c84b001d 0x213c007472790a6 0x1cfe405800e8e6f 0x3a3a7c857001d) (w 0x1c0f3400f8f92 0x2e00581e6800f 0x15c2006c00d03cd 0x15d20f3c5790732))) (q (q (w 0x87c4b945718b02 0x1d4e2a78abe8aeb 0x27323bdc42d1385 0x68c54247858006) (w 0x1e7e2a787be8f2f 0x1e8e27f84f70e39 0x18623d2c5e50c05 0x281c12f81db0b9e)) (q (w 0x199a3dfca570f57 0x181434587c18706 0x24cc4fa89b30f32 0x7323e4c7bd153e) (w 0xe32405c00b000e 0x10ac30b483586ca 0x213e1f189409097 0x214e2d685af1281)))) (q (q (q (w 0x1c1a389c7130d19 0x255430348579266 0x270e20087b092e7 0x102a4e6c6f705e9) (w 0x113c2248a8580ba 0x186412f8a06957f 0x1de43de4aef8c22 0x181a578c86d1502)) (q (w 0x2bce2298481121a 0x2bd608681090d39 0xdcc34f4af7831a 0x2bee3288ace95f3) (w 0xee61dc83b10e29 0x1ea643685e50f51 0xe3a57ec27d071d 0x243457983670d46))) (q (q (w 0x12945724af38902 0x2bce2f28af295ff 0x25543014b0190da 0x2c0e3b1868a92ab) (w 0xe3a582c8570721 0x1a743a04b078e0e 0x3400386f89613 0x8bc4a04b0b8016)) (q (w 0x2c3e2dd8a0e961b 0x21b24a6c29b1299 0x19ec4314b118bca 0x25ce2f289729627) (w 0x13ca58ac4010899 0xeec21e4b1787a6 0x26cc3b24b198102 0x2c7642b838c9637))))) (q (q (q (q (w 0x9f434785e30c2d 0x2c862f28688963f 0x19044368b238f72 0xeb42988862964b) (w 0x3ec2784b2790d2 0x2cae01381c89653 0x189a4b1c29b12c5 0x1c743b84b2d8c7e)) (q (w 0x1b143b785b4965f 0x2cce02e86f89663 0x114259ac4a30eb9 0x64c5484b3780f6) (w 0x52c5754b398206 0x1b7c3a882890a5e 0x17942f586c50d3e 0x1a2c109824f0642))) (q (q (w 0xd9c1c7838d0d1a 0x1a4438387a712b2 0x154c41488671266 0x2c0259dc6410322) (w 0x2cec42f8b019486 0x644431867f10b6 0xeb425e85650ac6 0x21bc4388b2710d2)) (q (w 0x17bc4a04b3b9626 0x15bc4be4b3d8be2 0x21b443585e50b4e 0xebc4e28a4315ca) (w 0x114c4df84a309d6 0x21c459d88630ac6 0x21a41d68b1310de 0x16ec5664b3b964e)))) (q (q (q (w 0x2d0631f8672967f 0x2d163468b43861e 0x24825a3c2ff09dd 0x1a8c3044b4986ce) (w 0x128c2774b4b8722 0x2ce4548886101f6 0x6d440687ed0296 0x6442b1849514fa)) (q (w 0xeb42b2867f10b6 0x2ce64318b2710d2 0x21845a6c3b70b15 0x133c435875d0ade) (w 0x19dc33985a50b76 0x1c1c3b3838d061e 0xd9c0c889330f76 0x2c9c2b2885f1672))) (q (q (w 0x21bc59d8869075a 0x218c33f885b1626 0x218c33f885b1602 0x2c9c2b285630322) (w 0x19fc579885a9603 0x21b42b185650322 0x2c044e288631486 0x21a45854af3964e)) (q (w 0xf0e00c83c29603 0x1994585c2170b69 0xa545804b27926e 0x10e439183c29603) (w 0x142c2aa86cb0876 0x2ce60d5838c8e47 0x2c825a7c45314ad 0x12642754b518c82)))))))) (q (q (q (q (q (q (q (w 0x35c25c4b53875e 0x16625aac4f109d6 0x2d661e48b578b7a 0x1a2451cc5a51471) (w 0x4741014b5b8cca 0x16625afc02b16bb 0xfac3084b618792 0xf0c21c4b6387da)) (q (w 0x47427843c38876 0x4c17881ee96cb 0x10f42c7866b041e 0xe7c22c85ad07d2) (w 0x1d9c42e88670da6 0xdcc0e940138f3a 0x85c2d682cb0e3a 0x190453b86650d16))) (q (q (w 0x14a4009873d0942 0x20a442e88670bc6 0x1ccc54f89b30f3a 0x139406284c112b6) (w 0xedc3dd874509c2 0x10542098438841f 0x12c040869c85e3 0x123c21e84390f96)) (q (w 0x20a442e861108a6 0x16244348b4e8103 0x12c00a869c873f 0xe7a369c43d0872) (w 0x138406286d30102 0x21841db89f709ca 0x16b438f885d1052 0x128432086650b4a)))) (q (q (q (w 0x83c17880130e7a 0x138427284c1018a 0x256c3a2879d0e66 0x217443383b70f76) (w 0x4e4fb886110e2 0x138427280c50941 0x83e589886e8103 0xe7e3dd879d164d)) (q (w 0xe7a3e5c67b10dd 0x10f21cfc6cb0ede 0xec42af84e50302 0x14a4320839f08b2) (w 0x21c442e8867041e 0x4c2fc89f710c2 0x263c39987bb0e8a 0x19a2009c52512b6))) (q (q (w 0x1dbc585c6651616 0x1a0c3324b278d96 0xe2453b4b4f8c06 0x74c4bb823296cf) (w 0x2bc42ee83fd048a 0x17943038b6703ce 0x26cc3bb882910ce 0x21b43de89f5153e)) (q (w 0x1c7436c85a70ec2 0x2d3c2d985b10dd6 0x217443385290a4a 0x1ef44fa87bb0f3a) (w 0x117c4ad898f0abe 0x21c44fb801310da 0x189c065849e8027 0x6942af46d98c52))))) (q (q (q (q (w 0x219c320839f08b2 0x17e44ad898f10ba 0x218c43887cb0b12 0x1b62375c5250a52) (w 0x16b44da873b0ade 0x217443386410cca 0x14a43dd879d0f1e 0x117c1cf87cb8a4a)) (q (w 0x14a442e886708b2 0x21aa1cfc6410a4a 0x136c43886eb0f96 0x218c009867b10de) (w 0x17945b386068dd7 0xe7c2af86eb10da 0x218c438867b10de 0x256c4c7801309b6))) (q (q (w 0x2a721cfc7bd13ea 0x2c5a375c82b0236 0x12bc37c47cb8242 0x25de1b3868a9057) (w 0x15bc39185d38ba6 0x2174433867f10b6 0x1904294850509b6 0x26cc39986d910c6)) (q (w 0x1eec54f895b0f1e 0x14a432089b50e76 0x142c26d885d10ce 0x4c438839f0a0a) (w 0xe7e1d784f08027 0x104c2ed47238b16 0x4c4374a9d8836 0x1dca009c8630cf6)))) (q (q (q (w 0x26442ad4b178d3e 0x19fc5554991871a 0x218c54f89b30d1a 0x4c33d886f0c82) (w 0x2c22009c87110c6 0x189c31486d90196 0x1644021865f03da 0xebc37c88590b16)) (q (w 0x13bc2758aaf023a 0x13ec414885d15ba 0x2aae28787ed0a0a 0x8aa56ec0430d25) (w 0x277c09f422b806e 0x168c1f6859a969f 0x2da61e984f096cf 0x1be25b5c7070721))) (q (q (w 0x158a5b6c11b022e 0x2dbe0098865090a 0x1c4e29185350e25 0x2dbc59d848b0ac5) (w 0x25da59dc01310ca 0x190459d886d0bca 0x2a7c4d9887110de 0x219454f89b30e26)) (q (w 0x21c443786410026 0x25d2009c85b10c6 0x158a389c285064e 0x19ec00949779362) (w 0x148c2b2401390c6 0x2dbe2f1861a9677 0x4e431867f0025 0xe2a5b8c6610d19)))))) (q (q (q (q (q (w 0x192c59e8327050a 0x192e347868d0c9a 0x115c5b9c5ef0c05 0x122c2428af296eb) (w 0xfac5aa4b778ac6 0xf245aa4b798746 0x16945b74b7b8746 0xe842de8aee96df)) (q (w 0x2dfe24c862a96fb 0x2d6a5c0c67f10b5 0x1e525adc9b30f3a 0x14dc1d64b838d3e) (w 0x18fc33845398a72 0x117c49c4b85861e 0x14a459785b6970f 0x157c10a83e70a4a))) (q (q (w 0x263c30186070aba 0x2e263de895b13ea 0x14b41b7875b0ab9 0x166401782028eb7) (w 0xb541614b8b8b36 0x19ca5c6c30d0616 0x2e461c68b8f861e 0x124a5c9c30f0721)) (q (w 0x184c30882211602 0x2c0618786708927 0x2e5624e810909cd 0x189a5cbc5c50759) (w 0x17042cc4b9989ba 0x2d862e08b609737 0x196a5cec12116d1 0xcdc338830705b6)))) (q (q (q (w 0x40c08787ed10b2 0x134c5304b9f81f6 0x2e8e2dd8acf1743 0x2e961d185c514c1) (w 0x166c5c584a3168d 0x2b1c5308acd0cee 0x2e225a3c5bb174a 0x197442e8867034a)) (q (w 0x20ac2754ba78b12 0x2ea61b3838c9057 0x2d1c436845f174d 0x179400988690866) (w 0x10cc4348b4710da 0xd9c1c74b478026 0x2d1e2b88b46974f 0x178c2ee83430d15))) (q (q (w 0x195c31f84930c52 0x29843378677074e 0x124e4348ba510de 0x27bc548843714fd) (w 0x1ddc3dd878f0ade 0x2b744da4437953e 0xa9c20784370dd6 0x189c31683ad0c8e)) (q (w 0x13c424c84a301f6 0xeec1d9886109d6 0x16942c583af076e 0x19fc5d2885b0926) (w 0x20a442e886710d2 0x1e9c2b780130866 0x1eec3c787671266 0x2d1c4358a9f0eee))))) (q (q (q (q (w 0x18a2153c86f10ca 0x1a7c1198649053e 0xeee41488670db6 0x1c7c29286470d11) (w 0x181c12285ab0776 0xfec54785dd0c06 0x2bc422f85e507fa 0x15bc42e886710da)) (q (w 0x1e3c49987a70efa 0xa9c54f87770f76 0x218c4378b4710d6 0x1dc410842a790ca) (w 0x1714301886c8777 0xfc453044378b4a 0x24345d344938746 0x169430187890e22))) (q (q (w 0x2bcc1d3848714c2 0x179433f849310b6 0x158c0c8886d08a6 0x4c434856516ee) (w 0x1a3a36dc863054e 0x1e9c1ba89cf0bfe 0x8ca53fc1911266 0x10da56ec6990dae)) (q (w 0x15a44368a7f0bca 0x148c2498a61174a 0x24cc3be8535101a 0x1b6c298853315e6) (w 0x21a400982a710c6 0x1eec3c786268027 0x275a21bc56f054f 0x16942cc46db8106)))) (q (q (q (w 0x2d1e15b830c94ff 0x196a5bbc3310ce5 0xdc0a04bab85ca 0xe8c1d38af2975b) (w 0x107420f8562975f 0x17340ee865a9763 0x2ed63c787ba9767 0x2e2a5bbc65316ed)) (q (w 0x4040c44b8b958e 0x13f40d5855e976f 0x1e925dcc3370fda 0x2c4c0094bbb88be) (w 0x2ef62e28aee8027 0x16625dfc1a514f1 0x14451f4bc1879a 0x21ac2b7858a947f))) (q (q (w 0x2f0e224899f075e 0x1b7a5e2c6570ce5 0x13c236fc2890d8a 0x168a4a8c3cf12a2) (w 0x2f042e184f116be 0x23437c4b5f879a 0x1e9443640918122 0x2e2a37cc5a50b76)) (q (w 0x1be637c86771772 0x1a4c2d283bd0b15 0x18b431f80c70cde 0x2f0a5dcc56f0c4e) (w 0x1d9c0cf84011552 0x1fb41d685a50eaa 0x2d845e089330f76 0x2b94251857116be))))))) (q (q (q (q (q (q (w 0x217c437886910c2 0xcdc5c54aa98026 0xa1434f4b5f8cee 0x1c7c12586491717) (w 0x179423286050d12 0x16942dd886d0f52 0x13d427e87ed16be 0x20a442e886709f2)) (q (w 0x1d543be86f90f4e 0xe1c3024bc79266 0x16ec43687a90bca 0x67c3f68b5f0b4a) (w 0x24cc3be8bc714f2 0x21bc4328aa90ae2 0x2bbc5884aa990c6 0x298431f83a70d12))) (q (q (w 0x20aa588c8690cde 0x2f0c2c58407075e 0x2c42415c9510ade 0x2d7e437882b0b4a) (w 0x216402182a50d39 0x47437587250c5a 0x13ac27883bf0932 0x16341d783df003e)) (q (w 0x2184414885d0b16 0x2b442298b5e877f 0x1eec3aa87a70ece 0x4c42f88611266) (w 0x1a145cc46eb90c6 0x9f40d2838f14f2 0x2bc42ed85e30c2e 0x162c1d7844907f2)))) (q (q (q (w 0x4c42f8b110b4a 0x24cc3d387070ade 0x1ddc3dd878f0ece 0x21ac375886f153e) (w 0x1bac2298ad08dd7 0x219455489330eaa 0x2544599844e8dd7 0x2af242cc3cd133e)) (q (w 0x35c2784aa98906 0x216657283cd10b2 0x1ed255ec3670d19 0x2d6c3ac47b588a6) (w 0xf145aa47578eae 0x16c2264ad18746 0x13c45b687ec9623 0x216442f4b338a1e))) (q (q (w 0x19043324b5b8026 0x21942ac87590f3a 0x114c2d2886f10e2 0x15c45e08b5b0dd6) (w 0x2d723acc01310be 0x2ccc27887ed0006 0x47c5454b338a1e 0x87c599875896b7)) (q (w 0x21941e68bc10b46 0x217c2b886eb10e2 0x6942ad47598026 0x21bc59286410eae) (w 0x1e6c4d98abc8eaf 0x2bbc32085a50cca 0x37255ec67f10b6 0x1ed43ab4b2581ca))))) (q (q (q (q (w 0x21c4432875913ee 0x126427947578dd6 0x189c32f882a8eb3 0x218c5df8aab0932) (w 0x1d9c2b7801310be 0x21c443587bb0f1e 0x2aa443647b590de 0x143c3f683bf0b4e)) (q (w 0x1ed422985590aba 0x15bc009885f09b6 0x1e3c3b389330eaa 0x21bc438886b0f76) (w 0x181412285dc877f 0x1c7410681d30bd2 0x190c322866b0b1a 0x2b842d3846908ca))) (q (q (w 0x20a442e886710da 0x24cc3cc877d0ade 0x2a7c3bb87bb0ece 0x100455e45e990d6) (w 0x190e2ac84530892 0x177420880510e29 0x16b430885e30bb6 0x126c24e801b0b4a)) (q (w 0x164427084e50b16 0x114c2f48643075e 0x21844fb855910c6 0x20a442e8867077e) (w 0x1d542b7801310be 0x1d9c4ad87471266 0x21ac54f87770f76 0x21943ab886f10e2)))) (q (q (q (w 0xa045c543bf8dd6 0x16bc0f5858c8ab3 0x190e17686668bd3 0xaaa375c10f0319) (w 0xebc2c547578592 0x1c743c9864e8f6b 0xf0600c83c08f27 0x193a3f6c07b0899)) (q (w 0x131c3c9482b9706 0x47c27744c785a2 0x131c3444aa98962 0x2c4c1df44c78d1e) (w 0x2aae2108610877f 0x2ef2510c4751441 0x294a55ec3ad08f6 0x35415e4a5388f6))) (q (q (w 0x13bc339863d0cfa 0x2b861108618857b 0xf344cf8a85089d 0xe841e28abe950b) (w 0x1eae21087aa9627 0x295a555caab15dd 0x2d763d887ab8f56 0x2afc5afc3ed15dd)) (q (w 0x2db623d83a10cf6 0x19aa5c1c41f14bd 0x150c2af4947928e 0x169442c84530c06) (w 0x2a3c51f48599782 0x2bc43bb89f50bba 0x219c2b78a9f0f7a 0x21b42f2801310ba)))))) (q (q (q (q (q (w 0x11444ac8aa6947f 0x180c28e80fb0f12 0x16942aa84eb09e2 0x21941e68bc110b2) (w 0x2166009885f077e 0x1d1427283c113dd 0x12c0c543c18f76 0x12e118814f0bbe)) (q (w 0x26d43668af50781 0x14942aa84690e3e 0x13ec2af43c18a52 0x1d5402583c11712) (w 0x1a44499877712b2 0x21ac42c8861153e 0x219c43685e5147e 0x1494009882910ba))) (q (q (w 0x218c33f885b0a52 0x2f021e0c865077e 0x169457748598b76 0x11341d784010b16) (w 0x111c290486d889e 0x1772553c4f3147f 0x189c31686830692 0x3ec0a28aa70932)) (q (w 0x21b403d89ef0316 0x114c42c886b0ade 0x1d9c4ac87550abe 0x1a4449987771426) (w 0x216c2918a9f0f76 0x218c2b883c10cfe 0x217c4378865077e 0xffc2ed4aa78026)))) (q (q (q (w 0x178c394856f0096 0x114c30889b5164e 0x19942af85a507ca 0x1ddc3ce89590eaa) (w 0x2a7c3dd86911266 0x12e43886410bf2 0x149442e8867154e 0xf0433f885b0a52)) (q (w 0x21941df88630ae2 0x1482394c01310de 0x11d455e84a314c6 0x2a4403d814510da) (w 0x298e3dd876713de 0x29844bf85a51785 0x13c4251851d079e 0x15bc53180fb09de))) (q (q (w 0x21643dd886b0ece 0x217c437857110d2 0x16fc59948598026 0x298e1e68bc10b46) (w 0x21ac2b78bb50db1 0x142c4da873b14c6 0x1ca442c88710c82 0x148c42e886710c2)) (q (w 0x4c42f85290a4a 0xefc43185710782 0x1392394c86f10ca 0x16641d383af173e) (w 0x21662b885bb15de 0x1c7c1ee83e50b15 0x434084814f0d3a 0x21b403d89ef0316))))) (q (q (q (q (w 0x114c42c886b0ade 0x1d9c4ac87550abe 0x1eec34889330e8a 0x217c414885d10ce) (w 0x219c025886f0026 0x4c294852510ba 0x15c41e0867f10b6 0x1ca443283bf10c6)) (q (w 0x53c5dc404b90de 0x84426e84df1522 0x1d5437c886b0ade 0x24cc509876713ea) (w 0x219c54f87bb0f7a 0x27dc27d882910ba 0x1c743b884f909b6 0x12c2aa84f9136a))) (q (q (w 0x15c41e085f90e52 0x2174433867f10b6 0xefc43185290a4a 0x28aa025c86f10ca) (w 0x8c42f043bf8546 0x1be610083d08783 0x12e431867b0095 0xf3427880d715c9)) (q (w 0x20a61e38b9a8e53 0xe4242cc2190405 0x1c1c2af866b0c02 0x1eec499898f0f3a) (w 0x694025455f92b6 0x5942b4404b90ca 0xf1425884ea90b7 0x219e0b2856290cb)))) (q (q (q (w 0x4c42f804b175e 0x14d4431486d90d2 0x2e02436c04b10da 0x21b440687a906de) (w 0x2ebc0b285630a46 0x12c009885f10d2 0x3ec4f747a990c6 0x113c2248a5d00f6)) (q (w 0x217c5d78165078a 0x2bcc0c888690026 0x2e92436c04b0a66 0x19924fbc61d10d2) (w 0x1e742c5862709ba 0x15bc3dd87670f1e 0x2df4507886b0b4a 0x21844fb88710c82))) (q (q (w 0x14cc57987a910da 0x59443185690ac6 0x4c42f804b175e 0x13aa009c20f10d2) (w 0x1ba438f404b878a 0x4044d4420f8552 0x1ea6353834e89bb 0x19c242fc4d31755)) (q (w 0x108c03b486985ca 0x21b6268852090d7 0x26a601580d70391 0xb324fbc3cf09e1) (w 0x84c12684190992 0x1b3a0b6c16f02da 0x22220b7c3750a5a 0x8b413b424d8652))))))))) (q (q (q (q (q (q (q (q (w 0x10663518a4c859b 0x2642264c0950899 0x1a72351c50f0652 0xe32367c14d029e) (w 0x1a324c8c32106e2 0x28ae1b8838d059e 0x297629e853b0759 0xc7c1c64a638ac6)) (q (w 0xd945834aa786c2 0x2c4174af19266 0x216257ac881001a 0x2bd2136c02704da) (w 0x23c13c4859800e 0x2c9e149827695eb 0x1142599c28d04ed 0x81c13d4b81812a))) (q (q (w 0xbc13d4b899466 0x2e6612082729717 0x21625cdc29304f1 0x12042b348599102) (w 0x39c0a98178973f 0x2ee610f8206976b 0x1da5dec1f504e5 0x2efe0bb817904c2)) (q (w 0xeb25e1c27d1499 0x28bc4224bc7878e 0x1a943f68186945f 0x61e4a9834d0e02) (w 0x1c0651481e904f5 0x21123f6c30d144d 0x2f264ec811f0242 0x28a25d0cba10cdd)))) (q (q (q (w 0x1c042c84bcb84ee 0x29845d98a668e03 0x280e50186029767 0x7a414d82a30fd9) (w 0x245c3db858d0c5a 0xb023f6c6030efa 0x1b1c3954bcd85b6 0x13ac4d484f08e57)) (q (w 0x2f462b885a2979f 0x27625e9c67b12cd 0x27625eac95315ca 0x1da42c84bd789d6) (w 0xa344f5476985ee 0x13bc4ec4bd983b6 0x190418e86ee97b7 0x19bc4a18a3c863b))) (q (q (w 0x1bbc17a863f0de6 0x162c3c686288ddf 0x19dc33985a50c7e 0xc7447686ef061e) (w 0x3ec5e48a270546 0x1e0c33f889317b6 0xebc4b3884515da 0x254c4ec8bd7079e)) (q (w 0x2f4c4ee854b11d6 0x206a18ecbd513b6 0x148c29b868d06de 0x1bce30782768ddf) (w 0xc1410f8ad3040a 0x148402c805f151a 0xa6c1518a270dde 0x101c47583cf0c52))))) (q (q (q (q (w 0x27644a983c5063a 0x284c2a589e112ce 0x16942c587651366 0x2f5c1d78bd313ba) (w 0x19dc5a08bd513b6 0x1e361168bca8f07 0x52c29085371035 0x1a141a74a3d828a)) (q (w 0x1ddc3b586a70bba 0x183c3c646858eca 0x1a145148095089a 0x27842d2858b14ce) (w 0x254c4b3840713b6 0x2f0c13b46858c7e 0x1a2c3d78a2913ea 0x1c023c6c36f0bca))) (q (q (w 0x28a23d7c7a7122e 0x184c110800b051a 0x23a43d7868b0bc6 0x206c229836f0f1a) (w 0x16402f8159151a 0x2e8431f86570a42 0x2f4c4ee83af0cde 0x101c3c18bd513b6)) (q (w 0x259c2a5895317ae 0x3ca3d7c31d13c2 0x13640ac82df0262 0x1d944d986ef0a42) (w 0x169433686850b16 0xebc3c18a3d0f5e 0x2f544ed8bd313ba 0xf1418e84070012)))) (q (q (q (w 0x152c4b3895317ae 0x28b2079c9d909de 0x1b64117829f0b5e 0x1edc1a7834d0b16) (w 0x1e9c1b786a7122e 0x14dc377881b0f66 0x210c47189670a9e 0x4c632084bd0a96)) (q (w 0x9dc336c27d174d 0x1c043b587111452 0x23a424187d9032a 0x2a3440d84530f1a) (w 0x148402c805f02b2 0x3cc47686410262 0x101c33f8893147a 0x276c4b389dd063a))) (q (q (w 0x254c5eb83af17aa 0x3ce2a58bd311d6 0x14840ac81551089 0xeb420083cf0a72) (w 0x27645eb83c501e6 0x4c64b3895313c2 0x19042c58b1b0d15 0x17945d988ed1236)) (q (w 0x277447583af11d2 0xdbc5ea89db17a6 0x19fc44981311036 0x254c5eb83c501e6) (w 0x152c4f0896713b2 0x289c1518186863b 0x65427780fb1792 0x28a449280950fb2)))))) (q (q (q (q (q (w 0xdbc18e8475089a 0x224c098881b0296 0x3cc1d684010cfe 0x2f5c1e28bd311d6) (w 0x259c4a989d913c2 0x9451740f38a96 0x12bc098c4f108a2 0x254c4ec896701e6)) (q (w 0x246c2f287ec830f 0x278433f8bb31126 0x12b447584a30932 0x23a44ec896701e6) (w 0x276c4ee89db0a96 0x11d40c383cd09d2 0xeb4256895308a6 0x259c4ec80f30946))) (q (q (w 0x28bc226418793c2 0x12bc4a9818712a2 0x61e4ec896701e6 0x254c0c383c50261) (w 0x259c4ec80f3095e 0x259c28e80f28263 0x269c1c840f38262 0x61e06a81cc8263)) (q (w 0x2e2410381db0481 0xc765c4805f1436 0x199a342c5ed0d15 0x10645d346ef8f3a) (w 0x10242904419850e 0x1e0e0fe830a8e03 0x1e360e581c904f5 0x11341e680631711)))) (q (q (q (w 0xc5c09847af889e 0x168c10f82028263 0x69c1c742038b32 0xa8c41947ed86ca) (w 0x246e1e685a2908b 0xc1a101c3cd0405 0x8140ee821b0586 0x15bc3134953971a)) (q (w 0x269e1e28bb292cf 0x169431f8b030c09 0x23f24ecc6770ce6 0x109424b49db93e2) (w 0x2776509862a892f 0x23c24f0c2a305e5 0x289e2c085831782 0x1132514c3cd09e1))) (q (q (w 0x15e45084a2d8806 0xfe42f04a2f8732 0x2bb61f684f0947b 0x254e4a980271719) (w 0x2c0e01380290b45 0x18b258dc6410ccd 0x114c3034bc39426 0x2bbc1f6844e9793)) (q (w 0x16ec2cd447b88f6 0xa741b5834a9797 0x15a429d816486d7 0x2f562b280f297a7) (w 0x102a52dc1e914b5 0xfb41ec4bd7883e 0x99e133800a97b7 0x158a5eec5e50d15))))) (q (q (q (q (w 0x18a25efc67309a6 0x27140094be18ade 0x2f96231860897c7 0x2f9e446814b1029) (w 0x2fa644d814b1045 0x10ea5f5c14b1035 0x28dc3484bed88be 0x1c3934a3786ce)) (q (w 0x9025f7c8f90016 0x72c1394bf184aa 0x1c0e4800b000e 0x1c4194bf38016) (w 0x2caa5fac8970016 0x2cae13b827300b2 0xb025fac00d17e9 0x72a5fbc35d0cfa))) (q (q (w 0x345f94bf98476 0x2fee26684b897e7 0x169c37745198a32 0x109c50346ef8f5a) (w 0x2ffe309861917fb 0x9ca600cb6707a9 0x168a601c2210436 0x133425a4c05875e)) (q (w 0xd601a813a980f 0x3026230846d117d 0x1f9a605c5230ac5 0x1fe2606c8270a1e) (w 0x173a607c8e10a1e 0x26c430c4c1195da 0x30560fd830c9827 0x206260bc5950cdd)))) (q (q (q (w 0x19044604c198a5a 0x307632087e29837 0x307e2b28a710a89 0x30861ae80d517ed) (w 0x9ea611c56f1105 0x10b403b4c2586b6 0x309e214856680ef 0x30a61d083a30a89)) (q (w 0x159260ccc1911a9 0x2abc0914c2b9852 0x7fc13c4c2d89de 0x15c42cd4c2f9606) (w 0x12341d64c318cfa 0xac13c4487890e 0x30d60c38c33804a 0x19cc32d83a315a9))) (q (q (w 0xb2c20a884e95ab 0x1a24301824b0426 0xc12427c6050d16 0x117c2ae4c3784d2) (w 0x9e402d82409873 0x88410d81db1806 0x30ee2d386049807 0x2df261ec0390275)) (q (w 0x9da61fc3a31362 0x1e3c3164c4180f6 0x2b862e38ae09887 0x61a622c48f0759) (w 0xc141858095012e 0x134c60f4c4784f2 0x17944be4c498aca 0x2d5400283d69897))))))) (q (q (q (q (q (q (w 0x17944aa4c4d8972 0x1204049844c92ab 0xdf40f0837e989f 0xf6420f8abe86fb) (w 0x25143de437f8f62 0x140c3f849458ade 0xbc5e74c51913e 0x174262ac00318a7)) (q (w 0x98c4f54c5787e2 0x145c2754c5983c6 0x13ec28187fa98b7 0x201c27e88ec98bb) (w 0x143c3fb4c5d98ba 0x36c1614c5f918e 0x18d616d863518c3 0x1732631c30104f5))) (q (q (w 0x1252379c3f10de6 0x158c632c3a3074e 0x317462f88d298cf 0x31a616d830498bf) (w 0x1d72635c78b0d15 0x9ca636c4eb07da 0x3541614c6f80b6 0x1eba638c30b060a)) (q (w 0x31bc13c47af812a 0x88c10f827898df 0x2f6c379844e98e7 0x11ee1d0847a98eb) (w 0x31de1d0840b1229 0x2eda63cc5c717fd 0xfb433b4bb78326 0x117c43b4c7b89d6)))) (q (q (q (w 0x36428c4c7d910a 0x21ae02b886a8a33 0x2b4a2fbc5850bed 0x24c0484ad38b06) (w 0x2ed61bb8bb48123 0x3052405c00d1015 0x15445754c158242 0x2e961d28ba495d7)) (q (w 0x1baa5cac54f1729 0x152c4ad46eb8a9e 0x28be0e38a2e98ff 0x1eba3c9c57f0f25) (w 0x6a40b747af8006 0x31e60ed8c7882df 0x2cf24e1c3a11385 0x15ec4294b3d8afa))) (q (q (w 0x2bde2a78af690a7 0x49e09380050251 0x30e2094c54917d9 0x78c5ec4bed8a92) (w 0x1a8e0d586a297b3 0x22261cca3318e9 0x2fd2044c0010d5a 0x7ec5c646ad912e)) (q (w 0x31d62b7858c97eb 0x320601785951771 0x205200fc01f03dd 0x9020f7c7c508c2) (w 0x320e1398c6f04b2 0x281a642cbdb0891 0xedc2c74c878742 0x1ec0f482789913))))) (q (q (q (q (w 0x32362d28bfe9917 0x323e2c185850c25 0x13c2648c4450b45 0x7cc4f54c9387ae) (w 0x941854c9583fa 0x321e64385ce992f 0xf6264cc5e3142d 0x17c5954c9b98ee)) (q (w 0x166c5b385d0993b 0x133424a85628ba3 0x16da64fc3a3074e 0x118c45b4b17962e) (w 0xac41824ca18fb2 0x24042d389089947 0x329e006878c994b 0x1c005800d0e9d))) (q (q (w 0x30042d14ca991fa 0x32ae32088d09803 0x18f232ac6550c79 0x34c0b04cad8c7e) (w 0x31bc012809a995f 0xfd40204cb184f2 0x112428d8a429967 0x32de08e8306996b)) (q (w 0x32e647e864111f1 0x343a7864117dd 0x32ee65c80070016 0x32f62b184ef06fd) (w 0x1c005800d039d 0x7f42e84cbf8b02 0x330e157880a9983 0x196a662c00d0391)))) (q (q (q (w 0x19044824cc7899e 0x332e1238adc9993 0x2b0a666c6411111 0x134c5d94ccf8ade) (w 0x2d362b78b4c99a3 0x1a72669c5a70ccd 0x1a720a3c149028e 0xdd4523414981fe)) (q (w 0x1d8e3b18a4c99ab 0xac0fb8cc3060d 0x33662ac871e99af 0x325a66dc1fd1861) (w 0xfc433b4c97804e 0xae4157865a99bb 0x321e6438bfe8573 0xc1266fc11f060d))) (q (q (w 0x1ee43814ce183fa 0x338e23f86188f73 0x18a2672c2a305e9 0xcd465f4c6b98d6) (w 0x14542244ce78662 0x1c0e5451589d6 0x52c40c4ce9801a 0x16e2676c18b19d7)) (q (w 0x15bc46d4b2f965e 0x33c624483ac99df 0x1fda52fca5f155d 0x13ba679c10f0202) (w 0x143c53c4cf581f6 0x33de07988eb100a 0x2c00680071335 0x9c120827699f3)))))) (q (q (q (q (q (w 0x40c4474cfb8006 0x40c43c4cfd8fe2 0x1f6267fccf30fde 0x3a680c19b033e) (w 0x239467c4d038016 0x34003872099f3 0x2fba682c8f10016 0x120c30c4bef801a)) (q (w 0x34261f6890a9a0f 0x2eda685c10f05ed 0x6741c64bb78296 0xb3c0e94d0d862e) (w 0x72a687c57f041a 0x48a688c1170236 0x2400183390662 0x5d4039853e9a27))) (q (q (w 0x160c3374d1582f2 0x14c1334d178b0e 0x2a944ba426780b6 0x34660ce8800954b) (w 0x10f2582c3191609 0x118c4b94d1b876e 0x29ac5af83ac9a3b 0x1c72535c8cb1362)) (q (w 0xca459c4b5f8a4a 0x347e2ab868c9673 0x262a57cc37115f1 0x11945b94d21992e) (w 0x348e2ac879496e7 0x349629485250e3d 0x348e1678d230c9d 0x2a6a693caf90d15)))) (q (q (q (w 0x14a45af4a9b8a16 0x34a630e8c7096bf 0x19921e8c1ff07a1 0x6c0f84d2b87ca) (w 0x166c63985d09a5b 0x28ee2608a3a9a5f 0x28f2698c07b089d 0x7c2c64a3d845a)) (q (w 0x245c36885a71586 0x22c4f1401f8d32 0x34ce3bc85dc93c7 0x286a69ac09504ed) (w 0x7ec13c4d37812e 0x2dc453c4d39812e 0x1a7c69289330f4e 0x1d544c8838d1536))) (q (q (w 0x34ee49987071266 0x113269ec4071351 0x1a4a69fc08d080e 0x9f45a44d41829e) (w 0x35162dd86709a87 0xe3a6a3cb3b0e05 0x2ffa50ac68f142a 0x1ef26a4c98304b2)) (q (w 0x185a6a5c5e51a66 0x1ea43484d4d8922 0x152c0d28b1c8f53 0x1ec41d18a6a8a97) (w 0x9f44ba4a6b88fe 0x33940c2834c963b 0xd9c37686fb1266 0x15a20c2c8d10546))))) (q (q (q (q (w 0x14ec24346ed8902 0x205c6a7c5690aca 0x6840cb8d518faa 0x10626a9c38d0322) (w 0x114c24087d50342 0x1c1c6a988c69aab 0xd9c46581850a96 0x191c39e849e830b)) (q (w 0x534314862d0d92 0x28dc5718a13045e 0x2af26a9c367153e 0x11fc52189c30a62) (w 0x26543f64d579196 0x1f5440b8a47050e 0x158c0da81b10a46 0x355c4678d550ad2))) (q (q (w 0x354c07989a3138e 0xc5418883170fee 0x23342b781851356 0xa8c1b3883b1192) (w 0x21e23f6c87911a2 0x5c4f74185830a 0x534517810b05f2 0x69437b8231045e)) (q (w 0x1a4451b8ae31aa6 0x20ec46480f3118e 0x268a4cac2a306ce 0x1e9c0da89330dda) (w 0x2764143868b0faa 0x19cc4de863f0bca 0x354446349d98cee 0x6440d281a1032e)))) (q (q (q (w 0x19ec4624d519196 0x26542c489d89ab3 0xc4418b87f70fda 0x61418789ab062a) (w 0xd9c43c8d5911a2 0xa1c5f24185911e 0x1fde23089388fdb 0xb3243cc1e905f1)) (q (w 0xb360c5834f00f6 0xb324cac07b04f1 0x270a166c6c3155a 0x2d7c0e949ab88e6) (w 0x1ec0f4827093b3 0x2ab6243856884e3 0x9d25f2c10b0d25 0x19ec4e34275845a))) (q (q (w 0x3576187854a9ab7 0x357e1fa83f30c31 0x2ee26b0c46519b1 0x1b4434c4d63804e) (w 0x2dfe31f8b7e8da3 0x15aa6b2c5c51825 0x18c50d4d67890e 0x245424b844c9ad3)) (q (w 0x1b0e3618aea892f 0x19da2e5c5cb0cf1 0x1c445c84d6b937a 0xf842dc4b918d22) (w 0x35022dcc58d0b22 0x35b634c8d41829a 0x178c2f28a59119d 0x2f960838be494b3)))))))) (q (q (q (q (q (q (q (w 0x181c30283e50b6d 0x1a426b7c24b04a2 0xe346b8c71101e6 0x231c4478367034a) (w 0x142c695893a9ae7 0x1a2c127869f1a4a 0x24cc5a487990f4e 0x228c0d283670f72)) (q (w 0x231c079883b1192 0x32ac46888d3111e 0x35cc19383211ab2 0xd9c2a54d7391a6) (w 0x1b8458c82889aeb 0x17b40e986c70d36 0x144a363c68f1456 0x2e5a289c6cb0e96))) (q (q (w 0x1b8630b86190be6 0x1b843a5c4891889 0x19c464c861a972f 0xd2c06387568ce3) (w 0x9f44904757869e 0x3116447836701e6 0x1dc256bcad71721 0x16342dc83e116be)) (q (w 0x34825c8c56f128a 0x9e46388c6f1946 0x1d9c56b8b9103d2 0x35ac49987bb0f4e) (w 0xe345d3830f0426 0x23244518c451ae2 0x223c1b388c701e6 0x35644688d730cba)))) (q (q (q (w 0x2b5e2fc818510c2 0x223c1b380f31241 0x31161b38d5c9723 0x31bc61a4c99911e) (w 0x30d60fe8783060a 0xd2434586491aa5 0x352c16687a71a43 0x30d4466856f1266)) (q (w 0x3cc41d88c91932 0x23444478367118e 0x17946ac818510c2 0x233c5c8828504fa) (w 0xb6c56a4ad795ae 0x69456b4b918ce6 0x31bc5cc48c7918e 0x262a5ccc1f315af))) (q (q (w 0x89c5644c99822a 0x354e0f4858e9593 0x17826aec1af02f5 0x35ae2b78a9f0eee) (w 0x35c616b82dd0609 0x22cc0e9885315b1 0x189c52c85ed0982 0x1ee42b7868b153a)) (q (w 0xc9c6ac88d11956 0x284c3b38991071a 0x9f438387a70eee 0x2d244998a9f0f76) (w 0x20ec46488a3119a 0x234c4478367118e 0x9f41878c3495b3 0x35661b38ba7071a))))) (q (q (q (q (w 0x6144478ad910ae 0x11fc5b68b5c95b3 0x2686465867b1342 0x2d762c583df0cc9) (w 0x2a742f688531476 0x1a2c26080cb053e 0x1e744b38be10e06 0x245c3ba87b71366)) (q (w 0x15bc38387090e16 0xfe42918a008eeb 0x26ac52c8a6b1486 0x2e9c13e89c71346) (w 0x2344655856f0eea 0x20ec46488a31342 0x234c4478367118e 0x7a4d0c8cd15b2))) (q (q (w 0x2e9c38987a70502 0x15bc3ba868b1322 0x271c33d88d11956 0x23344d088cf0bca) (w 0xbac41d88c91146 0x614469888f06ce 0x268a00fc86115b2 0x148c2f288cf1486)) (q (w 0x234465587030d16 0x1c244d989c70cf6 0x218456c801f1ab2 0x223c1b388c7030a) (w 0x2d04345401f91a6 0x2ba24d0ca590eeb 0x185c3388c830b4a 0x20c1d9843c8ce3)))) (q (q (q (w 0x12f43ea8a9d0e9a 0x114c4d884910d8e 0x232445185f90ce2 0x231c2a9883b1196) (w 0x84c187827d003e 0x1ccc5d38367071a 0x1d9c54f877712b6 0x21846ac88cd0f76)) (q (w 0x352a338c88f030a 0x19c446785e51a42 0x24cc3d389a11166 0xc3c10988cd0ade) (w 0x2e9c1c68d5904fa 0x5340a7814b10ae 0xd9c463883b1192 0x19ec468801f111e))) (q (q (w 0x19c60c288c510c2 0x1c1c5d3827d0599 0x223c1b386711266 0x355460542cd90c2) (w 0x355c4678671948e 0x19c44de46c786ce 0x26cc3638589130a 0x223c1b388c70e12)) (q (w 0x19c60c2867b0ae2 0x1e9c0f486a90ced 0x23343638c470ade 0xe346ac827d061e) (w 0x19ec4688671174e 0xd9c46389a3138e 0x61400f82cd111e 0x1f0461d401f90c2)))))) (q (q (q (q (q (w 0x7cc63842cd8b4e 0x1aa60da85648ce3 0x203a00fcd51003d 0x20c37546c78632) (w 0xddc1bc88588f83 0x435981508fab 0x1ace04b82788003 0x20ee42c85c71109)) (q (w 0x215e1c9839709cd 0x1ec0f482790025 0x171c30c486184fa 0x231e14183909167) (w 0x25451948c9862a 0x268602a817c9197 0x1a624d5c3751029 0x21c00049bd8622))) (q (q (w 0x96c4c14a01810a 0x11641f74a3b84c6 0x9ea1d8c3b109f2 0x1a8443c43ef812e) (w 0xfd401f46bd8d7a 0x1f4c22f87e087eb 0x13ec48348799812 0x29662ae855b08da)) (q (w 0x9da535c4d30571 0x1fba56cc2350516 0x2126ca1f049a 0x7cc13c4ae9907e) (w 0x2c6744b6d851e 0x302e19c86729813 0x32ae006800b02c1 0x1f325f7c8f917dd)))) (q (q (q (w 0xc12674c7e50632 0x150c54a4d218392 0xdd4411454397da 0x14ac293871e9aab) (w 0x14ae1ba87b88a4f 0x31c26abc30f0ced 0x15ec3324d5983f2 0x43c43d4d738afe)) (q (w 0x140b04d77918a 0x114c05e41618006 0x35ee57c8d249af3 0x340e003800d1a05) (w 0x35f6001800502cd 0x14de29b80ed02ed 0x3492690c1cd1a41 0xccc5d64d7f8d9e))) (q (q (w 0x44e3588112975b 0x1a2a358c3e50f25 0xae43394d81859e 0x36161518ae29b07) (w 0x361e19c86530ce5 0x1a6c4c3b70b21 0x195c6054d8b8672 0x363e024869a9b1b)) (q (w 0x209a6c8c5e5117d 0xc6446146c78d8e 0xc646544d9390ee 0x3439f485990b2) (w 0x24ea6cac00b000e 0x1cda6cbc4f908b2 0x36660058007001a 0x25020d4c1a915e1))))) (q (q (q (q (w 0x366e46b883f114a 0x213447988ad1281 0x184c1318bfe9283 0xdec13081769b3b) (w 0x30160f48c049b3f 0x30226d0c49b0e29 0x334c44f4da384a6 0x1f126d2c8991136)) (q (w 0x32da6d3c1990346 0x206a5a7c11d169e 0x52c3e24da9832a 0x1c4204dab8f9e) (w 0x36626d6c00d0016 0xedc47f4d9991ea 0x36b646c8dac9b5f 0x340a6d8c50f113d))) (q (q (w 0x36c43f84d038fba 0x1fd45f38a729b63 0x36d629688269b67 0x67e0d1819f0f85) (w 0x5d40bd84d501e9 0x36e622f893a9b6f 0x36ee17f84e90b45 0x1482034c069016d)) (q (w 0x11843f14dbd82b2 0x29dc4824dbf9182 0x2dec69e899e9b83 0x2f044a78c5715ca) (w 0x17442c483cd144e 0x34f60ee8d5898af 0x23c26accdc1120d 0x32a46618cbb125e)))) (q (q (q (w 0x24ba654c2af1b32 0x1f9449e87e1183a 0x2b942678b54927b 0x1c6624c1d879a) (w 0x169c4a34cc58016 0x29d608a8a749b83 0x47465b863b09dd 0x4f426889de9b87)) (q (w 0x277e08e8cb709de 0x31c64f88ad518e1 0x2f826e2c5a712a9 0x2f726e3c9051992) (w 0x2f7647f89010c82 0x20626e4c46d1499 0x88c2cd4dcb950e 0x36526e7c1f91b9b))) (q (q (w 0x101c6904d95903e 0x24ec29681ee9ba3 0x13f446741ef94f2 0x291c46e4dd39006) (w 0x1fc427e888e9bab 0x1f9c27e88169baf 0x37663208948902f 0x2cc05c83f30081)) (q (w 0x32ce1148cb29bb7 0x30fa687c1c11a1d 0x153468d4c3f874a 0x15262a48a9a8a9b) (w 0x124a4f5cc8f13d5 0x15ec58b4493874a 0x2b760e18adc9537 0x1bb258bc1c31995))))))) (q (q (q (q (q (q (w 0xe8c6b24ccb835e 0x35960d78d4e9a37 0x279a574c8a515d1 0x7446b749e7991e) (w 0xa860e282a083a3 0x2e5a370c1e30dc1 0x151c52c4b9783c6 0x29664f88ad48a8f)) (q (w 0x1b0a56ac9f11721 0xd9c55246c38aa2 0x2e4614a8b96954b 0x24ba5cbc4610875) (w 0x35be45f88bd1836 0x371e4838dc711fd 0x302249ec46d1279 0x31842774ddd84b2))) (q (q (w 0x40c5434c61860e 0x1f5c0cd87f89bbf 0x378e0cd87c49bc3 0x2ab26f2c1931045) (w 0x378a6f3c6a90a62 0x236a544ca890326 0x118c2a64de3876e 0x37ae15b81cc9bd3)) (q (w 0x223e44784fb1125 0x37b64a38a771949 0x27aa5eec36f17b9 0x357c01f4c87990e) (w 0x369c6d487d89abf 0x35666f68d589b4f 0x22644008ddf1041 0x2a844084da9919a)))) (q (q (q (w 0x19ec46e4aa19126 0x37966f288029bdb 0x2b5a62ccc59190d 0x37be5ff8c87043e) (w 0xebc526897b0b21 0x25ee226845108a6 0x31ae320856f18d5 0x20826f8c3af1651)) (q (w 0x2b725eec89917ba 0x303440d4df380a2 0x19c60ee8670981b 0x315a6facb3d109d) (w 0x2f0448d8a29043e 0xdbc0a5834c98af 0x14cc61f83ac9bef 0x12c45ad4df98a62))) (q (q (w 0x233c27d88e896b7 0x223c44f4dfb920e 0x15bc07d8722911f 0x1c8e6068805150e) (w 0xebc3168a5b0b21 0x296e27784f10932 0x286a606c1e918e9 0xadc66f4dfd83d2)) (q (w 0x380611a8c089bff 0x1eec3ce893d1275 0x380e2b78a5a927b 0x226c44c8dd91139) (w 0x381e0f98c6e9c0b 0x1e6440285a71635 0x24cc287891d1246 0x47c49f4e099ab2))))) (q (q (q (q (w 0x2dc03381b8927f 0x376440240b78176 0x382e19488031002 0x2ce2706c67b1121) (w 0x383e44d880306ce 0x382e2a98e0b1c11 0x244c3fe85e5109d 0x141448e89231222)) (q (w 0x1d9c33186610a1e 0x3824705877d0f4e 0x213e2a989330f76 0xca46e04e098cfa) (w 0x383c33d88db0ff2 0x382442789330e0e 0x2d244c88558909f 0x2dcc325871f0aae))) (q (q (w 0x24cc4fa87070f4e 0x1fa43f987bd06ce 0x36c4491891f0ffa 0x213c28785050a16) (w 0x1c82427c5531c12 0x357248fc7271bb2 0xd7c1ae492380ce 0x2b6413e8ca91242)) (q (w 0x35bc4f28a8d1196 0x36e43cc84530116 0x8ec499893b127a 0x27cc1878d58927b) (w 0x32a6071813e93e7 0x213c49e89f3123d 0x237248fc1a50026 0x247e48f893d8cfe)))) (q (q (q (w 0x30ea4f9c11d136d 0x2144457890119b2 0x197c32085e516e6 0x336628585050afe) (w 0x169c6aec5e50f91 0x32946ae48cd919a 0x15646928b50994b 0xa6c65b830f0722)) (q (w 0x18ac0e383990af2 0x13bc24c8ca50c4e 0x264466c88cd023a 0x1df4383850b09f6) (w 0x2a7c50989330f4e 0x2c8c3268cd88c57 0x18ac2ab89330efa 0x13bc24c84368aaf))) (q (q (w 0x33244828dfb023a 0x154c48f855711fe 0x1a2a21bc67d109e 0xd9c5a486410bfe) (w 0xd8c49045579202 0x1c7438f81d30ab2 0x244448989490996 0x11a46b985570b4e)) (q (w 0x1d9c193832108ca 0x24ec53c87990f4e 0x69449987bb1ab2 0x2482232c4371c0a) (w 0x1a2c429824f034a 0xc8429485250cca 0x35643dc87990f4e 0x23fc456884d1266)))))) (q (q (q (q (q (w 0x11941b389051992 0x2272232c4371c0a 0x1984320838d06ce 0xc3406d8b8c8aaf) (w 0xd9c3208d1e8c9b 0x274c44c89010c56 0x24cc3dd87a70ece 0x19340f484f1075e)) (q (w 0x13ec00f811d09de 0x18ae21b8465109e 0x18ac47f89451209 0x13c41d7864d03d2) (w 0x13ec00f811d09de 0x119621b884f08ca 0xa044c8867b1b35 0x14a42928469050a))) (q (q (w 0x29e449d8b490e0e 0x11940d28e0d1266 0x19c05c462b886e 0x37b2466c1af0116) (w 0x2e4a315c4650c56 0x7a438f830b0ab2 0x162c4e98b730af2 0x26442d389111226)) (q (w 0x1df43b388db034a 0x141449987bb0e0e 0x47427883af0a16 0x13bc25684fb003e) (w 0x18ac27d801f023a 0x2374427843708ca 0x7c08e84ef095a 0x10dc232862b09f6)))) (q (q (q (w 0x47464c4437909e 0x18ae194880488cb 0x213e27d84ef003d 0x244606984650fd5) (w 0x303a489c27d18dd 0x3ec548491f823a 0x27ce4f987ea96e7 0xcfa64cc1af02e9)) (q (w 0x34840ea81d9025a 0xe405a412d93e6 0x74c00a8d8e93e7 0x21c621b8870994b) (w 0x10dc66cc67f11c1 0x356621b88e09a3f 0x148c52d84e90a41 0x114c48489390ade))) (q (q (w 0x1a5422684510cf6 0x284c4388095080e 0x240c3dd8767153e 0xe326aecd59086e) (w 0xd9c2f285591b02 0xedc178871f1692 0x1ccc3d387071b2e 0x1d545f684c512b6)) (q (w 0x35fa6b7cdb91266 0x2a4440380870a1a 0x215407d811d13de 0x5f26c0c8fb1162) (w 0xc1c63082d705b2 0xe341878d810cf6 0x227c499870706ce 0x1f9403385231186))))) (q (q (q (q (w 0x35bc00f8b49050e 0x230c6dc8bed1b6a 0x24cc3aa8d591aba 0x240c47d88b110aa) (w 0x10dc68f889f120e 0x6e60dc8dda98c3 0x7a44a2867b1211 0x24c2278a1b075e)) (q (w 0x151c2298d5d8fca 0x240c49987551272 0x114c2368d5c8a8f 0x2b8c16485589abb) (w 0x6a40a585270a96 0x2fc40bc41a986ca 0x1f9404981af04ee 0x2d24070827d050e))) (q (q (w 0x317c27c81a9104e 0x151c2918d5d1276 0x23ec45888550aa6 0x234c630874f10e2) (w 0x241c4818d1f113e 0x230a0d4cd59086e 0x215446981a91ade 0x241c48188fb1162)) (q (w 0x6a621b8d1f113e 0x1d9c5548e031211 0x47c54f87bb1426 0x240c630874f0352) (w 0x3ec4a641a9886e 0xd94548854b15c6 0x5642a3c89f104e 0x51421b8d1f1ab2)))) (q (q (q (w 0x57447048718352 0x6a421b88710e9e 0x35640aa8546929b 0x10dc438874f129a) (w 0x6a60d281a9028a 0x10de25c83a31925 0x189c2d680cb041d 0x149432086650c52)) (q (w 0x1e3c3bb8a9d1322 0x2a7c53c87070f32 0xbac499856f0f76 0x236c46b88a50682) (w 0x19f446f88c509f6 0x1e623a80788a8f 0x2c9a313c0631621 0x306429548718116))) (q (q (w 0x149424f452b9032 0xd7c37387b90e32 0xa6c065835d0552 0x1e3c1a08629054e) (w 0x26442b786410f76 0x8ec17589330e0e 0x151c26d88df10c6 0x83a2a3c67d11b6)) (q (w 0x149433286290b5a 0x29e454e86411322 0x235c452834105d6 0x1e3c3ce856f017e) (w 0x1ddc49987070f76 0x296a107c8db153e 0x13ec60788c508ca 0x1eec3b3878f041e)))))))))) (q (q (q (w 0x210446d88df0ade 0x13ba107c67d0a8e 0xc9c4634437886e 0x151e1488e0688cb) (w 0xe841d4842114ad 0x4b21d4cabf0892 0x93c42947199552 0x2d244c886650d16)) (q (w 0x1c1c292864106ce 0x105449987a70f32 0x9ca463c93b14f2 0x366a4a6c29103e6) (w 0x14142858529064e 0x1ee41c6868b049e 0xd9c5a488c71322 0x1c1c41f88a50c82))) (q (q (w 0x237c46d89330f4e 0x163a52dc20f1122 0x22944298d9b07ba 0x23343eb4b11907e) (w 0x31bc0f48b1104fe 0x2102466c27d08a6 0xc9c3fc88cd12ae 0x26441c68b39061e)) (q (w 0x1d9c60c85290a4a 0x29e449d8b490e0e 0xd9c2a989330f76 0x7c27d8013119b) (w 0x4abc89111b6 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,163425615864559321056148537350),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(9,1425502),(15,14362820694),(17,109413823348873),(26,7416311777694326096007),(29,954875282531164297),(37,118211594543305),(52,62870636653077122505597064),(59,995390085313699978),(60,72845492303143909704466573),(64,846853145309238579751365017670),(68,193138594659002634868287946758),(72,113809252556943),(91,554660008236408864685138469000),(121,1835103),(137,118477903405421912725274630),(147,117659959230615),(148,12322934001327489499150),(150,9150553435094935224454),(152,2029358041783033077782),(163,15089733908563463725062),(164,123615100178949695544115210),(176,119857237680263),(177,119859250954395),(178,1026944424327389391),(182,212523165492200682788326650029407069528578917757329434),(183,436900846807416861),(185,121508719665298),(194,117660227911766),(195,98416425255046),(207,83572548182049),(212,74962256289190918019096670),(220,4543695556892443121413238981492870),(223,80273610948643),(228,91819019944070),(229,94018043199622),(230,98416089710726),(231,124804368777350),(232,111234457600773039487164461),(233,14905419600110310195234),(234,92918531571846),(235,95117554827398),(236,99515601338502),(243,194621209362531),(247,62265435742876078841724960),(248,1324114368224616454),(257,69823804979453883109982342),(258,1035923583082487942),(259,1035927981128999046),(260,1035927981531652230),(263,337598327712478110571808927761474494644256),(264,7302553858654636807934968194465862),(274,1121528813870252208),(277,70124486732194071539032209),(281,1342104577746755594),(286,102266259734699),(287,95669055742090),(288,102266125508746),(294,136351656902713),(307,584376614251204040031361687691),(310,100067437764751),(312,792729753093464079),(314,792729752825872427),(336,2028404386284037923462673126735878),(339,522480785271013458),(340,11289668611578937106450),(341,282280554095039643588122443794),(342,11289920815357093109778),(348,1103498469489172659),(350,75264635376617605081743542),(351,1089973376620331187),(352,1089971177462849682),(353,1089973376486105234),(354,1089973376620322962),(358,931042135182645058132356423741),(361,124523639335178673135697940),(376,12322848430735546228806),(385,828762947891413043),(398,69520097636387947350704262),(406,614054529363309102598229131288),(424,423370803921633306),(437,1414162722278776874),(446,12685099164),(447,569519219266552935536223912070),(463,14429634631),(468,74962293182698311858643142),(472,3579060206902842753046),(476,16617114724944771795730637837180223498),(477,8194979881215310306588647251050566),(479,34758831188952601950683158),(480,1630356946144419851),(481,6775131975356348764950071230414920),(488,1040455772629491847),(500,127243279833567804797796360),(503,932341341542989959),(506,1049431081818857606),(511,1486230763086635018),(524,508950742317662225),(539,599232500292500697545736077446),(562,1441218403963764753),(571,1026937277300465809),(573,132505044328590),(579,1026944424327389329),(585,136905439715529),(587,72543814313632103021019278),(591,1522263958689046546),(592,1522279351851835410),(611,63140763971218915807341201539184787522),(612,936862535503962251),(622,28411823044005510519136270),(649,2434136767347830231678982132613144),(650,8154447287109476278470),(652,133055739748507),(659,123314123386407213708361757),(661,8265123215510673973342),(667,66196547657538609962229900),(668,1026942225773822109),(672,123160135155868),(673,34156139369260889183739936),(675,1085468127255666827),(676,12987052816778052313120),(677,6510051384),(678,12322888959833724805134),(683,96722994631038068396335136),(684,15089945614031377539106),(687,36574175444404037701009440),(696,1982691),(697,1884387),(698,136355079839911),(730,13282160193960348811304),(731,13282196222757367775272),(732,891425031574052344718489354278),(741,1121530461124231337),(742,1080992019110232232),(743,1117020816129196200),(744,9150666051479267508390),(745,1711431636719591483),(756,13208413748962376736809),(762,16108069036),(763,15906611372),(787,114363102224523),(789,1089954680828477497),(794,134704335896755),(801,113643491678315715204898855),(805,63144820470472317848695823777978089506),(806,8929174493463661822102),(807,13724918087124272185396),(810,8966135550450710519986),(812,136355885498580),(813,134706416484532),(822,175933739196448),(824,8929061902373466005673),(834,208914994397229),(840,3539038),(841,14351864145614343323654),(842,8486466158039661658246),(843,14499438098204019736582),(844,14315123789751604543522),(845,14942159955973048975366),(846,15089733908562725388294),(847,15089887040847405711394),(848,3449143),(849,4464548966684787441689),(850,3514655),(851,3547451),(852,123709823328401),(854,837768498281513018),(855,3481873),(856,2434178864865653283477311055216692),(857,932341891634348167),(858,3350811),(859,3416349),(860,3383583),(862,1292624905967648790),(864,1117015865104793657),(865,43432856993809),(866,14499591230488700059682),(867,1116992773615460380),(868,14794739135668052885538),(869,14499591248083033849922),(870,3187015),(871,15089733922307694616582),(872,10884029392041627942946),(873,67963555842068352477073370509482319890),(875,3186987),(876,111838108835827811588161620),(877,28412671598735401274228753),(879,277328793864097631546246447120),(880,9187564032779745624237),(881,3186995),(884,3350835),(885,1288077325875019790),(886,123708950970513),(887,14056963983500848717880),(888,10588867999156358742048),(889,70428415436174596618125454),(890,2810167),(891,3547447),(892,1040455772629557383),(893,3383611),(894,3416379),(895,3984938105674054058010),(896,66499000698578074529382538),(897,1711434386572542012),(898,80273610948675),(904,3547457),(905,1441218408795824169),(906,2028448957264014187361744988487686),(907,3285329),(908,9150679553479170670726),(909,3318109),(910,14942313105852063088706),(911,15052993570294320398402),(912,1035908187906162790),(913,2194747647783684557672015710393754045453588396680025473048),(915,1089951383434608754),(916,127008023109779),(917,12212194965348715659298),(919,3023183),(920,3481935),(921,3514703),(923,1080944184179867760),(925,3187027),(927,702641815480746012),(929,3383639),(930,3449175),(931,3514711),(933,1085492868750647441),(934,247617025508219547944967749660),(935,1116972981198831736),(937,1288077325875019802),(939,52174511276858908223245567086349860904),(940,118210788769875),(941,32644576221327636767703069),(942,1035946125889749192),(945,209464549048368),(947,3449191),(948,31133455732197912253612054),(954,1711504759947362364),(955,3416427),(956,3481963),(957,68010231737543660301041803),(961,1040432681274695830),(962,64685206127272410331078795),(963,16712106153),(965,3121523),(966,788210208669253766),(967,3449203),(969,297140974714950986839901093940),(971,436897547668373521),(974,3449209),(975,48384350666807),(977,122408203798455938494070850),(978,202317723664464),(980,423371354281426970),(981,74962293182703809416749256),(983,7933036814229268979851),(984,8486466158589753508040),(986,1612398074985767010),(987,3383667),(988,544998783139414076),(989,3440734),(990,3473502),(991,74962293182703809416757448),(992,10551929466763845304337),(996,4464634545524142047326),(997,1040449725516931207),(1002,6973711533059362496566),(1013,684627416971264024),(1014,1657386792259280913),(1019,3579091739247462580241),(1029,1026919683100868776),(1035,7895909108658951888924),(1044,1121523315976560841),(1045,2434178864865468816020628893401122),(1047,819735405792378934),(1049,837749804301860922),(1050,1441184320109936669),(1052,927821796849270862),(1053,75264229273503114548084790),(1054,963869287847886934),(1056,119856566452358),(1058,56220437682920203387068467),(1061,1085489020191482032),(1063,7748470262960195641433),(1065,2454431560583041301546289728946210),(1067,1540282755446235158),(1068,9150404814659709632569),(1069,1026944424327372960),(1071,134706416558269),(1072,51680335159311),(1074,1094492920844198035),(1075,1026944424864284879),(1076,1121523863249158325),(1077,111611974123661),(1078,8117553797862142460053),(1080,1085463728873414795),(1084,1080977169931051089),(1095,9150593984536695742522),(1113,1121528812326486185),(1123,20106906168396240532067066019792044064),(1124,1441182120080048145),(1125,932341341543014539),(1126,2709837298255065927101823802774669934220238880),(1157,133605361377478),(1158,95667176218673),(1159,100949475365906288218857546),(1160,55314075418151553732362264),(1161,96218408640561),(1162,113813011112078),(1163,3383655),(1164,2629919),(1165,1040455773166624934),(1166,9150621011629736509529),(1167,74961444564897681529118809),(1168,51681073430560),(1169,66497856761726133561598091),(1170,932357836364963985),(1171,238048025903136),(1172,157783677075488),(1173,1585320401054597152),(1174,193520556769360),(1175,13872496542763753201752),(1176,2892063),(1177,3383390),(1178,123709018022033),(1179,544999332895195192),(1180,436900847076114464),(1181,436900846807679008),(1182,16107659376),(1183,120410953146515),(1184,594245071879327059109264850984),(1185,3481959),(1186,517970588305244198),(1187,544992735825428536),(1188,4464634545523806421080),(1189,1855549574715605048),(1190,1085468127255675049),(1191,74962256293719262832951494),(1192,118211460325511),(1193,599232499111764944048062873743),(1194,62129387061328),(1195,330792680374126190972427122014930718146592),(1196,3547423),(1197,3506270),(1198,423369154989801494),(1199,1080949679992578107),(1200,119857236910139),(1201,101167351095319),(1202,118210788794503),(1203,1666395641519857746),(1204,15033565217),(1205,111225640025567413313937456),(1206,1020099166546597750554042433568),(1207,1013423728900579470),(1208,1396182408629731366),(1209,62128715857968),(1210,175925820325936),(1211,1085492869623152852),(1212,118211527385238),(1213,512568232257422252904391508006),(1214,34156139369264188121284678),(1215,72846267160992591470190726),(1216,1445688469694529562),(1217,1121528814205984944),(1218,1044962122311065775),(1219,136905372786872),(1220,132506252337312),(1221,963850593868234838),(1222,7674750867052342616200),(1223,3514721),(1224,175929981050912),(1225,132506252288160),(1226,96768768655375),(1227,86322065752122),(1228,2580767),(1229,1008886590141939808),(1230,8412728729038447321295),(1231,1040449725382910154),(1232,66497856824778177679360139),(1233,14362984543),(1234,2629943),(1235,5050919226832315765706500391690439),(1236,116009685147786),(1237,113260167282749),(1238,1040432131183337622),(1239,9150593984536427307062),(1240,1085492869623087313),(1241,3416445),(1242,14315123807345938333762),(1243,824241204979908742),(1244,3383631),(1245,2951834874649145196561),(1246,117269494108169190139822114),(1247,14362722399),(1248,15369683039),(1249,8486488679886492393677),(1250,13825851487),(1251,14631485535),(1252,1044962120432017583),(1253,1040432130981970062),(1254,1950089428668399638),(1255,51680267993117),(1256,8892344067255361183910),(1257,13208413754460270542886),(1258,136353267253343),(1259,3468240113826955182094),(1260,2028481148842970340620963707944994),(1261,15369437304),(1262,1878064824006098994),(1263,7932928714642596003993),(1264,11437499272096421175334),(1265,842269899086766219),(1266,932347939015483531),(1267,72846340956976084891861126),(1268,118211795402899),(1269,9150670557827942449320),(1270,1035930179346415643),(1271,51679194169358),(1272,16711983288),(1273,62871558931738411075223692),(1274,3481969),(1275,118211392749703),(1276,1080987070167130256),(1277,981898531508961418),(1278,6494024117452704669832),(1279,522468138336845856),(1280,195614475623089175148057739279),(1281,1670897591410032720),(1282,113812742193233),(1283,15906472108),(1284,4464634542775094444088),(1285,1445688469694595098),(1286,2213875032012842336282),(1287,1085495068847743184),(1288,2028404384168011861222355525255174),(1289,3416435),(1290,114859759865078811290206240),(1291,208923651833916),(1292,1666398390298755122),(1293,837765749099577482),(1294,80273879416966),(1295,136349642858551),(1296,1085492868750647503),(1297,11585073225236054728730),(1298,96218408665131),(1299,125908511481958),(1300,127008023109782),(1301,1711543786435682336),(1302,936862535705018507),(1303,29922832695026112912244742),(1304,103915594293390),(1305,96218677321870),(1306,1630366293939535914),(1307,51681006338090),(1308,132505110683753),(1309,1121528813870096557),(1310,199025229127778),(1311,66499000698578623949652111),(1312,1026944424797135008),(1313,132506252443855),(1314,131953073455153),(1315,208914793332796),(1316,118211393167510),(1317,68917073721254765286482070),(1318,202317723467824),(1319,1040449725315760270),(1320,1026944424931451080),(1321,1085485721589465289),(1322,1080963428250878096),(1323,74962293209726508034818248),(1324,75264561576132708304060583),(1325,337600321797937455471874022136475676295200),(1326,1026944424931295389),(1327,8412710711340396249223),(1328,1121529363693338836),(1329,1026944424058880157),(1330,16711614569),(1331,9187577558973267345608),(1332,34155991790795352554471462),(1333,1103503417291497651),(1334,8486326530506415587462),(1335,136905439903956),(1336,15101173920),(1337,1288077324331466777),(1338,828762948898070675),(1339,544998783139381304),(1340,436900847076180000),(1341,175925618802717),(1342,1080987619922919581),(1343,127008761233513),(1344,199019188731978),(1345,69823878608786598065922194),(1346,8523377664984039940300),(1347,10551960980964577091606),(1348,85772108693537),(1349,1040449725517127830),(1350,114363102093451),(1351,13577312604388663763017),(1352,51679194202134),(1353,423381797829787665),(1354,13577312604388730871887),(1355,61057026490673648194666635),(1356,1085494518957400233),(1357,297137347494716228791800496162),(1358,199018182058061),(1359,3407966),(1360,67706708789827878559105056),(1361,63778922938460),(1362,486439341250773040),(1363,1441184319908610073),(1364,133605092679827),(1365,132506722107595),(1366,1026944424326987921),(1367,14430126215),(1368,114363102478471),(1369,136905573720217),(1370,932356186828890247),(1371,109413756493959),(1372,136904768413865),(1373,8486331036855090659496),(1374,9187564041576107335884),(1375,981899081869263046),(1376,15906644173),(1377,13208413754460270772294),(1378,950360688727310483),(1379,136904701657257),(1380,1040455771153162409),(1381,1121523315976364201),(1382,8560329705974331457736),(1383,136905574195431),(1384,1089990971021189321),(1385,1080992019110232231),(1386,75264561576132708304052391),(1387,837766299459616934),(1388,842269349196734606),(1389,1085497266327126161),(1390,30225285546889652440727562),(1391,1396163716999209010),(1392,1121528812326559913),(1393,423371354281492506),(1394,127008023134415),(1395,1121528814205984976),(1396,65888597117425474510864390),(1397,1288072926284955665),(1398,128107534688406),(1399,132506722107596),(1400,423370803787333661),(1401,123708749971630),(1402,792729752825897095),(1403,1012721393541574235948188811274),(1404,1842027227269890082),(1405,1121529914053157077),(1406,175933739204640),(1407,1094501717474189519),(1408,136905574121529),(1409,127008760782983),(1410,544987235649716256),(1411,226503422246944),(1412,12507189738243388162054),(1413,931039717331005828323848421448),(1414,16617053857906804222980023630287929378),(1415,9187564043226448634064),(1417,981902930227093705),(1418,986402681496641678),(1419,30225396254380090508771338),(1420,100949106390483070995275783),(1421,1693419988063158328),(1422,175933739196472),(1423,14020610977884839313457),(1424,208914994831452),(1425,63779258482780),(1426,64383048328715367900954771),(1427,1085463728873414798),(1428,14430027799),(1429,792729753094414482),(1430,1666466560019808338),(1431,2434166482744992868098160277864488),(1432,2271889873848535090615370251567138),(1433,1085463729074946190),(1434,8486488680436583743688),(1435,113813011087375),(1437,15100805213),(1438,279807395206457740615961870370),(1439,75264524642109967228846280),(1440,16711614581),(1441,16711065657),(1442,1711504753772953657),(1443,842273746773524627),(1444,51681006321696),(1445,4169432579003828797472),(1446,13208386727914704134223),(1447,64987585052536518210691208),(1448,1711434386572714076),(1449,14429085767),(1450,1089990971021230278),(1451,1085494518957547718),(1452,1085494518957662409),(1453,8966158069548157690003),(1454,931039112868096016611281748041),(1455,14942313113000029519938),(1456,1121523315976626377),(1457,132506990485703),(1458,118210789040281),(1459,127008761258150),(1460,127008022642823),(1461,226503153811488),(1462,824254950418817166),(1463,1085481871217631337),(1464,14020070482157679116345),(1465,83019436392474),(1466,1657386792259280973),(1467,136905506611381),(1468,1089990971021205705),(1469,1089998118048161993),(1470,132506654998729),(1471,1666466566462398514),(1472,932356186829086859),(1473,1026942225236975816),(1474,136904767873081),(1475,4169401061505434771488),(1476,8486322025257252274310),(1477,896312544523829383),(1478,8929061901822569136274),(1479,16712106041),(1480,1121528812594897041),(1481,175934275977248),(1482,1540294300318351379),(1483,100948885029553636389298190),(1484,6863013050920530706601),(1485,1085463728604979342),(1486,127008022913159),(1487,1013430876330262673),(1488,1121529363693338845),(1489,9187568552323835527389),(1490,136905439977673),(1491,175925820260384),(1492,175925820325920),(1493,134706416484541),(1494,6752269527285920612497),(1495,15101239470),(1496,15101173963),(1497,75264561576132711257112776),(1498,8117409665079062012051),(1499,10551960980966120595481),(1500,1049465169229701254),(1501,1657386792259428431),(1502,1040428282691272873),(1503,544755278406032920444406988938),(1504,1044962122311327951),(1505,1878064273109434418),(1506,136903493353653),(1507,8523422699330979070151),(1508,1657439569421631536),(1509,1121528813870399654),(1510,1103514961828012178),(1511,118210788909194),(1512,133056410730662),(1513,8412728729037641613469),(1514,14765260895),(1515,121510666264714),(1516,9150670557827942441133),(1517,1049465171377447046),(1518,940907578724448779548335480934),(1519,1121520016569270456),(1520,1666395641519857714),(1521,1687726),(1522,14351864157160289263626),(1523,927843788289327131),(1524,1080966175620202523),(1525,1008892084880891931),(1526,12987016787981905813536),(1527,1089970077414260850),(1529,8412526042313250930856),(1530,73146875099735434166681735),(1531,56826413423925238221193362),(1532,842269349062525062),(1533,1089992620489990290),(1534,15906513068),(1535,132506721845420),(1536,8523413693231168536710),(1537,102266997956777),(1538,127008760193063),(1539,995415378779332754),(1540,1026919682631098536),(1541,136905573703833),(1542,1612380483537928295),(1544,9150634525731381903510),(1545,8892375604000980631728),(1546,968374537145409671),(1547,1121530463137620135),(1548,123159933321309),(1549,1089984367642452046),(1550,9039994594235728453839),(1551,1013429777154179228),(1552,56826413423925238221193367),(1553,1035927977571672118),(1554,842269348727054478),(1555,1013430876196044941),(1556,121510666248348),(1557,1013429776415981724),(1558,968389380820631698),(1559,1040455770549117063),(1560,127558852501670),(1561,96768768532615),(1562,1040432681274704047),(1563,6789226075725338370219),(1564,576949579437753854169768378502),(1565,13577348635934797389872),(1566,7416311777694326096017),(1567,132506655137993),(1568,96768768688143),(1569,1896078671618916402),(1570,12415934523),(1571,7637780809464317075622),(1572,1103505618394939548),(1573,4169432591651031351366),(1574,599232500292500700848365093064),(1575,1013423729169260689),(1576,9150422813659485626426),(1577,118208708296839),(1578,14429773959),(1579,74962330121229603585056975),(1580,9150670554526656102568),(1581,121510733471942),(1582,1117015863091470423),(1585,6752314571529672384654),(1586,1080981022584717456),(1587,8855450586257318068368),(1588,1103483076057931942),(1589,4464630039175399702578),(1590,1049465171444646094),(1591,96768768655499),(1592,616567288431679147526644490420),(1593,128104850071694),(1594,1612351895497400358),(1595,981898531710288010),(1596,136905372336297),(1597,1121514518809747640),(1598,8855364996965891448886),(1599,3506273),(1600,128106460790951),(1601,1067455378080784550),(1602,70428415458710739180142726),(1603,9150670554525783654568),(1604,13208337187767973437478),(1605,96768767614991),(1606,132502963716201),(1607,16175112368),(1608,8523413690482456576143),(1609,8486470661089399062662),(1610,614091105974070521880817033383),(1611,101167351849095),(1612,56825306493165181198278796),(1613,569518312424582741825109966982),(1614,792729752087707787),(1615,8855450582408893153424),(1616,8265069165717538734161),(1617,828762948898177171),(1618,16616688715104353277841031299877453839),(1619,564555066033151200969620537478),(1620,6789217054780376113288),(1621,68916815309192502525001883),(1622,1094498968359288949),(1623,981870491076845706),(1624,7600851288121161212048),(1625,128103306305670),(1626,8892344073854645821638),(1627,968375087236792473),(1628,136355684065397),(1629,9150675030637351862389),(1630,4665511347751768357002355804389510),(1631,124806650757288),(1632,74962256293718160435437736),(1633,8412557571359201657000),(1634,1026919682631073959),(1635,134706416476340),(1636,1090003059340124272),(1637,1013423726149181585),(1638,1116992770998689846),(1639,13208413755560453529670),(1640,616568195199875894981846343880),(1641,13872496542763753201720),(1642,208914793332765),(1643,68915671629080378624761991),(1644,16644530296),(1645,1044962119693820079),(1646,136903225057464),(1647,968375087236792467),(1648,1040432681274720431),(1649,1085495068646301872),(1650,11437499272096421175318),(1651,1121521114201645228),(1652,1116992772810154000),(1653,119857236893723),(1654,86446239585475346231984142),(1655,126458467868771),(1656,8892357580805304287377),(1657,117657945169943),(1658,14430126103),(1659,73148276912643758413807648),(1660,1008905284121591904),(1661,6862981525173181931655),(1662,963872585039691799),(1663,117659959230487),(1664,123154966257689),(1665,810742502202146832),(1666,1035926881885814886),(1667,1085495067438088337),(1668,1094502817254269129),(1669,1396163716999208998),(1670,175925887426585),(1671,1819518574713471015),(1672,968367938397724810),(1673,1121498024188764299),(1674,4543799557155107736773363735101585),(1675,2040037),(1676,126454038577185),(1677,9187564041576979701936),(1678,508958440241365009),(1680,828762946549137542),(1681,2434178864865948503441732438204450),(1682,15052993577442286829634),(1683,123626685103568789487026210),(1684,6863017558368784269427),(1685,13872496542762075299913),(1686,1324114368224616471),(1687,74962256293718159898493070),(1688,114363102445583),(1689,233653469462570),(1690,932341891634380939),(1691,7637789812264853913735),(1692,932345739992227975),(1693,164713282907308015925002468046619172683808),(1694,8929264565456276480169),(1695,986402681496150155),(1696,14351864159359312551942),(1697,97313087774752),(1698,1121530463808970936),(1699,14020538893904468926524),(1700,9187564043776405405867),(1701,62128984408106),(1702,1085497267669303441),(1703,1026944420837302417),(1704,14362001441),(1705,1612380482799722566),(1706,131951865233469),(1707,16712007737),(1709,16309207135),(1711,8892123369431062618246),(1712,18777373921608059924081185396179214370),(1713,1049465169229701263),(1714,1026944420635943057),(1715,8412728728488221343889),(1716,7490215859675513274510),(1717,517970588305276970),(1718,2028404386283927211470834052063238),(1720,103916131229862),(1721,206716307021912),(1722,6510043192),(1723,119861130215447),(1724,6493974569610130817105),(1725,247617327739620402908436430882),(1726,119859250946183),(1727,2028481148842970340624811327447046),(1729,9187433414645045977267),(1730,4243174508307478405146),(1731,136905506594969),(1732,13208332681419566997542),(1733,75264044819568778020069511),(1734,136903493329049),(1736,131955220652110),(1737,1117005969499996217),(1738,810742502202245148),(1740,1080962878159519856),(1741,65889556564314830814937128),(1742,132506721951920),(1743,544750745893543643508466991252),(1744,156546505898354161178027518096747805097990),(1745,1026919682966642856),(1746,931005871798895159290219675704),(1747,123155772473377),(1748,5801338663746843256998559864307744),(1749,837755302261776400),(1750,119858848432296),(1751,8855473044873370263623),(1752,9150422813660022513722),(1753,708163969013839111175342243872),(1754,1116978477548707933),(1755,465519862336850895076083253388),(1756,4169401061505166336032),(1757,69823804979456082334638231),(1758,8117553796212875042955),(1759,8929151952371149709393),(1760,4464621029226762141752),(1761,1094492919300546713),(1762,544997684231782480),(1763,111834788989416825252872242),(1764,1657386791789264913),(1765,86446239585475346231984150),(1766,1040455770616176806),(1767,1040455771018895529),(1768,66196326490279354777616518),(1769,8855401009271242760281),(1770,1711499814426607676),(1771,7896044216647773003834),(1773,435805674616520401644369838214),(1774,1067478468093370536),(1775,86441664482177448709169177),(1776,119856969154593),(1777,1035947766901760071),(1778,1080949682677350433),(1779,8412728727934975811729),(1780,100949475365900790123339790),(1781,842273747645841542),(1783,74962293182680717524852908),(1784,14428987415),(1785,30225912763214154443350056),(1786,284383374390356128959444418741978210379772631227629602),(1787,172627285393437),(1788,8892371100401353335003),(1790,837765747488931879),(1791,968376736571383955),(1792,8412557569709665771688)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2456446,get4 s2456446 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2456446 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x178c252897f0c29 0x1a2c42784f11822 0x1e9c13e8661123e 0x24cc4668b490a96) (w 0x4c38c854706ce 0x236c4488a5b12ae 0x83e0d4820f11b2 0x306c45788511a75)) (q (w 0x2dbc34546158c82 0x19fc10747198cca 0x22644b3889c919b 0x247e2ab868d06ce) (w 0x184469285e31a4d 0x7142d283e50732 0x286433282a7064e 0x1e3c3d3864114ee))) (q (q (w 0x1e646b984530f76 0x112430a497f9266 0x1c641218c830aea 0xc9c6f786170c32) (w 0xd9c5a4838d04fa 0x148424c897f113a 0x29e429187a70e0e 0x1e646b9893b08a6)) (q (w 0x8bc34f46159266 0x22bc4288d250bbe 0x1a0c32083db113a 0x251c33287ab064e) (w 0xfe455585a50b06 0x114c4c88d730c2a 0x24ec38387990eee 0x18564998a9f14f2)))) (q (q (q (w 0x1a5422684a31441 0x296e06d8ac492ff 0x83c46686150025 0x20c5cb46158352) (w 0x9f45a4888d0f9e 0x18c2038b2704ee 0x36c2562c3f900ba 0x12641b3884f023a)) (q (w 0x13ec00f891f0d1a 0x350c44b491f8aae 0x2542e7897f13ce 0x25fe2518a531702) (w 0x226445e85d30785 0x15e44da86cd0ade 0x24cc3d382a70732 0x27aa2e9c95b0e66))) (q (q (w 0x2d24345827d0bc6 0x25fc2e9889d06ce 0x155429485210932 0x155c562891f0a46) (w 0x1c1c2a3850b0a0a 0x256c39989330f4e 0x24fc09687bb0f1e 0x4c30a84fb003e)) (q (w 0x155e0d4820f119a 0x1c8c2b7865f054d 0x154c6d8891d100a 0x1eec3b3895b0d4a) (w 0x19ec2ab45d38a1e 0xec1fb420f841e 0x265c295403b8b92 0x83c1a0855311be))))) (q (q (q (q (w 0x14b43dc452b8d02 0x57c39f872706ea 0x2a322abc15b02ba 0x21c449d81ef08a6) (w 0x7be02f81590026 0x1c1439081bf118d 0x1c6230ac8330e4e 0x84c12282ab0c82)) (q (w 0x1ea41c682c904fa 0x35cc1b38ae31242 0x1c1c3cc87a708a6 0x154c4998aa11276) (w 0x7bc30a80bf02aa 0x7be2ab814505d6 0x6ec13e8b9313bd 0x174c00988711656))) (q (q (w 0x2dcc383884f0932 0x13ec00f81451266 0x24fc0ac805f0aa6 0xc220ddc4fb003e) (w 0x7340e48833188a 0x7c49f81bb1222 0x155c0f784fb0a1e 0x6ee10781a90a56)) (q (w 0x1a520f7c3270dbd 0x6ea155c06100b2 0x255c0dd43098cfa 0x2d24448452b8612) (w 0x16402f827704fa 0x4c295820f025a 0x6ec2958aa90612 0x4b433d81ba825b)))) (q (q (q (w 0x24c593412d834a 0x2e401c8cf08377 0x19c04589fd0a6e 0x368205cc29310e2) (w 0x120c69f420f893a 0x14ae09688e08613 0x19fc5c680251435 0x7ec00280030cf6)) (q (w 0x29040794557937e 0x18562a888b48ba7 0x197e20089530895 0x197a366caf301e5) (w 0x19ec00286cd08e6 0x4841e780f31492 0x7ec69b44738aae 0x11ce00184730cbf))) (q (q (w 0x22f2366c5511175 0x6743fa47058aa2 0x11cc5fa89c48e33 0x19ec2ab8121000a) (w 0x154445f44738cfe 0x9ec1108e008e47 0x12b45e848c784f2 0x11cc10087cb07a6)) (q (w 0x155e4e384738aae 0x155c3e5c12113ed 0x20e2239c4730c2a 0x59422445578aa2) (w 0x244602e844e919b 0x3cc25284e91199 0x169c1948b4a919b 0x13a448888cc923b)))))) (q (q (q (q (q (w 0x233607984a502ca 0x247e30a809510c5 0x18f4180827b10c5 0x247c3bd854509a6) (w 0x13ac2b183c514c6 0x233433e80f30c4e 0x11cc08f884111b2 0xacc32a491f8c2a)) (q (w 0x254e3288a668cab 0x9dc0f982371811 0x247413e890d18de 0x24324abc8d90322) (w 0xc0448e827d18de 0x14ec2698a890c7a 0x254c47089570aca 0x59427584450caa))) (q (q (w 0x247c229848108f2 0x23643fc8573119a 0x236c30a884111ba 0x11cc079811f023a) (w 0x13ba32ac67b138e 0x1322466c165094a 0x18ec1d68a6d0806 0x2aa442084ef094a)) (q (w 0x292423988d9119a 0x19ec4e380f30caa 0x262a264c67b0c2a 0xcfc69046558a9e) (w 0x11cc0ea81d9023a 0x2b0c5a9896683ab 0x15bc3d389170f6e 0x32e447e890d96a2)))) (q (q (q (w 0x247e47a891d91f2 0x259a4abc5511181 0x2cd45d9497f8932 0x2436320890c9317) (w 0x1e2e344878b12cd 0x7a4bfc97f09d5 0x2eba4efc67f0a9e 0x2eba4f3c27d04ee)) (q (w 0x3ca520c1e904f6 0x290453449e793ce 0x29a607985a713ce 0x17ac288832b1281) (w 0x199433382c90492 0x1e646fb834f0d16 0x1d9448b86a71366 0x9261b7858b0ed6))) (q (q (w 0x1b243db873d0db1 0x1bfc14f87a7045e 0xcae2b78c6b0d16 0x37c36c87b705a5) (w 0x250439d8323053e 0xcac2f685eb136a 0x15bc12485af0b5a 0x3324482889b06de)) (q (w 0x213445688f31006 0x56402f8a691046 0x1114290814503aa 0x13ac08e83af0882) (w 0x132425e84a309de 0x277c49f84db0cfe 0x37e079856308a6 0x23d444b84190fb9))))) (q (q (q (q (w 0x37c0b241d58322 0x158c229848103aa 0x37e33f80f30aca 0x13ac1e2891f0759) (w 0x148c29985310a2e 0x29044bd424981e6 0x1484222805f13ce 0x15bc20384a309d6)) (q (w 0x241c484874f02ca 0x9242b180df11fa 0x24fc264847301e6 0x279c3b140df93be) (w 0x11140ac805f17ba 0x59425184eb0a42 0x19fc079856308a6 0x92620388ff11e2))) (q (q (w 0x14c428b804b0759 0x23c439082490a66 0x3cc49f80df1206 0x12e4ef84c908e6) (w 0x1df41d787b712fd 0x158c229860312fa 0x190448685e50a46 0x255c4ea85a70ade)) (q (w 0x277c02587050e46 0x3a025c4c901e6 0x5644cb87370832 0x4742208521036e) (w 0x64425184ef09d6 0x174c229848102ca 0x277c2b1893f1a2e 0x37e025847301e6)))) (q (q (q (w 0x27040b28c8514c1 0x345c4d3424981e6 0x145c28d824909d6 0x11cc07980df0a62) (w 0x31b206fc04b0992 0x29842b182498a2e 0x1b344c583a30926 0x3cc02580df1346)) (q (w 0x9dc522404b8992 0x280c4b340df84fa 0x236c2d384990bca 0x3cc46e856308a6) (w 0x132402588df0c82 0x12c264868085a7 0xebc2b78c4a8647 0x158c22982d309d6))) (q (q (w 0x132446f89c701e6 0x12c46d88dd0b4e 0xb4c291890c85a7 0x271c46f88dd11b6) (w 0x192169c04b0992 0x6dc11c806d02ae 0x25f42d28ab90016 0x2104191856f0bca)) (q (w 0x4741d78441088a 0x13ac2298481023e 0x195c2b18bd509de 0x299c5d984d3099e) (w 0x237c56882d311c2 0x236c30a88dd11b2 0x11cc079804b138e 0x124c24a404b8992))))))) (q (q (q (q (q (q (w 0x2bbc5ed8cb480db 0x11fc23989c71386 0x2aaa169c04b01e6 0x1efa191c7ab0b06) (w 0x10ac195caef0b06 0x10ae1d483c514ae 0x2bbc52985830759 0x132629985310a36)) (q (w 0x12c079847f1486 0xa5403445af85a6 0x6dc420808d0016 0x47c08e80230662) (w 0x133426984ef0ce6 0x171c4c48abf0a8a 0x290c50785c514c6 0x2364079847f08e6))) (q (q (w 0x6dc19b8b4e8047 0x113430b80a5007e 0x8c1d38bb11582 0x283c2e385c514c6) (w 0x2364169847f0856 0x290c4c485af08e6 0x1842011c0f30096 0x268a034c5830b0a)) (q (w 0x154444642958046 0x16be2b180f285a7 0x16bc28b8c6d141d 0x8c02586cd0c2a) (w 0x2cd44d845d3852a 0xa5401186cd0c2a 0x3cc02585d30916 0x12e4ef89c68047)))) (q (q (q (w 0x1ca45e781cf1235 0x113c02e8295879a 0x11cc4cf83cd0ba7 0x316a36cc04b0046) (w 0x14cc29883ad0792 0x8c07986cd0b5e 0x1b6430a86d90096 0x8c0fe89c48097)) (q (w 0x12c079847f0db3 0x1cf663789c48dff 0x155c37f859b0c1e 0x15c44d18473127e) (w 0x3cc23f86150046 0x15443e946ff8096 0x185433d86fe8ec7 0x1bfe02580f308fe))) (q (q (w 0x1c8c22984190ec5 0x64433f82d30dfe 0x1cf23b2c6150096 0x24fc2ab80b10db2) (w 0x11cc30a89a30096 0x155e07985650eca 0xf241f889c91389 0x155c2998531075a)) (q (w 0x3cc4d186cd0c2a 0x5922abc04b0046 0x3cc57286d98946 0x8c2c48a270096) (w 0x36ec339473d8aae 0x13c42b88ae518ae 0x1bfc1e6873d183a 0x148239ec5570046))))) (q (q (q (q (w 0x11044e58a1b00be 0x26fc0fe85a3088a 0x271c01185570096 0x19cc66047658ae2) (w 0x193463981250266 0x26fc0fe8985012a 0x1d9425484cf0caa 0x19fc0b285710aca)) (q (w 0x3cc39e89c71382 0x155c37f804b08e6 0x26745fd44738046 0x1624513872915ca) (w 0x195602580f30046 0x19544e389c11339 0x11cc2ab804b01e6 0x289c57f816488e7))) (q (q (w 0x12c2ab80230b12 0x11cc6ad847301e6 0x12e5648d3c8047 0x11ce011855110ed) (w 0x154600480d30e01 0xefc18c898713a9 0x1544091813306ce 0x128c55784ef01f6)) (q (w 0x268c011819112ee 0x3cc24284730d9a 0x122c2b289b1166a 0xefe36689a301e6) (w 0x34c2a8841d0a41 0x268c01184ef185a 0x1d8c24386a90946 0x268c07981910832)))) (q (q (q (w 0xefc39184530d9a 0x255c33f82d30b5e 0x167a169c0f30aca 0x11ca1dfc5a503d2) (w 0x153c0c244858632 0x148418e8bae8a9f 0xc7627584450882 0x19fc01184a3155e)) (q (w 0x155e07982d30ac6 0x19fc2ab81d502c9 0x158c24084530aca 0xb4c521857118ae) (w 0x2b9418e41d581e6 0x345c0b284a3155e 0x158c33f802303aa 0x19fc2a780f305a6))) (q (q (w 0x8c43d41d58046 0x16343218be085a7 0x1e0448b87b70f3a 0x169c2b786030efa) (w 0x237462b85e511b6 0x15c42d7845308fe 0xb4c30a89c701e6 0x75446f88e10c82)) (q (w 0x153e13e8272863b 0x48a2abc31905a5 0x19cc015859f8266 0x3074394891b09e2) (w 0x271c30a8023079a 0x7a446388628c87 0xc3c3b4868111b2 0x11144be85a50cee)))))) (q (q (q (q (q (w 0x13bc27580fb075e 0x299c2b784cf0cae 0x15c42f2864311b6 0x114c24982d311be) (w 0x23644e3816511ba 0x1594521861501e6 0x1854079831d0ac6 0xc7633d81d583aa)) (q (w 0x267c54284030529 0x199c14d8cac852b 0x1bdc3ce855705ea 0x169c30187890f02) (w 0x15cc4a985e511c2 0x129407d8ae511b6 0x11e40b288cd11ba 0x3cc2d7845308fe))) (q (q (w 0x271c16988d90c2a 0x1c120eac1d5063a 0x18fc2e085e50f16 0x19cc33b87230932) (w 0x12144ea8ba518f6 0xc3c4ab81d50a46 0xbdc1df8666863b 0x1ecc3d686f70f3a)) (q (w 0x1c8c2788b5101f6 0x148c0798c3f0792 0xefe320847303aa 0x178c30b827d0721) (w 0x1e6c38889b30d12 0x283c2d286670f42 0x11ce36681d50a46 0x11cc39186ef16a1)))) (q (q (q (w 0x148c32083bf0e0a 0x15a40c88531075a 0x3cc0ea85330d9a 0x29842e08248877f) (w 0x15c44ab83bf13aa 0x1b3429883ad063a 0x9260ea80f30a66 0x23c218ec4c901e5)) (q (w 0xf1428a43bf923a 0xf3428a4473875a 0x23d468b83be890b 0x148c18e848508e6) (w 0x75412485310a66 0x316a124c67b01e6 0x14c429983ad07d6 0x92436680f303aa))) (q (q (w 0x345c48e8a26863b 0x11fc291899d11ea 0x9240ea831d01e6 0x2a12124c9df0cf6) (w 0x10ac18ec99f083e 0x271c0ea80f308fe 0xefe12488d90c2a 0x237462b890d11b5)) (q (w 0x23842918571077e 0x7544e3861511be 0x9242ab442b8492 0x1216124886288e7) (w 0x12c465e81870c79 0x8c24287af1082 0x155c504863f0ae6 0x10ac14a88db0b4e))))) (q (q (q (q (w 0x23742f289c70c2a 0x92447080f3077e 0x18544a881d50a46 0x271c5898249138e) (w 0x27321dfc2490c2a 0x180c14d878908e6 0x236c2b985a70c7a 0x134c07d8ae50bca)) (q (w 0x59446688dd094a 0x3cc1df845308fe 0xb4c46c861503aa 0x9244e3842b11c2) (w 0x45c19c8ca885a7 0x34149803f036e 0x1ebc2fb88410c2e 0x7542b4802313a2))) (q (q (w 0x18544a888d914c6 0x9244e380f305a6 0x2e845dc85c710c6 0x254414a81d511b2) (w 0x9244e3861505a6 0x334453343bf8046 0x75446c83bf0857 0x18541698951052a)) (q (w 0xaf21dfc249138e 0x75401184a509a6 0xaf612489c705a6 0x12c42778117036d) (w 0x218c49280951082 0xaf41d6841f089a 0x254414a8573077e 0x271c53185690c2a)))) (q (q (q (w 0x92407981d511b2 0xaf60d88c28852b 0x292415e89510245 0x15a414a8ad110ca) (w 0x3cc30a81d50046 0x299a011c249138e 0x59426684d315ca 0xb4c011847f08f2)) (q (w 0x9244e3861511b2 0x1062011c0f303aa 0x1f3443980f388c6 0x13b20eac88510ee) (w 0x18fc4ff42498796 0xa5633b866f061e 0x1d7210cc21918f1 0xb4e57d82bd894a))) (q (q (w 0x16ec32b833d0ced 0x18f21dfcacf158e 0x2e22239c4cd09a6 0xfac27544858476) (w 0x13b606880f48993 0x8c13e82770025 0x19bc31884ea8a2b 0x2602298c3f107d6)) (q (w 0x19413e8391045a 0x2b04216841f0c2e 0x14ce1b385610322 0xa6c13e8a0b0721) (w 0x164c2ba847318de 0x14cc2a284cd09d6 0x6446148c730b9e 0xd9c2b08069141e)))))))) (q (q (q (q (q (q (q (w 0x97412980648a67 0x155e12e829884a7 0xd3c37d87070719 0x16be4d98dd48b27) (w 0x295a30acc81179d 0x18dc2a285a31582 0x1a461484eb099a 0x295c5b488408c87)) (q (w 0x12c426685451582 0x19560348c2909de 0x294366cc830c2d 0xb45f18a1b0136) (w 0x185433e86430caa 0x2962b08069141e 0xa4c0db8d8b0135 0x19cc0098a1b051a))) (q (q (w 0x1d7456086310c2e 0xb4c58785c70a8a 0x1a45078615014a 0x8c2b08c290cfa) (w 0x9341b389fe814b 0x61c08b863d0c7e 0xf5c258859709de 0x286c5e78c550392)) (q (w 0x19f40c88c290a46 0x16bc35d464397c6 0x224432ac36719da 0x13c2377c0230cfa) (w 0x1bba37fc029004a 0x148c448864300f6 0x190e05281910cfa 0x1854380ca1b17c5)))) (q (q (q (w 0x18561b38191052a 0x1aec37e8961069d 0x1c160118ceb1b96 0x16ba30ac67d0c29) (w 0x1952391c6bb06ce 0x185403d86558046 0x29432188910322 0x1452052c67d0a46)) (q (w 0x1c1c1a78ba7045a 0x145635d86b90dfa 0x14cc6c98aeb19d1 0x19f40b185150026) (w 0x8c0c8836719d6 0x8b43bd854482c7 0x30b42c984cd0a67 0x33ac0b181b5049a))) (q (q (w 0x2433e819106ce 0x26cc3838a1482c7 0xd9c67686bb0d72 0x148c0b1807b0046) (w 0x19ca0b1c5610322 0xf5c31884f10b3e 0x15160348b0f0eba 0x30a42a281631121)) (q (w 0x24001867d0ac2 0x20c67440a5814a 0x16bc384838d1b26 0x16bc384416386ce) (w 0x58c0da824d071a 0x58e0c883670dde 0xd3c37d87a71ba9 0x58e29181628b27))))) (q (q (q (q (w 0x13c46408a250b25 0x14546e5801301f6 0x1456011836719d6 0x14ce26685330b25) (w 0x148c1b385150529 0x195403d81630322 0x29444881910a46 0x15d418640a58cfa)) (q (w 0x58e27784f10c76 0xc3214ac1211081 0x26dc31d851598aa 0xa56554829509de) (w 0x8b45f18871036d 0x58c07d811d0e0a 0x6da2bac191052a 0x2c2788b91023a))) (q (q (w 0x2c3c5bb85c707ae 0x1a4507800305a6 0x1a450785750ac2 0x29414a85611852) (w 0x3ec29984ee85a7 0x195403d87231b96 0x33ac33e852306ce 0xb4c0c882950046)) (q (w 0x48428a40a5814a 0x19f4052889085a7 0x286c2cb8472814b 0x11ce33e81870136) (w 0xc3c5de8d5f0285 0xd9c5d3838d04fa 0x1c1435c822d0e0e 0x11cc0048c2d1b96)))) (q (q (q (w 0xeac52f84d50026 0x13bc07d875d14e2 0x13342758c290922 0x8c0528569183e) (w 0x6840cb87c488e7 0x15a424884730a2b 0x1c8c6e54473814a 0x64c3fc45338046)) (q (w 0x164e0cb88188aeb 0x11cc29180fb0a66 0x29460f84cd09de 0x9cc383866c88e7) (w 0x4c35c822d03fa 0x19f44488dcb0e0a 0x165e2488a890046 0x165c29985751031))) (q (q (w 0x3ec4488473023a 0x307c266875d09de 0x148c61480a50ad2 0x9438040a58cfa) (w 0x12c4091800318aa 0xfb4576847389d6 0x6c40348a0f14ba 0x14ce33e80a50ac2)) (q (w 0x15a42bac8d91361 0x14ce052853b0a66 0x1f4c6c982871549 0x1f5a2cbcd91117e) (w 0x167e01189ef0106 0x300c5f145978b2e 0x19dc3378653067a 0x165c239867d07da)))))) (q (q (q (q (q (w 0x148c07d88d914ba 0x2940d981b10cfa 0xe32239c5330322 0x1c441b381d5143e) (w 0x29720eac0230d22 0x75468b866f07da 0x11cc27784f10c62 0x2940c881b10366)) (q (w 0x22d20eac5330cfa 0x371446d44738b3e 0x18dc2cc88dd11c2 0xfc41f5853109d6) (w 0x29722cbc02308a6 0x7542b4859711b2 0x1b6a0eac533014a 0x1f3c1438101062e))) (q (q (w 0x6440d881b30fe2 0x75444845338046 0x3ec23941d58cfa 0x1a45078a5d15da) (w 0x15a40c885610366 0x2a922b0c53b0aea 0x230c3fa82870652 0x15d66c888bf0fa6)) (q (w 0x3ce3eb80f311b9 0x3cc45a45758aea 0x2942b081910366 0x4746f0857481e7) (w 0x125624a89790a62 0x15a424a88d9090d 0x14f429d852301e6 0x2244052856103aa)))) (q (q (q (w 0xd9c35140a58cfa 0x1e9c58f897481e7 0x75649983670e0e 0x4746e1833702c5) (w 0x8c36081d482c7 0x23543fb87d683ab 0x25a429188b50046 0x34043fd4495814a)) (q (w 0x9342a5419f833e 0x2f8a0eac1d506ce 0xc37f8241164e 0x12c426685451722) (w 0x75458785c518da 0x150433e8523035e 0x1a450780a5092a 0x16465980b48a63))) (q (q (w 0xb7468a8d7d02ce 0x19cc216833d05be 0x12c426686310a7e 0x75458785c718da) (w 0x12542a0867d0a46 0x14c40348a0f014a 0x238418c8d7482cf 0x36b20eac8d510f6)) (q (w 0x18c45c886730672 0x2c3c2e38c6d099a 0x1a4507816703aa 0x23520b3c0a5092a) (w 0x148c0b384531272 0x22da0b3c023014a 0x69446a41d5834a 0x59e0528167085b))))) (q (q (q (q (w 0x1fe2258c4cd1721 0x3ce46a88e101e6 0x2a0b1c02302c6 0x171c5bb8c6d0962) (w 0x148c14a8163161e 0x12540b38069141e 0x6743fd4163814a 0x8c0794295834a)) (q (w 0x13bc3ae811d159e 0x123c29f84cd09a6 0x148c0b38163084a 0x2372079c495014a) (w 0x235445a8023170e 0x148c46a81a502c7 0x19f444880a501e6 0x3ce0118b48814b))) (q (q (w 0x1ffa0b3c19d0fcd 0x8c53c4495833a 0x14c63298ace8963 0x2dc229ec27d01e5) (w 0x2a7c53c854b1366 0x1bc4575453f8046 0x212a2a2c02308c2 0x171c55c4561884a)) (q (w 0xc6c0f582f68aeb 0x167e19b8cb68b2f 0x24ca2d7cd1714cd 0x8c49c46158046) (w 0x59e0cb81668c63 0x237231dc5e511d1 0x24d2321c8b508be 0xf2c4b24655891a)))) (q (q (q (w 0x1a8e13e8c8e8cdb 0x1b6e0d281971035 0x1bbe07081170275 0xe42378c3210d31) (w 0x8c00946fb849a 0x1c0619487f88027 0x168a382c1ff15e9 0x1d72391c3d303fe)) (q (w 0x6845754729899a 0x1d8e26985ae8e7b 0x23b23b2c0830f9d 0x69443e4769834a) (w 0x1d743948c4c8ed7 0x306c4614729814a 0xbdc13e82708f03 0x256437b8391031a))) (q (q (w 0x72a138c0230e22 0x1e2e1868c15023e 0xc34187829b1419 0x6223cdc1fd0f06) (w 0x8c0c641898046 0x138601184e0831b 0x62a2adc0230ab5 0x8c0c7418b8046)) (q (w 0x1576011855c831f 0x139a272c02309c9 0x8c27144e78046 0x1e86011896c89c7) (w 0x10f221dc0230875 0x8c21c443d8046 0x10fe011843e8873 0x275a3d5c02313dd))))))) (q (q (q (q (q (q (w 0x8c4e747ad8046 0x1ece0118a768f5f 0x25723dbc023150d 0x8c49b47bf8046) (w 0x1f2601187c88fef 0x1eea348c0230d21 0x8c54f47bb8046 0x218e011895a9097)) (q (w 0xf0a3dec0230f79 0x8c36943c38046 0xd4601183508da7 0x2a42040c0230101) (w 0x8c58c48c78046 0xbc601182f0919b 0x24ea3adc0230eb5 0x8c51b490d8046))) (q (q (w 0x5be011816e922f 0x251248ec02312a9 0x8c153491f8046 0x24ce0118af0854f) (w 0x2a8a49ac0231291 0x8c3dc49378046 0x24e60118ae28f73 0x2c1249dc023176d)) (q (w 0x8c68e49458046 0x25560118d4a9293 0x24824abc02312e5 0x8c6b549218046) (w 0x2186011886092b7 0x215a3d4c0230f51 0x8c54948578046 0x137601184dc92bb)))) (q (q (q (w 0x37024b0c0231b09 0x8c59149658046 0x25b60118dca92cf 0x377a4b9c0231b51) (w 0x8c4a3497b8046 0x4b6011812c928f 0x36e20d4c0230351 0x8c2af497d8046)) (q (w 0x8e011852a8abf 0x237a111c22318dd 0x2944394452b8cfe 0x25fe13b80128e53) (w 0x1d1c272498180f6 0x267614680129317 0x81a4d1c2790025 0x158a013c277004e))) (q (q (w 0x26c13c49a794a2 0x9da4dfc20718de 0x16e24e0c2731ac6 0x20c0c649c583d2) (w 0x181c1288a9a938f 0x37c421e49cd8c12 0x24c6498855c939f 0x2b3c4c382e1198d)) (q (w 0x2756033817693a3 0x275e283850d0e3d 0x30c219ec2e10679 0x4a10cc5bb0432) (w 0x279e13e89df986a 0xe3c1c689ef861e 0xcc4634867293ff 0x1c142b88c009407))))) (q (q (q (q (w 0x19fc44e47058516 0xac466f4a0991be 0x27a608f89e89417 0xa62506c11f0e4d) (w 0x4845064a1f8156 0x28961ba8824941b 0x1f8a51bcaed0b99 0x9940be4a41850e)) (q (w 0x29160a5818a84cb 0x351252fc2210ce1 0x492530c33118d2 0x24aa533c0030012) (w 0x1c52534c6b90eaa 0x2a2a38ac4c10192 0xccc1154a6d895e 0x8920fcc1f90b7e))) (q (q (w 0x2a6a115cae704be 0x5140c7425f842e 0x29e64ac869094ef 0x1e9c3254a85831e) (w 0xd9c34886150e22 0x2a1e0d087e28c97 0x23e40cb8d651049 0x2a1e54381a511d6)) (q (w 0x3272544c9b31095 0x1bdc6854a8b8012 0x2a4e38886909523 0x2a1e543819d1009) (w 0x1a7a54fc7510a5d 0x22c56c4aa18496 0xfbc04a81cc9547 0x2abe1d789fa954b)))) (q (q (q (w 0x192397c72f0879 0x72203cc44d00f2 0xc2c18381fb056e 0x2b0e0fe85a29573) (w 0x372017c02f13f5 0x4a07cc4b301f2 0x25640c54ac58522 0x1c6534ac98e6a)) (q (w 0x9546044ae38016 0x2bb633982dd0f0e 0x2bc619d83391811 0x226a013c02704e5) (w 0x272c0094af38546 0x2b86570867695eb 0x4a33cc3390cf1 0x2540094b0584f6))) (q (q (w 0x2c461498012961f 0x19ba589c9850025 0x2c8e5678b1998da 0x10ea59ccc4d0965) (w 0x171430c4ac99592 0x2d3e30a8b6a9693 0x286a366c6cd0025 0x2e240094b5380f6)) (q (w 0x224c41a881a96d3 0x25b64b6889096d7 0x4c25b7ca930719 0x1662098c101033a) (w 0x342a5b8cacd07d6 0x18543be4b738632 0x162a5cbc609170f 0xa1c3034baf876a)))))) (q (q (q (q (q (w 0x2d3c4fa896a9763 0x674539496b8f7a 0x2ede3a384e694e7 0x20525dcca890d15) (w 0x27744254bd1832e 0x70c0e385e093bb 0x2f76241861697ab 0x2f8e4c98a5d0ac9)) (q (w 0x2f25f8c24f0d1d 0x2f725fdc0730912 0x19fc4624bdd8526 0x135407b4185830a) (w 0x21a616e886881ef 0xcf6337833d0ced 0x2ee2607c7790f79 0x37cc2ee4c118bca))) (q (q (w 0x37345de4c159502 0x250c3de4c1d83ea 0x2f1a614c58d183f 0x11dc226844f0802) (w 0x2f1e06d82c08803 0x24aa616c46d0ab9 0xa1c6e44c4588be 0x1864222859c9897)) (q (w 0x854598459d84f2 0x31360d88be29663 0x218a4a5c6151295 0x1140004c558e66) (w 0x9b6136844e808b 0x2fca0a8c0c702a1 0x1a3a62dc37906ee 0xfbc0094c5f9512)))) (q (q (q (w 0x541178a1087df 0x231c0c5834f0092 0x212c37e88630d4a 0x13d427c871e8093) (w 0x116c22b871e869f 0x2846296863088af 0x218a630c2871241 0x31a61db898b9316)) (q (w 0x317a635c28701e5 0x190449b4c5f86ce 0x31ee2458a50926f 0xe3413f82830de1) (w 0x19fc44d46f1871e 0x32763948562990b 0x28c01081370079 0xfdc2d0844f0436))) (q (q (w 0x17041e385690cee 0xf60cb88348043 0x208a09bc56f054d 0x6845a743f7832e) (w 0x20d658189ca8b43 0xcce19783331b31 0x1cda653c22118dd 0x19ca654c11f0242)) (q (w 0x6843d54cad85ca 0x303e60785e09967 0x227a65acd7709c9 0xa8c1a84cb98632) (w 0x33464cc8df6997b 0x2ea2676c2a31276 0x176a4d2cce5134a 0x1282678c3950732))))) (q (q (q (q (w 0x340627284e7097e 0x317c34584cb0c9d 0x193e30a87a706ce 0xc541b18d6d0315) (w 0x24844ac810b0622 0x347634887ab169e 0x2f941a683610d31 0x35044de4d1f8306)) (q (w 0xa8468f88c70f7e 0x21c150c6910d4e 0x34741b18315010a 0x1854383838f0722) (w 0xbcc1a1838c937b 0x30f21a1c20b0426 0xa1c5e44c3d835e 0xc5c0ce84dc9a3b))) (q (q (w 0x4fc051813c89bb 0x347e0a981748147 0xc0417e82230ced 0x182443c8ca08447) (w 0x16940c686bf13ea 0x261c13e893d1862 0x25403d80fb186a 0x360a35fc08b12d2)) (q (w 0xbf433b85cd0746 0xa344f8880a9a6f 0x88c35f8d3704e6 0x8ec18082fd055e) (w 0x1afe146880a8447 0x34de157894d04e6 0x19cc5358c670571 0x8ec17e89f11a6e)))) (q (q (q (w 0x22c04a82230602 0xae622f89568447 0x239a535c35704f5 0x29ac0094c678ade) (w 0x37ac17e8c970602 0x325e6e988e885fb 0x88c17e823b18c5 0x133c25c422385fa)) (q (w 0x88e111801285fb 0x2752631cd55071d 0x64436d896902ae 0x34f60d288e49a77) (w 0x21e643c8ca111d1 0x2ab2650c79d0f75 0x2bec5c84aad9a2e 0x350e231843c9a7f))) (q (q (w 0x97a6a5c85b10ed 0x153c0094d5587ca 0x35660d986ec8a9f 0x180a6adc3370ced) (w 0x306a6aec3dd07c2 0x272c1554c1b8cfa 0x18fc60842ab80be 0x2e665cc8bf29abf)) (q (w 0x1076228841d089d 0x24e2668ccd10f6d 0x2b4a4b1c8c712c6 0x88c1854d638b2a) (w 0x35be24c84e09ad7 0x4a279c11f09e5 0x8ec0094d7583f6 0x35f627d855a8477))))))))) (q (q (q (q (q (q (q (q (w 0x304086816b0089 0x2bac04189c70142 0x2866b58304808b 0x4a0b5c1f7066a) (w 0x16146ee41f7812e 0x3606229843c9ad7 0x346a010c4790041 0x64c4bd43a5874a)) (q (w 0x25ee1978a748327 0x1bb20fcc29703f1 0x86c6534a75836a 0x283e0348a0e994f) (w 0x2e82034c06914ad 0xe8c4a94a579a2e 0x154606b855092a7 0x13ba2a2c1a30a89))) (q (q (w 0x15ec5984ba181b6 0xaae02c82aa9663 0x1c5201dc3a30075 0x136c65a4715872e) (w 0x83e1cb820e996b 0x2eca68dc8811a95 0x6bc05c4bb39a2e 0x10ae68b842a8173)) (q (w 0x2c1e0c686b9160d 0x254a096c65d0259 0x345c57643ab8756 0x35606a8ba092a7) (w 0xea155c0030555 0x56405c403b891e 0x402386ea8173 0x89469f8bfc891f)))) (q (q (q (w 0x9f44ca4aed9306 0x41e08382ac932b 0x13aa156c07b13f5 0xdb434246338c66) (w 0x1a1612c89ea86db 0x2e8621e8de31189 0x358a5fec1030ff1 0x17943ad4d3f87da)) (q (w 0x243450888168eb7 0x2e8662a8ba0902f 0x239c4758c671851 0x24ac27e87f89853) (w 0x1fe4080887a98ab 0x358e6cf81789a97 0x360e3f88329113d 0x4a6c2c5950ced))) (q (q (w 0x2404d41f383e6 0x11843184d8b800a 0xa1c4b54d8f8346 0x32e665c887292d7) (w 0x365e4428319120d 0x2ea26ccc3110ab1 0x29a40c54d9f8632 0x368608b80dc94d3)) (q (w 0x36a61b383751021 0x1afa6d8c8531661 0xedc27046bf8522 0x2a96552827a9b73) (w 0x1824302845f1b21 0xbe437a84e69b77 0x36be6d788be8deb 0x226a6e0c07b087d))))) (q (q (q (q (w 0xa444594dc388be 0x354e2d28d529167 0x156c49584591a49 0x34945f882889b8b) (w 0x1a625f8c45908be 0x84c3478a2b049e 0x5b26e4c38f071a 0x2444529416d87c6)) (q (w 0x1d321f1c3c51442 0x2a2452349118836 0x347e0708d1e9513 0x33526e5c59f036d) (w 0x2dba6e6c6150f4e 0x1e9c58f4dd3861e 0x2c7e1ba86150f5e 0x112667c3b7199d))) (q (q (w 0x218c49086af0d4a 0xb7c09d40458f7a 0x33ac44846af8282 0x377650d80129bb3) (w 0x1f5a6efc1a10f99 0x25340094de18342 0x2ec62318bb0929b 0x23844628ccf11b5)) (q (w 0x25442e9899e9bc7 0x15740b6855a8ba7 0x1c1c3aa838f071a 0xd9435d86b90d6e) (w 0x24b427c852682db 0x19ec052455b8aba 0x1aee19487e68d6f 0x176a496c61d1749)))) (q (q (q (w 0x163220bc411082e 0x8924cfc217041a 0x2d226f6c983084e 0x22625a4c3ad1442) (w 0x13ec4864df18ade 0x37ee399843e9be7 0xfd2700c65514a1 0x6843f042298452)) (q (w 0x1f0c3ee8c4c87eb 0x9e2701c19d0342 0x16943da4e05992a 0x23a46338a808f6b) (w 0x38261ba88209c0f 0x27ec0168a6b0619 0xc009809703f6 0x89c6614a6b8cfe))) (q (q (w 0x382e2c1830b061a 0x15c2706c19d100d 0x2ac0ba4e0f8cfa 0x29ac50d40ab8162) (w 0x25e04b800303f6 0x4a535c41f1561 0x10945354097812e 0x2ac60028bf494d7)) (q (w 0x4c32fc0030cbd 0x384651083a897eb 0x4a709cd390025 0x2e0400942ab8556) (w 0xc04a84849c2b 0x8d41468272890b 0x65c40f4e1783f6 0x386e04980129c33)))))) (q (q (q (q (q (w 0x59c36d8a750a29 0x1cfe0cb873e9c3b 0x100c035862700c9 0x317a035c08d151a) (w 0x2a3607986310bfe 0x2952022c2870089 0x12140094a5583ba 0x2c0c0ff8d2e9c3f)) (q (w 0x166c11385d09c43 0x388e6d48b6e844f 0xc8419386631be9 0x389e08c8ab09c4b) (w 0x202440e85fb1a4d 0xb2c55045fb842e 0x17ec2f2868b0c0e 0x199410b85b11a4a))) (q (q (w 0x19044098809103a 0x18543d387990efa 0x17ec2858e248bf7 0x207430a877d0f4e) (w 0x149432088131012 0x2a863d988268bf7 0x199c2d98af91821 0x142c69286150f32)) (q (w 0x202440e85fb1542 0x206c41386411026 0x209c32089668b67 0x20822d9c5b30bf7) (w 0x1f2416685a519b6 0x25144088687101e 0xa1c40680f31242 0x1df40c881b50f8a)))) (q (q (q (w 0x1f12166c6150f32 0x1a1c35485671a3a 0xb3430a877d0a46 0x19042d985fb1822) (w 0xf0c40a42cd904e 0x1c9438f84810826 0x25ac4c885590f8a 0x202440e82eb0df6)) (q (w 0x218c39987071026 0x1e6466985110a12 0x15940c886410c2a 0x1f9c281856308a6) (w 0x1aec3d985fb0a46 0xf0e2d98827059a 0x203c40685711309 0x199c41085a50786))) (q (q (w 0x1e6416686bb19a6 0x209c320861d0c2a 0x251c26f89d2859b 0x169c18d859703d6) (w 0x2d6218dc6910dee 0x2bbc1d683eb0c66 0x323c6f68afb159e 0x32fc5e543c38b76)) (q (w 0x183c1364509998a 0x9b61e68bc11236 0x246c101802b13ed 0x107620e83ac8b67) (w 0x288218ec31d0149 0xc76052831d15fe 0xaf22fdc5c715c1 0xaf2319c9b10916))))) (q (q (q (q (w 0x13243ae42bd8746 0xf34513841c8993 0x1aee2298a38883b 0x193a342c6851381) (w 0x1564310864f8f2a 0x17941b585dd122e 0x1a4435387bd0ef2 0x193a392c3671822)) (q (w 0x5fc17a464f8ab2 0xc4414e8ba91272 0xd9c34886f70e22 0x11a46fb852e82ff) (w 0x193c3a8871f0546 0x105434886a70ab2 0x18123a8c17f18be 0x245c39286210d62))) (q (q (w 0x1de44fa836b0bba 0x132c34886a70f7a 0x317c20a83671822 0xf94586436b8bca) (w 0x181418a841506d6 0x1ef44fa897512ae 0x304426586910e22 0xdae2f28c5f06ce)) (q (w 0x13844618c57003d 0x1ccc2ec861f0872 0x1392358c61d0e8e 0x127c34d843d002a) (w 0x18b454080c907fe 0xf9c2d489030d62 0x22c442a871f07c2 0x218c3a3873311f6)))) (q (q (q (w 0x212c50987bd0ef2 0xd9c60884cb0bf2 0x227c11885e518be 0x2a6a00ac7410e5a) (w 0x541cd8a9d0ade 0x317c3de87790c02 0x227c2f2864f0ab2 0xa1442a828103a6)) (q (w 0x1d4448e401591f6 0xa8c5118571002a 0xdac392864f0c3a 0x1a9c47d88b110aa) (w 0xd9c60884cb0d22 0x5fc44f85e518be 0x1fc6a04015913e 0x353a0bfc18d0312))) (q (q (w 0x71c2ee439b8366 0x31ec2b446018386 0xa1c4ab46b18aca 0x353c2b487e308a6) (w 0x6cc520472591f2 0x1d465538d6c8e5b 0x132c1f284551b61 0x251c48682d10496)) (q (w 0x2dbc67b8b4f0fee 0x6ac2a988af10a2 0x1e56402850f0652 0x2ea43abc3830ead) (w 0x284161480d91ee 0x19cc10280d505b6 0x2cba102c9871576 0xb0e10b83e70cc6))))))) (q (q (q (q (q (q (w 0x16fc0fa82910b39 0x198e03d8aae8b3b 0x1eaa40ec26917fd 0x6c4392496b80f6) (w 0xc6461a88869473 0x3cc5b7827d061e 0x290644e836710de 0x2912550c0fb0319)) (q (w 0x1ea24cccdf71332 0xdbc4378277045a 0x2abe44e88250296 0x227455781910a79) (w 0x1ec53c8a448a7b 0x227441281910a7a 0x2abe22f8a108a7b 0x2aee0aa81590e4d))) (q (q (w 0x62a570c33905d1 0xd9c3d44aff80f6 0x2cbe19b8306961b 0x25f422f84df0879) (w 0x32fe16a89ac98f7 0x336e228806313f5 0xf6434a806318ed 0x30441678b6e98ef)) (q (w 0x3494167c55915f2 0x22bc318890d07ce 0x1df4526891d042a 0x214447b8a870c2a) (w 0x33de2dd8d48842b 0x163c1ef80191afd 0x214412c86130b4a 0x9e40f488f7115e)))) (q (q (q (w 0x1ec13b822d161a 0x237c437867f113a 0xdb410987569a3b 0xf7c3c98ba901e6) (w 0xb1c103858f05d6 0x2ffc5f78cfb0b4a 0x7a467b89011a3a 0x1ec13b8279045a)) (q (w 0x1c1c3b388f7115e 0x212c37e86150f4e 0x31e433f889d0cba 0x1eec48684c50a52) (w 0x237c10a890510de 0x1d5a1efca870c62 0x18fc3458213049e 0x19cc1b38ba901e6))) (q (q (w 0x31bc10382eb0662 0x23dc5f782410006 0x1e9c3838a8710de 0x227442586fd0c2a) (w 0x137c3d54793845a 0x163c1d78bcf11a2 0x1eec3b38a8703d2 0x2a1c26f896a97df)) (q (w 0x283451089be99f7 0x13c427584a30dfe 0x23e41d78cfb11a2 0x21b2053c0a710de) (w 0x10f44608a210886 0x16945f78279014e 0x185c309817b02fa 0x96412a823704ae))))) (q (q (q (q (w 0x8b458681450f26 0x148c3de873111f2 0x209463c867f113a 0x2414437890d1422) (w 0x2a1c31888df042a 0x2032053c90107be 0x18fc1b6868b0baa 0xb0c10986730b1a)) (q (w 0xd9c5d480f3061e 0x9cc01381e905d6 0x23dc4578901014e 0x18543d387070ece) (w 0x19fc44e884b0dfa 0x2434262852918f2 0x854482886f0f76 0x29e543863111be))) (q (q (w 0x36745ff84d704c9 0x260c56783ad1576 0x29c6f68c2f0b76 0x241429188f9174a) (w 0x20942b8886f042a 0x2a1c31888df1422 0x2a1c33f8a40814f 0x95618c8b6e842b)) (q (w 0x19fc558425795f2 0xbca132c12d023a 0x165c0f58ba9020e 0x21444c882570632) (w 0x1eec3508a8711ee 0x99444386150e0e 0x349437382151202 0x142c468880516be)))) (q (q (q (w 0x29c48484fb0a1e 0x21bc47b88af11be 0x29e5438631121a 0x9f4083cba71411) (w 0x18543838a87014e 0x18543838106814f 0xf945984107950e 0x2d7c26384b0842b)) (q (w 0x9fc235846703a6 0x35ac04982c70fc6 0x7a4105827304f2 0x2a1c47b88af10a2) (w 0x22cc32e86150f4e 0x9f443786170bc6 0x95e0538453020e 0x119c38f86cf1411))) (q (q (w 0x2d2400e87e3097a 0x10844b58aff0126 0xebc1ee8449089e 0x22bc42882570b1e) (w 0x1d9c54388f911ee 0x185c43186a50f76 0x18642d282251202 0x9f4053845310de)) (q (w 0x2ca43d5401d820e 0x177a132ca8704af 0x99446842c3845a 0x24041d783b7086a) (w 0x114c083827d044a 0x996053801d1182 0x1a7412586dd17e1 0x13c00d8a2f0d26)))))) (q (q (q (q (q (w 0x1c9c05f818b0f56 0x10fc6b5808f058e 0x21841398c6f04f2 0x163c2c581e90416) (w 0x23046df846104ca 0x186448085a5003a 0x214445982250c2e 0x1d9c54388f7115e)) (q (w 0x1cc430a87a70f76 0x114c43186a50f7a 0x21bc083827d014e 0x760fe8b468037) (w 0x2d7c38e85050961 0x9fc235846703a6 0x1854383899108ca 0x7ec0fe812c84cb))) (q (q (w 0xc645d48a0883f7 0xf7e30a8707150e 0x1e5408a8b471481 0x23c4608727025a) (w 0x7ec63782790126 0x9943f183df110e 0x21442fc801b1212 0x2a1c43788f7115e)) (q (w 0x6e083827d014e 0x113413b83f90585 0x17fc46087e30126 0x6c482845f08da) (w 0x1de4437810704fa 0x6e05384530f7a 0x29e13c8c81089d 0x1862161ca451411)))) (q (q (q (w 0x11142cc40a7814e 0x2c1a1efc2250b76 0x3ec4e3442180f6 0x112654384f10887) (w 0x227413e8a8701e5 0xd9c4ff44678a56 0x131e4c98a5c88d7 0x2412287c31716dd)) (q (w 0x24244c386731abe 0x1c1c5d4830f0632 0xd9c54388870c2a 0x16346e98c348b1b) (w 0x16364378a8706ce 0x16ec1128ce316e1 0x2dbc1a287be8b1f 0x16345044597918e))) (q (q (w 0x17560d88a248b1b 0x16322efc7411a01 0x2974512446788ce 0x163600d88eb11f2) (w 0x20142c685d50ac9 0x2a1c4908b4f062e 0x20aa2eac01b11d6 0x12f42f68319062a)) (q (w 0x28ac346868f16de 0x29c4291858d075a 0x23e447b88510aca 0x1c1c00d88eb150e) (w 0x17522ffc6150f4e 0x175648287e3050e 0x2094402893b1411 0x6c47581b3036a))))) (q (q (q (q (w 0x2302393c69112b2 0x20140808a8712ba 0x209404182c28e83 0x11fc4608741189a) (w 0x17fc39387e30baa 0x2a1c47c869112b2 0x2852161c01b11d6 0x163654385230b1a)) (q (w 0x185438387a70ac6 0x175600d88eb0586 0x298c2918dcd1049 0x6c47588f90ac6) (w 0xb0e2ea89050586 0x29ec41281b30e49 0x2a1c32a8805062e 0x1c1c161801b11d6))) (q (q (w 0x28e441245d58c2a 0x201400d88eb06ea 0xa1c4908b4f062e 0x175654385d50fc6) (w 0x251413e8685190d 0x2bbc2e285c91212 0x23e42ea89051362 0x6c4758a8710de)) (q (w 0xe8c1d082eb08ce 0xebc22442c38586 0x26042a6843d11a2 0x84c13f8757045a) (w 0xd9c0798ba915fa 0x23043f1852b113a 0x23dc229847f0922 0x240400d88eb150e)))) (q (q (q (w 0x256430a870708ce 0x218c39986910d4e 0x313431544498586 0x23e444e853d1752) (w 0x15a430a8707150e 0x14ac00d88eb0892 0x1c1c2c68ba51212 0x11242b186150f4e)) (q (w 0x1592224c01b11d6 0x237c39684678a6a 0x9dc03d8a45104a 0x22745d48757045a) (w 0x9f414082850a56 0x2a1c43788f7020e 0x218c352801b11d6 0x1a4435386150e0e))) (q (q (w 0x6e1618449120a 0x1afa083c19b138d 0x66e6708c350566 0x6a161c48f0311) (w 0x190460844498cf6 0x14ae33e801a891f 0x2d5229ec8070c82 0x14d429d8b630cfa)) (q (w 0x178c1ba87e714ba 0x1ffc29186890d1a 0x3041fe80008b1b 0x20c575895d0876) (w 0x25643f987e902d2 0x6443de87310d22 0x12443e188cd036e 0x290c2b187f508a6)))))))) (q (q (q (q (q (q (q (w 0x1e9c398858d0aca 0x14f41a086150f7a 0x64459d453d9002 0x9341b38ba90d1a) (w 0x1a4430a87110f4e 0x13222c6c53d0fe2 0x290c2b18977094a 0x17fe560832a8bab)) (q (w 0x29423f806980d2 0x190400d85d50cf6 0x18ae3ff88070b1a 0x19f643283e30fd5) (w 0x11fc4a8862b0746 0x6c2ea867b014a 0x201c3ff858d0c82 0x1a41d183e28b1b))) (q (q (w 0x1f2c3ff8aa90fd6 0x6a034c47f0b1a 0xd9c40380690f72 0x1a6291853d0fe2) (w 0x29413e8d090c35 0x6442f1801b1242 0x264c2458c5f0f72 0x1ffc29180690e52)) (q (w 0x14f43f88367100e 0x1264320813680d3 0x158c2ea84c90036 0x1ffc40380691486) (w 0x128c3fc40699002 0x1ffc2b189770992 0x1ca435b8ba4826f 0x4de03487ff026e)))) (q (q (q (w 0x1ffc1d1867d1749 0x290c2918b1e87c7 0x1f9c23f89890322 0x11fc4a883e314ba) (w 0x1ffc03481371486 0x11fc1e685d280d3 0xc76485831c826f 0x133418e8df916a9)) (q (w 0x1fe218ec56309d6 0x158c18e83c914a2 0x1f0a18ec0690ffe 0x1ac40c8849112ba) (w 0x13bc09b87f501f6 0xc744d887f90946 0x1f9a034c7ff00d2 0x1f0c4b1839b0296))) (q (q (w 0x200c3ff838f050e 0x684079413780d2 0x4dc3f7431d850e 0xf40a5830f12c2) (w 0x1f0c1cd87e702ce 0xd9c30a8707063a 0x6c03488030ffe 0x199c1c4860880d3)) (q (w 0x1a603487f0826f 0x1fe21f1c1fd18dd 0x1812034c0690cf6 0x2d145d4448b8bca) (w 0x1636291853d86ce 0x1a6034867f0ff1 0x174e04189cf138d 0x1b230dc0831331))))) (q (q (q (q (w 0xa4c683406d884a 0x18ae19e8c5c884b 0x1fea33dc0c70c59 0xa8c48b467d834a) (w 0x1f3404188768d0b 0x1f9404188c28e4b 0x200c08288848e4f 0x1fe428188e0820b)) (q (w 0x1db42dc472989ca 0x1d0608080688e5b 0x113231ac63509dd 0xfb4708475788fe) (w 0xd322e7c5cf0746 0x6121b4c369053e 0x1d046794793821e 0x1e560418de88e83))) (q (q (w 0x1f8e03d8a790315 0x24823f5c07b1711 0x1bdc34847ff84fa 0x1dc5da480585f2) (w 0x54c1bb80e702ea 0x1de0c8851503c2 0x226c4af83f71241 0x38640c88de6901b)) (q (w 0x1422412c1670a2a 0x164a298c22b0a62 0x14540b38e191bce 0x251a415c1910db6) (w 0x16c422d86090712 0x1f7a22dc6150efa 0x6743e145b18342 0x190415348518342)))) (q (q (q (w 0x118449889c690cb 0x21be0458a9690db 0x36f23adc1990eb5 0x6a443c4070a72) (w 0xacc00d44ad895a 0x194e329801a8567 0x196231ec63d0035 0x187432d46598c3a)) (q (w 0x15c630e85708cb7 0x6a31bc6370035 0x18bc00d46398c72 0xb0630e82c08c5f) (w 0x6a25cc61d0971 0x12ac00d44a5894a 0x12ce30e84b28957 0x12ea25bc61d096d))) (q (q (w 0x187434044bb8c3a 0xb1630e82c48d03 0x6a15fc61d057d 0xaec00d46518ca2) (w 0x227630e8a6e8577 0x6a457c61d16a9 0x18745d148c195f6 0x237e30e8b7a91a3)) (q (w 0x2de2249c61d0925 0x2ddc00d48eb8c3a 0x23e630e8ad091ef 0x2eca480c61d1719) (w 0x18745d549058c3a 0x242e30e8a569213 0x146242fc61d10bd 0x187452c45198c3a)))))) (q (q (q (q (q (w 0x24ee30e8cc89263 0x2b524c0c61d1975 0x187463849938c3a 0x273e30e8c569333) (w 0x19c2504c61d1b8d 0xeac00d46718c3a 0x193630e864c8757 0x12a21bc61d086d)) (q (w 0x29400d404b8c3a 0x10ae30e842a814b 0x27423c0c61d0f01 0x187452f49d18c3a) (w 0x285630e8b38941b 0x3e2382c61d0e09 0x18745e640f98c3a 0x28ae30e8cc6944b))) (q (q (w 0x30a2517caed0035 0x187417e4a398c3a 0x29065ad801a85fb 0x6a35bc6b70035) (w 0x18cc00d4a579552 0x296630e8ab08c67 0x81252fc61d1c4d 0x18745e342058c3a)) (q (w 0xf0e1e1801a94df 0x6a15ec2bd0035 0x175400d419b8336 0x1b630e806c8bab) (w 0x6a298c5310035 0x3804354401b9b0e 0x257e4af889a8c3b 0x19cc2cf811d0c69)))) (q (q (q (w 0x327c25c459f866e 0x29e664686668c6b 0x2a543c4a71139 0x157254bc28f0516) (w 0x9345a74aa988a6 0x268602f89a09563 0x2aee3de856f1a65 0x1ef43bc8cef0bb9)) (q (w 0x235427d88e095a3 0x2bb62f18ad095ab 0x18843454aef845a 0x17746f8891706ce) (w 0x18543de87a70ef2 0x8b42f18aef0cfe 0x285650a875c8c43 0x35ac3068a031981))) (q (q (w 0x7f44c2804b04f2 0x96411e805b0ae2 0x2bbe073817c80b7 0x2bee5e5826919ed) (w 0x1a1644f86851111 0x2bf665c83671771 0x252a40ec81d0b35 0x1694342864115fa)) (q (w 0x17d402d8afb103a 0x18842b8822d0bc6 0x166a02dc259047a 0x16a342cc830c1a) (w 0x24dc470405b8476 0x19fc2f185631832 0x72c5778afb084e 0x16fc6b5860d185e))))) (q (q (q (q (w 0x18842b8823f103a 0x17dc503842f0bea 0x16c120835b06aa 0x33ac3d4405b84b2) (w 0x2684448881906de 0x300c6b582dd05be 0x9042fb823d045a 0x16c295844904b2)) (q (w 0x321c1598c36847f 0x16142a3819b1ad6 0x17d4295823d0482 0x9f46f7436f84b2) (w 0x7a217c89112ea 0xbdc3d180fb09e2 0x7a464087610cd6 0x207434281e70b4a))) (q (q (w 0x17742b6842f0b12 0x1c1c3cc86f70ef2 0x21ec30a86910f7a 0x8b42f188a511ae) (w 0x281c20785f5047a 0xdbc295844904b2 0x22420f3c05b047e 0xc6443d423f92ea)) (q (w 0x11240f3830f06de 0x16c22488e100b6 0xc3c549823e83cf 0x194c67b8d4504fa) (w 0x109c11e88b31ad6 0x9642fa81e7140e 0xdbe02d852b0892 0x9f43068b01047d)))) (q (q (q (w 0x81c3488c830e22 0x194c120800306de 0x8f44598d6b11ee 0x79c50384270a56) (w 0x16c22482590bea 0x3ec4d68d7680b7 0x8f648f882083cf 0x31d211fc91f1131)) (q (w 0x355430242598b4e 0x1ec502436f8c0e 0x109e2348d60881f 0x6ae67c81ab0cf9) (w 0x226c449897d1119 0x16fe15187be885f 0x200c44285f5862e 0x1836043818e8bef))) (q (q (w 0x1a2a310c97d1109 0x194e32087031222 0x1daa335c197101d 0x19ae33588811aca) (w 0x19f607681711acd 0x359a3b0c25b06f5 0x1dae01c8a5d01da 0xe452e80a90ad5)) (q (w 0x19ae3358dde8153 0x1fba33ec67d0275 0x21ea335c66b033a 0x22041cd49118892) (w 0x19ac1268ba89297 0x19fc43986150e0e 0xd9c5b7497590f6 0x2816439866b1343))))))) (q (q (q (q (q (w 0x10f40c283af115d 0x346c392879508c6 0x1f3429a853b17a6 0x2214440894b0aca) (w 0x281e5e985648f2b 0x220c43187330f29 0x308c2f28c148f2b 0xc9418f838f06e6)) (q (w 0x1f34143831d0722 0x1e540d881b30fde 0x18543de87070ef2 0x1e56442866b10fe) (w 0x1df41878a650c11 0x2a4e30a8ab1169e 0x1ccc2b184530ba5 0x1eac4318cff0d4a))) (q (q (w 0x19ac52188770e4a 0x14d443d4ab18f9a 0x1e544a581b11562 0x1e56440879517c6) (w 0x2ac643d85350ac5 0x15942e981b119fd 0x21dc33587cd138e 0x252c39986a50a6a)) (q (w 0x2ac4229887b10c6 0xa1c3358a929297 0x1f3422985650362 0x297423f88850902) (w 0x2a4e440894b08f2 0x298c0d8802112e9 0x2a4c3ca88810ad2 0x26e42e947959296)))) (q (q (q (w 0x14d4052494b8d72 0x26e63ca891092eb 0x2852549c1b10ac9 0x2d8c5ab4ab191d6) (w 0x2c0611b8d3495fb 0x76e0ed8235004d 0x1572586c6c116d5 0x23b41c8870f131e)) (q (w 0xbd469682f28e1f 0x2ca60d288e6963f 0x68e4cd81a3001d 0x69e68181a71b29) (w 0x2c2a59cc30f1751 0xc3c5a74b458ee2 0x126c26582a69693 0x2d561f28bae8937))) (q (q (w 0x21fc5af8ccd1689 0x20ba5a2c88910ea 0x2b8a5abc15502b2 0xb5c15f4b5b98e6) (w 0x21dc310887c96c7 0x133425946218cd6 0x2b3c170850896d7 0x2dde148828d130e)) (q (w 0x218a5bcc3190719 0x24b459f4b7b976e 0x2514701881e971b 0x37d240fc27d06ea) (w 0x334c27b84ff0626 0x22a44238577126a 0x212c4d9879d0b4e 0x1d9c18d87bd13ea))))) (q (w 0x179455d43138f76 0x2e8e24885688637 0x2e960c88e191c06 0x2eae187867510b1) (w 0x79418789f110b1 0x225a42cc1e303be 0x19fc17588591342 0x9f191b2))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,163425615864559321056148537350),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(9,174),(10,1116994970223255607),(13,136901345615986),(14,8523238035801190350995),(15,14362820694),(16,1121523315909451977),(17,9150621008333282263137),(19,8486322025807343861928),(23,8043712753078981705863),(26,7416311777694326096007),(29,8892249488366194991249),(30,175925820325917),(34,2292127710960905689199564971835409),(36,16616688734915927710272063885044563986),(37,8523413677836462268531),(45,1941675),(52,123709487775768),(53,936862535705043083),(54,75264487703576477149823091),(59,6899897515923695812641),(60,40047192331988312521137636160897663115),(64,103375628089503363965288518),(68,193138594659002634868287946758),(72,113809252556943),(75,13893034119),(80,1121499123901980838),(81,6789090952341408063631),(82,995415378846400626),(83,72845455409661261185933454),(84,564568665895151981096003018889),(85,63173310847859545213141137),(91,554660008236408864685138469000),(92,596756015787733446905841197195),(106,14429872275),(111,1080957378722119729),(121,3959816224),(123,995394484165582994),(124,296761785104262134830914751935056557793395),(130,8855256894083166822423),(131,1288072925815160849),(137,118477903405421912725274630),(147,117659959230615),(148,12322934001327489499150),(150,1035928528602734689),(152,30239791300633),(155,931042135182645058132087799841),(163,15089733908563463725062),(164,123615100178949695544115210),(168,10404224894390000377866),(176,119857237680263),(177,8855446081557708374048),(178,1026944424327389391),(179,10470228001),(181,1121499123834757255),(182,47688082829932397457917331615655370778),(183,53332219920413),(185,121508719665298),(191,963203791195364248659031146513),(194,14362787926),(195,98416425255046),(196,157232310468630),(197,157232310468622),(198,157232310435854),(199,157231907782670),(201,1288077326143430681),(205,72846304054465343981478002),(207,123155504037921),(209,8264798949741574537249),(211,6641602578040793202721),(212,9150666050926625734753),(213,8264952087524081336353),(220,4543695556892443121413238981492870),(221,1085481321395208337),(223,80273610948643),(228,91819019944070),(229,94018043199622),(230,98416089710726),(231,124804368777350),(232,111234457600773039487164461),(233,14905419600110310195234),(234,123159127375905),(235,95117554827398),(236,99515601338502),(237,8486344547104082747565),(243,8523377664432270598167),(247,2454448890835900699883448677187600),(248,1324114368224616454),(249,12282306727),(251,13892706439),(252,8892371075658583056529),(253,824254950284402785),(257,69823804979453883109982342),(258,5050916743394753519215210799349875),(259,1035927981128999046),(260,1035927981531652230),(263,2332724718724998253256490438705158),(264,7302553858654636807934968194465862),(266,277330306866190676790396420130),(268,1121528813870080169),(273,1121499123834839191),(274,1121528813870252208),(275,9150666051479267647654),(276,128102769434758),(277,1121528813870252205),(281,1342104577746755594),(285,12550758539),(286,8486204898674880069660),(287,8486340006663701348390),(288,102266125508746),(292,968389382095683719),(294,136351656902713),(297,7453281838030795161739),(298,66524480462880),(299,118210787803150),(300,13208413755560453529638),(303,297137347494716231541116469282),(306,2454419179369148992811811387736081),(307,584376614251204040031361687691),(310,72846304045475188767637681),(312,130872677099352133174820886),(314,792729752825872427),(330,15033630753),(336,136123914096138964260731154650879536218118),(339,63779392733266),(340,11289668611578937106450),(341,963884131992952971),(342,981898531508928527),(345,100617462112370),(348,62128917176368),(349,100617327632498),(350,1035946126091075698),(351,837769598330101875),(352,819754100241612915),(353,389297484450790414671770274324876382846982),(354,837769598262722675),(358,1116978477213294620),(359,123616834470143394928934944),(361,118209782366343),(376,1504253408134668358),(382,1103501769634365555),(385,828762947891413043),(388,1085487920612253835),(393,69215467807483044058292279),(397,63229502742570),(398,7583784977),(401,9150670554527931392200),(405,9150670554527931400392),(406,614054529363309102598229131288),(409,8855270421928506237040),(414,1121523862779265176),(417,792375319070627035314632597536),(423,123314123386405015691821122),(424,32438948806682),(436,11585073224685896048666),(437,2434168957112659673141874459541538),(438,208914994389037),(439,61146921975065661993044060364001869858),(446,12685099164),(447,569519219266552935536223912070),(461,125359426347153),(463,14429634631),(466,1121528813467541680),(468,74962293182698311858643142),(469,1121528264047370354),(472,3579060206902842753046),(476,16617114724944771795730637837180223498),(477,8194979881215310306588647251050566),(479,75264524642109967161540760),(480,1630356946144419851),(481,9187564043225575850098),(488,1040455772629491847),(495,75264524642109966758838415),(497,1040432131049119883),(500,127243279833567804797796360),(503,113810863341703),(506,131951059927073),(507,131951865233441),(511,1486230763086635018),(512,69823878784447326914224270),(519,113812741693455),(523,199018181959757),(524,508950742317662225),(526,69823399137573463825432678),(528,644047735284301846),(530,1085495067438080145),(531,2292159902540046377448017102250018),(533,9187559539076595515507),(534,15034171425),(535,72543814246066556087255072),(539,569518312461471699435135221875),(540,1504246261309063238),(541,1504246261309063182),(542,1504246261309030414),(543,1504245711217672206),(545,1288112511857721361),(548,1794162),(555,123314603015258981840576578),(557,4464621020979418177569),(562,1441218403963764753),(563,123709756276893),(565,1441278886632972320),(569,981897978128367638),(571,1026937277300465809),(573,132505044328590),(578,8486434621845811880075),(579,1026944424327389329),(581,202317723664432),(583,66528171925564),(585,136903225057395),(586,15369175073),(587,72543814313632103021019278),(589,517967839459205205),(591,1522263958689046546),(592,1522279351851835410),(594,118211795902578),(597,117112149532786),(598,120410953375858),(600,53332488683552),(601,981902380739747955),(603,963886882650996851),(604,981901281160478835),(605,981902380672106611),(611,8892357587952934846621),(612,1035946125889773774),(622,30239925411854),(624,1540279456911474758),(625,1540279456911474710),(626,1540279456911376406),(627,1540278906820018198),(630,954879131560116373),(633,968389381894627475),(644,75264524642111064458494120),(647,32989040082969),(649,2434136767347830231678982132613144),(650,10470162465),(652,121510196109427),(659,123314123386407213708361757),(661,1532018),(664,75264524642111066337509490),(665,557129238669591922964911570999),(667,66196547657538609962229900),(668,1026942225773822109),(670,14020966784795389943840),(671,544988887400284192),(672,123160135155868),(673,34156139369260889183739936),(674,436899746691629073),(675,1085468127255666827),(676,12987052816778052313120),(677,6510051384),(678,12322888959833724805134),(679,11409866801),(680,8117553794013985955987),(683,1080961228623446157),(684,15089945614031377539106),(685,8276094658304262991257189004607517),(686,1585320401323032608),(687,4464621025927824343072),(688,132505983885488),(696,1859699),(697,1884387),(698,136905372393641),(710,14020966784804046987296),(711,75264524642109967967109296),(713,14631010337),(715,265743168031686678),(718,8892371099300633370793),(719,1121514517198987417),(720,3758489617),(727,1121530463741853896),(728,126453501706273),(729,8523413693780991590574),(730,13282160193960348811304),(731,13282196222757367775272),(732,891425031574052344718489354278),(735,517946396499173398),(741,1121530461124231337),(742,1080992019110232232),(743,614091105863399089379644924072),(744,9150666051479267508390),(745,100955858443749603603120145),(746,72846267160999739034099826),(751,123323051687096784127180818),(756,13208413748962376736809),(762,517946396431818774),(763,72542264476330953554747414),(765,136905372598441),(767,74962293214230107460862152),(768,24294293539),(774,1288072925882269703),(778,413),(781,2914851303514062430225),(782,1026944424796692625),(784,8855446074959027961910),(787,114363102224523),(789,70125962498741015371522135),(791,16443531378),(792,53332488618016),(793,596756620582909859418164805746),(794,594279228978066643760893263987),(795,15235440754),(796,15235178610),(797,131956428611680),(798,1099002567986659442),(801,1080983771161567313),(805,299615645351229325294250188834),(806,7785363769252576936051),(807,2434171436923296868801944423374882),(808,136905641074802),(809,63140784256101981538333166044669509660),(810,123708548259985),(812,136355885252723),(813,134704402956403),(815,932347389729431687),(817,981898527481847823),(821,12214255649),(822,118210990121095),(824,6863017558368448749683),(828,1121530463204581529),(829,13651108582383788711955),(830,4624946511013085029141205778276488),(832,14631256179),(834,72846525428928117323718822),(840,432),(841,14351864145614343323654),(842,8486466158039661658246),(843,14499438098204019736582),(844,14315123789751604543522),(845,14942159955973048975366),(846,15089733908562725388294),(847,15089887040847405711394),(848,3449143),(849,16175112241),(850,3514655),(851,3547451),(852,123709823328401),(854,837768498281513018),(855,815239503753166984),(856,1085492869623144608),(857,932341891634348167),(858,3350811),(859,121510464962674),(860,3383583),(861,132498466873425),(862,1292624905967648790),(863,8892357563211104788655),(864,1117015865104793657),(865,43432856993809),(866,14499591230488700059682),(867,1116992773615460380),(868,14794739135668052885538),(869,14499591248083033849922),(870,1085481871889268902),(871,15089733922307694616582),(872,10884029392041627942946),(873,8296332496021207130562548075782162),(875,3186987),(876,68917073739273562312286415),(877,15033663521),(879,277328793864097631546246447120),(880,9187564032779745624237),(881,3186995),(884,3350835),(885,1288077325875019790),(886,123708950970513),(887,7932820613957418115208),(888,960738189015586722443776229393),(889,70428415436174596618125454),(890,26297162157928486757777430),(891,3547447),(892,1040455772629557383),(893,11807033199947459985440),(894,3416379),(895,14429577351),(896,119856968966201),(897,1711434386572542012),(898,571992983282041853086264336499),(903,614085963759079988423983235104),(904,3547457),(905,1441218408795824169),(906,2028471242300489109506482273075206),(907,3285329),(908,113259898847265),(909,3318109),(910,14942313105852063088706),(911,15052993570294320398402),(912,1035908187906162790),(913,1040455773166362759),(914,927841588460568591),(915,1117005966950203407),(916,103372308143979641864503318),(917,12212194965348715659298),(918,960749673774033640112840310822),(919,1661872248266997774),(920,3481935),(921,3514703),(923,1080944184179867760),(925,3187027),(926,157235464585233),(927,702641815480746017),(928,123705259122711),(929,3383639),(930,3449175),(931,3514711),(933,1085492868750647441),(934,247617025508219547944967749660),(935,1116972981198831736),(936,435578046347533668746836626380672511188998),(937,1288077325875019802),(939,1085491219147604110),(940,118210788769875),(941,508960089576005661),(942,1035946125889749192),(944,103916332548273),(945,9187559539076595622088),(946,837748700830187535),(947,3449191),(948,136354475212833),(949,564568665895151981096271487113),(954,1711504759947362364),(955,3416427),(956,3481963),(957,68010231737543660301041803),(960,1117005965138223182),(961,1040432681274695830),(962,64685206127272410331078795),(963,16712106153),(965,64986515114354248252702858),(966,788210208669253766),(967,3449203),(969,117659958435863),(970,1013409982253522998),(971,436897547668373521),(973,571983612963129055019895357466),(974,3449209),(975,48384350666807),(976,124523824041332732282142752),(977,122408203798455938494070850),(978,202317723664464),(980,32989308600346),(981,2147663886),(982,252227969559478286),(983,3221487645),(984,8486466158589753508040),(985,66528171720760),(986,1612416773058781282),(987,1288061931168702486),(988,66528171753532),(989,420),(990,424),(991,30790016974870),(992,10551929466763845304337),(996,544999334170427496),(997,118211393020039),(1002,6973711533059362496566),(1009,9596829722),(1013,8486322025257252208655),(1014,1657386792259280913),(1019,66528238829624),(1023,11878760480),(1026,30239925518358),(1029,1026919683100868776),(1030,1080966175620202544),(1035,7895909108658951815200),(1038,72846340961487379489980587),(1039,596756318240558279497930481719),(1042,123709756244001),(1044,1121523315976560841),(1045,1277985),(1047,819735405792378934),(1049,837749804301860922),(1050,8523413676186657964167),(1052,927821796849270862),(1053,75264229273503114548084790),(1054,963869287847886934),(1056,119856566452358),(1058,56220437682920203387068467),(1061,416),(1063,7748470262960195641433),(1064,10201727009),(1065,2454431560583041301546289728946210),(1067,188022327369750),(1068,15369420857),(1069,1026944424327372960),(1071,134705007009907),(1072,3288653839),(1073,428),(1074,66528171802706),(1075,1026944424864284879),(1076,136904768463029),(1077,111611974123661),(1078,3579082724898228060177),(1079,61057211016662830317445259),(1080,1085463728873414795),(1084,1080987069696835665),(1091,68916852337807882366197899),(1095,9150593984536695742522),(1102,136904768651379),(1111,981902930495455347),(1113,1121528812326477993),(1120,1121528813870293106),(1123,2147696662),(1124,1441182120080048145),(1125,932341341543014539),(1126,12322888955985366491143),(1128,9187564043226448633971),(1135,1040451375120064627),(1141,981902930294153331),(1147,136901480063090),(1148,981902930159935603),(1152,6863013045421294633075),(1154,9187559539075991535731),(1156,134704403030131),(1157,136904768725107),(1158,53332220182560),(1159,100949475365906288218857546),(1160,12214747190),(1161,96218408640561),(1162,113813011112078),(1163,3959832618),(1164,2629919),(1165,1040455773166624934),(1166,7584153680),(1167,63228831383590),(1168,4026925088),(1169,66497856761726133561598091),(1170,932357836364963985),(1171,238048025903136),(1172,157783677075488),(1173,1585320401054597152),(1174,136905372541043),(1175,13872496542763753201752),(1176,75264487744095128156168307),(1177,32438814507037),(1178,544999334170386520),(1179,66528171884636),(1180,32989308665882),(1181,1080930438875078768),(1182,16107659376),(1183,120410953146515),(1184,594245071879327059109264850984),(1185,3481959),(1186,66524144861216),(1187,66527433523256),(1188,62127708962833),(1189,15237978922789741264913),(1190,132503433461929),(1191,74962256293719262832951494),(1192,118211460325511),(1193,136905573769387),(1194,7584104490),(1195,7583957040),(1196,3547423),(1197,63228831416362),(1198,43432856961041),(1199,1080966175620202557),(1200,517946946456313882),(1201,6789226010846232313882),(1202,544997684231733304),(1203,7785554012),(1204,15033565217),(1205,9596829718),(1206,10552519497145680920598),(1207,1013423728900579470),(1208,1396182408629731366),(1209,708171223601909577270332014624),(1210,8302030246898272804978),(1211,1085492869623152852),(1212,118211527385238),(1213,100617461899411),(1214,508960090113040416),(1215,11812552846),(1216,9150395803062139527283),(1217,1121528814205984944),(1218,1044962122311065775),(1219,136905372786872),(1220,132506252337312),(1221,48384350666774),(1222,7674750867052342616200),(1223,3514721),(1224,175929981050912),(1225,75264487744095128089059443),(1226,96218407903247),(1227,86322065752122),(1228,616566683599636299254683041907),(1229,1008886590141939808),(1230,16174686381),(1231,1612345298024603689),(1232,3959881760),(1233,11812520078),(1234,4243016880121228558358),(1235,1026944424797143240),(1236,116009685147786),(1237,113260167282749),(1238,1040432131183337622),(1239,9150593984536427307062),(1240,1085492869623087313),(1241,3416445),(1242,14315123807345938333762),(1243,824241204979908742),(1244,123707273224246),(1245,2951834874649145196561),(1246,247611886577249404253492232224),(1247,569514684466392652439331405958),(1248,8597218666330316988586),(1249,8486488679886492393677),(1250,891425033308082321392344514600),(1251,1288072926284922897),(1252,1044962120432017583),(1253,1040432130981970062),(1254,500915584819723041118006952914951292125218),(1255,74962256293718162583183475),(1256,1121528813870276723),(1257,13208413754460270542886),(1258,66496823744058005491163275),(1259,123314123386405014953541657),(1260,2028481148842970340620963707944994),(1261,15369437304),(1262,63779392602162),(1263,127005942538416),(1264,11437499272096421175334),(1265,842269899086766219),(1266,932347939015483531),(1267,127005942538289),(1268,118211795673235),(1269,9150670557827942449320),(1270,1035930179346415643),(1271,127005874397233),(1272,15368380448),(1273,62871558931738411075223692),(1274,3481969),(1275,118211392749703),(1276,1080987070167130256),(1277,981898531508961418),(1278,6494024117452704669832),(1279,1441278886632980512),(1280,195614475623089175148057739279),(1281,136901480063142),(1282,102266795655222),(1283,1026944423991443613),(1284,111834788980404120722473010),(1285,968375087236817043),(1286,6863013051470286495859),(1287,132506722214096),(1288,53331682918429),(1289,3416435),(1290,69521278376647796853375091),(1291,208923651833916),(1292,1666398390298755122),(1293,837765749099577482),(1294,80273879416966),(1295,8855378505021028368525),(1296,1085492868750647503),(1297,11585073225236054728730),(1298,1103481976277581939),(1299,125908511481958),(1300,127008023109782),(1301,134704335847539),(1302,936862535705018507),(1303,9187564043222958350450),(1304,103915594293390),(1305,96218677321870),(1306,1630366293939535914),(1307,8855486620552029077654),(1308,8486511143451823439910),(1309,1121528813870096557),(1310,199025229127778),(1311,66499000698578623949652111),(1312,8523364149785433104498),(1313,132506252443855),(1314,1288061931168702478),(1315,208914793332796),(1316,118211393167510),(1317,68917073721254765286482070),(1318,202317723467824),(1319,1040449725315760270),(1320,1026944424931451080),(1321,1085485721589465289),(1322,131953543487632),(1323,118209782112370),(1324,6863013050369096867955),(1325,116010826260627),(1326,1026944424931295389),(1327,6863013050369298194547),(1328,9187564043223428407462),(1329,1026944424058880157),(1330,16711614569),(1331,117657945956491),(1332,3579064711049474424846),(1333,121509928083591),(1334,8523382168583599734931),(1335,950359589014364275),(1336,15101173920),(1337,157236001456153),(1338,123708950913169),(1339,157240564826126),(1340,113647919167146770964578360),(1341,175925618802717),(1342,1080987619922919581),(1343,127008761233513),(1344,199019188731978),(1345,69823878608786598065922194),(1346,1745010702),(1347,9187523502032567820403),(1348,7584055356),(1349,96768768565387),(1350,508960090381312032),(1351,13577312604388663763017),(1352,1950106471165780006),(1353,123709823361177),(1354,13577312604388730871887),(1355,8412526042863006523531),(1356,1085494518957400233),(1357,297137347494716228791800496162),(1358,199018182058061),(1359,15052975560844150145052),(1360,157240296472590),(1361,842269349196734603),(1362,7637758287067730985106),(1363,1441184319908610073),(1364,1585381974309830688),(1365,132506722107595),(1366,1121520016501768337),(1367,508960089508675613),(1368,69521278376647797054750835),(1369,136905573720217),(1370,932356186828890247),(1371,109413756493959),(1372,6899911046515867697290),(1373,63229167198250),(1374,9187564041576107335884),(1375,981899081869263046),(1376,15906644173),(1377,1040455772025577647),(1378,16174686377),(1379,136904701657257),(1380,2951834876848168452110),(1381,1121523315976364201),(1382,8560329705974331457736),(1383,136905574195431),(1384,1035947768781045802),(1385,1080992019110232231),(1386,1117015867520655447),(1387,837766299459616934),(1388,842269349196734606),(1389,1085497266327126161),(1390,30225285546889652440727562),(1391,1396163716999209010),(1392,75264635128894884081246356),(1393,8412526041763293757582),(1394,127008023134415),(1395,1121528814205984976),(1396,65888597117425474510864390),(1397,1288072926284955665),(1398,1067479570154676266),(1399,66497856869814173953056908),(1400,9187505471138766872729),(1401,8855274888140710928435),(1402,127005875323022),(1403,1012721393541574235948188811274),(1404,1842027227269890082),(1405,9187564043226314039467),(1406,1085497268072366281),(1407,157239759601690),(1408,932341891634405515),(1409,127008760782983),(1410,11409866894),(1411,270242368068960270),(1412,12507189738243388162054),(1413,931039717331005828323848421448),(1414,792356586808438597562869219360),(1415,13892706443),(1416,16174686353),(1417,127558852821175),(1418,986402681496641678),(1419,30225396254380090508771338),(1420,9187577553474702426318),(1421,1693419988063158328),(1422,175933739196472),(1423,93702598165047054264844328),(1424,208914994831452),(1425,9187577559522016379086),(1426,64383048328715367900954771),(1427,1085463728873414798),(1428,126458870415393),(1429,792729753094414482),(1430,1666466560019808338),(1431,1121496924475826326),(1432,277330306866150144393750085666),(1433,1085463729074946190),(1434,8486488680436583743688),(1435,113813011087375),(1436,175934276067360),(1437,15100805213),(1438,279807395206457740615961870370),(1439,75264524642109967228846280),(1440,16711614581),(1441,16711065657),(1442,511825889608644089368301604118825305440310),(1443,842273746773524627),(1444,12415533088),(1445,4169432579003828797472),(1446,13208386727914704134223),(1447,3758489632),(1448,1711434386572714076),(1449,837765749099544591),(1450,13208332681419567013961),(1451,8080493645739030790198),(1452,1085494518957662409),(1453,8597209658031483486350),(1454,931039112868096016611281748041),(1455,14942313113000029519938),(1456,1121523315976626377),(1457,851282596369686643),(1458,118210789040281),(1459,127008761258150),(1460,1035927981263011974),(1461,995415378779332723),(1462,824254950418817166),(1463,4026990624),(1464,8560329705974331482318),(1465,1396182410777255974),(1466,1657386792259280973),(1467,9187564043226448273583),(1468,1441218405239021600),(1469,47834259308566),(1470,132506654998729),(1471,1666466566462398514),(1472,932356186829086859),(1473,1026942225236975816),(1474,136904767873081),(1475,369),(1476,8486322025257252274310),(1477,896312544523829383),(1478,75264524642109967228846195),(1479,16712106041),(1480,1121528812594897041),(1481,175934275977248),(1482,1540294300318351379),(1483,62129386946608),(1484,68915634731086982579347628),(1485,1085463728604979342),(1486,127008022913159),(1487,1013430876330262673),(1488,8486484176278274039822),(1489,132506251952273),(1490,132506520920097),(1491,175925820260384),(1492,175925820325920),(1493,73753035105496680661057593),(1494,6752269527285920612497),(1496,1657386792527716369),(1501,1657386792259428431),(1502,1040428282691272873),(1503,544755278406032920444406988938),(1504,1044962122311327951),(1505,1878064273109434418),(1506,136903493353653),(1508,1657439569421631536),(1509,1121528813870399654),(1511,118210788909194),(1512,113260167282721),(1514,24294015011),(1515,121510666264714),(1516,9150670557827942441133),(1517,1049465171377447046),(1518,1085497266461335697),(1519,1121520016569270456),(1520,1666395641519857714),(1522,14351864157160289263626),(1523,927843788289327131),(1524,1080966175620202523),(1525,1008892084880891931),(1526,12987016787981905813536),(1529,8412526042313250930856),(1530,113811937222791),(1531,56826413423925238221193362),(1532,842269349062525062),(1533,72845344589573134576918664),(1534,119856968687639),(1535,132506721845420),(1536,8523413693231168536710),(1538,127008760193063),(1539,995415378779332754),(1540,1026919682631098536),(1541,136905573703833),(1542,1612380483537928295),(1543,6577274922),(1544,7785553980),(1545,8892375604000980631728),(1547,1121530463137620135),(1548,123159933321309),(1549,927844335696650318),(1550,1040455770481967273),(1551,359),(1552,56826413423925238221193367),(1553,1035927977571672118),(1554,842269348727054478),(1555,1013430876196044941),(1557,1013429776415981724),(1558,12987016787981905428497),(1559,1040455770549117063),(1560,127558852501670),(1561,96768768532615),(1562,1040432681274704047),(1564,576949579437753854169768378502),(1565,13577348635934797389872),(1566,7416298266895443984529),(1567,132506655137993),(1568,96768768688143),(1569,1896078671618916402),(1570,12987016787981637378080),(1571,7637780809464317075622),(1572,1103505618394939548),(1573,202317723607057),(1574,1085492869622636697),(1575,1013423729169260689),(1576,9150422813659485626426),(1577,118208708296839),(1578,106393515591103980252037152),(1580,9150670554526656102568),(1581,68915745429563624255717533),(1583,7248511035),(1584,62126433763345),(1585,11806997156854105505824),(1586,1080981022584717456),(1587,1035951067315855456),(1588,463919145969901590),(1589,62126366654481),(1590,1049465171444646094),(1591,96768768655499),(1594,1612351895497400358),(1595,569518312424582741827056156806),(1596,136905372336297),(1597,826978101976098343806891646990),(1598,8855364996965891448886),(1599,3506273),(1600,128106460790951),(1602,131956093091898),(1603,9150670554525783654568),(1604,13208337187767973437478),(1605,96768767614991),(1607,16175112368),(1608,8523413690482456576143),(1609,8486470661089399062662),(1610,614091105974070521880817033383),(1611,8855446079355061403737),(1612,56825306493165181198278796),(1613,569518312424582741825109966982),(1614,69521647356566916719821000),(1616,377),(1617,828762948898177171),(1618,16616688715104353277841031299877453839),(1619,101716571005067),(1620,8855405529915917942896),(1621,68916815309192502525001883),(1622,136901882740917),(1623,981870491076845706),(1624,7600851288121161212048),(1625,1476534286),(1626,12618554831197564493894),(1627,968375087236792473),(1628,1116994974383554617),(1630,517946396431958042),(1631,8523229028602338467990),(1632,74962256293718160435437736),(1633,8412557571359201657000),(1634,1026919682631073959),(1637,1013423726149181585),(1639,108203325485551235315195983),(1640,265739867953274902),(1641,13872496542763753201720),(1642,208914793332765),(1643,68915671629080378624761991),(1644,16644530296),(1645,981898531509198990),(1646,136903225057464),(1647,968375087236792467),(1648,1040432681274720431),(1650,11437499272096421175318),(1651,1121521114201645228),(1652,1116992772810154000),(1653,119857236893723),(1654,517946396431851545),(1656,24294293571),(1658,14430126103),(1662,963872585039691799),(1663,117659959230487),(1665,810742502202146832),(1666,1035926881885814886),(1669,1396163716999208998),(1670,175925887426585),(1671,1819518574713471015),(1672,968367938397724810),(1673,1121498024188764299),(1674,4543799557155107736773363735101585),(1675,2040037),(1676,126454038577185),(1679,56826413324833400894414988),(1680,828762946549137542),(1681,2434178864865948503441732438204450),(1682,15052993577442286829634),(1684,6863017558368784269427),(1685,13872496542762075299913),(1687,74962256293718159898493070),(1688,114363102445583),(1690,932341891634380939),(1691,596756014607177867081553363110),(1692,932345739992227975),(1693,8265132239754171080737),(1694,15369764897),(1695,131957033328807),(1696,14351864159359312551942),(1697,12322933991431280402446),(1699,14020538893904468926524),(1701,119858982486039),(1702,1085497267669303441),(1703,1026944420837302417),(1704,14362001441),(1705,1612416770911297606),(1707,16712007737),(1708,123708950945937),(1709,136904768413849),(1710,1657386792527667271),(1713,66497783078335928956305556),(1714,1026944420635943057),(1716,7490215859675513274510),(1719,1540347076943732806),(1720,103916131229862),(1721,206716307021912),(1722,12282290311),(1723,119861130215447),(1724,6493974569610130817105),(1725,247617327739620402908436430882),(1726,12987052816778924843040),(1728,1504317179809021966),(1729,1116994972370288697),(1730,1121523314164433063),(1732,13208332681419566997542),(1733,113259563843727),(1734,136903493329049),(1735,53332488609809),(1736,131955220652110),(1737,1117005969499996217),(1739,1117024661197946937),(1740,123616834470147793982201890),(1741,65889556564314830814937128),(1743,1441218405171912736),(1744,64987511238522682488291475),(1745,1026919682966642856),(1746,931005871798895159290219675704),(1747,123155772473377),(1748,12483526717),(1749,837755302261776400),(1750,119858848432296),(1751,8855473096552094556231),(1753,708163969013839111175342243872),(1754,1116978477548707933),(1755,465519862336850895076083253388),(1756,12618036865563303231567),(1757,111230030769504917283151920),(1760,1504280895925338182),(1761,8855274878243026100282),(1762,1010265461218782103974638534688),(1764,960756330244685100811729256480),(1765,75263565195218960382132368),(1767,1040455771018895529),(1768,66196326490279354777616518),(1769,12415631392),(1770,1711499814426607676),(1771,7896044216647773003834),(1772,119859250954267),(1773,435805674616520401644369838214),(1774,102265722617994),(1776,14630912033),(1777,886440030015632560117227855951),(1778,1080949682677350433),(1781,842273747645841542),(1782,1121528813870227632),(1784,1035930176594927674),(1785,544988887064903712),(1787,172627285393437),(1789,1932087675817869326),(1790,837765747488931879),(1791,968376736571383955),(1793,1085491215791685665),(1794,614091105974070521880817033358),(1795,109416642148230388211515466),(1796,126454307012669),(1797,8597025012095827361942),(1798,136349643374625),(1799,1859771),(1801,113811735838855),(1802,113813011087499),(1803,8892172917275381571719),(1804,15369207841),(1805,13892722831),(1806,13892812833),(1807,1035941726299537547),(1808,9150666051479267565703),(1809,102265050824736),(1810,4237642503471852493875556038549682849250222114)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2456446 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x276a5d7c67f11b1 0x34a447a81e904b2 0x248418787670d46 0x26146828b6f0f76) (w 0x27c444085830b02 0x7940f1889706ce 0x11240098baf03be 0x351c47e49db91b2)) (q (w 0x225c1b384951ab6 0x23642c1867f0892 0x212c4d989db0322 0x14d424881a6892b) (w 0xc4c47a85650ad2 0x78c0ef81e50c82 0x11244ed819111b2 0x12544408d1711fa))) (q (q (w 0x7940f1883d11b2 0x7a468541a783be 0x261444088590b36 0x160441e81a711e2) (w 0x78c0f281df0b06 0x36020d3c7bb0d42 0x14d417b856b0302 0x166470c81e9075e)) (q (w 0x23c451388bb0b36 0x22044ed81910b06 0xc4e46c858110b2 0x323c1c58491103d) (w 0x334c47a86a30c22 0x160c44088590626 0x1eec350879d0b0a 0x185438387bd0e62)))) (q (q (q (w 0x78c0f284491302 0x345c47e81df11b2 0x114c2b541a7834e 0x14d447a85a7026e) (w 0x26146828e19174a 0x345c4c088fd034e 0x1ef43ce89f50892 0x77c2c185810f76)) (q (w 0x276c0c881e303ca 0x3ca09bc01311b2 0x9f414987dd035a 0x225c09b88e5191e) (w 0x34a20d3c013175e 0x48452c4313861e 0x125621386308717 0x17941678a8f1a49))) (q (q (w 0x239445488470aee 0x69c47a8285026e 0x4dc4728a8d174e 0x34f40d388f5112e) (w 0x341430a87070efa 0x7940f181df026e 0x1bdc5d582f2826f 0x78c0ef85870d22)) (q (w 0x160c2cd81e903ca 0x220415188810b02 0x160c2c08013130a 0x236209bc137112e) (w 0x4de5d781370892 0x69e03d80fb14ed 0x2340efc1a51335 0x19fc25d41e392d2))))) (q (q (q (q (w 0x25c09241e58a56 0x101c70a412581ae 0x23423b844a8aef 0x35c04884508897) (w 0x64442d89688b03 0x5dc28a4583826e 0x9f43d645858322 0x161e6908273061e)) (q (w 0x26a40e5809910a2 0x35c07d807b1c2a 0x11442c0811d0f96 0xc9403f87508b03) (w 0x25641c8818d0312 0x22441b186910e22 0x229441f88d70ff2 0x1fe428835f06ba))) (q (q (w 0x1f5c03f88511241 0x9dc13e827b0602 0x1e34203806300c2 0x47400980d70f96) (w 0x26203fc0fb0b02 0x1744d481cb0b0e 0x3ec428807f00f6 0x160408e87cb01ae)) (q (w 0x35c3e58a1c80ff 0x24603f80d70122 0x2c1204cc5690529 0x24403f808d05fe) (w 0x2462c0809100c6 0x23a447385a71471 0x2b4c33a802311da 0x1f2c5828af503d2)))) (q (q (q (w 0x120c23e84a5099e 0x244227848108ee 0x18c203807f011a 0x24469081370b02) (w 0x49403fc0d70f96 0x4c4b5878c8123 0x35c07d80910232 0x59c1cd88508123)) (q (w 0x3a092c137052a 0x46439f899b1996 0x2440d281a1024a 0x78c228409181ae) (w 0xc2038e1d08ce 0xaac0bb41898322 0x20ac0c8896900ce 0x16402985848397))) (q (q (w 0x15c030817680a7 0x6442b281ca80b3 0x62460384b509a2 0x72e6ec88c68313) (w 0x8c46a85650362 0x232c37982ff0cea 0x3ec3c289cb04f6 0x301c53381890006)) (q (w 0x79425a84cf0746 0x17403180d700fe 0x6c402c40238122 0x3854011801280b3) (w 0x4dc22540238122 0x62659b87aa80ff 0x8e04885770045 0x7a048c04b1981)))))) (q (q (q (q (q (w 0x126407d81e516f6 0x8c27480d7075e 0x78e0d789d48047 0x94016851d08a1) (w 0x79601180d70256 0xb4001840b08a1 0xe9c011812b004a 0x79606b81e5096a)) (q (w 0x15bc316867f1089 0x1264012882f0e42 0x1eec3c7845101ae 0x15c401189a91236) (w 0x38540f284e9095a 0xc9628e81e509d2 0x34d2225ccdb04f5 0x80c136809519b6))) (q (q (w 0xc642cb426d8ae2 0x9c4348446791c2 0x119e43d84671972 0x25423eccdb1711) (w 0x9b65e7826d0412 0x19ca101c2030411 0x2a8c4e7800b1a26 0xac101848503ea)) (q (w 0x1b6c0e54203826e 0x114403081e30406 0x2afc13689f9011a 0x3ec5e7802b0246) (w 0x15c406b82fd0046 0x22bc26684d1074e 0xae19281e509d2 0x13a400980950895)))) (q (q (q (w 0x72e0f2802b064a 0x15bc3dd82a31885 0x2ad441787211066 0x35c24c81cb0816) (w 0xc9427488af074e 0x15c40f2802b1236 0x3ec0c441cb8046 0x13a445783a70816)) (q (w 0xa520c4c32503ca 0x35c0c481df0236 0x246c0e58e1f03ca 0x79401185710056) (w 0x3ec69887aa8057 0x1ec23e80128313 0x2f020e5c0030f56 0x25420e83f10c6e))) (q (q (w 0x4c25281cb0b12 0xac19280fb0312 0x62601181e509d2 0xac252847712d1) (w 0x72e09b818903ca 0x100c02b89f30759 0x72c4b4808d00fe 0x794274802b094a)) (q (w 0x64406b80030246 0xae09b80230312 0x15e0d1811b033d 0x3ec02b82ad0f55) (w 0xac19284e901ae 0x24c4fd405783ca 0xc9401580570026 0x3a015c1e509d2))))) (q (q (q (q (w 0x1ec01280931966 0x113a012c0d701f6 0x944fd80578db2 0x4dc01581e509d2) (w 0x15e09b8056804b 0x1142012c0250025 0x14e029851500b2 0x19cc4e7848508cd)) (q (w 0x15c402985650266 0x2e0c25284d1099e 0x11e4240816508fe 0x2e0402b844f00c6) (w 0xc0918013012a 0x794274802b004a 0x4dc06b80fb0046 0x12d425b84488047))) (q (q (w 0xae2b9863c804b 0xe6a029c4b90149 0x171c33b4057826e 0x27ac2f98c8680b3) (w 0x23609b83ac80ff 0x5920c4c1371495 0x4dc5414165826e 0x68e09b894e833f)) (q (w 0x320e5c1371361 0x4dc005400d826e 0x1e09b80068017 0x23420f2c1371579) (w 0x4dc29c4203826e 0x9b609b8a628413 0x121a156c1371015 0x4dc4bb4325826e)))) (q (q (q (w 0xeb609b8a208737 0x304a1f8c1371705 0x4dc5f9441d826e 0x119e09b8cc28897) (w 0x335a23cc1371929 0x4dc133447d826e 0x120609b8d6484cf 0x3022243c1371955)) (q (w 0x4dc05c44a5826e 0x12b609b8a508173 0x2bc225ac13714b9 0x4dc3a544b7826e) (w 0x14e609b8ae289a3 0x31322b9c13718b5 0x4dc6d14577826e 0x161609b8c9c8b03))) (q (q (w 0x2e6223bc13708ed 0x4dc6624587826e 0x18de09b8d368b8f 0x353a31ec137134d) (w 0x4dc35f4675826e 0x100609b84008d47 0x219a284c1370a11 0x4dc70246bf826e)) (q (w 0x18ce09b86328db3 0x1872358c1370d61 0x4dc2ea461d826e 0x173e09b85ce8bab) (w 0x14c20cdc1370335 0x4dc2634531826e 0x1bce09b8886898f 0x1daa39fc137152d))))))) (q (q (q (q (q (q (w 0x4dc054474b826e 0x19f609b867c8153 0x2d6a3b5c137140d 0x4dc5bb478d826e) (w 0x1f2e0758174826f 0x12fc0648b090941 0x21c1db8c6916f6 0x3263d588c7008e)) (q (w 0x2dbc49084cb1a45 0x1eda250cc111512 0x65c087803d1232 0xcc423e80a08997) (w 0x8c514447d83c2 0x310421f47dd95ca 0x218c6078733045a 0x202e1cc83950726))) (q (q (w 0x178c4a28ae71161 0x10e46788453013e 0x212c3998777087e 0x1f441ca839310c6) (w 0x4c405827d0526 0x19fc452409f9142 0x207e3ee88a29017 0x3434539834515bd)) (q (w 0xd141c6482f862e 0x15dc45381a50ea6 0x1fcc2658adf1026 0x261c45844cb905e) (w 0x1bdc265830f0632 0x215c3a4871112b2 0x207c405888b021e 0x5540bc409f813e)))) (q (q (q (w 0x29942c544cb8412 0xc6445887bb0ece 0x27c45583990726 0x1aec2ed47f3861e) (w 0x1cc43bc858b0872 0xe4c3dd87bd0ece 0x27c4558399072a 0x1fcc0d683908873)) (q (w 0x184c13e86910e22 0x11fc45384830fa2 0x1d9c2c585a50c22 0x176c2f183930f76) (w 0x22ac1cc87bd0ef2 0x10e44508395013e 0xe5c1cc8864813f 0x1ef43bc8a80835b))) (q (q (w 0x22b41cc83950873 0xa4413c409f813e 0x184e22488a48c23 0xe5c1cc8bc31095) (w 0x26540c643978c26 0x1aee38889590722 0x6b645881ad0c25 0x15c45e584391159)) (q (w 0x7f43098399072a 0x6b404f887510ba 0x9cc1878b1c835b 0x7a4116829b060a) (w 0x247c6078707072e 0xe641ca83930c2a 0x222c04f887510ba 0x202c30981ad1156))))) (q (q (q (q (w 0x11f40b584a4813f 0x27c07e814882d7 0x6b60fa86108293 0x12921c9c4d10c2d) (w 0xa1c2d0432f865e 0x18b41d78758872b 0x24a40c543978b16 0x10e649e889a8733)) (q (w 0x287223ec25b0531 0x15c42845a180f6 0x2c92309c1670c23 0xc744494759894e) (w 0x12523e8c7d911d2 0x6121c3c09f070e 0x12561d783cd0f3e 0x1a523ecc11f14d9))) (q (q (w 0x303c1fc8521095e 0x1fce00285890ade 0x22144838d9f1135 0x16b62d68b5c9017) (w 0x162a409c64d0a41 0x1b8240fc57b0af2 0x3624424482f851a 0x24aa41ec1c1038e)) (q (w 0x27c1dc44fd89fa 0x21166518d288773 0xebc1de84f3003d 0x1dbc37885b8877b) (w 0x16441de86970d26 0x2fc52d884503d2 0x120447443bd813e 0x2dba279c3f5034a)))) (q (q (q (w 0x33b4411459192be 0x329452248479136 0x1a9414f82450426 0x24e43d48591101a) (w 0x23cc4268863118e 0xfdc4af88231136 0x2fc2248591813e 0x20360aa815d028a)) (q (w 0x654474861d0fc1 0x6564118de50332 0x24320ccc0731931 0x325c42bc98b086a) (w 0x233c40181030f56 0x24e242cc8e9034a 0x216e44d895f17d2 0xccc47487050351))) (q (q (w 0x4f429a82fb066e 0x33c22481af1ac6 0xac40028009030e 0x6c443c42b1901a) (w 0x1ccc187854d027a 0x22fc47f886316de 0xccc0fe8a1a8667 0x140048187019e)) (q (w 0x1f841fa8d8b0106 0xa6c42d83670562 0x4c46788bf1136 0x226c30d88228563) (w 0xcce0c887e1117e 0x21b413f828313b1 0x20c1b38b070762 0xccc0d888e9021e)))))) (q (q (q (q (q (w 0x21343f0813d0322 0x221445f889b11e6 0x33444114333813e 0x334230dc191035e) (w 0x132c42ec823032a 0xa6c30d81390072 0x140048187019e 0xa6c199810f0273)) (q (w 0x140048187019e 0xb1c5b188851136 0xac422482bf05aa 0x4142fb40cf919e) (w 0x33c46784491136 0xbec5a9843e820b 0x17ac2eb86730772 0x1c0c3478647120e))) (q (q (w 0x23cc42680bf0d1a 0x226c11883670012 0x2b0c2d78a088563 0x148420483a107aa) (w 0x15c448b82b10a46 0x212c3d387331426 0xa6c406861510c6 0x226c06d80050012)) (q (w 0x41446788bf0892 0x240c384ef0026 0x1a6a082c0db000a 0x2b7c17c8d0f03da) (w 0x16420c3c09f021e 0x112405f82b197d2 0x286c1048a3e8667 0x7f45618cc10b82)))) (q (q (q (w 0x15c4004804b130a 0xe860ce88028097 0x19cc187833716de 0x12c4258a131412) (w 0xd9c00983330892 0x2034082829b1136 0x1af456b43b981b6 0x24c1fa8a550dd6)) (q (w 0x16460f0810f00f6 0xa6409881391005 0x286c13b81e904fa 0x78416a82410b22) (w 0x2d8c15f810f03ba 0x112400983b9110a 0x41444d80090536 0x286a082c0d5119e))) (q (q (w 0x4c656181fd088e 0xebc50d81e90de9 0x4e608784510cfe 0x26b444d88850546) (w 0x1ec28e86950cfe 0x12642248009000a 0x35c25788cf01b6 0x26b409c88848773)) (q (w 0x24002851d0d2a 0x12bc46780db0932 0xa8c642413981ae 0x113a223c1390892) (w 0x62c1d783f508ee 0x7a41a486a5123e 0x23fc50d87f310c6 0x22144d6893d0872))))) (q (q (q (q (w 0x2428b8139088e 0x203406d84a90892 0x241a09cc3b901ae 0x40c4018b2f1276) (w 0x23fc2b782a70f56 0x126422489ad07ea 0x35c25788cf01b6 0x36e09c80930772)) (q (w 0x24c1dc83f50f55 0x36c442810f0272 0x36e00984af119e 0x23a209cc6fd1095) (w 0x1eac1fa81a51ab2 0x1eec35082f9002e 0xc5418886991a82 0x27c44d88f3109a))) (q (q (w 0xee427989a48773 0xee644d822f0546 0xd2c1dc85f51005 0xa8c07d8139069a) (w 0x4e644d83670892 0xee6080819d1349 0x112408282db057d 0x200c18b83b8857f)) (q (w 0x112409c80dd01c2 0x36c17582bf1136 0x1fac5224139901a 0x218c1a886a5045a) (w 0x233c0878cd086a3 0xa8c17583510fba 0x6545f488231136 0x4c22480050272)))) (q (q (q (w 0x9dc51e84508273 0x247c3f083af0126 0x311c0a781e9077a 0x9f4109830f12c6) (w 0x23cc426892116de 0x1854383856f06ce 0x1de44a188ff1136 0x2214199804b0f7a)) (q (w 0x203406d80130272 0x13cc1d0404b8892 0x19fc199804b01b7 0x216c53e865a8097) (w 0xafc49f80cf10b2 0x22fc14d810505b6 0x33e224867f0096 0x23fc4258a1317c1))) (q (q (w 0x1aec3c88628820b 0x3384600830f0ada 0x674009810503fa 0x41646788030206) (w 0x189409cc69b0775 0x140c4a1814f010e 0x231c3d58b7b0a02 0x23fc6d78c690f7a)) (q (w 0x40c45f88f3109a 0x15c46004195813e 0x187c09c42bf83fa 0x140c4a1814f010e) (w 0x1eac5bd81050a02 0x65463487bd118e 0x2fc00288ff1b5e 0x12c45f88f3109a)))))))) (q (q (q (q (q (q (q (w 0x33c224867f1136 0x200c0ce88cf0206 0x1400982bf013e 0x296a082c4490096) (w 0x3740bc8d6305ba 0xac407081b10a6a 0x19fc224880d017e 0x19f209cc115019e)) (q (w 0x4e408240a98152 0x2a46138bbe820b 0x3840d8853502ee 0x120443540a98012) (w 0x5dc06b82610a42 0x6c429a80a902f2 0x226c406885d01c2 0x19d43f040a98cfe))) (q (q (w 0x43c43186a5020e 0x137206bc885117e 0x35c0d987e10106 0x211c44282a3117e) (w 0xa8c08780a91006 0x226c0258105110a 0x2a646784490cfe 0x18c206bc859117d)) (q (w 0x7c422a83b705e2 0x1a6c34e86d5069e 0x1eac0a7808710ae 0x27c4318733118e) (w 0x1a8417c820d034a 0x213405f87bb0f7e 0x2a447488bf11e6 0x19fc44d82a30096)))) (q (q (q (w 0x416467810f0892 0x4c4d68b2f0351 0x35c0828885022a 0x12c00280a911d2) (w 0x4945d440a9819e 0x37466f80e1061e 0x2fc0048ca90562 0x2a425780cf101a)) (q (w 0x226c22486150e0e 0x4042fb40d78cfe 0xac2082c8851006 0x35c0828da101c2) (w 0x19fc44d880d017e 0x2a425780cf0892 0x1daa067c8dd0153 0x3a45df40d78362))) (q (q (w 0x41608b84ee81d3 0x1a6a083c09f0f45 0x27c34e4139813e 0x98604f8af6832b) (w 0x26d215fc09f0e39 0x27c38f4333813e 0xe8604f86ca86a3 0x1a5a1dcc09f0d25)) (q (w 0x27c36943bb813e 0xfd604f874c877b 0x1b3a21cc09f1679 0x27c4294447813e) (w 0x51e04f81468953 0x349226ec09f16bd 0x27c5f244f3813e 0x15b604f8d408a07))))) (q (q (q (q (w 0x2293c09f0a4d 0x27c5004001813e 0x170604f89d68b23 0x1222fac09f0c95) (w 0x27c1504049813e 0x17de04f89bc8543 0xd3a289c09f0a25 0x27c22b434f813e)) (q (w 0x22604f808888af 0x3712213c09f084d 0x27c2ad461b813e 0x5b604f816c8ab7) (w 0x38921b5c09f06d5 0x27c3a8461f813e 0x5fe04f817e8c4b 0xb0a132c09f04c9))) (q (q (w 0x27c6bd42c3813e 0x11604f80448c97 0x322329c09f0ca5 0x2fe4009409f813e) (w 0x19f60d288e88193 0x1592029c053180d 0x11fc31944c7898e 0x1de00480768c67)) (q (w 0x2614637860f0899 0x15c400981fd012a 0x1a52347c4070892 0x101c00184db161e) (w 0x25a470185148d27 0x231c5f588928d2f 0xc3c54582048d37 0x24841c6857504fa)))) (q (q (q (w 0x18c42918db50a42 0x1a443888003025a 0x128c27780fb0d36 0x128c3798da71b52) (w 0x1d5c2268453075a 0x7c52983090892 0x2c3c203868f0d26 0x1ffc54542058cfe)) (q (w 0x15d670e8da90026 0x2b2c11b829918dd 0x1a3e4e581fd1a5e 0x1ea2349ca0d0531) (w 0x8f411f869d8296 0x8dc3498c6f03d2 0x34d211ec3af045a 0x8f40328a330aae))) (q (q (w 0x15c42038b810d1e 0x36a410280130892 0x1a5211ec575161e 0x1a6a2abc4070006) (w 0x13bc07d87630352 0xc2ab84a30a42 0x1292347c08d080e 0x330411b869b9406)) (q (w 0x245434789cb03fa 0x4c4928b6d189e 0x38745878571047a 0x81422484070aea) (w 0x24140d487d0847b 0x155c25186bf08ee 0x824011864d03fa 0x25448a844d0de6)))))) (q (q (q (q (q (w 0x81422484070006 0x81633f8013047a 0x145211ec9e50025 0x17c5c445578dda) (w 0x2542038a4f0006 0x1ee43874575840a 0x135448582e9061e 0x36a41be852309a6)) (q (w 0x128c25286f30a42 0xeb4148860f12d2 0x113422989150612 0x12142248009058a) (w 0x8142ba8b89046e 0x2540018407149e 0x36a4490429184fa 0x8241bece1d058b))) (q (q (w 0x25413e8407122a 0x202a26ac205090a 0x11dc4828583149a 0x1df426a85210946) (w 0xa4434886150e22 0x11242268453122a 0x15d41028a4f090a 0xa4613e8095080e)) (q (w 0x12b40b284a30a41 0x101c04a844d122a 0x6443188b0c89ab 0x1bcc29080b30a46) (w 0x114c48a84a313f2 0x24c410e8055089a 0x1c4410381dd0436 0x31bc6408bff0d22)))) (q (q (q (w 0xc5c482371702 0x15d422484d50522 0x2542038a4f090a 0xa1c674421d840a) (w 0x1c442c1c921071a 0x8fc40583670d22 0x11dc4b486910e22 0x7745ff8931043a)) (q (w 0x7a41038c810436 0x8dc26a829118de 0xc2ba84491712 0x12142268b81075e) (w 0x81404a8407149e 0x21cc20c87cc8437 0x1d6c43e421d910a 0xdf2148c873101e))) (q (q (w 0x2a2c13e815f02b2 0x2454256856486fb 0x148220cc095080e 0x244fc8497004a) (w 0x86c2038095089a 0x32045ff402586fa 0x43c4d7448598de 0x6143a484e109ce)) (q (w 0xc3c09f824c892f 0x8c4e88497124e 0x1e437980f10932 0x121413e860f103a) (w 0x8145c083af0016 0x11341d684490ae2 0x86c34a81ad007e 0x1d5c4b48003122a))))) (q (q (q (q (w 0x254203837d0612 0x1e41468b0080f3 0x8dc12e806480f3 0x1945198a1e835b) (w 0xb12032c095035a 0x1abc16f817502ce 0x195c09589530ce6 0xa6423b80b1015e)) (q (w 0x166c69785c30f1a 0x6b4032805504d2 0x1a54226800904fa 0x81410d867f0006) (w 0xdf420384490ae2 0x1b6a032c079012a 0x6b60c88ddb0a6e 0x78c67f862b1315))) (q (q (w 0x3c60c2820901e2 0x3bc09f80ad0279 0x2dbc187812b0372 0x11dc0d680f11b52) (w 0x11341d78915189e 0x2e041028c810cfe 0x24637819f03ea 0x154001821b0d2a)) (q (w 0x101c1be806504ee 0x43c5bd4055812a 0x14840c88499043a 0x15401284ad0832) (w 0x6141be867f00f2 0x11341d784530436 0x101c04a8b81122a 0x3032012c013040a)))) (q (q (q (w 0x15633b88450b4a 0x4a032c07b1541 0x7f453040799462 0x3c660f8c74815b) (w 0x1df410b83611399 0x18545cb8b4f1242 0x67e15f87708257 0x6b61ee84150e29)) (q (w 0xc64334862305e9 0x81642b87aa8373 0x4c0fe80931735 0xdcc1938698842f) (w 0x1c1c4c88921169e 0x23c5cd421b8c2a 0x87608187c2811f 0x9de1db8b950b21))) (q (q (w 0xd32162c3fd0781 0xfda16fc34b009a 0xbbc46340db81b6 0x3ac64c42f59272) (w 0xee434c43098e7e 0xf062f2854286fb 0x218a1fbc1e9123d 0x2212203c3b71bf6)) (q (w 0xf9c12f441995e6 0xe3c1c88c450596 0x2b3a12fc7070eaa 0x1e0a170c98705c2) (w 0x2cc43334485997e 0x10ec2098630892f 0x10ee431873308aa 0x1824303825104bd))))))) (q (q (q (q (q (q (w 0x4de09b801284a3 0x10f226ac9c90025 0xeec089443d8c86 0x8041e985a28227) (w 0xeee14589688403 0xf4e08d80330d5d 0x208a270c0690ff5 0x22c00942cd859a)) (q (w 0x150e22580128117 0x4a01ac11b0069 0xf2404643bb8776 0x170e13980128aeb) (w 0x2ee05d84290165 0x23400383cb1319 0x2d21e5c07300e2 0x10a60c880330dfe))) (q (q (w 0x644214856912d1 0x262214c1910132 0x5c401a40998322 0xf2a01ac56b096a) (w 0xf4c0a0813b01da 0x46c01a89690066 0xd60c884290132 0x64401a85690db5)) (q (w 0x2660d28892806b 0x25a428a84b50ac9 0x5c601a83f30322 0xcc14a805702cd) (w 0x8842c0403382e2 0x4c0b8c27904f6 0x12d4029824884f7 0x3b40b285650a6a)))) (q (q (q (w 0x46c09d8035000a 0xd601981910c26 0x4ec01a80f70ac9 0x644309811b0d5e) (w 0x1a01ac033000a 0xf4c0a082210776 0x1bfc336808d0176 0xcc08d813b01da)) (q (w 0x6444b486db052a 0xa3c0094007806a 0x5ec1af848e8067 0x1b6c0c8806702b2) (w 0x554290403592d2 0x35e448e4053895e 0x227433985a5026a 0xe4c06d80350ed2))) (q (q (w 0x24243b0837b04c6 0x78c29b817b01d6 0x14c0ef806702b2 0xa5400381910892) (w 0xc22029c9690db6 0x8b44fe834b06be 0x1a44353801310de 0x19c04c81910546)) (q (w 0xe436d800703be 0x2d205dc969052a 0x19ac08e89790116 0xe403381910176) (w 0x1adc4b482950412 0x77c0ac8053004a 0x82205dc6db000e 0x2ec08b80e1187a))))) (q (q (q (q (w 0x25a436d829500a6 0x2ee39f801280a7 0x78c0bd80eb0ec1 0x255c06d40f780ce) (w 0x2cc22984d104fa 0x14dc0468039016a 0x644033805d080a 0x2ce4b486db052a)) (q (w 0xe610480390ddd 0xe40bc82d71ac5 0x77c07084af1b42 0xa5400381910166) (w 0x77a01cc9690db6 0x14c01c815902aa 0x159201cc0070db6 0x209401c85350322))) (q (q (w 0x23ac25a40398072 0x14e3b58565014a 0x20aa059c3670f71 0x33c39b40b580ae) (w 0x25841c285be8237 0x2d401c8de0826b 0x5e607681e2816b 0xe605a80390859)) (q (w 0x1452015c6510055 0x13aa05ac85101ae 0x29241e280238046 0x92634f835083c7) (w 0x2f2131c3891875 0x19c075812f0176 0x19dc69f8900825f 0xa3e08e8b65066e)))) (q (q (q (w 0xdc05e82210281 0x8862958038817b 0x3ae075837702e9 0x19fc08e84b909dd) (w 0x8e40ba80ed17ee 0xde468f81df02ae 0x1c0c881e100e2 0x25a436d82950072)) (q (w 0x4745d640718442 0x64401c80eb17ee 0x8e614b8bfa82eb 0x88424787870ed1) (w 0xa5401b82390cfa 0x1b6c4b480710016 0x8841d3865b0322 0x196c0768d3a8473))) (q (q (w 0xa5e36d829510be 0x6440a18ca70025 0xb5e4b48295006e 0x2341f5812f0179) (w 0xd7c11c82d701da 0x24038800b02ea 0x1b6c0ab80eb12d2 0x2f60c88039052a)) (q (w 0x19f411080350859 0x1da419d85ca806b 0x23405e803b006a 0xa5c16b80ed02e6) (w 0x25a40ba835f0472 0x3ac00580090442 0xe414a86db02ae 0xe411d80710322)))))) (q (q (q (q (q (w 0x3401b813a806b 0x54c08b80e101d6 0x1c0c8803503be 0x25a436d82950072) (w 0xad43ac403580e2 0x30f401b808d001a 0x1bbc0a9811701c2 0xd4033807303be)) (q (w 0xa5436d896900e2 0x1e01c80070322 0x155a01ac67f00a5 0xde0c8812501ae) (w 0x49428a861d0b25 0x6442b48035000e 0x33a2003c0070072 0xf7449540358342))) (q (q (w 0x14a4279834f09ca 0x1ec6fe82f88073 0xee34887ab0dee 0x14e15f87710b69) (w 0x1c600b8019123d 0x136026804f181d 0xbe2039c10f05f1 0x5bc46a40bd8546)) (q (w 0x137c1de40e19032 0x267437040ed8212 0x49611a8012822f 0x236a097ce170025) (w 0x143a09dc83f013e 0xd8c1c7416f86ce 0x5d60fe801282e7 0x138a110ce210025)))) (q (q (q (w 0x1e7435087450372 0x8d6026818a8373 0x6b211ccce10025 0x12c448688b9106e) (w 0x1eac0238019040a 0x218c3a384e3118e 0x4a14bc98b035b 0x6b427241f583ea)) (q (w 0x218c6348747116e 0x22f410288e6857f 0x192c28742bf857e 0x114c13e822485af) (w 0xcee39d83328613 0xbc429284590102 0x12c448687450e62 0x4a040c7bb0f7a))) (q (q (w 0x9c009437b9666 0x62c0278406804f 0x11646dc820f010a 0x25643a2873105e2) (w 0x1ef4258890d021a 0xedc63486910f76 0x7c409c86d4870b 0x74c1b186f083e3)) (q (w 0x63408681390772 0x1d7c388895908ca 0x1e5c495814d029e 0x21fc39287cd08c2) (w 0x10921dec877105a 0x43c05e43c58b76 0x2a60548736817b 0xf2e44187c10fbd))))) (q (q (q (q (w 0x43c416838510ed 0x76a1e9c10f10fe 0x25f447f41db851a 0xc3c1ca428d917a) (w 0xafe1e982be87bb 0x162c1dc857b0665 0xff42a6856f010e 0x243c22f82f1172a)) (q (w 0xf4e41e8bed076e 0x1db21f5c4691219 0xc7444843f38772 0x118c02244258fae) (w 0x10a65618012808b 0x21ea22cc5a50cc9 0x5c43c144df8ea6 0x138e1b384a082e3))) (q (q (w 0x2222272c3371869 0x7c43989af077a 0x13ec0d6879e877b 0xef408786eb0e4e) (w 0x6b600f88630d4a 0x264444487270dd5 0x1c4443186a5035a 0x22120d6c01f0d22)) (q (w 0x21fc416887309c6 0x1456327836a877b 0x14de5f68d7d1185 0xd3a2abc6d1163d) (w 0x171425a456b81da 0x16d66b988fa896b 0x5c60fe848502e1 0x1c9a242c30f1c45)))) (q (q (q (w 0x5c22e5c07b1736 0x231c0c580fb00f6 0x125a303c8630d4a 0x367c43e449786e6) (w 0xc3c4f3887a8c27 0xd9c388854b16f2 0x2244470869101e6 0x2cc2315c8d5085a)) (q (w 0x1ecc33383730a22 0x1fc46c18b6f169e 0x190430a87991062 0x244c3a74511913e) (w 0x3ec090811f160e 0x193e0fe879b0b96 0x19a644483671445 0x644336cba30d2d))) (q (q (w 0x1abe2bb87f88d1f 0x240235bc593033a 0x155a35ec1711b16 0x1c1419746cb8416) (w 0x7f40fc8c3504e6 0x1adc21641f98526 0xcbe303801284e7 0x22344618d9f10ed)) (q (w 0x227c65c87b28d6f 0x1b4606b8c508d9f 0x272a369c1710025 0x73204ac09519b6) (w 0x9f44d68c6f0576 0x1c4435d839101f6 0x2540e741cd83fa 0x2904009865f1586))))))))) (q (q (q (q (q (q (q (q (w 0x15dc5e84095879a 0x22420e7c71903aa 0x197e348871108d6 0x197c36acd9f10f5) (w 0x224447086910e22 0xa1c23687a08dc3 0x1bbe3ee888e8ddb 0x7f461a8a551a51)) (q (w 0x1f3c1ca8013061e 0x15c404846f19136 0x1c4423546f38026 0x157c44946f58d22) (w 0x1bf6377889f1972 0x164c6f084810ff1 0x18ac3708703833a 0x117c12f86088c57))) (q (q (w 0x224436a88e084bf 0x226a36ac6910e22 0x26bc2af46e18dfa 0x12043f846fd90fa) (w 0x20ac04c87058f9e 0x1f92387c19d0342 0x1f2a38cce0d0902 0x17c0338a671ae2)) (q (w 0x286c4e581710e7e 0x20aa0b8c1fd04f2 0x9e60ce81a10e0a 0x25a4009809302e1) (w 0x5c641580070322 0x157235ec1fd0d79 0x186a2aec4550a52 0x157418f869f0b82)))) (q (q (q (w 0x1c7614f832d0e0b 0x20446d4852d0f71 0xa4c59c8c348e3f 0x1cfe49f888e8e77) (w 0x174a3a2c50302fd 0x1a4443189590e66 0x6b623081ad0e93 0x1e642858371092d)) (q (w 0x20c430a86cf16de 0x125e44f86411972 0x4a12fc77d04bd 0x20b430f474d94be) (w 0x198618c866110fe 0x155a048c0910025 0x1d461b18361050a 0x1d54223855d069d))) (q (q (w 0x81430a88c7010e 0x21c15042058f56 0x1eac1408285010a 0x5cc12f475b8bee) (w 0x43c0dc41738e0e 0x97e15285908373 0x159a0fcc1f90025 0x159e0c886970922)) (q (w 0x19ac01a85bf0f9d 0x227c38f8892806b 0x24844f78b6e8e3f 0x117c318475f9b52) (w 0x1d8644688931136 0x19a21e4c3c90851 0x1a9c363814b0f72 0x1c7c6d4869116de))))) (q (q (q (q (w 0x2c4a38fc75f0a46 0x1b3a3b5c5710b7a 0x43c102476d911e 0x23ec42a888911da) (w 0x1e0c6be86128f07 0x185438387550d6e 0x2d643b5801f0eda 0x14dc483476b8ae2)) (q (w 0x2d4447445379afa 0xf2400f853711da 0x15c430a87550f4e 0x2fb45a888ec8793) (w 0x1d543d386b71016 0x1dac1e486150e0e 0x148c315871f0412 0x26405987688793))) (q (q (w 0x20ca059c5230792 0x1f3c1af8b9d1246 0x12c46c787b90e7e 0x227c19781451126) (w 0x10c0a88a188793 0x213c5ce88330932 0x1ad43b88b0b0e7e 0x4741e484f309ba)) (q (w 0x224c44a81690b12 0x18543cc832f0c82 0x54644f87bb0f1e 0x54444784591599) (w 0x1e644c885490a22 0x190430a8711131e 0x227c449869118fe 0x15c42fc8589111a)))) (q (q (q (w 0xf26274864c82a3 0x1cec0c680fb0d79 0x10fc39a871112b2 0x172c1e4852107f2) (w 0x2b0c0fe8145075e 0x230c1b380130c9e 0x35a44e5443f8ae2 0x10241498ada88b3)) (q (w 0x1a1422c805d0136 0x7ec0a283c90a42 0x15c410086071586 0xfe46e0845880bb) (w 0xebc1e488b70a42 0x2b0c0fe805d028a 0x15c421f80130c0e 0x218c399862b0166))) (q (q (w 0x10fe1a7861a80bb 0x15740a7818304c2 0x230c476832f040a 0x18543aa88fb10aa) (w 0xf52274c8630d4a 0x4c1878ac3156e 0x2b342d284e91636 0x18543cc805d003e)) (q (w 0x2cc3af81510ae2 0x2dc45be405d8c56 0x15c402e8b590b7a 0x209c1518df680bb) (w 0x6b2059c89f1112 0xc4411786df013a 0x17dc5d489170426 0x227c44488ed0546)))))) (q (q (q (q (q (w 0x1adc2fc88fb10aa 0x54602e86150e0e 0x224c43984971289 0x125e2308748835b) (w 0xdb443f882d03dd 0x19046cf8ba91322 0x1e9c383849703df 0x6b430980f30c2a)) (q (w 0x17e42c486b702a2 0x6b602e86150e0e 0x1c1c6f9846103dd 0x184c07986150f4e) (w 0x7c35b81510eda 0x17430a8707035a 0x546379805d8bf2 0x6b64448015120d))) (q (q (w 0x25145bc82850c95 0x226c43987610a92 0x2254418888d1126 0x7be30a87550e0e) (w 0x27841b183610d95 0x365c20c894516f2 0x1c1c42688f3110a 0x10663dd86a10c2a)) (q (w 0x13a62bd857d1529 0x25f426286611751 0x1d54383854917da 0x106430a87a70efa) (w 0xa8c3a845118b12 0x364c43b854b0722 0x1c1c28888b9106e 0x10643dd86a10c2a)))) (q (q (q (w 0x1d445bc45118b12 0x1b044a282a30a6f 0x144442188e310fa 0x1a840d681ef0832) (w 0x54430a87bb0e0e 0x7e202ec58900ba 0x43c2df4151800e 0x354433581ef8d82)) (q (w 0x2420fcc0070132 0x25a40d281f902a2 0x1762b8805d052a 0x15241a885050c35) (w 0x1bd444f41518aba 0x3ec536874e8833 0x7a42d982f907a2 0x144644480251236))) (q (q (w 0xa841b1822f0695 0x2b7c0a78017062a 0x7c05e87530dd6 0x1a9435086a70a22) (w 0x218c3dd86910546 0x215444f84191112 0x14462b8862b11f6 0x199419383e500a5)) (q (w 0x105432087b30a4a 0x224c37784b1121a 0x1e642fc8589112a 0x1f640e440538c2a) (w 0xf9637c80251236 0xebc0a28d6f0a41 0x9456186070262 0x148c00988630e8e))))) (q (q (q (q (w 0x18543aa84fb1afa 0x1741f2801f0a22 0x2c2a098c62b0ae2 0x1dbc0a5852f073a) (w 0x1b14024871b020e 0x1a2c193841b03a6 0x2ea44c887b906da 0x266c05f83670c82)) (q (w 0x7c098884311c6 0x162437c805307ca 0x17e431580250ae2 0x1e9c3cc86910e22) (w 0x14e02e85110c2a 0x251c12586450429 0x24344a28b790fee 0x224c37788731972))) (q (q (w 0x2d12098c5891062 0x13ec0dc86411a56 0x17e42c48df31afa 0x18543cc87550f76) (w 0x21f210ac7dd003e 0x1f7400f821503de 0x1a4438880530262 0x14e02e85f90a22)) (q (w 0x2e9a098c5710122 0x1c1c20084bd084e 0x18543cc84fb0b6a 0xc843e68e1b1be6) (w 0x20b444286fd0dda 0x18543dd84fb0372 0x1b041518ade8373 0x1b840d681b910fa)))) (q (q (q (w 0x7c3dd86a10262 0x15c43158053139e 0x2114690405380ba 0x6b6009813183fa) (w 0x69402e817103f1 0x1124315405380a6 0xbd401e405380a6 0x1854383814b06ca)) (q (w 0x6e6085818c80bb 0x1d7a0cdc19b0025 0x7be31580530a6a 0x158c27784a30395) (w 0xf8c00941f9823a 0x13bc07d818d0b42 0x9f449f839b0946 0x7e40348329169e))) (q (q (w 0x218c35285710402 0x1ec36c801283f3 0x85635e80128403 0x183c10087ab01f6) (w 0x2b342b184910c16 0x106461f81ef03f2 0x24431580530ae2 0x7be31584490ae2)) (q (w 0x12b20fcc0fb0f55 0x244125c567187e 0x7bc029862b0ae2 0x290a0f7c62b0892) (w 0x14c3158c3f095a 0x15c404881ef073b 0x1c92048c62b0892 0x1b1c522861d00ba))))))) (q (q (q (q (q (q (w 0x2dbc3528cb9049a 0x244029862b10c6 0x97c44641ef9b52 0x1efc3d588c71062) (w 0x1d0412fc1690b7e 0x7bc3ca8577049a 0x2ca0f7c09100a6 0x1d02059cda9091e)) (q (w 0x5418c825f1526 0x202c05985350f2a 0x185434887070d4e 0x244029862b03de) (w 0x122059c62b0892 0x20b40f7c2c90186 0x1746fb87b710fe 0x248436382130296))) (q (q (w 0x218c3528da916de 0x2ca12fc6910d4e 0x26e412f439d873a 0xf8e048805310e6) (w 0x17444f848f1135 0x1b3a1f2c2cd1b52 0x273c00f80530da2 0xf8c1f285710166)) (q (w 0x521f2c091073a 0x165c200cd970632 0x7c1f1810f07ca 0x2442b8839d139e) (w 0x2ce31584490166 0xd42df861d0fe1 0x6840ce866b0802 0x19ac0038d51021e)))) (q (q (q (w 0x14c059824b0122 0x2e7c42840358c56 0x1122029c19101ae 0x1a7201ac62b006a) (w 0x9d4009409186ca 0x15b446b86988167 0x92e042818a833b 0xa8c4a283190a6d)) (q (w 0x23fc47788491106 0x1eec35086150e0e 0xe762b6869884eb 0x1414285861f0ccd) (w 0x24d43be87990f4e 0x22642d386410c2a 0x2254418889f1136 0x17ac132846e87c7))) (q (q (w 0x54410d89370c62 0x1ba4371871709ba 0x18c210dc6e50dce 0x192c28284a9082e) (w 0x17a4367866706e6 0xaa4175831916f2 0x16b431480cb0436 0x1d9c3c787771322)) (q (w 0x17e4388898f0f32 0xa9c30a87bb1096 0xf8c348864110c6 0x20c444f88991be2) (w 0x1c74314421b912a 0xf8e42a88fb06da 0xf9611785ed0bb9 0xf8c38286490659))))) (q (q (q (q (w 0xe21f1c85511f6 0xcb434f801f0206 0x1a3414d829f19be 0xc3c42a88fb0c52) (w 0x3fc0bf403985d6 0x1a6436f80490ada 0x2fc01c8649065a 0x215447d8d390e9e)) (q (w 0x84c13e87bb0f1e 0xf8c461802505d6 0x84c3dd878f05d6 0xe6079836716de) (w 0x53c34c87450dbd 0xe444486690622 0x1ddc10983e50026 0x1d1c4c787a70d4e))) (q (q (w 0x3cc4708b6f0d4a 0x18542b786911096 0x23ec42a890310c6 0xd410d83670bf2) (w 0x7ec5ec8ad68073 0x9f434585e30026 0xd9c30a80f30f4e 0x20b42d6824887c7)) (q (w 0xdb4611888310fe 0x149418c8321064e 0x1e643d387670a52 0x18543dd853f16de) (w 0x19041f1864106ce 0xe601a821b0072 0x17941f1ca8f09e5 0x241c5238401859e)))) (q (q (q (w 0x1df447d88551206 0x16b220bc6150f4e 0x123c47f89410ade 0x1a2c2948525049e) (w 0x105c32089910a7e 0xd9c0798ba90426 0x1c1c3cc87a70ece 0x86c01c86150f76)) (q (w 0x13041244039806a 0x16b41b68213153a 0x1ddc5b787b91322 0x1c1c3cc87a70ece) (w 0x212c1b380f3054e 0x239c32086150f76 0x224c42188e311da 0xe601a803918ce))) (q (q (w 0x86e117824f0bb9 0x92641085771001 0x189409c807d0315 0x1b7c0bf80ff01fa) (w 0x84c18f81d30d32 0x52c1b4832c81fb 0x15dc12f882705d6 0x1ddc10d80fd100e)) (q (w 0x84c35287070d4e 0x15bc348884b16de 0xd9c07988630c2a 0x23ec42a8903113e) (w 0x3fe2fc8039006a 0x1b9434585ed0d91 0xc9c2bb82a91b52 0x20c444a8d830632)))))) (q (q (q (q (q (w 0x17ac54e893682ff 0x199c1b984bf0952 0x32c0bf8b6f0f66 0x1e3c3bb89910c52) (w 0xa9c38387990f4e 0x37c430a87bb1096 0x5fe32088311132 0x7c2d6849b06a1)) (q (w 0x2004034856f0d3e 0x1d9c30a87990fd2 0x233408942a98f76 0x20543e2814f0a9a) (w 0x62c06082491012 0x97c10087ab148a 0x218c39986a5006a 0x15dc248847f08a6))) (q (q (w 0x106c12782a90ac6 0x148c34585e30afa 0x84c18c83210652 0x2dbc3dc87a704fa) (w 0xd9c320861501e6 0xd401c80ff02fe 0x16a46ae858a8073 0xb3c54e864706a2)) (q (w 0x17942b78a891822 0x27d44a187790426 0xd9c3de80f316de 0x2154481889f120e) (w 0x7a418140ff91f6 0xebc24c89d31432 0x7c08e8b6509de 0x17bc2f881d3020e)))) (q (q (q (w 0xc3c65c8d83064e 0x1e3c33387c91322 0x169c38387990ece 0x226c49a86150f76) (w 0x190444a88311132 0x16b42608940820f 0x179447f856f054e 0xc84345841b049e)) (q (w 0x1e643d387670426 0x1eec0798b6f0f72 0x41c1b386410c2a 0xe601a803901fe) (w 0x24e4061829f0091 0x9f40594049918e 0x1ee426086528167 0xc2a061c14b068a))) (q (q (w 0x48409640ff83f6 0xa1414082a0820f 0x258a089c5f7010a 0xe42244121861e) (w 0x544008819482ff 0x4845b74201825a 0x9f4709812c8243 0x29d4212424981e6)) (q (w 0x92446a857711ba 0x93e19187568493 0x50446e874b0849 0x37642bb81b1027a) (w 0x235407f8012827b 0xca43fc811d027a 0xd9c4708b6f061e 0x3fe44883670242))))) (q (q (q (q (w 0x4f623f847b049d 0x6742bb828111b9 0x27c100810d11aa 0x376407982130eaa) (w 0x20fc46d814d029e 0xca43fc899111ae 0x27e30a87071752 0x1fe404f82491169)) (q (w 0x2ea46ec88e10652 0xd9c09086150e0e 0xd407f801f1122 0xe60bf86d50072) (w 0x27e2bf857d0d15 0x1efc3d580c70b21 0x3fe0b6818a818f 0x187a0a0c4811a31))) (q (q (w 0x1054301416d89ee 0x1a0c131417f8bce 0xe20d8c92f12ca 0x13fc22d4201885a) (w 0x16c2124c0071aa2 0x68438c41418282 0xfd426281b0849f 0x1df41248b750bea)) (q (w 0x6c62d386150f32 0x80610087030071 0xa9c31485ad0185 0x1e9c3cc864118ce) (w 0x1eec3c787670c2a 0x11240d28b2911c6 0x5fc1a840c38ed2 0x21427f820e82ff)))) (q (q (q (w 0x63c634860d09ce 0x175c203425f876e 0x1a2c20d825f0302 0x1c6a886410f72) (w 0x1d1c35286150f4e 0x177a12fcb2910c6 0x139c04280cb032a 0x1d1c352818f0c1a)) (q (w 0x11c42ec8b548197 0x104402881950e72 0x434084854d080e 0x6c412f80cb0302) (w 0x6840038d51076e 0x1d9c4318733032e 0x238c4218b290f76 0xd9c3d48939034a))) (q (q (w 0x4c0dd863a8197 0x18543d386410d16 0xd9c3d4822d12d2 0x1da406180cb03aa) (w 0xe401a81a51126 0x2c9c00940c38402 0x80406184488197 0xe412788248187)) (q (w 0x2092084c2010186 0xe406181418282 0x24d20c0c0350402 0x226c6d2824902da) (w 0x1e9c3cc877d112a 0x1eec3b3883d0c2a 0x36a0b6c0071aa2 0x5b41b3809f0362)))))))) (q (q (q (q (q (q (w 0x1e9c0d28d51107a 0x1c3dd87670c2a 0x65c41285350ace 0xd410080390186) (w 0x5b60c081090c82 0xc8427f84f70871 0x169c66989350f92 0x22fc44688370e26)) (q (w 0x3544320818102da 0x1c30a87990e0e 0x30c41285350ace 0x112408482010072) (w 0x209429a80530402 0xe610080390186 0xe4029c5fb0a61 0x42609b83c28187))) (q (q (w 0x2b3c084862f16e1 0xe434080c30b76 0x4262b88b128187 0xe420b6cb8709d1) (w 0x16943d24181850a 0x42c188819c831f 0x1d6c5b782850502 0x20fc43d89610bee)) (q (w 0x22d4448816d06ce 0x30c32f88d511ba 0x6866e1888c82db 0x6c61d083e70f49) (w 0x6e20c0c3150301 0x197427141b9810e 0x237446b883f0072 0x30e061816d1122)))) (q (q (q (w 0x112a0b6c3311415 0x4c0ddc8b31722 0x6ee14981ba83ab 0x6ec459882f1a05) (w 0x114c23081bb91ee 0x1f5c26881ba8403 0x2e9c4a587068377 0x5146b18dd88493)) (q (w 0x1c1c5538d9a849f 0x1ae41d985070826 0x26ec5348ac90a8a 0xa0c07a824f0316) (w 0x20c0de824904fe 0x1fe410081bb013a 0xe447b88910b3e 0x29415e8a570026))) (q (q (w 0x30c34088b511b6 0xd442aa80ec81eb 0x13e427a855d0a7a 0x1c1c3aa87a70e66) (w 0xedc30a88630102 0x1a0407a801f0276 0x236c41f88d7116a 0x20601c80c31122)) (q (w 0x30445d485a51709 0xf4a076c367123a 0x3b207ac01f09f2 0x237409dc6150e0e) (w 0x20401c88910c86 0x16c30b408191aa 0x80624c8b228377 0x80400f849d030d))))) (q (q (q (q (w 0x86c5f0862d0c7e 0x17dc151856f058a 0x20fc46b88b510f6 0x1e3c350889111b6) (w 0xe442587770f76 0x144c2d483968403 0x2a7407d8d77021e 0x1d6c080856f098a)) (q (w 0x237448686310546 0x235c32188b510f6 0x80444888db107e 0x212c3b3878f0eee) (w 0x30c01c865d0f76 0x90c6d640c38102 0xc4400d8059033a 0x1fe418782f5062a))) (q (q (w 0x20fc1b3816f1752 0x1a940dc86150e0e 0x224443d88b510c6 0x235c27188dc8037) (w 0x30c00d8891107e 0x235404080390cba 0x2b3c51584ee8037 0x30e2dd81088103)) (q (w 0x806224819d8072 0x2b0c0c783af0e5d 0x14820c7c013130a 0x17c1e0821b8a46) (w 0x116450d85a50792 0x7f44c28ac31396 0x15c40c7807b0026 0x8040d0889b111a)))) (q (q (q (w 0x6bc07b405f8036 0x297c2728da90262 0x375c00989ff066e 0x243438381450a46) (w 0x185419786f10c62 0x8040d0803900be 0x17e00d84490036 0x2ea407bc30f130d)) (q (w 0x1c1c235805e8263 0x1924213405f8c2a 0x1694078418f8a4a 0x31bc11b81e917fe) (w 0xe2c149883310e2 0x24fc24b87cf0026 0x15bc10841af9132 0x13d427c83a10ede))) (q (q (w 0x6bc00f8385076e 0x1eec3aa87670aba 0x225441888990c2a 0x6be01c85f90cba) (w 0x212441089ed01fd 0x16c1c940ff91de 0x1f7c39088710526 0x145c496875c83fb)) (q (w 0x5dc17184ec8403 0x564037852102f6 0x14b4410406f880a 0x6f403740ff81fe) (w 0x2cd40fe808d013a 0x20c07f406f8e42 0x1be59a806f03fa 0x2762688293016d)))))) (q (q (q (q (w 0x2ea41f282130e09 0x1f1c3e1856f01e6 0x151c020809d0fb6 0x1ddc12b807b0b42) (w 0x1c1c3aa884b092e 0x8041eb806f0c2a 0x24fc0d7838b0b3e 0x6c02f892d166a)) (q (w 0x14f2020c0130072 0x1be30a87a70e0e 0x204a04ec8ef087d 0x101c48f83f903d2) (w 0x1bc291809d076e 0x3ec0868145088e 0x1d5421d87ab0316 0x20f443186a50c2a))) (q (q (w 0x48204ec7bb0ece 0x23bc1b382050306 0x2de3dd8767107a 0x207c07fc34f0709) (w 0xedc1788b95032a 0x21c042806f016e 0x218c3a38733013a 0x7c3dd8767107a)) (q (w 0xe400d81af0082 0x19ec0ca404180be 0x63446380870e2a 0x37c454e85c10292) (w 0x20cc3f880430a1a 0x225449f838b051e 0x68448686311062 0x1eec3c788630d4a)))) (q (w 0x1d1c3b3877701ea 0x4c26287550e66 0x185443187bb1096 0x226c0d08631121a) (w 0x37c0391132 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,17530678889124769464139782),(3,1761313),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(9,174),(10,1116994970223255607),(13,1008926177124368416),(14,8523238035801190350995),(15,14362820694),(16,1121523315909451977),(17,118211393142935),(18,14698537099),(19,1035927981665894568),(21,9187514493733734596722),(23,8043712753078981705863),(25,11879653521),(26,16644890810),(27,15101190177),(28,2031802),(29,56221507594033043469500438),(30,175925820325917),(32,4888615373884195145705225055756320),(34,34155364493398358328868881),(36,284756434395002852171841798170),(37,1080984320984899696),(38,6576889867),(41,1121528813870252146),(42,886440330623620845860467662951),(43,15100780689),(44,136905372401833),(45,1941675),(46,32439284269085),(47,69823731151933646819827744),(50,157240297381920),(52,123709487775768),(53,936862535705043083),(54,75264487703576477149823091),(55,326709291991337531973889645483710097080352),(56,63228830932999),(57,1396163716932059174),(59,842272645986779169),(60,12684992654),(63,9150670554527729844392),(64,75264524642103917632733299),(68,23575307942155871548686342),(69,9731956875),(70,14228750536),(71,1085463728604979335),(72,3959767069),(74,69823509831548704025665650),(75,13893034119),(76,123157785034785),(79,25502195772),(80,1121499123901980838),(81,6789090952341408063631),(82,995415378846400626),(83,72845455409661261185933454),(84,1080984316354281584),(85,63173310847859545213141137),(86,9187564043223428407471),(89,91268994965547),(90,123708950839329),(91,4665407325725450107068426733486095),(92,72845861093901949281116299),(93,98967925956747),(94,11437499287489785290790),(97,1121528813870047347),(99,1602453976660029837196619042480150),(100,102815814008966),(101,132502560841870),(103,16107331696),(106,14429872275),(107,123708950945945),(109,16107044897),(111,1080957378722119729),(112,1008926173768122416),(116,4462657536921223530864991035064458),(117,56523960509000859153277068),(118,11807037665609104449568),(120,63228898762790),(121,3959816224),(123,136905372786745),(124,296761785104262134830914751935056557793395),(126,435608951831528025426178960992896796590105),(127,67792960517181004277531823269826805792),(130,118211594100883),(131,8486470648441726771297),(132,127558852468851),(137,2292159897098957734867316498358278),(139,1121528812595183789),(141,131950657454192),(144,824191721117319194),(146,12550774955),(147,117659959230615),(148,12322934001327489499150),(149,2434168957717639150332246824861728),(150,1035928528602734689),(151,1085470326815826055),(152,11807037735987982065696),(154,4243016879569996300310),(155,136905372786865),(156,1823976541990764550),(157,1121458434991415328),(158,9150670554529072275598),(160,1035951624051015713),(163,1841990941238583302),(168,123323420653510604347793440),(176,119857237680263),(177,8855446081557708374048),(178,123709286916303),(179,10470228001),(181,9187320822454533054599),(182,1121514516997644435),(183,32439284269081),(184,8523404682182281060385),(185,68457675951880885720917219554778955808),(186,15503646887),(188,66498779098929819039178891),(191,1010270297401707440203186733128),(192,1441214006856851488),(194,14362787926),(195,51509958133631061579194132508990128138),(196,8302003220902328230038),(197,157232310468622),(198,157232310435854),(199,2373326683992125266893367876657186),(201,1288077326143430681),(202,1841990940500246534),(204,61964384938171274156474513),(205,1085494516138827890),(206,1085494516273045619),(207,1625854446699905096),(208,8855364999164914704442),(209,9150666051479267770566),(211,157240565883023),(212,9150666050926625734753),(213,8264952087524081336353),(214,69822329100303200804716659),(216,973132096223128011509785559116),(220,1288072927828508679),(221,132505111232683),(223,80273610948643),(228,91819019944070),(229,132506252378321),(230,1072125896239518597484896518176),(231,132504976212001),(232,111234457600773039487164461),(233,14905419600110310195234),(234,75264524556531676422209681),(235,95117554827398),(236,99515601338502),(237,8892366574258851537069),(239,1008886590141939745),(241,14430101705),(242,1121528812595175628),(243,8523377664432270598167),(247,16616567037981821221875464189732143127),(248,30829084315358019092299782),(249,12282306727),(250,15503532199),(251,13892706439),(252,10133700622),(253,824254950284402785),(257,1121528813870358643),(258,247617327518290995371210702870),(259,1035927981128999046),(260,121510733349021),(263,2332724718724998253256490438705158),(264,7302553858654636807934968194465862),(266,69823066979073349246910579),(267,1085494517682331793),(268,1121528813870080169),(269,986403780672307293),(270,684626314036174864),(272,1117024664487215239),(273,1121499123834839191),(274,1121528813870252208),(275,9150666051479267647654),(276,128102769434758),(277,1121528813870252205),(281,1342104577746755594),(282,1288083371645321227),(284,127005942538418),(285,12550758539),(286,113812004274315),(287,8486340006663701348390),(288,102266125508746),(293,1288072926284955659),(294,136351656902713),(296,4594454426482128090202614201080814515964362784),(297,7453281838030795161739),(298,66524480462880),(300,13208413755560453529638),(304,123623216985037856403734538),(306,299611716231585561064742584337),(307,71333560143779537324466315),(310,123709018407069),(312,130872677099352133174820886),(313,16175022113),(314,594280738806770214743078035488),(315,56826829551951518652948251692725657615),(316,123707540848673),(317,101716906524814),(326,72544035606949261717733408),(327,616566683046233976491627135091),(328,67706708906955555409100854),(330,15033630753),(331,7600495455916540559382),(336,16616546745664767841152858178443100166),(341,963884131992952971),(342,98968060395688),(344,8855274910680901091346),(345,100617462112370),(348,62128917176368),(349,100617327632498),(351,38219848648653855873743617100272558112),(352,819754100241612915),(353,47521665562563928693284526450299518982),(358,1117024659453141020),(359,123616834470143394928934944),(361,118209782366343),(363,2028481148842970291074770065948697),(367,1414163272303001611),(368,136905372786869),(376,1504253408134668358),(382,1103501769634365555),(388,1121528813869211697),(393,6863013053118949515321),(397,63229502742570),(398,7583784977),(402,123709286916241),(405,9150670554527931400392),(407,127005874192410),(409,1747451636638908488),(413,1526775254897754184),(414,1121523862779265176),(417,792375319070627035314632597536),(423,15052993577442018517068),(437,297139765272509936609960263714),(439,61146921975065661993044060364001869858),(445,132502762373262),(446,247603725516224686323537100806),(447,569519219266552935536223912070),(450,2332732150294759442171193404440608),(451,2292159902540341538861246558117922),(453,7932937721842857205875),(457,1085497266796888209),(458,7583760401),(459,7505377983404543734616880419979314),(460,252227969559511054),(461,132506252443860),(462,247605841431574934802063908870),(463,14429634631),(466,1121528813467541680),(468,74962293182698311858643142),(469,1121528264047370354),(470,132505379938511),(472,3579060206902842753046),(476,1751918947952836614),(477,123157181997089),(478,72542412185394280965521440),(479,75264524642109967161540760),(481,9187564043225575850098),(482,9187564043225038971025),(485,708171222421128775677394935840),(488,1040455772629491847),(494,12416065553),(495,75264524642109966758838415),(497,1010270297401725456251433525341),(498,199018181779501),(500,127243279833567804797796360),(501,508960090112991264),(503,113810863341703),(504,121510196502728),(505,1625818158386462726),(506,30226687684108831536250908),(507,91816939282502),(511,1486230763086635018),(512,61146779973437217609698945176596398112),(519,113812741693455),(526,1085495068646342832),(528,644047735284301846),(530,119859250856049),(531,279804675603033005058632851490),(532,127008761233591),(533,9187559539076595515507),(534,15034171425),(535,72543814246066556087255072),(539,569518312461471699435135221875),(541,436892599731879950),(542,827016489835519112375316299790),(545,1288112511857721361),(547,1842004685469474822),(548,1794162),(555,15053052125886106181711),(562,1441218403963764753),(563,842273747646120104),(569,981897978128367638),(571,116562259992721),(572,74962293209700666021634215),(573,132505044328590),(574,1080967826297389200),(578,102266997800992),(579,8043591158639566749851),(581,202317723664432),(583,66528171925564),(585,136903225057395),(586,8523328116590300037175),(587,968327251500466193),(589,517967839459205205),(591,1522263958689046546),(592,36271980955049418520018976),(594,98967590625448),(597,117112149532786),(601,981902380739747955),(602,9187564044325758935197),(603,1121498023584948377),(604,981901281160478835),(605,981902380672106611),(611,132506251952285),(612,1035946125889773774),(613,66196068168295132548989075),(616,132505379938449),(618,127558852591799),(623,10552519494942027153434),(624,118207701319704),(625,36271980955049418452910112),(628,1657386792058101839),(633,1837523630058872904),(638,12986944724889504055321),(641,1751930493898776586),(644,9187564043223227007144),(647,32989040082969),(649,297135835857889432578000748568),(650,2434171436923296868801944624726050),(652,121510196109427),(659,15052993577442286829597),(661,1532018),(665,557129238669591922964911570999),(668,810744151738220686),(672,123160135155868),(673,98967859069096),(675,1085468127255666827),(678,12322888959833724805134),(679,11409866801),(680,8117553794013985955987),(683,51509653890049997393332488773183012898),(684,15089945614031377539106),(685,1010265461218782103424949551133),(686,1585320400450592800),(687,4464621025927824343072),(688,132505983885488),(693,55497297305167872291720338552861769751),(694,1751932692922064902),(696,1859699),(697,6973711529761297465501),(698,1040449725651321031),(699,132506251927705),(704,98967926169768),(705,96723215973965198516518944),(706,8486515702034012422344),(707,6863013053119621095596),(710,14020966784804046987296),(711,75264524642109967967109296),(713,14631010337),(718,8892371099300633370793),(719,1121514517198987417),(720,80273610948623),(726,113652235457531251960594505),(727,1121530463741853896),(731,13282196222757367775272),(732,891425031574052344718489354278),(737,11812552870),(739,98967590600871),(742,1080992019110232232),(743,74962293196215708481609896),(744,9150666051479267508390),(745,100955858443749603603120145),(746,8892366595152122929266),(756,13208413748962376736809),(763,30226060341671993282936864),(765,136905372598441),(767,74962293214230107460862152),(768,24294293539),(776,123705595461665),(778,413),(782,123709756219537),(784,8855446074959027961910),(787,114363102224523),(792,53332488618016),(793,8892366595151787335794),(794,594279228978066643760893263987),(795,72844680538322124993282214),(796,15235178610),(797,131956428611680),(798,123709756670152),(801,1080983771161567313),(805,30226724577590380878692386),(808,136905641074802),(810,123708548259985),(812,136355885252723),(813,134704402956403),(817,981898527481847823),(821,12214255649),(822,132506251952161),(824,6863017558368448749683),(826,123705796829329),(828,1121530463204581529),(830,131956428636193),(832,14631256179),(839,16175079457),(840,432),(841,594267440659900176538755268723),(842,8486466158039661658246),(843,16174415905),(844,14315123789751604543522),(845,9187302802008642486438),(848,3449143),(849,1085466478256726191),(850,3514655),(851,3547451),(852,123709823328401),(854,837768498281513018),(855,1085491219885432856),(856,132506252435616),(857,932341891634348167),(861,15975668589030485000214),(863,123709823811791),(865,43432856993809),(867,1116992773615460380),(870,1085481871889268902),(873,127005875159182),(875,3186987),(877,15033663521),(879,277328793864097631546246447120),(885,1288077325875019790),(888,72544072410409949964689466),(891,3547447),(893,11807033199947459985440),(895,14429577351),(896,119856968966201),(903,12482723873),(904,3547457),(912,1035908187906162790),(913,1040455773166362759),(914,927841588460568591),(915,1117005966950203407),(916,103372308143979641864503318),(917,12212194965348715659298),(918,960749673774033640112840310822),(920,3481935),(921,3514703),(923,1080944184179867760),(926,157235464585233),(928,123705259122711),(929,3383639),(931,3514711),(934,837770146273615987),(937,1288077325875019802),(940,64987621918987124745617555),(941,279804674938837614119545470998),(942,1035946125889749192),(945,9187559539076595622088),(946,837748700830187535),(947,3449191),(954,1711504759947362364),(955,3416427),(956,3481963),(957,68010231737543660301041803),(960,1117005965138223182),(962,64685206127272410331078795),(963,16712106153),(965,64986515114354248252702858),(967,3449203),(969,117659958435863),(974,3449209),(978,202317723664464),(981,2147663886),(982,252227969559478286),(983,3221487645),(984,8486466158589753508040),(986,1612416773058781282),(989,420),(990,424),(991,30790016974870),(992,10551929466763845304337),(996,544999334170427496),(1000,1080987068354658400),(1002,6973711533059362496566),(1006,15503909071),(1009,9596829722),(1014,1657386792259280913),(1023,11878760480),(1026,30239925518358),(1035,7895909108658951815200),(1042,123709756244001),(1044,1121523315976560841),(1045,1277985),(1049,837749804301860922),(1050,8523413676186657964167),(1052,927821796849270862),(1053,75264229273503114548084790),(1054,1612415116274950179),(1056,119856566452358),(1058,6863017558367844589683),(1061,416),(1064,10201727009),(1072,3288653839),(1073,428),(1076,136904768463029),(1084,1080987069696835665),(1102,136904768651379),(1111,981902930495455347),(1113,1121528812326477993),(1120,1121528813870293106),(1123,2147696662),(1124,1441182120080048145),(1135,1040451375120064627),(1141,981902930294153331),(1147,136901480063090),(1148,981902930159935603),(1152,6863013045421294633075),(1154,9187559539075991535731),(1157,136904768725107),(1158,53332220182560),(1160,12214747190),(1163,3959832618),(1165,1040455773166624934),(1166,7584153680),(1167,63228831383590),(1168,4026925088),(1173,1585320401054597152),(1174,136905372541043),(1176,75264487744095128156168307),(1177,32438814507037),(1179,66528171884636),(1180,32989308665882),(1182,16107659376),(1183,120410953146515),(1185,3481959),(1186,66524144861216),(1188,62127708962833),(1189,15237978922789741264913),(1190,132503433461929),(1192,118211460325511),(1194,7584104490),(1196,3547423),(1197,63228831416362),(1198,43432856961041),(1200,517946946456313882),(1201,6789226010846232313882),(1203,7785554012),(1204,15033565217),(1206,10552519497145680920598),(1207,1013423728900579470),(1208,1396182408629731366),(1209,708171223601909577270332014624),(1210,8302030246898272804978),(1213,100617461899411),(1215,11812552846),(1217,1121528814205984944),(1218,1044962122311065775),(1219,136905372786872),(1220,132506252337312),(1223,3514721),(1225,75264487744095128089059443),(1227,86322065752122),(1228,616566683599636299254683041907),(1229,1008886590141939808),(1230,16174686381),(1231,1612345298024603689),(1232,3959881760),(1233,11812520078),(1237,113260167282749),(1238,1040432131183337622),(1241,3416445),(1243,824241204979908742),(1244,123707273224246),(1247,569514684466392652439331405958),(1248,8597218666330316988586),(1249,8486488679886492393677),(1250,891425033308082321392344514600),(1251,1288072926284922897),(1255,74962256293718162583183475),(1256,1121528813870276723),(1257,13208413754460270542886),(1262,63779392602162),(1263,127005942538416),(1264,11437499272096421175334),(1265,842269899086766219),(1268,118211795673235),(1270,1035930179346415643),(1274,3481969),(1275,118211392749703),(1277,981898531508961418),(1279,1441278886632980512),(1282,102266795655222),(1284,111834788980404120722473010),(1287,132506722214096),(1288,53331682918429),(1290,69521278376647796853375091),(1291,208923651833916),(1293,837765749099577482),(1294,80273879416966),(1298,1103481976277581939),(1302,936862535705018507),(1303,9187564043222958350450),(1305,96218677321870),(1306,1630366293939535914),(1307,8855486620552029077654),(1309,1121528813870096557),(1313,132506252443855),(1314,1288061931168702478),(1315,208914793332796),(1322,131953543487632),(1323,118209782112370),(1331,117657945956491),(1333,121509928083591),(1335,950359589014364275),(1336,15101173920),(1340,113647919167146770964578360),(1341,175925618802717),(1342,1080987619922919581),(1343,127008761233513),(1344,199019188731978),(1346,1745010702),(1347,9187523502032567820403),(1348,7584055356),(1350,508960090381312032),(1351,13577312604388663763017),(1352,1950106471165780006),(1356,1085494518957400233),(1357,297137347494716228791800496162),(1359,15052975560844150145052),(1362,7637758287067730985106),(1363,1441184319908610073),(1364,1585381974309830688),(1365,132506722107595),(1366,1121520016501768337),(1367,508960089508675613),(1368,69521278376647797054750835),(1369,136905573720217),(1372,6899911046515867697290),(1373,63229167198250),(1376,15906644173),(1378,16174686377),(1379,136904701657257),(1382,8560329705974331457736),(1383,136905574195431),(1384,1035947768781045802),(1386,1117015867520655447),(1388,842269349196734606),(1390,30225285546889652440727562),(1391,1396163716999209010),(1392,75264635128894884081246356),(1396,65888597117425474510864390),(1397,1288072926284955665),(1398,1067479570154676266),(1399,66497856869814173953056908),(1402,127005875323022),(1404,1842027227269890082),(1405,9187564043226314039467),(1406,1085497268072366281),(1407,157239759601690),(1408,932341891634405515),(1409,127008760782983),(1410,11409866894),(1411,270242368068960270),(1415,13892706443),(1416,16174686353),(1417,127558852821175),(1418,986402681496641678),(1419,30225396254380090508771338),(1420,9187577553474702426318),(1421,1693419988063158328),(1424,208914994831452),(1428,126458870415393),(1429,792729753094414482),(1430,1666466560019808338),(1431,1121496924475826326),(1434,8486488680436583743688),(1436,175934276067360),(1437,15100805213),(1439,75264524642109967228846280),(1440,16711614581),(1441,16711065657),(1443,842273746773524627),(1444,12415533088),(1445,4169432579003828797472),(1446,13208386727914704134223),(1447,3758489632),(1451,8080493645739030790198),(1456,1121523315976626377),(1459,127008761258150),(1460,1035927981263011974),(1461,995415378779332723),(1462,824254950418817166),(1463,4026990624),(1464,8560329705974331482318),(1465,1396182410777255974),(1468,1441218405239021600),(1469,47834259308566),(1471,1666466566462398514),(1476,8486322025257252274310),(1477,896312544523829383),(1478,75264524642109967228846195),(1479,16712106041),(1480,1121528812594897041),(1481,175934275977248),(1482,1540294300318351379),(1488,8486484176278274039822),(1489,132506251952273),(1491,175925820260384),(1492,175925820325920),(1496,1657386792527716369),(1501,1657386792259428431),(1502,1040428282691272873),(1506,136903493353653),(1508,1657439569421631536),(1509,1121528813870399654),(1511,118210788909194),(1514,24294015011),(1515,121510666264714),(1517,1049465171377447046),(1518,1085497266461335697),(1519,1121520016569270456),(1520,1666395641519857714),(1523,927843788289327131),(1524,1080966175620202523),(1526,12987016787981905813536),(1530,113811937222791),(1531,56826413423925238221193362),(1534,119856968687639),(1535,132506721845420),(1536,8523413693231168536710),(1538,127008760193063),(1541,136905573703833),(1544,7785553980),(1547,1121530463137620135),(1548,123159933321309),(1549,927844335696650318),(1550,1040455770481967273),(1552,56826413423925238221193367),(1553,1035927977571672118),(1554,842269348727054478),(1557,1013429776415981724),(1558,12987016787981905428497),(1559,1040455770549117063),(1560,127558852501670),(1561,96768768532615),(1564,576949579437753854169768378502),(1572,1103505618394939548),(1573,202317723607057),(1575,1013423729169260689),(1577,118208708296839),(1578,106393515591103980252037152),(1580,9150670554526656102568),(1583,7248511035),(1584,62126433763345),(1585,11806997156854105505824),(1586,1080981022584717456),(1587,1035951067315855456),(1588,463919145969901590),(1589,62126366654481),(1590,1049465171444646094),(1594,1612351895497400358),(1595,569518312424582741827056156806),(1596,136905372336297),(1597,826978101976098343806891646990),(1598,8855364996965891448886),(1603,9150670554525783654568),(1604,13208337187767973437478),(1605,96768767614991),(1608,8523413690482456576143),(1609,8486470661089399062662),(1613,569518312424582741825109966982),(1616,377),(1622,136901882740917),(1623,981870491076845706),(1624,7600851288121161212048),(1626,12618554831197564493894),(1627,968375087236792473),(1630,517946396431958042),(1632,74962256293718160435437736),(1639,108203325485551235315195983),(1642,208914793332765),(1644,16644530296),(1645,981898531509198990),(1646,136903225057464),(1650,11437499272096421175318),(1651,1121521114201645228),(1652,1116992772810154000),(1653,119857236893723),(1658,14430126103),(1662,963872585039691799),(1663,117659959230487),(1669,1396163716999208998),(1672,968367938397724810),(1674,4543799557155107736773363735101585),(1687,74962256293718159898493070),(1690,932341891634380939),(1697,12322933991431280402446),(1701,119858982486039),(1702,1085497267669303441),(1704,14362001441),(1705,1612416770911297606),(1707,16712007737),(1708,123708950945937),(1709,136904768413849),(1722,12282290311),(1723,119861130215447),(1730,1121523314164433063),(1733,113259563843727),(1734,136903493329049),(1736,131955220652110),(1737,1117005969499996217),(1740,123616834470147793982201890),(1744,64987511238522682488291475),(1748,12483526717),(1749,837755302261776400),(1750,119858848432296),(1751,8855473096552094556231),(1753,708163969013839111175342243872),(1755,465519862336850895076083253388),(1757,111230030769504917283151920),(1764,960756330244685100811729256480),(1765,75263565195218960382132368),(1767,1040455771018895529),(1768,66196326490279354777616518),(1769,12415631392),(1770,1711499814426607676),(1771,7896044216647773003834),(1772,119859250954267),(1774,102265722617994),(1777,886440030015632560117227855951),(1781,842273747645841542),(1782,1121528813870227632),(1784,1035930176594927674),(1785,544988887064903712),(1791,968376736571383955),(1795,109416642148230388211515466),(1796,126454307012669),(1797,8597025012095827361942),(1799,1859771),(1802,113813011087499),(1805,13892722831),(1806,13892812833),(1807,1035941726299537547),(1809,102265050824736)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2456446 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5fa04ec3350ce1 0x2a9c28685591536 0xa14140828f1002 0xa340b98bed098a) (w 0x1974477884911fe 0x1df43aa8707127e 0xe7c48f40f58c2a 0x1eac07d890103d2)) (q (w 0x15b436e4149927e 0xf9409082130512 0x15bc1b380f31752 0x56630a8707109a) (w 0x125c0ac845f01d9 0x52404386150e0e 0x1bc07a884b0eee 0xe400d805f0082))) (q (q (w 0x1ccc63d87aa81eb 0x23fc05b814990c6 0x111c47980fe816f 0x1eac0c58149021a) (w 0x52643186a50876 0xd9c2ae809f01fd 0x5240438085032a 0x1e9c3aa83b7172a)) (q (w 0x2dc43187470c2a 0x7c3dd8767107a 0x6c020806f01ea 0xf9407e404180be) (w 0x1be0798ba90ade 0x20dc45c859f0fea 0x1a9444686150e0e 0x1ddc45e85f910c6)))) (q (q (q (w 0xc2a05bc0391096 0x98407d8773138a 0x1d9c43186a50f56 0x15b439640f58f76) (w 0x53c07a807110c2 0x15bc090830f133e 0x20dc1b380f31752 0x1eec3b386150e0e)) (q (w 0x2dc00f80ff8bf2 0x223445e80390cba 0xd146e98306816f 0x13bc24c862d0536) (w 0x1a943d5818b01f6 0x5263dd878f10c6 0xc74090814d0111 0x15bc0a4807106ce))) (q (q (w 0x22f41c588390086 0x24fc45f8837111a 0x5de05b801b0026 0xed42d4846907d1) (w 0x14a42798031069e 0x3cc18e8a8d050a 0x40c2b684470d56 0x22f43d5818b021a)) (q (w 0x1eec41b888d1172 0xc645f88630d4a 0x53c0a680710111 0xc41b3831d0242) (w 0x22fc44688bd106e 0x1040bb801f016e 0x112400d403180be 0x115a018c0310083))))) (q (q (q (q (w 0x19243d286050ab2 0x261434585a50c8e 0x238c42185710c76 0x27d438489b3116e) (w 0x224c1b389ff0e1a 0x4c018819d11d2 0x3f42cf87fa80bf 0x17e447188431126)) (q (w 0x3cc5d48c6707ca 0x1a9444986150e0e 0x2d0c34540b790c6 0x18ec1b380fd9752) (w 0x18543d38707016e 0x17c42587771126 0x3d205bc0390062 0x319c0a7891f10c2))) (q (q (w 0x239c421865d0242 0x2ea418782130bf2 0x1854383836701e6 0x22dc00f83b71126) (w 0x16a41fa40f591ce 0x291c2c583fb0936 0x4840a58c671c0e 0xedc07a88e906ce)) (q (w 0x1d9c3bb80b7003e 0x18543d387bb1096 0x224c01c805f11ce 0x112401888b711c6) (w 0x31c46340318036 0xc3c07d8a1100bf 0x261c170808108a6 0x125c3e78b11044a)))) (q (q (q (w 0x2de439888d1062 0x2dc063c5711719 0x1c1c09840b78072 0x4c601c80f58c2a) (w 0x11542ad40b7816e 0x21413b8195041e 0x6e427c8b9516f6 0xedc08786eb0ea6)) (q (w 0x22644468873057e 0x18543aa88951062 0x5de43187470d4a 0x2c5c56e82451241) (w 0x176c07883fd03d6 0x178c2d282c71576 0xe4c5c886190d5a 0x134444a82931166))) (q (q (w 0x125c3e78df10026 0x2cd444c888d10e6 0x20ec16386de81e3 0x3cc1f2899f1722) (w 0x28143e68c23113a 0x17e4441887f105a 0x1b7a0bdc7bb0ece 0xf94109817f8622)) (q (w 0x1f1c0798ba90ade 0x185438387df0fb6 0x84c122817e8307 0x3cc5d48917013e) (w 0xe4c2f1860106ce 0x5ec15181830526 0x18543d387070bf2 0x2cd407884970026)))))) (q (q (q (q (q (w 0x2d0c314417b925a 0x21dc2b782a31752 0x24b4078817b117a 0x1eec3c786150e0e) (w 0xd9c04f820481e3 0x5ee30a87a7021e 0x434223824b0329 0x1574102834f172a)) (q (w 0x220c43f82bf076e 0x18543aa883d02f6 0x1d9c43187470d4a 0x7a4059410d8f76) (w 0x2f4079891700f6 0x43443b82a30dd6 0x1ddc078801f02ee 0x1eec42586a50d42))) (q (q (w 0x6c01c80b710c6 0x94449040b38062 0x5ca05bc6150efa 0x23ca078c2871296) (w 0x5ce30a85f702e6 0x6e408984470315 0x2cb2089c8630d4a 0x5fe3ae85af0932)) (q (w 0x154409181790811 0x23425184ef0a42 0x26cc07e41238412 0x2eec3c4877f0e22) (w 0x17941b3889d0b4a 0xa445ab8123074e 0x4c2b88b610e46 0x221463e80f10f9a)))) (q (q (q (w 0x197443b8873105a 0xc42c480b30036 0xf9c2db40f18072 0x14940d8876f123a) (w 0x6842ae818117da 0x197444a842f1136 0x1df43aa87070b12 0x3c401c80b30c2a)) (q (w 0x9140a6837c81fb 0x258416f83150622 0x5cc1b38ba9122e 0x1854383884d11e6) (w 0x1a940dc86910d4e 0x4ea091c2a310c6 0x71c4aa413b88be 0x4ec09141738386))) (q (q (w 0x3c42c4865d01fa 0x3b207ec0390166 0x2ea42928311084e 0x20dc45f8a8d01e6) (w 0x1c1c07e88b9111a 0xe405980f10c2a 0x8142ae856a81e3 0x21cc416862118fa)) (q (w 0x18543aa887710fe 0xd3a07ec8630e66 0x157405b805f1b32 0x20c444d81a1155e) (w 0x43c30a8755112a 0x2f40e0817a80bf 0xa5c3dd86a100be 0x5c044405f821e))))) (q (q (q (q (w 0x2f40a6836718c2 0x17c4468837117e 0x3f43758753008e 0x218c3dd86a50d42) (w 0x19742c480f1003e 0x17e05980310072 0x21cc4428c7d01d9 0x144a05bc6150e0e)) (q (w 0x2412078c4c505ae 0x2fb407883db166a 0x10bc44d855d0302 0x1c1c32e88951062) (w 0x2dc26d86150eaa 0xc44122839c81e3 0x2ea448b8961062a 0x213447985f706ce))) (q (q (w 0x1a940dc86150e0e 0x4ec091c2a310c6 0xf8a078c0b701e2 0x604200413b859e) (w 0x22fc0bcca8d01e6 0x22f445c888d106e 0x1df438380b701e2 0x318404440b78c2a)) (q (w 0x5c023814d06ce 0x1bac3a98837117e 0x5dc07e810d017a 0x1a9435080b7003e) (w 0x2cc02f88630f76 0x17e018801b0072 0x102078c293145d 0x7040f840fd80be)))) (q (q (q (w 0x190c495410d841a 0x13c4251857482ef 0x43417c417b89de 0x4361518ce5029a) (w 0xbe40c1c047002e 0x5f20cec7ab118e 0x103c486417d8846 0x19ca0d0c4950f56)) (q (w 0x126410d41af8ca2 0xd1c1fc862d148e 0x308c18d8a810692 0x2e220d8c1451106) (w 0xdf20f5c4511716 0xe5c06282d10b56 0x1d9c1a6862d0c52 0x1a4435387bb0f1e))) (q (q (w 0x14a419d40c581f6 0x130c0c38a47093e 0x2f8431683e5068e 0x1e9c151856f0636) (w 0x1ddc3dd878f0d42 0x20fc0a6814f1096 0x1df42f28a8f11ae 0x15fc062414d8c2a)) (q (w 0x15bc12382310c52 0x1e3c4b082a3197a 0x316463810b0f76 0x29a0f8c50b07d5) (w 0xbe2049c4830126 0x1eec35087ab1916 0x30b41f08526814f 0x654000823f18ea))))))) (q (q (q (q (q (q (w 0x286c15281e90112 0x20c444a80250076 0x1eec3b386150eaa 0x1c403d8df1009a) (w 0x621988990f56 0x4a2026c4491121 0x13e042818b009e 0x231c5f389c71b55)) (q (w 0x5da042c8630d4a 0x412094c8e109f6 0x17145074105895e 0x5de23f863d0ac6) (w 0x4a0fec1ff0025 0x9ac00941ff84de 0x81614580128403 0x4a106c2690025))) (q (q (w 0x1e14009421b846e 0x8de51980128463 0x4a11fcbbd0025 0x2cac0094247984a) (w 0x92e62780128493 0x4a127c4790025 0x30e400942519866 0x97e5b6801284af)) (q (w 0x4a131cad90025 0x151c00942699982 0x2e605c801284d7 0x4a137c2710025) (w 0x1e2c00942718e46 0xa0e4e0801284ff 0x4a144c9bf0025 0x14e4009428b9572)))) (q (q (q (w 0xa3e2b98012851b 0x4a148c9ad0025 0x34d40094293906a 0xa9e2c38012852f) (w 0x4a154c6370025 0x2a9400942bd93c6 0xb163518012857f 0x4a167cc1d0025)) (q (w 0x30bc00942d18b3a 0xb7e359801285af 0x4a00ec01d0025 0x79c00941fb83f6) (w 0xbd6697801283cf 0x4a181c3d10025 0x2c0400941db83b6 0xc8657d8012863f))) (q (q (w 0x4a191c6bb0025 0x2b4009432d8d26 0xcee1e28012815b 0x4a01dc03b0025) (w 0x4009408f811e 0x24e04980128003 0x4a053c0a70025 0x734009409d813a)) (q (w 0xd166588012839b 0x4a0f5c1eb0025 0xe2c00940f181e2 0x4e5ee8012868f) (w 0x2321a4c0071aa1 0x2dfc636434d8b8a 0x18a21a7c6770ce6 0xe721a8c57f0af2))))) (q (q (q (q (w 0x2f43a980170382 0x124c21543698dd6 0x1f3a1b6c5690aca 0x24843f88287036a) (w 0xdf62998da90a1e 0x13bc2d784cf1209 0xc5c08083228717 0x6bc1a686768727)) (q (w 0x24e5888092869b 0xe7e0db84b50679 0x232059c0b31125 0x1f3a1d0c92d166a) (w 0x161422984910ba6 0x1fc21d9c88d125a 0x1f3c1ba861d0a1e 0x6e45ca89c70586))) (q (q (w 0x1d1c3488959021e 0x155a161c83110c6 0xd8c1b0820b0382 0x1bdc5b78b4f13c2) (w 0x1eec3c783510d22 0x17c449420b8546 0x36b21b1c09906c3 0x1d4a1dac7f91b1a)) (q (w 0x226c449810f0002 0x60c2869112b2 0x8e4fb83cf0045 0x8b43e78e1b16d1) (w 0x226c449831b1896 0x18543be82eb1132 0x6fc0bc43c18046 0x1c1c4cd87210e6e)))) (q (q (q (w 0x1fea0bcc6150efa 0x3cc62f88010276 0x1c1c0c085e502de 0xa8c1a886150efa) (w 0x4140b987bb0f1e 0xa8c1a881790096 0x1eec3c780230782 0xbac0008023804a)) (q (w 0xfe41178a348003 0x5c34a82a1021a 0x1d4c05e807b029e 0x1bdc4ac810f0dd6) (w 0x61442587770d22 0x1e3c151835105d6 0x15bc1f2404b8f76 0x1d4c0a7810d0542))) (q (q (w 0x1bdc4ac810f0dd6 0xd4442587770d22 0x4163dd878f0546 0x185438381730302) (w 0x245c1a18104821b 0x1c1c086884d01e6 0xa8c34886f70c2a 0x4ec088803a8277)) (q (w 0x8c0c280010546 0x2a7a000c2eb004a 0x44c31683fb0982 0x22dc6338e0718be) (w 0x174421863b11d2 0x212c3bb82eb016e 0x1eec3c782a306a2 0x22da011c3630072)))))) (q (q (q (q (q (w 0x43c42188e90eb6 0x1e3c151835100be 0xd8c01181850f76 0x2244000c2eb0002) (w 0x5cc0a680c48047 0x44086403b91b6 0x235401d81850096 0xbac46e81730302)) (q (w 0x8c00086150e0e 0x4d2000c0010036 0x2f40e08187029e 0xd2434886f7021e) (w 0x1ddc1f2801b8546 0x18b424e86291096 0xa8c3dd878f0ade 0x2ca404c80238692))) (q (q (w 0x9d448140018002 0x12e1b88b168077 0x2484188828115b9 0x2a04028804b16de) (w 0x37c444d81810636 0x185438388951132 0x23fa025c84b0eee 0x35c410405f8ade)) (q (w 0x82c18b805d1002 0x1a41b48184816f 0xbac0b783e50c92 0x1ddc34886f712b2) (w 0x1e3c31483511096 0x160a062c2a30f76 0x18746d48b6f171e 0x185438382eb01ae)))) (q (q (q (w 0x18543838181018a 0x1e3c2b786290c7e 0x2582062c2a30f76 0x19241098011073a) (w 0x46c1b38ba907ca 0x18a4062884d01e6 0x185438380b70ade 0xd44000884b0eee)) (q (w 0x943dd878f0546 0xd3c3c940118096 0x22f401d830f0eb6 0x71c02f856f0416) (w 0x1e3c151835105d6 0x5c082403b8f76 0x2c640c286eb017a 0x1c1c17581730302))) (q (q (w 0x1a4437b89590c2a 0x18a431f862d0932 0xa8c3dd878f0076 0x2dc09188be816f) (w 0x46008804b0072 0x206205bcc6b0fbd 0x2374212805d1ab2 0x31602580010022)) (q (w 0x22d4087883d0eb5 0xd443b382eb030a 0x4163dd878f0546 0x126431f8b190071) (w 0xec082862d0c52 0x31415187bb0f1e 0x4446e804b0022 0x4413c80008023))))) (q (q (q (q (w 0x401181408077 0x236a000c0110076 0x44000803b0046 0x1bac0c187528003) (w 0xd82008c0bd021e 0x3042011c0010fba 0x2dec31189670c96 0x22400b801905f2)) (q (w 0x13e40128833017e 0x1d4c0d080471122 0x8c0c2810f0dd6 0xd8c62584330606) (w 0x1df42b882eb1126 0x20c434886f712b2 0x1c1c44d8181112a 0x2a2200bc0010c2a))) (q (q (w 0xc94291853b1b52 0x2ec42b485650f9e 0x1df43ee888d06fa 0x285a00cc5e50c2a) (w 0x1fc406b86731b52 0x1f3a011c30f062e 0x8c1ca8e231ab2 0xe42f286150f4e)) (q (w 0x29fc48e40239136 0x376201dc435075e 0x1f3c33a803b0586 0x8c446837d1762) (w 0x640c286eb0ea6 0xbac44d85e5002e 0x18543be80010ae2 0x61200bc69112b2)))) (q (q (q (w 0xa8c0ce40118022 0x13bc07d86910dee 0x19cc31f89dd0932 0x44105830f0546) (w 0x16241758017006a 0x1a4437b89590002 0x36c24780148003 0x46000870f06ce)) (q (w 0x19241b5838915bd 0x1a4437b83491822 0xd9c3dd878f06a2 0x19f415189170386) (w 0x438780110cba 0xd9c59d8a468023 0x1c3c008801581b6 0x18543d380010322))) (q (q (w 0x1592008c04d0003 0x5cc27140178ec6 0x18543d38367013e 0x6422488dc8033) (w 0xe432e80110002 0xc4414e8ade8033 0x238c474863b0a2a 0x1a4437b81a51086)) (q (w 0xe432e80190692 0x52000c0110002 0x4008884b1366 0x232000c0190322) (w 0xc245a74011878e 0x1f411a4015921a 0x1efa00cc69112b2 0x7b409c8503054a)))))))) (q (q (q (q (q (q (q (w 0x74c34c87730b72 0xe341b8837315f2 0x1eec3b386150e0e 0x1e3c5a086288047) (w 0x1c41f940358f76 0xbbc176818d0b72 0x8c1878035054a 0x24c3e788c90032)) (q (w 0x1c1c2fc82eb0166 0x1d9c34889590c2a 0x401c865d0f76 0x22646f888951062) (w 0x1a1c55486168077 0x9c1168abb0bc6 0xe345a7827d18f2 0x12e30a87550e0e))) (q (q (w 0x9f41168c79004d 0xbac038c0f3122e 0x401c803b0546 0x6a03ec0990077) (w 0xf94314862d093a 0xec1a48b290ade 0x212c3bb87bb0f1e 0x8a00dc07d0546)) (q (w 0x6cc3e788c90032 0x17e41c68da9098e 0x20c430a87070002 0x8e01c865d112a) (w 0x6c01c81771121 0xbbc01a403b8002 0xec448861d010a 0xc3c18b87f10aee)))) (q (q (q (w 0x400d80390046 0xe2011c8991be2 0xa8c00082eb00e2 0x19b400040238046) (w 0x6e01181910036 0x6ec0134023809a 0x178c3ba403b8bf6 0x1e9c1a684750c2e)) (q (w 0x4020830f0c2a 0xd9c079827d0036 0x8c30a87071752 0x6c22440418072) (w 0x1343578818809b 0x8c000805d02de 0x270c0f240238082 0x11242164041875a))) (q (q (w 0x8a00dc0230036 0x6e000801b0d1e 0x2dc2011c0f112d1 0x37b40bd85210882) (w 0x27441018997044a 0xbdc6d4827d01f6 0x16ec2cc8b6f169e 0x2f2c0f486910dee)) (q (w 0xe400d80010ae2 0x2f2c0fe889101ee 0x6c01c80010ae2 0xe400d800101ea) (w 0x2e3419d8968809b 0x6c2b8804d000e 0x192a026c0010072 0x178c34484f91192))))) (q (q (q (q (w 0x260c31f81850f9e 0x9f456783c3145e 0xbac00a8b6f169e 0x1c1c01c801b0002) (w 0x225441886150f4e 0x6c01c889301ee 0x3dc4d0804d0002 0x8c00d80010072)) (q (w 0xe4000801b009a 0xefc0998080802b 0x163c4c3841d05c2 0x80c2b281370b76) (w 0x5401c82eb0ae2 0x14a011c0010036 0x8c026c8c10396 0x54000801b0072))) (q (q (w 0x237200ac87b0003 0x12200dce1b084a 0xd9c0d88023933e 0x21fc4168015140a) (w 0x18543d38c23110a 0x1d9c00088731106 0x212c3bb87bb0f1e 0x113413e8bc880a7)) (q (w 0xfe43e78e1b12fe 0xc6c5408c4b045a 0x22644498df10bca 0x1ddc30a877d1136) (w 0x24fc50e405d9096 0x1a040298097004a 0x26dc49f801a80e3 0x1ec58787ab01f6)))) (q (q (q (w 0x1c6029809700e2 0x25fc12081e11331 0x3cc5d4827d061e 0x1a0401286150e0e) (w 0x1f601c805300ba 0xd9c546809f07c5 0x5cc13080b70bca 0x53c30a87a70efa)) (q (w 0x46c34889590316 0x1ec70d8b0f0fa2 0x25c038801f00fa 0xef2029c05300ba) (w 0x1c601c805d8cba 0xa9a03ec00100a6 0x312c3eb4089863e 0x2e9c38689f50167))) (q (q (w 0x2ec44888d511ba 0x295c50e808904fa 0x14c04b844911ee 0x27a05dc07d0072) (w 0x18543d384e306ce 0x2374425877717aa 0x2ec34a83f91122 0x1f404b865d0892)) (q (w 0x210203ec03900a6 0x112400d409f961e 0x3042029c05300fa 0x3cc54680ed031e) (w 0x20b430a870706ce 0x21cc43e888510fe 0x50a03ec0390002 0xcdc07780af0162)))))) (q (q (q (q (q (w 0x299c2c0832d08ee 0x37744d1821b0c4e 0x246c04e86d315ea 0x2682057c1750ae2) (w 0x2c3c37881ad061e 0x1f404b80af1c36 0x17403ec03900a6 0x2b1a02ec0010072)) (q (w 0x8e415982ad0c72 0x377410d8a67066e 0x254058c6d315ea 0x14c02e81750892) (w 0x1a4204ac03900fa 0xa4418780fb0646 0x25404f82bb0472 0x5d403e8449012e))) (q (q (w 0x171a029c05300ba 0x25fc582897b0776 0x256c216822d1ba2 0x386c19b869507f2) (w 0x1c4b482951652 0x31dc4fd405d812e 0xa341dd831f12fe 0x97c02e844911ee)) (q (w 0x1c01c89691c36 0x4029866b012e 0x40b8866a80fb 0x14e029807d012b) (w 0x95c03ecd57169d 0x27a4482409f84fa 0x17f42c540bb91f2 0x25bc1fc83af0bb6)))) (q (q (q (w 0xa1c3e6824b1c36 0x212c49987670eee 0x203c441856f0f76 0x21cc44280711372) (w 0x372038c00100a6 0x19dc26b82fb05fe 0x1afc24985cd0b5e 0x147c28e851b0ac6)) (q (w 0x377450e893f0d2a 0x2745fa8681004a 0xc7400740bd80a6 0x3e5878e1b1066) (w 0x22643e783dd00a9 0x152062c7bb0ece 0x1d9c06280b71672 0x3c34887bb0e22))) (q (q (w 0x386c58786810152 0x1c45fa8039017a 0x234313877a801f 0x78c50e86bf02ca) (w 0x3c5fa8a570756 0x156029803900e2 0x27a054cc9b13f5 0x1a54054808900c6)) (q (w 0x112447b8bf500aa 0x6c038800f0072 0x14c01b800f0892 0x24841428048801f) (w 0x443f882d10e6 0xe40a5865d077a 0x26e44078365110a 0x6e000887300a6))))) (q (q (q (q (w 0x15a2024cbfd0319 0x6b419b826d036e 0x10a470d8b0f088a 0x6c5fa8571015e) (w 0x3c02980390042 0xdc41c1836e8043 0x12840e6877d06e6 0x226c34886150bca)) (q (w 0x1562c48831112a 0x2c1a031c1750161 0x1f5c15d828703ce 0x2c3c1b388dd1082) (w 0x154031807b1c36 0x19743ee80210892 0x6c5fa800f0072 0x3c01b8052801f))) (q (q (w 0xffc14f872a801f 0x2aec2f0834b0bd6 0x8b4013401b87ca 0x84c13e8c790036) (w 0x1a9c3bb8ba706ce 0x212c00c8707140a 0x21cc61186150d22 0x4441887f105a)) (q (w 0x24c3e689110072 0x66000800f0866 0x44398131001d 0x2f1404640198032) (w 0x27a4046401b925a 0x39409f4021925a 0x45433b865b0452 0x9e19b8ab312f6)))) (q (q (q (w 0x14e4498dd71219 0x205c40d814b0241 0x6f402980e91b52 0x113c2298483004e) (w 0x1a541ec851b0a3e 0x287423d81e50042 0x3c01c8681004a 0x2c52029c01917ea)) (q (w 0x3c340805308ea 0x7240fc890080a7 0x64340802517ea 0x824074405580f6) (w 0x1eaa031c3a302aa 0x29143f3407199fa 0x218c3d586a50206 0x6f400f806300e2))) (q (q (w 0x940f280270042 0x45c0b6800c804b 0x941d384750082 0x14c03d8e1b00aa) (w 0xe4340809d17ea 0x1a040bb8019001e 0x222012c00f0072 0x3c135800b133a)) (q (w 0xae255802a8017 0xeb408b85fb0019 0xae47b82bb0056 0x112447b800b1082) (w 0x3c0128039012e 0x15c45e540258032 0x940ba800f0072 0x111411540418032))))))) (q (q (q (q (q (q (w 0x2f2c67384d504f6 0x66c01c85bb015a 0x6401281750082 0xdc02e4019801e) (w 0x643358039013a 0x3c01c80c30002 0x9600080190cd6 0xdc04a802b03bd)) (q (w 0xe404b88f70016 0x3c00c866b004a 0x1ac008400b8002 0x1132007c477089e) (w 0x24b431e40119556 0x3f443e401988fe 0xc2012c00b0002 0x1f22012c0250016))) (q (q (w 0x169c66787811b22 0x8a015c7bd1286 0xf41b289430ade 0x203c3de87070296) (w 0x21fc4dc88830c2a 0x8e0008873105a 0x13bc51b84a31139 0x158c2918cd48063)) (q (w 0x15c0bf8811091a 0x22344e387cf1be2 0x18543d3869112b2 0xc407d87bb0f1e) (w 0x2c01c8023013a 0x16342b1403d804a 0x1c442b7817f091a 0x1e3c30a87a70d22)))) (q (q (q (w 0x124c2b140418f76 0x14e3dd878f02fe 0x15bc02985350109 0xc407d803d0082) (w 0x940058023013a 0x15c3ef403d8072 0x22f4463895d13da 0x3ec01e80250016)) (q (w 0xe4011809d0062 0x2a1c21b4031804a 0xd1c04e84ef146e 0x9400580390046) (w 0x31b444e403d8062 0x25b402b8a7d0c6a 0x3ec08f800b004a 0x8c3488959007a))) (q (q (w 0xc601880250072 0xee41788da91b91 0x21c280820f02d2 0x31a45bd8277008e) (w 0x33f43f888c70f56 0xedc3e78b950c3a 0x20c444a888d008a 0x1ef4398801f0016)) (q (w 0x18543d386910e22 0x36ca01ec8630e8e 0xc2a020c00b0c3a 0x2ce433b4045890a) (w 0x1041db858b0b4a 0x1ef44a180570ade 0x10634889590e22 0x2272029c31d0fa5))))) (q (q (q (q (w 0x162c2d2802514fa 0xedc3de89430ade 0x21202ac00b00a6 0x7a402a804501f6) (w 0x10402983b7123e 0x8c018801f007a 0xf601280390016 0x10602b861d12e5)) (q (w 0x1fb46a183e10255 0x1f7c143808308c6 0x226442488bd0082 0x27d432e8025007a) (w 0x1a444ac87bd0e62 0xc600580390062 0xf66758da90241 0x8c022c02500ae))) (q (q (w 0x22442128031004a 0x20c0ac40238062 0x22fc44d8149010e 0x2c3de877911fe) (w 0x8c000888500be 0x240422187e08063 0x247c15881e900ae 0xc400f8daf172a)) (q (w 0x23fc45f8025019e 0x1a444ac8001110a 0x2c01188630e8e 0x54018c4490047) (w 0x540188044802b 0x138a00ac0311122 0x22440b9831d0fb6 0xe432e8031002a)))) (q (q (q (w 0x5601888dd0046 0x24e45b7828503dd 0x52c1b28933118e 0x21fc44289b9101e) (w 0x940008873105a 0x9402b8da88047 0x29541898b4e8063 0x2c10a834504fa)) (q (w 0x11600a802302ea 0x22343e782871291 0x27fc01883670016 0x5401186150e0e) (w 0x112402b80448063 0x5419788dd17d2 0x560188023004a 0x8e2b4806d0ac9))) (q (q (w 0xc608c8d750615 0x2641b38b411821 0x43358295066e 0x2ab2022c039002a) (w 0x59c55986a909a6 0xe40c880450cea 0x11600080150cd6 0x319466e8a710119)) (q (w 0x25a44288569066e 0x19ac01c81910016 0x36a029c001002a 0x5600a8053008a) (w 0x11609681fb011d 0x5414a8ba310a1 0x2bac36f40538322 0x256412282130592)))))) (q (q (q (q (q (w 0x2445b789211272 0x1560a583650d22 0x203a02ec0a50ba9 0x20b443f887700aa) (w 0x17e4005800110e6 0x7e41854055802a 0x226202fc1e910c2 0x18e005888d1912)) (q (w 0x258c5f38c8913d9 0x24844a1805f00c6 0x36a400f800b0f7a 0xcdc6ad859f0b4a) (w 0x9400a857700aa 0x26e402a405f8072 0x242a02ac0250002 0x158c2c289750b8a))) (q (q (w 0x10da031c0150016 0x27a41a3847301f6 0x72c31984c90946 0x54005805700c6) (w 0x5400583b280c7 0x3532035c0250072 0x6dc1d08b111582 0xe400a800b0d62)) (q (w 0x1a444ac806b007a 0x17c03187bd0e62 0xf601c802500aa 0x2c01e844900b9) (w 0x1fba01ec025002a 0x21cc4dc880f0326 0x3fc45e40558002 0x7c00a800b111a)))) (q (q (q (w 0x18e3b2807080bb 0x1f0c3ef87db00dd 0x1a444ac86150e0e 0x15bc22e821080d7) (w 0x1ff42a683b70ee6 0x53c081880104c2 0x1ac041873d138e 0x256400a85f900c6)) (q (w 0x1cc442587770d22 0x7c3de8943107a 0xedc6a986cc80d7 0x2c4402084910c32) (w 0x1743de894300d6 0x7c348895900aa 0x11ca020c65d002a 0x16c6a6406b843a))) (q (q (w 0x20c03580cb1622 0x174020804900f6 0x256402a865d0016 0x10600a801f0d22) (w 0x25b202ec00b1169 0x17c67e806300ae 0x1ac02b8dd880c7 0x1241b380830242)) (q (w 0x104224805d00c6 0x2c348895900aa 0x7c012805f0072 0x3d4439401f807a) (w 0x16ec08480150002 0xf600f8039002a 0xf401c804d0029 0x77a00fc01f004a))))) (q (q (q (q (w 0x247c05c81e9108a 0x1b6c59483b70d02 0x14c5d183370e9a 0xe4000866b0322) (w 0x2c0e786970692 0x31a012c015003e 0xe400f80070016 0x52005c015004a)) (q (w 0x23dc0ea40258d2e 0xd340d784891622 0x20ac2638295066e 0x64433580250016) (w 0x540008039003e 0x2e2308df28003 0x240a00ac3410001 0x200fc9070636))) (q (q (w 0xabc00040258cfe 0xf615a80008073 0x2020c3770001 0x57c000404986b2) (w 0x14e0ae8000809b 0x202ac15b0001 0xd6c000405d82ae 0x18e0a9800080bf)) (q (w 0x8ca035c35d0001 0x14ac000406d802a 0x1c61aa800080df 0x2041c1250001) (w 0xd5c00040858476 0x23e15b80008113 0x2048c3530001 0x544cb409586f2)))) (q (q (q (w 0x27611e80008133 0x204fc2470001 0x2d1c00040a59842 0x2be6188000815b) (w 0x2b72058c4670001 0x5458b40b7802a 0x2f670780008173 0x2061c01515d1)) (q (w 0x37fc00040c584c6 0x3961458000818f 0x2074c2190001 0x1f5400040ed851e) (w 0x3c649e800081df 0x2050c0a10001 0xaa400040f38446 0x3de60d800081eb))) (q (q (w 0x207ec2bd0001 0x387c00040ff9c16 0x4260978000820b 0x200ec01d0001) (w 0x1dc000410d99b2 0x326064800080ef 0x2088c1db0001 0x5ac00041139bd6)) (q (w 0x3ae07580008233 0x9da000cbf70001 0x8dc1464015802a 0xcd40f980a08237) (w 0x48e4c980a08243 0x4960fb802f05bd 0x4ae37f8c531345 0x4be2478b791109))))))))) (q (q (q (q (q (q (q (q (w 0x4c612c89711105 0x2372099c5e515a1 0x8b409acad10bca 0x22e20a0c0250277) (w 0x378c46e414389d2 0x28440614149916a 0x1f5c060810b08da 0x1ec70d818b0f56)) (q (w 0x8b402883f903d6 0x236c2b7831b1502 0x1a444ac887b11ba 0x1bc01287bd0ef2) (w 0xccc36b806c80a3 0xae42928a8f048a 0x2fb4027831b0bca 0x235c46e88db0aba))) (q (q (w 0x1d543488959116a 0x218c39986150efa 0x94028806f009f 0x14601288d5034a) (w 0x2be42d684f30c61 0x15bc320846504ca 0x236c3eb894516f2 0x1c44470883f11ae)) (q (w 0x250c30a87990d22 0x2ffa036c0930f7a 0x142060c1110506 0x9443d802500da) (w 0x198c3d5406d80de 0xd417682ef123e 0x236c2b7804b061e 0x1440368025020a)))) (q (q (q (w 0x2354037802510f6 0x1440498969004a 0x5442f48af8806b 0x235c46d8b790ade) (w 0x21ec45a88e1107e 0x18543aa86910e22 0xd401287bd1286 0x1b601288d500de)) (q (w 0x5410881470ee5 0x6e41db856f0762 0x20fc46d8d770dd6 0x250c3a3887b116a) (w 0x61426f88d70f7a 0x56431869112b2 0x19cc50a86571b59 0x12c187892d00b2))) (q (q (w 0x19742fc88db002a 0x1b446a811100de 0x10b401a8051004a 0x4b40864015804a) (w 0xebc1fb4035812e 0x9401a88d48097 0xa6c1cb4035802a 0x15bc2d3810705a6)) (q (w 0x22d447088db1bc6 0x1eec3c787bd1286 0x2312028c1a901e2 0x2e45a87d70016) (w 0xb4c0958ac50161 0x2c001c1090006 0x762005c12d008a 0x2a02cc05d00c6))))) (q (q (q (q (w 0x144470804512d2 0x235401a8015004a 0x2c12005c06f004a 0xfe411684510096) (w 0x2cc540831b1c36 0x21a201ac8db0ade 0x214155806b04ae 0x31414680a90162)) (q (w 0x11604b81211c36 0x1ef43be87790069 0x31201ac0f10c2a 0x1144b4404b9c36) (w 0x16c4bf4051800e 0x4e5888e1b0026 0x1b61d38475022d 0xcc400d84751459))) (q (q (w 0x484582837b0b8e 0x2ce064801b961e 0x48404181ff0d35 0x443da844e8187) (w 0x25c05988408023 0x840368dac8167 0x1b609080b302da 0xd2008c56f0021)) (q (w 0xa5c420406d80da 0xed40138083133a 0x114c1d684fd18aa 0x9e00980970242) (w 0x3ec0818b2f0ff1 0x1ec58787ab0226 0x25c46280270022 0x1ef44a186150eaa)))) (q (q (q (w 0x14446d806d006a 0x235401280150016 0x4640644011804a 0x9402740278106) (w 0x158421840358022 0x3424485f300ea 0x1034420816d0042 0x125c3eb8b1101fa)) (q (w 0x860018121116a 0x13d427c819f0421 0x15bc2ae83b7070a 0x22d441f88db118a) (w 0x1ef44a186150eaa 0x17e432e802111ae 0x540058025006a 0x9421688d50022))) (q (q (w 0x352c0c6400b80de 0x1132008c8630d4a 0x129c0b286bf07e2 0x8b409980ce802b) (w 0x1ca2010c0250192 0x21ea01ac18519fe 0x9f400f804f928a 0x8b40128021024a)) (q (w 0x8040dd401f810a 0x2c00f847f027a 0x321c10f89a2803f 0x1d6432c405197fe) (w 0xc3c1af803d05d2 0x24842528d1101c6 0x9f456286fb0722 0x185438380850106)))))) (q (q (q (q (q (w 0x12442ff8d4c80db 0x321c02885c91b16 0x21ea03ac00b17fe 0x6146c98ce90f82) (w 0x9f4588806d0722 0x20c064802100ea 0x218c35286150e0e 0x4aa00fc025003e)) (q (w 0x1ebc3634021810a 0x1c1c37d83910aee 0x13c46bb40758c2a 0x94403d8029031a) (w 0x4ec03a827d00a2 0x20c43186a5003e 0xfba00fc00b004a 0x9f40274029805e))) (q (q (w 0x4c40f485c3005f 0xd7c035829b1412 0x1bdc4a1878f025e 0x1a443de87bb0e0e) (w 0x7c08680250c2a 0x173c5078a42809f 0x13c01780c080eb 0x7e012801f021a)) (q (w 0x1ba017cd770f55 0x36417e401f803e 0x19540b08c92809f 0x17c00f40b380ae) (w 0x222424788848207 0x4140148b68820f 0x7c0a287e30053 0x13ba084c0250206)))) (q (q (q (w 0x37c4a2410b8c6a 0x1d0403d80b30e4e 0x231c0c5818501f6 0x51400584df10f6) (w 0x218c3528103003e 0x582059c0250212 0x2b143a082070aee 0x32c582897f0e4a)) (q (w 0x2c463818b00f6 0x2cc43186a5028a 0x7c08180250212 0x218c35284de803f) (w 0x262409d40b3830a 0x2c00f80250322 0xa470d80b48197 0x2c00f80250196))) (q (q (w 0xac46d40b580de 0x9405a834901b6 0x2c00f868f021a 0xae02a8824803f) (w 0xe2a00fc01f00dd 0xbc3d588f901f6 0x7c0a0802900f6 0x133c2d74055804a)) (q (w 0x2d647584c91562 0xe8c48583ed115d 0x2d605a85850ac6 0xc4418a80b9071d) (w 0x8b44bf826f04fa 0x43c023807b026a 0x1c4443d80b3005e 0x2d446b81850d22))))) (q (q (q (q (w 0x94005801f00aa 0x38c00a8da080ab 0x80425280c90112 0x1ac16e813e816b) (w 0x12e406a800d01a2 0x1ec0fc84ef099a 0xa600580b50052 0xa428c8caf09dd)) (q (w 0xe7c136803f0076 0x23e42b1856912a2 0x24c0828111004a 0x7c005847f0bf6) (w 0x29ac205402980aa 0x24b4521837f0f62 0x41401fc02508fe 0xa402a800b003e))) (q (q (w 0xa0c01082888053 0x133c33787870c1e 0x16143ae8a150922 0x19e43fc4021925a) (w 0x83414683930cae 0xcf2049cac50c1e 0x2b1430785c71b1a 0x2d608880c1160a)) (q (w 0x7a43fc83171a15 0x31e42a189a31b1a 0x2c0e580b50126 0x24e34886f70222) (w 0x22d42d28b4d0795 0x158c01d890b1622 0x250c43186a50126 0xbc03d887b0f7a)))) (q (q (q (w 0x9402a8021030a 0x86014800b003e 0x1ba014cb2111b9 0x6441b640218042) (w 0x7c010868f0077 0xc1200fc06f0016 0x150c04e81f30226 0x2dbc490830f04fa)) (q (w 0x25c1af8041012a 0x5407380dc8043 0x23e40f981ff067e 0x1bc13f80c7023e) (w 0x324042800b01ae 0x2b200ac01f012e 0x1ec0ff818d01f6 0x22406480150152))) (q (q (w 0x218c3528025010a 0xe4200ac01f012e 0x44c04e827d0e02 0x35c00a810d00d6) (w 0x9404b800b0042 0x5600f86910e22 0x1382010c14100dd 0x2dbc1878329196e)) (q (w 0x62202ac06b06be 0xc0408d82530806 0x44c15f809d161e 0x154c02a8039011e) (w 0x43400f80970016 0xc1c032897e8127 0x2dbc490830f04fa 0x218c352806b06be))))))) (q (q (q (q (q (q (w 0xc9c05b895a80cb 0x90c1fc82cb1c12 0x46c34a89210722 0x10c04e8b0f04fa) (w 0x235c03280390226 0x54010810d0126 0x1bc04b86910e22 0x2a200ac025003e)) (q (w 0x21406480c30176 0x10e00f806f012e 0x13ac17f844504f5 0x158c33b865709de) (w 0x10ac2e6890505fa 0x1bc05d88f90b5e 0x25414c40938242 0x5c07c40ad81da))) (q (q (w 0x6dc0e483311856 0x3ec597830d01ca 0x25c054807b031a 0x2b403788630d4a) (w 0x24c022804300d6 0x5409080250016 0x11f404e4017803e 0x10c090806b002e)) (q (w 0x940058093008a 0x264a00bc01f002a 0x5c04782bf05f6 0x7c03780150086) (w 0x560058037004a 0x2c13f81ff0279 0x7c04b80850226 0x2f6c1008618802f)))) (q (q (q (w 0x25c04280170152 0x2c23f83a9003e 0x5c4a68074802f 0x2c23f801f004a) (w 0x12940b680a8802f 0x20c04280c90186 0x10e00f8121012e 0x15a413681131b95)) (q (w 0x11fc04b88f90036 0x2c00c80430026 0x2a009c01f00de 0x8c200cc06f007e) (w 0x4c00c8b0f08f6 0x2c00a847f002e 0x3ec1914013803e 0x56182830d061e))) (q (q (w 0x10da00bcd750391 0xca42708031023a 0xc0421b4019861e 0x2d3c13e85c31aea) (w 0x1c02a808f0032 0x2c200cc06f021a 0x44a00dc033040a 0x6c07e85c31aea)) (q (w 0x250c00c81488037 0x94010806f0f7a 0x7c009800b0aa6 0x19cc17289308033) (w 0x1a445b78015061e 0xec005403186be 0x1bc018806a8077 0xbec2a78b4e8063))))) (q (q (q (q (w 0xec0188123061e 0x7c00c802100de 0x7cc1068c868033 0x5434840218106) (w 0x114c5768616802b 0xc03d88b51742 0xe4162811300a2 0x2140128021002a)) (q (w 0x1bc347822d0106 0x4c00f800b0032 0x248413e8c588007 0x148c49b401586be) (w 0x114c19583a30736 0x178c03d88b51742 0x93c03f897f086e 0x3d41628d750602))) (q (q (w 0x540358039011e 0xc086894d004a 0x64037868f0026 0x72a001c01f0016) (w 0x33430b82e90cae 0xcc40508307041a 0x129402d808900e2 0x4840058083004e)) (q (w 0x1a3c0324013803e 0xc009801f0016 0x2f7c04640158032 0x75c13385f30c16) (w 0xbec1d2897f0cee 0xb1405880911aea 0x5401c808f01ea 0x6400181210026)))) (q (q (q (w 0x2e4a001c01f0016 0x17c001401584fa 0x9f457f897e8033 0x8643186a51242) (w 0x9e18681a7013d 0x38541d789d31c11 0x3c40e4806100ba 0x7a4086801f012e)) (q (w 0xc1c00a897e8063 0x231c0c580fb00f6 0x640018145002b 0x1a4438888630d4a) (w 0x5c013403f803e 0x65c166806300ba 0x218c3528003007e 0x1c0104017803e))) (q (q (w 0xafc08980310556 0x640018145012e 0x5c04787bd1286 0x1ec5824021803e) (w 0x35d443186a50316 0x13421b81488063 0x231c07d80310226 0x1ef44a18019028a)) (q (w 0x5c0108003011e 0xac0a44017803e 0x250c0108017000e 0x1bc001800b0f7a) (w 0x218c3528014802f 0xc0a286910e22 0x7c00c80170d1e 0xb1412440158016)))))) (q (q (q (q (q (w 0x5c00a8039011e 0x56001801f0032 0x1bc00a803b007d 0x5c0248002802f) (w 0xdec19885c6802f 0x62c07d807b060e 0x218c3528027118e 0x4c0248121028a)) (q (w 0xc00a80170d1e 0x32d2001c01f0016 0x218c3a3818515aa 0x336c0ff85a28017) (w 0x15c44e7800b075e 0x2382005c003004a 0xdd4083801396f2 0x301417b4015859a))) (q (q (w 0x35c67f824d006a 0x1c4437b80151372 0x273c43186910e8e 0x2c01285710006) (w 0x2e037800b006e 0x15c400182210191 0x1a443888012802b 0x10f407b401390f6)) (q (w 0xbd42d2807b0cce 0x5e0128003015e 0xb1c0e2864b070d 0x7a40fa85c712e2) (w 0x237c0d183af002e 0x6040f8855f0a0a 0x1ccc2b880030286 0x1a4437b871110c6)))) (q (q (q (w 0x9430a87990efa 0x9446e89450632 0x21ec0c2801311c2 0x20c01288d50252) (w 0x4e0058863131e 0x1f5c02b8a7b0599 0x1a443888319072a 0x33c012887b11c2)) (q (w 0x2dca009c0150026 0x9460088e103d2 0x4c00383490cd6 0x1a4437b8015000a) (w 0x1bc00580030ae2 0x2dbc18c810c800b 0x25402085c68017 0x4c0cb82cc8027))) (q (q (w 0xb3c08385d10016 0x1ac05e806f06be 0x2012005c003000a 0x15c44e78185021e) (w 0xb3c2e881e910f6 0x2c14d8003004a 0x21ea00ac571000a 0x1a4437b810d12e2)) (q (w 0x15c400185d103d2 0x5e012800b0536 0xb0458280331b15 0x5c0ee81f5047e) (w 0x140058003002a 0x7fc66d400580de 0x336a005c3cd1236 0x324200ac9a30b2a))))) (q (q (q (q (w 0x2ffc30b801503fe 0x2b5407040178106 0x107c577839b030a 0x11342058423074e) (w 0x80410680af0c1e 0x1c4005801704fa 0x1294042802500b6 0xc0c064808305a2)) (q (w 0x6600180050ae2 0x29e200fc25510f5 0x20c30a806d0f32 0x15c400182710192) (w 0x238400283190c82 0x2c6a010c02510f6 0x238443d83191942 0x2bf40108acd0b4a))) (q (q (w 0x14001802500b6 0x9ca00cc0190ae2 0x1400c8021804a 0x9e3ee80028033) (w 0x7e086835f003d 0x43c13e84211609 0xd7c07780ed0026 0x1ac012801e8057)) (q (w 0x294277401f8032 0x7a42e1403194de 0x251437b827d05e6 0x21ec47083190d22) (w 0x6400f80250536 0x1603780050042 0x79c463401980be 0x1a441c9887a803f)))) (q (q (q (w 0x36406984ee8043 0x140a280b30492 0x2382019c0250032 0xcc13e887b128a) (w 0x1342d04033804a 0x43c2c98a8500a6 0x8841a481450132 0x19ac00280030ae2)) (q (w 0x18c12440358066 0x1a3c34b86db1622 0x640028033006a 0x373c4ef400580de) (w 0x2f40ba8269044e 0x234a00cc003000a 0x1d0c3ce87291636 0x9f41c887070e16))) (q (q (w 0x9402d8697002e 0x300408a830f042e 0x76411c827f01f6 0x169407f83af005a) (w 0x166c21484a50162 0x20c04285711532 0xc002801902ea 0x3ec18787ac802f)) (q (w 0x2c4414882390d2e 0x170c07a807b04fa 0x640ba801715ea 0x160378003000a) (w 0x5433b84b70679 0x140128083158e 0x12ca00ac5710006 0xf417480dd0cae)))))))) (q (q (q (q (q (w 0x33fc25b80e3002f 0x5403d87ab01f6 0x129403880250016 0x20c0018571158e) (w 0xb9c339400b800a 0x2b1c25284f1002e 0x1c401280830ae2 0x146c28003000a)) (q (w 0xa0449040158006 0x4e43b981d303a2 0x237445a8087032a 0x11c17b88d7062a) (w 0x1eac37b877d038a 0x185443d80a7118e 0xb1c32e85890d22 0x3ec0058025017e))) (q (q (w 0xc2b88ac7094a 0x7a400a80050106 0x1a44548887a802b 0x2f3c2ca833c8033) (w 0xc3c25b8019030a 0x9404281e9002a 0x20c0018571158e 0x28c0084015800a)) (q (w 0x2b1c252867305ce 0x1401280830ae2 0x4200cc07b0006 0x9404280191a22) (w 0x12dc008401980f6 0x300403d809b0032 0x9400580151346 0x142b880c9010a)))) (q (q (q (w 0x2952005c0830006 0x49c32b808d0332 0x39c01e801705d2 0x2dac0be840a8023) (w 0x49c05580dd089a 0x39c00884b714aa 0x460388025007a 0x1e9c339863f0051)) (q (w 0x2d240128c190c2a 0x11345eb8562802b 0x18543be860908a6 0x940088015019e) (w 0x2b1c25280c9010a 0x16945b3827d0106 0x1f742b8820d0b36 0xc0058201000a))) (q (q (w 0x1df46dd88dc8023 0x5613e861511aa 0x295401081b509c1 0x1df430484530ad2) (w 0x33c2a9827d0c2a 0x446008025002a 0x2c106859b0b4a 0x15c456384a50192)) (q (w 0x2e0418003000a 0x18543be848b11b9 0x166c012827d0b4a 0x15c400181fd05ae) (w 0x345432b8ae08023 0x25a407380410996 0xdc41486db052a 0x64401e8003000a))))) (q (q (w 0x235402b8592802b 0x2c03b8025034a 0x2b1c25280110192 0x20c00180050ae2) (w 0x2c3c0eb400b80be 0xb3c0008dad00f2 0xc012800b017a 0x5e16a86728023)) (w 0xb3c015806b144a 0xb8c26c4019817a 0x1ac16c84d88043 0x8632b85410042)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,6936795525814429106322),(1,230),(2,248),(3,1761313),(5,131953610547315),(6,98967590600851),(7,8523350638984000815243),(8,594273787483573164446768480371),(9,103915124482205),(10,8338860665955721306145),(11,136905573703859),(12,338959622603479732599316836144319356919840),(13,100617327820945),(14,127005875159187),(15,8523377664432269426714),(16,5050874654341182213754149628248218),(17,75264487721589223304855667),(18,219),(19,1761487),(23,981902378725015566),(24,532371043121660994958738538611),(27,15101190177),(32,12685058205),(36,1466523),(37,13892952209),(39,1103501769634439283),(43,15100780689),(44,99516339675270),(52,123709487775768),(53,103366039781530),(55,114),(57,1396163716932059174),(60,12684992654),(62,136904767307808),(64,75264524642103917632733299),(69,9731956875),(72,1548467),(74,12684992669),(76,10537361542),(78,13892976779),(80,136901547188390),(82,6936795525814429106327),(86,1080967825693319312),(94,227),(97,136901479981199),(98,11611021454),(116,136905372786857),(117,6678442016945235763340),(118,103915661361309),(120,1966192),(121,136901480046743),(127,1049439330035351702),(133,4868335443788469519644026452705395),(141,98967590617230),(144,16711606441),(155,136905372786865),(177,8855446081557708374048),(179,10470228001),(186,15503646887),(194,14362787926),(197,157232310468622),(213,8264952087524081336353),(235,95117554827398),(236,99515601338502),(239,1008886590141939745),(254,15503515783),(277,1121528813870252205),(292,96768433021074),(317,101716906524814),(329,1040455771018838151),(330,15033630753),(351,932343540566245522),(359,127008761004201),(400,1121528813870399659),(420,704545),(439,61146921975065661993044060364001869858),(445,132502762373262),(460,252227969559511054),(495,75264524642109966758838415),(532,127008761233591),(579,8043591158639566749851),(585,136903225057395),(605,981902380672106611),(644,9187564043223227007144),(696,1859699),(713,14631010337),(737,11812552870),(739,98967590600871),(776,123705595461665),(778,413),(794,594279228978066643760893263987),(840,432),(850,3514655),(865,43432856993809),(877,15033663521),(891,3547447),(904,3547457),(937,1288077325875019802),(981,2147663886),(982,252227969559478286),(1006,15503909071),(1023,11878760480),(1073,428),(1084,1080987069696835665),(1123,2147696662),(1168,4026925088),(1204,15033565217),(1207,1013423728900579470),(1215,11812552846),(1230,16174686381),(1237,113260167282749),(1277,981898531508961418),(1309,1121528813870096557),(1335,950359589014364275),(1409,127008760782983),(1410,11409866894),(1411,270242368068960270),(1415,13892706443),(1417,127558852821175),(1439,75264524642109967228846280),(1445,4169432579003828797472),(1447,3758489632),(1459,127008761258150),(1511,118210788909194),(1535,132506721845420),(1536,8523413693231168536710),(1541,136905573703833),(1547,1121530463137620135),(1548,123159933321309),(1572,1103505618394939548),(1585,11806997156854105505824),(1622,136901882740917),(1658,14430126103),(1730,1121523314164433063),(1755,465519862336850895076083253388),(1770,1711499814426607676),(1805,13892722831),(1806,13892812833)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2456446 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (w 0x195c0108c1712dd 0x2c1400c8299001e 0x7840ec809d161e 0x1f740c284bb0022) (w 0xc00280bd059e 0xba007c0250016 0x165403e401180f6 0x25fa00ccb0513f6)) (q (w 0x4400c40218022 0x14013802104fa 0x24012800b0006 0xb74656400f801e) (w 0xd7c3ff80ec8023 0x1cc43d40018002 0x7a434886f70033 0x29bc27781851802))) (q (q (w 0x25403580a50536 0x15c41678001001a 0x3c012800b0006 0x1e9c1af8dd48003) (w 0x1aa013cc190c2a 0x401380298062 0x1eaa013c0250016 0x22c03d863519ea)) (q (w 0xae1c081d700f2 0xe345e7830f1b09 0x24006825b0b86 0x15c4167835f0056) (w 0x1434887110006 0x9400580270052 0x82000c001001e 0x30042e3806b04b6)))) (q (q (q (w 0xb3c00780250002 0x2600580030ae2 0x24006c29b0031 0x1bdc0c28c0103d2) (w 0xc2b886910002 0x5a000c00f004a 0x4008806b05b6 0x7a000c00b000a)) (q (w 0xc01287dd0092 0xdba004c001028a 0xc4436185e50f8e 0x318c4908b4f1356) (w 0x1ec4bf80c504fa 0x218c35282430316 0x18543be86910e22 0xb3c04c848710f6))) (q (q (w 0xc32e85890ae2 0x40128009028a 0x58a007c0050016 0x13c60540119832) (w 0x40400884ef00d2 0x6140a288c701f6 0x21ec43186a50ea6 0x940078059028a)) (q (w 0x600280010012 0x7f458280bd1605 0x12c70d811a8013 0x3c01b8968801f) (w 0x36006806a801f 0x1a4437b81e90026 0x3c60085930692 0x1c2b882cf004a))))) (q (q (q (q (w 0xc00580090002 0x9404c8592801f 0x2c0048001001e 0x19c075400f8006) (w 0x38740ef829512d2 0x460c88015006e 0x941a480410019 0x1c0088c0103d2)) (q (w 0x1bdc2c980030ae2 0x400780250d22 0x1e001800b0012 0x59c19c8c490ce5) (w 0x1c01280590db6 0x240008191001e 0x1bc00180050016 0x29406982488003))) (q (q (w 0x124c1ef8b3f0102 0x8ac51d899d06f6 0x15c419080e90a12 0x2ffa003c00300de) (w 0x16ec00381e1026e 0x600180050002 0x36dc1ea810b0379 0x6c04882bf04ba)) (q (w 0xcdc00e830d01fe 0x945b384290526 0x1bc2e185711626 0x284198827b0186) (w 0x4001800502ea 0x15c0d58b06800f 0x1ac1af8095015a 0xcdc00380fb01e6)))) (q (q (q (w 0x4842e1827d00f6 0x284198827b0186 0x4001800502ea 0x2d2c0118878800f) (w 0xc3400d82bf036e 0x59c3d680fb003a 0x15c458985a5000e 0x1ec19b830f00de)) (q (w 0x9ec06185c304fa 0x5d400280a10662 0x1e00080f10006 0xa52004c07b0731) (w 0xcdc18780090c22 0x51406185c304fa 0x284198827b000e 0xc0008175000a))) (q (q (w 0x240b383988013 0xcdc1878007028a 0x30c2e1827d00f6 0x14050833104f6) (w 0x1e001800102ea 0x170c003899d0a11 0x284198827b0186 0x1400081750242)) (w 0x6 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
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
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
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
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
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
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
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
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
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
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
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
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h15 h23 h31 h32 h45 h53 h55 h59 h61 h62 h79 h95 h96 h97 h108 h117 h119 h125 h126 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u64 := (R u63 (R u62 (R u32 Z3268 32) 62) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2456446 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3934,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z963,Z1880,Z2878⟩,⟨⟨Z307,Z4043,Z307,Z307⟩,(R u32 Z1197 32),Z2046,(R (R u125 (R Z3175 u117 117) 125) u126 126)⟩,⟨⟨(R u15 Z518 15),Z4155,(R u15 Z518 15),(R u15 Z518 15)⟩,Z1381,Z2232,Z3595⟩,⟨(R u15 Z729 15),(R (R Z1552 u96 96) u126 126),(R u98 (R u82 Z2577 82) 98),Z3828⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3955,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z1007 82),(R u98 Z1937 98),Z2921⟩,⟨⟨Z377,Z4079,Z377,Z377⟩,Z1247,(R Z2089 u45 45),Z3333⟩,⟨Z558,(R u32 Z1407 32),(R Z2324 u111 111),Z3642⟩,⟨(R u32 (R u15 Z785 15) 32),(R u98 Z1735 98),(R (R Z2645 u119 119) u123 123),Z3864⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z3998 u45 45),(R Z191 u66 66),(R Z191 u66 66)⟩,(R Z1074 u117 117),Z1985,(R u62 Z2966 62)⟩,⟨⟨(R u1 Z417 1),Z4111,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1285,(R u34 Z2122 34),Z3465⟩,⟨(R Z616 u108 108),Z1447,(R Z2378 u126 126),Z3706⟩,⟨(R u18 (R u1 Z833 1) 18),Z1769,Z2681,Z3886⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4023 u23 23),(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1119 82),Z2020,Z3087⟩,⟨⟨Z486,(R Z4131 u45 45),Z486,Z486⟩,(R u82 Z1329 82),(R Z2191 u59 59),Z3547⟩,⟨(R Z666 u79 79),(R u32 Z1501 32),Z2476,Z3773⟩,⟨(R u82 Z910 82),(R u34 Z1802 34),(R (R (R u53 Z2726 53) u55 55) u61 61),Z3914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3941,(R u65 Z28 65),(R u65 Z28 65)⟩,Z969,(R (R Z1901 u97 97) u117 117),(R (R Z2884 u55 55) u64 64)⟩,⟨⟨(R Z323 u23 23),Z4048,(R Z323 u23 23),(R Z323 u23 23)⟩,(R Z1205 u23 23),Z2053,(R (R u62 (R Z3198 u61 61) 62) u64 64)⟩,⟨⟨(R u15 Z525 15),Z4165,(R u15 Z525 15),(R u15 Z525 15)⟩,(R Z1391 u123 123),Z2239,Z3615⟩,⟨(R (R u15 Z747 15) u31 31),(R u32 Z1623 32),Z2594,Z3832⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3981 u23 23),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1012 82),(R u98 Z1944 98),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z392,Z4088,Z392,Z392⟩,Z1256,Z2097,Z3341⟩,⟨(R Z563 u79 79),(R u32 Z1413 32),(R u62 Z2343 62),Z3661⟩,⟨(R u32 Z793 32),(R u98 Z1740 98),Z2653,Z3874⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4005,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 Z1083 18),(R (R Z2005 u111 111) u119 119),(R u62 Z2972 62)⟩,⟨⟨(R u1 Z424 1),Z4116,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u18 Z1290 18),(R u34 Z2132 34),Z3491⟩,⟨(R u15 Z620 15),Z1464,(R u63 Z2390 63),Z3724⟩,⟨(R u82 (R u65 Z859 65) 82),Z1780,Z2692,Z3899⟩⟩,⟨⟨⟨Z276,(R Z4027 u23 23),Z276,Z276⟩,Z1156,Z2028,(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z492,Z4137,Z492,Z492⟩,Z1337,Z2211,Z3561⟩,⟨Z671,Z1506,(R (R (R Z2486 u108 108) u111 111) u128 128),Z3789⟩,⟨Z917,Z1824,(R u53 Z2757 53),Z3920⟩⟩⟩,⟨⟨⟨⟨Z88,Z3945,Z88,Z88⟩,(R u18 Z974 18),(R u34 Z1906 34),(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z333,(R Z4055 u45 45),Z333,Z333⟩,Z1215,Z2057,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨Z532,(R u32 Z1395 32),Z2243,Z3619⟩,⟨Z777,(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R Z2620 u55 55) u59 59),Z3841⟩⟩,⟨⟨⟨(R Z162 u2 2),Z3985,(R Z162 u2 2),(R Z162 u2 2)⟩,(R u53 Z1043 53),Z1955,(R u125 Z2944 125)⟩,⟨⟨Z399,Z4099,Z399,Z399⟩,Z1264,Z2106,Z3424⟩,⟨Z594,Z1424,Z2356,Z3684⟩,⟨Z816,Z1751,Z2664,Z3878⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4011,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u18 Z1094 18),(R (R Z2010 u111 111) u119 119),Z2994⟩,⟨⟨(R u65 Z441 65),Z4121,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u18 Z1306 18),(R u98 Z2152 98),Z3498⟩,⟨(R Z643 u45 45),(R (R Z1473 u31 31) u61 61),(R u63 (R u15 Z2402 15) 63),Z3749⟩,⟨(R u18 Z890 18),Z1791,Z2699,Z3904⟩⟩,⟨⟨⟨Z287,(R Z4032 u23 23),Z287,Z287⟩,(R Z1176 u95 95),Z2037,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z504,Z4142,Z504,Z504⟩,Z1349,(R (R (R Z2221 u108 108) u111 111) u123 123),Z3575⟩,⟨Z715,(R u62 (R u32 Z1513 32) 62),Z2512,Z3799⟩,⟨(R Z940 u23 23),(R u98 Z1837 98),(R u62 Z2768 62),Z3924⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z3951 u45 45),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z997 82),(R u34 Z1918 34),(R (R Z2910 u119 119) u128 128)⟩,⟨⟨(R Z347 u79 79),Z4059,(R Z347 u79 79),(R Z347 u79 79)⟩,(R Z1234 u96 96),Z2064,Z3321⟩,⟨Z546,(R u32 Z1401 32),Z2309,Z3635⟩,⟨(R u15 Z781 15),(R u34 (R u1 Z1669 1) 34),(R (R Z2641 u119 119) u123 123),Z3858⟩⟩,⟨⟨⟨Z185,Z3994,Z185,Z185⟩,Z1057,(R Z1979 u55 55),(R u125 Z2956 125)⟩,⟨⟨Z403,Z4106,Z403,Z403⟩,Z1274,(R Z2115 u97 97),Z3460⟩,⟨Z612,Z1436,Z2364,Z3696⟩,⟨(R (R Z826 u79 79) u96 96),Z1764,Z2673,Z3882⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4017 u23 23),(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1109 82),Z2016,(R Z3012 u126 126)⟩,⟨⟨(R u65 Z450 65),(R Z4126 u45 45),(R u65 Z450 65),(R u65 Z450 65)⟩,(R u82 Z1322 82),(R Z2166 u108 108),Z3521⟩,⟨Z653,(R u125 Z1492 125),(R Z2456 u64 64),Z3760⟩,⟨(R u82 Z903 82),(R Z1796 u97 97),(R u53 Z2719 53),Z3909⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4039,(R Z299 u66 66),(R Z299 u66 66)⟩,(R (R Z1180 u95 95) u119 119),Z2042,(R (R Z3123 u108 108) u128 128)⟩,⟨⟨(R Z511 u66 66),Z4148,(R Z511 u66 66),(R Z511 u66 66)⟩,(R (R Z1367 u31 31) u59 59),Z2228,Z3582⟩,⟨Z720,Z1534,(R u34 (R u18 Z2551 18) 34),Z3806⟩,⟨Z952,Z1852,Z2859,(R Z3930 u45 45)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3936,(R u65 Z24 65),(R u65 Z24 65)⟩,Z964,Z1882,(R (R Z2880 u55 55) u64 64)⟩,⟨⟨(R u15 Z309 15),Z4044,(R u15 Z309 15),(R u15 Z309 15)⟩,(R u32 Z1199 32),Z2047,(R u62 Z3194 62)⟩,⟨⟨(R u15 Z519 15),Z4156,(R u15 Z519 15),(R u15 Z519 15)⟩,(R Z1388 u95 95),Z2233,Z3596⟩,⟨(R u15 Z735 15),(R u32 Z1617 32),(R u98 (R u82 Z2583 82) 98),Z3829⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3957,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1009 82),(R u98 Z1938 98),Z2922⟩,⟨⟨Z384,Z4081,Z384,Z384⟩,Z1248,Z2091,Z3335⟩,⟨(R Z559 u79 79),Z1410,Z2329,Z3644⟩,⟨(R u15 Z786 15),(R u98 Z1736 98),(R (R Z2646 u119 119) u123 123),Z3866⟩⟩,⟨⟨⟨Z194,Z3999,Z194,Z194⟩,Z1076,Z1988,Z2968⟩,⟨⟨(R u1 Z420 1),Z4112,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1286,(R u34 Z2125 34),Z3467⟩,⟨(R Z617 u108 108),Z1452,(R Z2379 u126 126),Z3716⟩,⟨(R u18 (R u1 Z836 1) 18),Z1770,Z2682,Z3895⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z4024 u23 23) u45 45),(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1120 82),Z2021,Z3091⟩,⟨⟨Z488,Z4133,Z488,Z488⟩,(R u82 Z1331 82),(R Z2193 u59 59),Z3553⟩,⟨(R Z667 u79 79),(R u32 Z1502 32),(R (R (R Z2482 u108 108) u111 111) u128 128),Z3784⟩,⟨(R u82 Z912 82),(R u34 Z1810 34),Z2753,Z3915⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3942,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z971 18),(R (R Z1903 u97 97) u117 117),Z2897⟩,⟨⟨Z329,Z4051,Z329,Z329⟩,Z1211,Z2054,(R (R u62 (R Z3199 u61 61) 62) u64 64)⟩,⟨(R u15 Z529 15),(R (R Z1392 u95 95) u123 123),Z2240,Z3616⟩,⟨(R (R u15 Z748 15) u31 31),(R (R u32 (R Z1628 u31 31) 32) u64 64),(R (R Z2615 u55 55) u59 59),Z3833⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3982 u23 23),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1021,(R u98 Z1948 98),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z395,Z4091,Z395,Z395⟩,Z1259,Z2100,Z3351⟩,⟨(R Z564 u79 79),Z1414,Z2344,Z3665⟩,⟨(R u32 Z796 32),(R u98 Z1742 98),Z2654,Z3875⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4006,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z1087 18),(R Z2007 u119 119),(R u62 Z2977 62)⟩,⟨⟨(R u1 Z426 1),Z4117,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u18 Z1299 18),(R u34 Z2134 34),Z3493⟩,⟨(R u15 Z621 15),(R (R Z1469 u31 31) u61 61),(R u63 (R u15 Z2392 15) 63),Z3726⟩,⟨(R u82 (R u65 Z862 65) 82),Z1781,Z2693,(R Z3900 u23 23)⟩⟩,⟨⟨⟨Z277,(R Z4028 u23 23),Z277,Z277⟩,Z1158,Z2029,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z497,Z4138,Z497,Z497⟩,Z1341,(R (R (R Z2217 u108 108) u111 111) u123 123),Z3563⟩,⟨Z679,(R u62 Z1507 62),(R (R Z2487 u108 108) u128 128),Z3792⟩,⟨Z926,(R u98 Z1826 98),(R u62 (R u53 Z2761 53) 62),Z3921⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3947,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u18 Z981 18),(R u34 Z1910 34),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z336,Z4056,Z336,Z336⟩,Z1218,Z2059,Z3317⟩,⟨Z536,Z1398,Z2247,Z3620⟩,⟨(R u15 Z778 15),(R u34 (R u1 Z1663 1) 34),Z2623,Z3848⟩⟩,⟨⟨⟨Z172,Z3986,Z172,Z172⟩,(R Z1044 u23 23),Z1958,Z2946⟩,⟨⟨Z400,Z4103,Z400,Z400⟩,Z1265,(R Z2111 u97 97),Z3445⟩,⟨Z597,Z1428,Z2357,Z3686⟩,⟨Z818,Z1752,Z2665,Z3879⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4012,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 Z1103 82),Z2011,Z2995⟩,⟨⟨(R u65 Z443 65),Z4122,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1311,(R u98 Z2160 98),Z3503⟩,⟨Z650,(R u125 Z1480 125),Z2435,Z3756⟩,⟨(R u18 (R Z900 u2 2) 18),Z1792,(R u53 Z2706 53),Z3906⟩⟩,⟨⟨⟨Z288,Z4034,Z288,Z288⟩,(R (R Z1177 u95 95) u119 119),Z2039,(R (R (R Z3120 u108 108) u123 123) u128 128)⟩,⟨⟨(R Z506 u66 66),Z4145,(R Z506 u66 66),(R Z506 u66 66)⟩,(R (R Z1363 u31 31) u59 59),(R (R Z2222 u111 111) u123 123),Z3577⟩,⟨Z716,(R u62 (R u32 Z1515 32) 62),(R (R Z2537 u97 97) u117 117),Z3800⟩,⟨Z948,(R u98 Z1838 98),Z2795,Z3926⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3952,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z998 82),(R u34 Z1922 34),(R Z2911 u128 128)⟩,⟨⟨(R Z348 u79 79),Z4061,(R Z348 u79 79),(R Z348 u79 79)⟩,Z1235,Z2067,Z3325⟩,⟨Z547,Z1403,(R u125 Z2310 125),Z3637⟩,⟨(R u15 Z782 15),(R u34 Z1719 34),(R (R Z2642 u119 119) u123 123),Z3859⟩⟩,⟨⟨⟨Z186,Z3995,Z186,Z186⟩,Z1063,(R Z1982 u55 55),(R u125 Z2957 125)⟩,⟨⟨Z404,Z4107,Z404,Z404⟩,Z1277,(R Z2116 u97 97),Z3462⟩,⟨(R Z613 u108 108),Z1440,Z2368,Z3697⟩,⟨(R (R Z827 u79 79) u96 96),Z1765,Z2678,Z3883⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4018 u23 23),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1113 82),Z2017,(R Z3016 u126 126)⟩,⟨⟨(R u65 Z452 65),(R Z4127 u45 45),(R u65 Z452 65),(R u65 Z452 65)⟩,(R u82 Z1323 82),Z2170,Z3525⟩,⟨Z654,(R u125 Z1493 125),(R Z2458 u64 64),Z3762⟩,⟨(R u82 Z906 82),Z1799,(R (R (R u53 Z2721 53) u55 55) u61 61),Z3910⟩⟩,⟨⟨⟨Z300,(R Z4040 u45 45),Z300,Z300⟩,(R (R Z1181 u95 95) u119 119),Z2043,(R u127 (R u125 Z3162 125) 127)⟩,⟨⟨Z512,Z4149,Z512,Z512⟩,Z1369,Z2229,Z3589⟩,⟨Z721,(R (R Z1548 u96 96) u126 126),(R u34 (R u18 Z2557 18) 34),Z3823⟩,⟨Z960,(R u53 Z1855 53),Z2871,Z3931⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3937,(R u65 Z25 65),(R u65 Z25 65)⟩,Z966,Z1887,(R (R Z2881 u55 55) u64 64)⟩,⟨⟨(R u15 Z315 15),Z4046,(R u15 Z315 15),(R u15 Z315 15)⟩,(R u32 Z1200 32),Z2051,(R u62 Z3195 62)⟩,⟨⟨Z522,Z4162,Z522,Z522⟩,(R (R Z1389 u95 95) u123 123),Z2235,Z3613⟩,⟨(R u15 Z737 15),(R u32 Z1618 32),(R u98 (R u82 Z2586 82) 98),Z3830⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3958,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1010 82),(R u98 Z1942 98),Z2932⟩,⟨⟨Z387,(R Z4083 u45 45),Z387,Z387⟩,Z1251,Z2093,Z3337⟩,⟨(R Z560 u79 79),(R u32 Z1411 32),(R u62 Z2341 62),Z3651⟩,⟨(R u32 (R u15 Z787 15) 32),(R u98 Z1737 98),Z2647,Z3868⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4000,(R u1 Z199 1),(R u1 Z199 1)⟩,(R u18 Z1077 18),Z1991,Z2969⟩,⟨⟨(R u1 Z421 1),(R Z4114 u45 45),(R u1 Z421 1),(R u1 Z421 1)⟩,Z1287,(R u34 Z2128 34),Z3488⟩,⟨Z618,Z1453,(R Z2380 u126 126),Z3719⟩,⟨(R u18 (R u1 Z838 1) 18),Z1777,Z2690,Z3896⟩⟩,⟨⟨⟨Z244,(R Z4025 u23 23),Z244,Z244⟩,(R u82 Z1121 82),Z2025,(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z489,Z4134,Z489,Z489⟩,(R u82 Z1332 82),(R Z2195 u59 59),Z3559⟩,⟨(R Z668 u79 79),(R u32 Z1503 32),(R (R (R Z2484 u108 108) u111 111) u128 128),Z3786⟩,⟨(R u82 Z914 82),(R u34 Z1811 34),(R u62 (R u53 Z2755 53) 62),Z3916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3943 u23 23),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 Z972 18),(R (R Z1904 u97 97) u117 117),Z2898⟩,⟨⟨Z330,Z4053,Z330,Z330⟩,Z1212,Z2055,(R (R u62 (R Z3200 u61 61) 62) u64 64)⟩,⟨(R u15 Z530 15),(R (R Z1393 u95 95) u123 123),Z2241,Z3617⟩,⟨(R (R u15 Z749 15) u31 31),(R (R u32 (R Z1629 u31 31) 32) u64 64),(R (R Z2616 u55 55) u59 59),Z3835⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3983,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1023,(R u98 Z1949 98),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z397,Z4095,Z397,Z397⟩,Z1260,Z2102,Z3385⟩,⟨Z565,Z1418,(R u62 Z2345 62),Z3670⟩,⟨(R u32 Z797 32),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2655,Z3876⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4009,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z1088 18),(R (R Z2008 u111 111) u119 119),(R u62 Z2978 62)⟩,⟨⟨(R u65 Z434 65),Z4118,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u18 Z1302 18),(R u98 Z2148 98),Z3495⟩,⟨(R u15 Z630 15),(R (R Z1470 u31 31) u61 61),(R u63 Z2399 63),Z3745⟩,⟨(R u82 (R u65 Z864 65) 82),Z1789,Z2696,Z3901⟩⟩,⟨⟨⟨Z281,(R Z4030 u23 23),Z281,Z281⟩,Z1161,Z2031,Z3112⟩,⟨⟨Z498,Z4139,Z498,Z498⟩,Z1343,(R (R Z2218 u108 108) u111 111),Z3572⟩,⟨Z694,(R u62 Z1509 62),Z2488,Z3793⟩,⟨Z937,(R u98 Z1828 98),(R u62 (R u53 Z2762 53) 62),(R Z3922 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3949,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z983 18),(R u34 Z1916 34),(R Z2908 u119 119)⟩,⟨⟨Z342,Z4057,Z342,Z342⟩,Z1224,Z2060,Z3318⟩,⟨Z541,(R u32 Z1399 32),Z2307,Z3632⟩,⟨(R u15 Z779 15),(R u34 (R u1 Z1666 1) 34),Z2630,Z3849⟩⟩,⟨⟨⟨Z176,Z3991,Z176,Z176⟩,Z1051,Z1965,Z2948⟩,⟨⟨Z401,(R Z4104 u45 45),Z401,Z401⟩,Z1267,(R Z2112 u97 97),Z3449⟩,⟨Z605,Z1429,Z2359,Z3688⟩,⟨Z821,Z1754,Z2670,Z3880⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4013,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z1107 82),Z2013,Z3001⟩,⟨⟨(R u65 Z446 65),(R Z4124 u45 45),(R u65 Z446 65),(R u65 Z446 65)⟩,(R u82 Z1316 82),(R u98 Z2161 98),Z3505⟩,⟨Z651,(R u125 Z1482 125),Z2446,Z3758⟩,⟨(R u82 Z901 82),(R Z1794 u97 97),(R u53 Z2707 53),Z3907⟩⟩,⟨⟨⟨Z289,Z4036,Z289,Z289⟩,(R Z1178 u119 119),Z2040,(R (R Z3121 u108 108) u123 123)⟩,⟨⟨(R Z509 u66 66),Z4146,(R Z509 u66 66),(R Z509 u66 66)⟩,(R (R Z1364 u31 31) u59 59),Z2224,Z3578⟩,⟨Z718,(R u62 (R u32 Z1516 32) 62),(R (R Z2539 u97 97) u117 117),Z3801⟩,⟨Z950,(R u98 Z1841 98),(R (R Z2801 u117 117) u126 126),Z3928⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3953,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z999 82),(R u98 Z1932 98),Z2912⟩,⟨⟨Z353,Z4062,Z353,Z353⟩,Z1236,Z2080,Z3327⟩,⟨Z548,Z1404,(R u125 Z2319 125),Z3639⟩,⟨(R u32 (R u15 Z783 15) 32),(R u34 Z1720 34),(R Z2643 u119 119),Z3860⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3996,(R Z188 u66 66),(R Z188 u66 66)⟩,(R Z1071 u117 117),(R Z1983 u55 55),(R Z2962 u123 123)⟩,⟨⟨Z405,Z4108,Z405,Z405⟩,Z1282,Z2117,Z3463⟩,⟨(R Z614 u108 108),(R Z1441 u96 96),Z2370,Z3703⟩,⟨(R (R Z828 u79 79) u96 96),Z1766,Z2679,Z3884⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4020 u23 23),(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1114 82),Z2018,Z3071⟩,⟨⟨Z455,(R Z4129 u45 45),Z455,Z455⟩,(R u82 Z1325 82),Z2172,Z3545⟩,⟨Z663,(R Z1494 u95 95),(R Z2459 u64 64),Z3763⟩,⟨(R u82 Z907 82),(R u34 Z1800 34),(R (R (R u53 Z2722 53) u55 55) u61 61),Z3911⟩⟩,⟨⟨⟨(R u15 Z302 15),Z4041,(R u15 Z302 15),(R u15 Z302 15)⟩,Z1182,Z2044,(R u127 (R u125 Z3163 125) 127)⟩,⟨⟨(R u15 Z513 15),Z4150,(R u15 Z513 15),(R u15 Z513 15)⟩,Z1370,Z2230,Z3591⟩,⟨Z722,(R (R Z1549 u96 96) u126 126),(R u34 (R u18 Z2560 18) 34),Z3826⟩,⟨Z961,(R u53 Z1868 53),Z2872,Z3932⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3938,(R u65 Z26 65),(R u65 Z26 65)⟩,Z967,Z1893,(R (R Z2883 u55 55) u64 64)⟩,⟨⟨(R u15 Z318 15),Z4047,(R u15 Z318 15),(R u15 Z318 15)⟩,(R u32 Z1202 32),Z2052,(R u62 Z3197 62)⟩,⟨⟨(R u15 Z524 15),Z4163,(R u15 Z524 15),(R u15 Z524 15)⟩,(R (R Z1390 u95 95) u123 123),Z2236,Z3614⟩,⟨(R (R u15 Z745 15) u31 31),(R u32 Z1620 32),(R u98 (R u82 Z2587 82) 98),Z3831⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3959,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1011 82),(R u98 Z1943 98),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z388,Z4085,Z388,Z388⟩,Z1254,Z2094,Z3339⟩,⟨(R Z561 u79 79),(R u32 Z1412 32),Z2342,Z3654⟩,⟨(R u32 Z791 32),(R u98 Z1739 98),Z2652,Z3873⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4002,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z1081 18),Z1997,(R u62 Z2971 62)⟩,⟨⟨(R u1 Z423 1),Z4115,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1288,(R u34 Z2131 34),Z3489⟩,⟨(R u15 Z619 15),Z1455,(R u63 Z2388 63),Z3722⟩,⟨(R u18 (R u1 Z840 1) 18),Z1778,Z2691,Z3898⟩⟩,⟨⟨⟨Z275,(R Z4026 u23 23),Z275,Z275⟩,Z1126,Z2026,(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z491,Z4135,Z491,Z491⟩,(R u82 Z1334 82),(R Z2196 u59 59),Z3560⟩,⟨(R Z670 u79 79),(R u62 (R u32 Z1504 32) 62),(R (R Z2485 u111 111) u128 128),Z3787⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z1813 34),(R u53 Z2756 53),Z3918⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3944,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u18 Z973 18),Z1905,Z2904⟩,⟨⟨Z332,Z4054,Z332,Z332⟩,Z1214,Z2056,(R (R u62 (R Z3201 u61 61) 62) u64 64)⟩,⟨(R u15 Z531 15),Z1394,Z2242,Z3618⟩,⟨(R (R u15 Z750 15) u31 31),(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R Z2619 u55 55) u59 59),Z3837⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3984,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u53 Z1032 53),(R u98 Z1950 98),(R u125 Z2943 125)⟩,⟨⟨Z398,Z4097,Z398,Z398⟩,Z1262,Z2103,Z3395⟩,⟨Z593,Z1423,(R Z2351 u45 45),Z3680⟩,⟨Z814,Z1746,Z2656,Z3877⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4010,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z1089 18),(R (R Z2009 u111 111) u119 119),Z2989⟩,⟨⟨(R u65 Z440 65),Z4120,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u18 Z1303 18),(R u98 Z2151 98),Z3496⟩,⟨(R u15 Z632 15),(R (R Z1471 u31 31) u61 61),(R u63 (R u15 Z2401 15) 63),Z3747⟩,⟨(R u82 (R u65 Z866 65) 82),Z1790,Z2697,Z3902⟩⟩,⟨⟨⟨Z282,(R Z4031 u23 23),Z282,Z282⟩,Z1167,Z2034,(R (R (R Z3118 u108 108) u123 123) u128 128)⟩,⟨⟨Z501,Z4141,Z501,Z501⟩,Z1344,(R (R (R Z2219 u108 108) u111 111) u123 123),Z3574⟩,⟨Z695,(R u62 Z1510 62),(R u53 Z2499 53),Z3794⟩,⟨(R Z938 u23 23),(R u98 Z1829 98),(R u62 Z2767 62),Z3923⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3950,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z985 18),(R u34 Z1917 34),(R (R Z2909 u119 119) u128 128)⟩,⟨⟨Z345,Z4058,Z345,Z345⟩,Z1227,Z2063,Z3319⟩,⟨Z542,(R u32 Z1400 32),(R u125 Z2308 125),Z3633⟩,⟨(R u32 (R u15 Z780 15) 32),(R u34 (R u1 Z1668 1) 34),Z2636,Z3854⟩⟩,⟨⟨⟨Z184,Z3993,Z184,Z184⟩,Z1052,Z1971,(R u125 Z2955 125)⟩,⟨⟨Z402,Z4105,Z402,Z402⟩,Z1273,(R Z2114 u97 97),Z3452⟩,⟨Z608,Z1430,Z2362,Z3692⟩,⟨(R (R Z824 u79 79) u96 96),Z1763,Z2671,Z3881⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4014,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1108 82),Z2014,Z3007⟩,⟨⟨(R u65 Z447 65),(R Z4125 u45 45),(R u65 Z447 65),(R u65 Z447 65)⟩,(R u82 Z1319 82),(R u98 Z2163 98),Z3517⟩,⟨Z652,(R u125 Z1491 125),Z2448,Z3759⟩,⟨(R u82 Z902 82),(R Z1795 u97 97),(R u53 Z2710 53),(R Z3908 u45 45)⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4038,(R Z296 u66 66),(R Z296 u66 66)⟩,(R (R Z1179 u95 95) u119 119),Z2041,(R (R (R Z3122 u108 108) u123 123) u128 128)⟩,⟨⟨(R Z510 u66 66),Z4147,(R Z510 u66 66),(R Z510 u66 66)⟩,(R (R Z1366 u31 31) u59 59),Z2226,Z3579⟩,⟨Z719,Z1532,Z2541,Z3803⟩,⟨Z951,(R Z1850 u108 108),(R (R Z2804 u117 117) u126 126),Z3929⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3954,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z1000 82),(R u98 Z1936 98),Z2920⟩,⟨⟨Z362,Z4063,Z362,Z362⟩,Z1242,(R Z2086 u45 45),Z3328⟩,⟨Z554,(R u32 Z1406 32),(R u125 Z2322 125),Z3641⟩,⟨(R u15 Z784 15),(R u34 (R Z1729 u2 2) 34),(R Z2644 u123 123),Z3861⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z3997 u45 45),(R Z190 u66 66),(R Z190 u66 66)⟩,(R Z1072 u117 117),(R Z1984 u55 55),Z2965⟩,⟨⟨Z406,Z4110,Z406,Z406⟩,Z1283,(R u34 Z2119 34),Z3464⟩,⟨(R Z615 u108 108),(R Z1446 u96 96),(R Z2376 u126 126),Z3704⟩,⟨Z830,Z1768,Z2680,Z3885⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4022 u23 23),(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1115 82),Z2019,Z3085⟩,⟨⟨Z471,(R Z4130 u45 45),Z471,Z471⟩,(R u82 Z1328 82),Z2179,Z3546⟩,⟨Z664,Z1500,(R Z2460 u64 64),Z3764⟩,⟨(R u82 Z909 82),(R u34 Z1801 34),(R (R (R u53 Z2724 53) u55 55) u61 61),Z3912⟩⟩,⟨⟨⟨(R u15 Z305 15),Z4042,(R u15 Z305 15),(R u15 Z305 15)⟩,(R u32 Z1196 32),Z2045,(R u127 (R u125 Z3166 125) 127)⟩,⟨⟨(R u15 Z517 15),Z4154,(R u15 Z517 15),(R u15 Z517 15)⟩,Z1375,Z2231,Z3594⟩,⟨(R u15 Z725 15),(R (R Z1550 u96 96) u126 126),(R u34 (R u18 Z2561 18) 34),Z3827⟩,⟨Z962,(R Z1874 u45 45),Z2875,Z3933⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
