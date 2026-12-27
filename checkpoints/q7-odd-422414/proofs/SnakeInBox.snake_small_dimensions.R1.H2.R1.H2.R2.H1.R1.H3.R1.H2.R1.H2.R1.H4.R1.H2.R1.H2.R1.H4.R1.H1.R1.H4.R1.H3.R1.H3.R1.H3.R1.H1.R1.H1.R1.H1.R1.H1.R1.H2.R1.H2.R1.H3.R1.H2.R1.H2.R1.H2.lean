import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def s2500204 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 96768768655502) (lf 123709622509769) (lf 12483584058)) (node (lf 96216999387271) (lf 136351657132200) (lf 1044962122311188646) (lf 15034138710)) (node (lf 14563877001) (lf 14027399367) (lf 1085497268139327664) (lf 14563877001)) (node (lf 127005338427527) (lf 123709085573321) (lf 3342667) (lf 127005338427527))) (node (node (lf 11208302727) (lf 797232803100295312) (lf 6174621722) (lf 102266258800686)) (node (lf 114910844559497) (lf 9224218816401005428890) (lf 136905372803241) (lf 16108003440)) (node (lf 103914386186381) (lf 99740291179273090748661770) (lf 958517) (lf 103914386186381)) (node (lf 15637749897) (lf 5839167571) (lf 1335440) (lf 15637749897))) (node (node (lf 1812062219) (lf 819754100241744018) (lf 123709890961617) (lf 12214640694)) (node (lf 14161240211) (lf 1679561) (lf 138004481532075) (lf 14161240211)) (node (lf 352291) (lf 13758980237) (lf 7852630077) (lf 352291)) (node (lf 6862972516324592599178) (lf 14832804051) (lf 1335448) (lf 6862972516324592599178))) (node (node (lf 7453250302387237781643) (lf 3691397142) (lf 1876195) (lf 13825065027)) (node (lf 5838921751) (lf 118211393167559) (lf 132507057627309) (lf 5838921751)) (node (lf 1876149) (lf 122609573945547) (lf 3227941) (lf 1876149)) (node (lf 15906218125) (lf 122610110881991) (lf 12215091254) (lf 15906218125)))) (node (node (node (lf 1204363) (lf 3288719401) (lf 119311441666201) (lf 1835043)) (node (lf 113811198697607) (lf 32989308665882) (lf 1908841) (lf 128657222615126)) (node (lf 221195) (lf 15638077641) (lf 7852548179) (lf 221195)) (node (lf 8486322021408760414342) (lf 132505178595473) (lf 3342681) (lf 8486322021408760414342))) (node (node (lf 11208417415) (lf 1080961228892078224) (lf 761933) (lf 15033810990)) (node (lf 936845489248256140) (lf 499765) (lf 9150634525732254580904) (lf 131956831289446)) (node (lf 121508719730829) (lf 129206509461643) (lf 136355885383860) (lf 121508719730829)) (node (lf 58827831894059) (lf 5839151123) (lf 1179715) (lf 58827831894059))) (node (node (lf 5033385995) (lf 7852171315) (lf 123709958062288) (lf 131953610063926)) (node (lf 117108257235091) (lf 1876173) (lf 1126029664986939562) (lf 117108257235091)) (node (lf 1400995) (lf 15906611405) (lf 7785381948) (lf 1400995)) (node (lf 7315234859) (lf 16443482325) (lf 1245251) (lf 7315234859))) (node (node (lf 112710479093899) (lf 12282388631) (lf 1892455) (lf 15435874371)) (node (lf 100615582834823) (lf 127008023109831) (lf 1974385) (lf 100615582834823)) (node (lf 56628003282983) (lf 999913480378728646) (lf 3244331) (lf 56628003282983)) (node (lf 25841409253391) (lf 999917878962176150) (lf 14362574934) (lf 25841409253391)))) (node (node (node (lf 1105927) (lf 7583703081) (lf 136904298930377) (lf 15436374118)) (node (lf 927837190347636870) (lf 138001394393259) (lf 66528037642313) (lf 1876192)) (node (lf 102814874558603) (lf 8560262142083443769480) (lf 7785431090) (lf 102814874558603)) (node (lf 1384615) (lf 132506252353737) (lf 3342691) (lf 1384615))) (node (node (lf 84122371432583) (lf 32439284424723) (lf 121510263619740) (lf 128654538260526)) (node (lf 3422740499) (lf 103916332548268) (lf 59930565173291) (lf 136355548954736)) (node (lf 990895282651873420) (lf 5436448843) (lf 8121122920) (lf 990895282651873420)) (node (lf 96218878664843) (lf 14363033811) (lf 1179749) (lf 96218878664843))) (node (node (lf 11476770955) (lf 1548469) (lf 106993846205060452603936802) (lf 117660227125306)) (node (lf 117110136348821) (lf 47834058006599) (lf 62129722712141) (lf 117110136348821)) (node (lf 1384611) (lf 1695823) (lf 3162371) (lf 1384611)) (node (lf 12684992683) (lf 1761367) (lf 1245285) (lf 12684992683))) (node (node (lf 918828891648401546) (lf 12282405017) (lf 57181517660198) (lf 117661569302606)) (node (lf 118209782145159) (lf 963883583378350214) (lf 62129655382064) (lf 118209782145159)) (node (lf 88858040197222780681601030) (lf 999912930287337614) (lf 3178821) (lf 88858040197222780681601030)) (node (lf 25841342136334) (lf 1777753) (lf 15436316774) (lf 25841342136334)))) (node (node (node (lf 4764917767) (lf 132503030849705) (lf 6241804315) (lf 16107462768)) (node (lf 114908697059465) (lf 846779546229620890) (lf 132506789404841) (lf 16644833400)) (node (lf 102264984453258) (lf 7181295691) (lf 991349) (lf 102264984453258)) (node (lf 11879653513) (lf 8855446076609906966728) (lf 3219847) (lf 11879653513))) (node (node (lf 110511187435657) (lf 92484965266054652776169490) (lf 123160269340878) (lf 12214362166)) (node (lf 10403111059) (lf 614467) (lf 58830449360938) (lf 10403111059)) (node (lf 188431) (lf 7315628109) (lf 16712016089) (lf 188431)) (node (lf 102816082649227) (lf 6241853525) (lf 16107307120) (lf 102816082649227))) (node (node (lf 13624270987) (lf 16443220149) (lf 827491) (lf 126456320278586)) (node (lf 3691175955) (lf 56630151012359) (lf 7584194605) (lf 3691175955)) (node (lf 1482921) (lf 43985767317518) (lf 3326211) (lf 1482921)) (node (lf 11879686285) (lf 48384350666774) (lf 16107372656) (lf 11879686285))) (node (node (lf 5301723143) (lf 16711606425) (lf 128108608643239) (lf 126457662455886)) (node (lf 10268893321) (lf 5436416071) (lf 132507057660081) (lf 10268893321)) (node (lf 100616656707719) (lf 1513254010252525640) (lf 3162439) (lf 100616656707719)) (node (lf 96218744414351) (lf 1549304248486494280) (lf 11677319203) (lf 96218744414351))))) (node (node (node (node (lf 1138823) (lf 96218677297294) (lf 136904298930391) (lf 13825064995)) (node (lf 113809185431687) (lf 136351522816152) (lf 1044962122311188646) (lf 14362124374)) (node (lf 972861642219094152) (lf 14564270279) (lf 132506990543024) (lf 972861642219094152)) (node (lf 127005875298439) (lf 114912858284177) (lf 3178833) (lf 127005875298439))) (node (node (lf 10134610055) (lf 1080961229026328744) (lf 5503533082) (lf 11677491246)) (node (lf 792713258540826760) (lf 1126002723126591642) (lf 132506789159081) (lf 16643981413)) (node (lf 121506572230797) (lf 129206509478091) (lf 8121131093) (lf 121506572230797)) (node (lf 1400875) (lf 5839167571) (lf 11678122030) (lf 1400875))) (node (node (lf 2885804043) (lf 837768498751226002) (lf 1013431976714764496) (lf 15369420854)) (node (lf 14161436819) (lf 1745097) (lf 1126029664987136202) (lf 14161436819)) (node (lf 417827) (lf 14832771277) (lf 7315628093) (lf 417827)) (node (lf 8633859947400709554314) (lf 16443416787) (lf 11678187566) (lf 8633859947400709554314))) (node (node (lf 86321394720907) (lf 3691298838) (lf 1908965) (lf 14362001475)) (node (lf 10256777044238822162438) (lf 127007486189767) (lf 1080994218402152652) (lf 10256777044238822162438)) (node (lf 1026919682631073954) (lf 114912858300559) (lf 3309861) (lf 1026919682631073954)) (node (lf 8707709976289488486540) (lf 118211661586583) (lf 12483526714) (lf 8707709976289488486540)))) (node (node (node (lf 1335435) (lf 62125695688745) (lf 136903762043033) (lf 1835171)) (node (lf 927820697673220230) (lf 32989308600346) (lf 66528037642343) (lf 131955757547606)) (node (lf 483355) (lf 14027399305) (lf 7852417075) (lf 483355)) (node (lf 8486322024707295297670) (lf 132506252353741) (lf 3318163) (lf 8486322024707295297670))) (node (node (lf 13355901063) (lf 1466419) (lf 123709890928797) (lf 11677769774)) (node (lf 936845489248256136) (lf 499757) (lf 9150666052578913616040) (lf 136354877866086)) (node (lf 846763051944411276) (lf 113263389532298) (lf 134705476960436) (lf 846763051944411276)) (node (lf 58827831861259) (lf 5839151123) (lf 13825605710) (lf 58827831861259))) (node (node (lf 5033517067) (lf 7852236853) (lf 123709823844560) (lf 136351656640566)) (node (lf 99516339626131) (lf 1876181) (lf 1126029114627145898) (lf 99516339626131)) (node (lf 1466531) (lf 14832738445) (lf 7248511036) (lf 1466531)) (node (lf 7315267629) (lf 14832803989) (lf 13825671246) (lf 7315267629))) (node (node (lf 95118293082253) (lf 12282290327) (lf 57731273482279) (lf 15704342595)) (node (lf 118207768879239) (lf 118211393151111) (lf 62129722695729) (lf 118207768879239)) (node (lf 30239724199943) (lf 936862535504150670) (lf 3309867) (lf 30239724199943)) (node (lf 26391433527334) (lf 972895731106496662) (lf 1835164) (lf 26391433527334)))) (node (node (node (lf 1543626759) (lf 97318524526737) (lf 123709622395033) (lf 15704342563)) (node (lf 79724190736521) (lf 102816351084699) (lf 66528037642281) (lf 15436873830)) (node (lf 85772310036618) (lf 1663051) (lf 7785300018) (lf 85772310036618)) (node (lf 11342766217) (lf 123709085524113) (lf 3244397) (lf 11342766217))) (node (node (lf 110510650499207) (lf 3959873587) (lf 15101321431) (lf 131953073193006)) (node (lf 3422773267) (lf 499761) (lf 59380809351242) (lf 3422773267)) (node (lf 990895282651824268) (lf 6241755211) (lf 8121122904) (lf 990895282651824268)) (node (lf 129204361732267) (lf 14228807826) (lf 1876112) (lf 129204361732267))) (node (node (lf 13624254603) (lf 1482901) (lf 126459139874978) (lf 15033909306)) (node (lf 954862087250813074) (lf 56630687899719) (lf 7315742797) (lf 954862087250813074)) (node (lf 1417379) (lf 44535523139655) (lf 3187075) (lf 1417379)) (node (lf 11611234445) (lf 47834326425623) (lf 1876120) (lf 11611234445))) (node (node (lf 918828892453707914) (lf 16711606453) (lf 57181517430822) (lf 15034073166)) (node (lf 963853893275631750) (lf 1035941177416278150) (lf 62129386946608) (lf 963853893275631750)) (node (lf 100617059377319) (lf 1712209) (lf 3227973) (lf 100617059377319)) (node (lf 97318524510375) (lf 66526426882133) (lf 15704752234) (lf 97318524510375)))) (node (node (node (lf 4765048839) (lf 132503030849681) (lf 5570650139) (lf 16643981347)) (node (lf 114910844559503) (lf 1126003273486450858) (lf 136904835915977) (lf 15435874405)) (node (lf 86322065875085) (lf 5302214667) (lf 8121131093) (lf 86322065875085)) (node (lf 15637815465) (lf 8855378520966094717072) (lf 1245328) (lf 15637815465))) (node (node (lf 110512261177481) (lf 102816619602099) (lf 123710025212121) (lf 113261912113206)) (node (lf 12013723795) (lf 680003) (lf 130307900334251) (lf 12013723795)) (node (lf 1812127759) (lf 14027432139) (lf 136905574121688) (lf 1812127759)) (node (lf 129205167055019) (lf 7852466261) (lf 16644178040) (lf 129205167055019))) (node (node (lf 11476885643) (lf 1499191) (lf 860261) (lf 128655343566906)) (node (lf 5838659603) (lf 56630687883271) (lf 110016382146554406048989228) (lf 5838659603)) (node (lf 1876137) (lf 43985767284750) (lf 3350935) (lf 1876137)) (node (lf 15906250925) (lf 47834259308566) (lf 16644243576) (lf 15906250925))) (node (node (lf 5301985295) (lf 16711590041) (lf 128108608413863) (lf 128656685744206)) (node (lf 119307280507017) (lf 5973286983) (lf 132506789224625) (lf 119307280507017)) (node (lf 127005875314855) (lf 1513271052884082760) (lf 3211591) (lf 127005875314855)) (node (lf 792729753094504590) (lf 123709622509781) (lf 12214255651) (lf 792729753094504590))))) (node (node (node (node (lf 1204359) (lf 1450033) (lf 123709622509721) (lf 13825761358)) (node (lf 113811198713999) (lf 1531963) (lf 127558852591782) (lf 15369683030)) (node (lf 1269787) (lf 15638012103) (lf 132506722107568) (lf 1269787)) (node (lf 6715398561535624495238) (lf 132506252353743) (lf 3244369) (lf 6715398561535624495238))) (node (node (lf 11208351879) (lf 1080961229026328720) (lf 1810525) (lf 113261375242286)) (node (lf 936828446616682632) (lf 1548349) (lf 9150666052579048063144) (lf 16644874360)) (node (lf 121506572181645) (lf 113813212455051) (lf 8121131061) (lf 121506572181645)) (node (lf 32438747504683) (lf 696403) (lf 12214992950) (lf 32438747504683))) (node (node (lf 5033287691) (lf 1482805) (lf 123709958095064) (lf 126456051843126)) (node (lf 7748434236364146507923) (lf 1876169) (lf 1126029664987136170) (lf 7748434236364146507923)) (node (lf 811043) (lf 15906513101) (lf 7785513052) (lf 811043)) (node (lf 8633913990596238000266) (lf 14295916693) (lf 12215058486) (lf 8633913990596238000266))) (node (node (lf 95117487743115) (lf 30239925518358) (lf 1941733) (lf 1835075)) (node (lf 100615582834835) (lf 127008023060679) (lf 1067481769849749676) (lf 100615582834835)) (node (lf 1368103) (lf 114912858267791) (lf 3326245) (lf 1368103)) (node (lf 1433647) (lf 999917878962176198) (lf 1278019) (lf 1433647)))) (node (node (node (lf 1335443) (lf 7583703087) (lf 136904298930389) (lf 1876003)) (node (lf 927837190414786698) (lf 32438948806682) (lf 66527500755017) (lf 136353804124246)) (node (lf 3959644179) (lf 15638143177) (lf 6644457523) (lf 3959644179)) (node (lf 3288670247) (lf 123709085556881) (lf 3228003) (lf 3288670247))) (node (node (lf 13356032135) (lf 32439284441139) (lf 123709890863261) (lf 15369355310)) (node (lf 936845489248239752) (lf 103916399665309) (lf 1925227) (lf 131957099724906)) (node (lf 990878240020267148) (lf 128656552321162) (lf 2039929) (lf 990878240020267148)) (node (lf 90067113590792198824411146) (lf 679955) (lf 14362476630) (lf 90067113590792198824411146))) (node (node (lf 9597722763) (lf 1482931) (lf 1859683) (lf 12482797626)) (node (lf 99516339658901) (lf 125358554317000) (lf 1941613) (lf 99516339658901)) (node (lf 1859747) (lf 15906480269) (lf 2056415) (lf 1859747)) (node (lf 7315365933) (lf 16443416725) (lf 14362542166) (lf 7315365933))) (node (node (lf 112710479126669) (lf 100617327796375) (lf 57731273252903) (lf 16107044931)) (node (lf 118209782161559) (lf 127007486173319) (lf 62129655578704) (lf 118209782161559)) (node (lf 56628540203047) (lf 999913480378728590) (lf 3309875) (lf 56628540203047)) (node (lf 26391433527310) (lf 999917878962077846) (lf 1278053) (lf 26391433527310)))) (node (node (node (lf 4764852231) (lf 132503030849709) (lf 136904298930329) (lf 15704809578)) (node (lf 97316511015053) (lf 138001260109995) (lf 136905372803303) (lf 15705309290)) (node (lf 102265051635858) (lf 5302231115) (lf 6577340466) (lf 102265051635858)) (node (lf 15637749927) (lf 132505178546321) (lf 3252619) (lf 15637749927))) (node (node (lf 110511187370119) (lf 3691405331) (lf 15101321423) (lf 136351119769646)) (node (lf 5570453523) (lf 491568) (lf 59380809351210) (lf 5570453523)) (node (lf 221207) (lf 6241787981) (lf 8121024600) (lf 221207)) (node (lf 102815948431499) (lf 14363025554) (lf 15436218470) (lf 102815948431499))) (node (node (lf 10403045515) (lf 2007221) (lf 128658163130530) (lf 12483076154)) (node (lf 954862087519248530) (lf 56630687948871) (lf 7315742765) (lf 954862087519248530)) (node (lf 1482915) (lf 43435743043599) (lf 3195139) (lf 1482915)) (node (lf 15906218155) (lf 48384350765126) (lf 15436284006) (lf 15906218155))) (node (node (lf 1171471) (lf 12282306713) (lf 56631426072614) (lf 13825253454)) (node (lf 963870385950048390) (lf 1035945575462789254) (lf 132507057856721) (lf 963870385950048390)) (node (lf 96218610196615) (lf 62127843434573) (lf 3293509) (lf 96218610196615)) (node (lf 97318524510351) (lf 66526426882121) (lf 16107405424) (lf 97318524510351)))) (node (node (node (lf 9597689991) (lf 132503030833297) (lf 6174687306) (lf 16644333688)) (node (lf 114908697043081) (lf 1126003273486450842) (lf 136904835915945) (lf 15436914790)) (node (lf 103914386186389) (lf 58829174300683) (lf 8121131061) (lf 103914386186389)) (node (lf 1384585) (lf 8855446076609772716176) (lf 1278096) (lf 1384585))) (node (node (lf 900812294115631238) (lf 102816485367955) (lf 123710025212113) (lf 117659958689846)) (node (lf 14161207443) (lf 811075) (lf 130307900137643) (lf 14161207443)) (node (lf 1745010702) (lf 14832738507) (lf 16846250171) (lf 1745010702)) (node (lf 129204361715851) (lf 7852499029) (lf 1278104) (lf 129204361715851))) (node (node (lf 13624369291) (lf 30239992635415) (lf 893029) (lf 131953878499386)) (node (lf 3691175943) (lf 98531217785703672605851654) (lf 132507057873101) (lf 3691175943)) (node (lf 1482925) (lf 43435675926542) (lf 3211543) (lf 1482925)) (node (lf 12684992653) (lf 119311441748167) (lf 1277987) (lf 12684992653))) (node (node (lf 96216999387275) (lf 16711491737) (lf 127558852821190) (lf 131955220676686)) (node (lf 119307280490633) (lf 5973352521) (lf 132506990739664) (lf 119307280490633)) (node (lf 100617059360903) (lf 123709085573325) (lf 3293511) (lf 100617059360903)) (node (lf 96768768688294) (lf 136903762043093) (lf 12215148598) (lf 96768768688294))))) (node (node (node (node (lf 1335431) (lf 3288719405) (lf 136903762043081) (lf 14362632278)) (node (lf 113811198697611) (lf 33539064487979) (lf 127008761233574) (lf 126458199326806)) (node (lf 221203) (lf 14564335817) (lf 1085497268139327664) (lf 221203)) (node (lf 8486285992611741450374) (lf 123709085573265) (lf 3178841) (lf 8486285992611741450374))) (node (node (lf 13355835527) (lf 1080961229026295952) (lf 761941) (lf 117659421818926)) (node (lf 7674638247921714299016) (lf 499771) (lf 8855486620552901755048) (lf 128658296356966)) (node (lf 121508719730837) (lf 129206375243915) (lf 136355885383892) (lf 121508719730837)) (node (lf 32438747488267) (lf 712787) (lf 12483428410) (lf 32438747488267))) (node (node (lf 2885902347) (lf 4094074931) (lf 123709958095056) (lf 128655075131446)) (node (lf 86321931657363) (lf 1745101) (lf 1062978719843958954) (lf 86321931657363)) (node (lf 1368227) (lf 14027432077) (lf 7785513020) (lf 1368227)) (node (lf 1417261) (lf 14832836821) (lf 12483493946) (lf 1417261))) (node (node (lf 112709673787531) (lf 12282388647) (lf 2007269) (lf 1876035)) (node (lf 118207768879251) (lf 118210990497927) (lf 1080994217999302828) (lf 118207768879251)) (node (lf 30239724216359) (lf 122609439694991) (lf 3309863) (lf 30239724216359)) (node (lf 26941189316623) (lf 8191327264458147414166) (lf 13825704014) (lf 26941189316623)))) (node (node (node (lf 89070240874630) (lf 7583703085) (lf 123709622493337) (lf 15435874339)) (node (lf 927837190414786694) (lf 103916399648939) (lf 66527500754985) (lf 1835109)) (node (lf 102814874558611) (lf 15638012041) (lf 7785431122) (lf 102814874558611)) (node (lf 11879653543) (lf 132505178579089) (lf 3309923) (lf 11879653543))) (node (node (lf 7305658333200028598407) (lf 3959857203) (lf 123160135106764) (lf 126455514972206)) (node (lf 1812127763) (lf 103916399599773) (lf 59930565173323) (lf 136355146301546)) (node (lf 990895282651873428) (lf 1679437) (lf 66528238960728) (lf 990895282651873428)) (node (lf 102816082665643) (lf 118211795902611) (lf 1835152) (lf 102816082665643))) (node (node (lf 10403029131) (lf 12685058227) (lf 7181492323) (lf 113262180548666)) (node (lf 117108525703317) (lf 1630279) (lf 7584194667) (lf 117108525703317)) (node (lf 10773348927599370633250) (lf 8707854109071898132620) (lf 2048222) (lf 10773348927599370633250)) (node (lf 11879686315) (lf 9003002018649834406036) (lf 1835160) (lf 11879686315))) (node (node (lf 112711552966797) (lf 100617260679318) (lf 57181517660230) (lf 16643981379)) (node (lf 118209782145171) (lf 127008023044231) (lf 62129655578672) (lf 118209782145171)) (node (lf 56628003266567) (lf 999913480378695822) (lf 3350935) (lf 56628003266567)) (node (lf 26391433494542) (lf 999917328870719638) (lf 1876124) (lf 26391433494542)))) (node (node (node (lf 2617434119) (lf 97318524493969) (lf 9150562459341049888920) (lf 16107044899)) (node (lf 114908697059469) (lf 138001260044443) (lf 132506789404873) (lf 16107962480)) (node (lf 102265051635850) (lf 7181279307) (lf 2007157) (lf 102265051635850)) (node (lf 1450153) (lf 132506252353681) (lf 3187075) (lf 1450153))) (node (node (lf 92919001391241) (lf 3959840787) (lf 14967038159) (lf 102266795671606)) (node (lf 10403094675) (lf 581699) (lf 59380809154602) (lf 10403094675)) (node (lf 221199) (lf 7315529805) (lf 16712114409) (lf 221199)) (node (lf 129205167038635) (lf 1744981) (lf 15704653930) (lf 129205167038635))) (node (node (lf 11476787339) (lf 12685058197) (lf 1876069) (lf 15369453626)) (node (lf 1237015) (lf 47834057990151) (lf 7584194637) (lf 1237015)) (node (lf 1417385) (lf 43985767317574) (lf 3293443) (lf 1417385)) (node (lf 12685025453) (lf 48384350765078) (lf 15704719466) (lf 12685025453))) (node (node (lf 5301723147) (lf 16711606441) (lf 128108608643271) (lf 15369617486)) (node (lf 119307280507029) (lf 1646665) (lf 132507057856689) (lf 119307280507029)) (node (lf 127005338443943) (lf 62127843434569) (lf 3342661) (lf 127005338443943)) (node (lf 97318524477583) (lf 1549287205854937160) (lf 16644276344) (lf 97318524477583)))) (node (node (node (lf 10134560903) (lf 132503030800529) (lf 6174687258) (lf 100067235512366)) (node (lf 114910844559501) (lf 1126003273486385306) (lf 136905372803273) (lf 15705350250)) (node (lf 121506572230805) (lf 7181262859) (lf 958549) (lf 121506572230805)) (node (lf 1908905) (lf 1728595) (lf 1179683) (lf 1908905))) (node (node (lf 900812294652502150) (lf 102816619585683) (lf 123710025179345) (lf 15033876534)) (node (lf 12013756563) (lf 11953940565911115726914) (lf 129207851638955) (lf 12013756563)) (node (lf 319523) (lf 15906480331) (lf 7852630109) (lf 319523)) (node (lf 129205167022219) (lf 14564368595) (lf 1245219) (lf 129205167022219))) (node (node (lf 13624500363) (lf 3691397158) (lf 958565) (lf 136351925076026)) (node (lf 5838659591) (lf 98531217821732469624815622) (lf 132507057873069) (lf 5838659591)) (node (lf 1876141) (lf 114912858300615) (lf 3178789) (lf 1876141)) (node (lf 15906349229) (lf 119311441748119) (lf 11678220334) (lf 15906349229))) (node (node (lf 113809185431691) (lf 100067639099544) (lf 127558852821158) (lf 136353267253326)) (node (lf 14563877013) (lf 7047094345) (lf 132506990739632) (lf 14563877013)) (node (lf 127005875364007) (lf 114912858316945) (lf 3342663) (lf 127005875364007)) (node (lf 96768768688270) (lf 119311441764505) (lf 12482723875) (lf 96768768688270))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb32359c20d0b45 0x122c34c46b5860e 0xdfc1b646b78d26 0x1aee082829c8d73) (w 0xb3235ec10b0ca5 0x122c29746bf8812 0x1b0e08586588d83 0x1ad2362c1950955)) (q (w 0xb32363c36f0676 0x80a1c1c37f0706 0x5b40f546c98376 0x1b36082829e8d97) (w 0x7b2363c6c706e1 0x11ec25446cf8352 0xa9c15a46d1860a 0x14141a284fe8da7))) (q (q (w 0x82c24984ee8dab 0x1b5e010803e8417 0x1b66180830707d9 0x15ca35dc2a50d75) (w 0x5fc23f46db8b2a 0x1b7e1c284488dbb 0x3a370c3a707b5 0xe4422446e38c0e)) (q (w 0x182e305800e8dcb 0x15da300c601001d 0x1b9e2b282bf0ab6 0x1afa374c2e906d1) (w 0x5fc0fe46bf87fe 0x45c00481148dd7 0x45e1be82cc822b 0x9ba2fec5fd001d)))) (q (q (q (w 0x181c0b146ed82fe 0x15c415f46078d0a 0x53c2ad85648ddf 0x1596219854e8ab7) (w 0x1bc614e805b0535 0x1322379c1bb03f9 0xa2237ac53d0376 0x10d42a746f78466)) (q (w 0x1bee1d3841e8df3 0x95c1e5812701a9 0x95e0bf8484824f 0x11ca37ec17f0405) (w 0x181400746ff8916 0x1c0622786948c0b 0xfa2381c1b903fd 0x1c1e1ff8705875e))) (q (q (w 0x12a20c3c147030d 0x1c2628184ff0612 0x1c2e183830d0a09 0x1c3602e84c908a9) (w 0x1c3e0e881df0991 0x1c46232834509cd 0xe7616182c70739 0xcb2389c2ed06dd)) (q (w 0x15c05147158676 0x133427f405180a2 0x13fc1a284e48e2f 0x1c660ad819f0a0a) (w 0x88238dc5190a91 0x8ac14d471d832e 0x67c188471f8346 0x139623284e48e43))))) (q (q (q (q (w 0x1c8e12682510539 0x157c392c5970aa1 0x7c2393c14f0002 0x154400047298352) (w 0xc0417a45518aa6 0x1cae015836e8aa7 0xdb2396c5190a25 0x7122a9c3710aa6)) (q (w 0x8cc130472f839e 0x1cce0b684748e63 0x114e0a6846108a5 0x1cd602d805d0995) (w 0x1cde02b80590995 0x7fa39cc2330a29 0x7fa39dc1d103ae 0x125c27e473d831e))) (q (q (w 0x1d0626684fc8e7f 0x16e23a1c48908dd 0x1acc2dc4745841a 0x1d26267854a8e8f) (w 0xfbc1f4830305e5 0x1d3600283b28e97 0xfba3a7c4cf09e1 0xb323a8c029005a)) (q (w 0x1b641f48753878e 0x57411446d98686 0x140c0cd84a88eab 0x1004166475789fa) (w 0xbac1f743fb87f6 0x104620882cc8eb3 0x14aa3adc1570505 0x8923aec53b04aa)))) (q (q (q (w 0xeca112c22702ae 0x67c25342278782 0xe0408b475f8a76 0x1d861c28368822f) (w 0x61a3b1c53d0985 0x3a3b2c26f0322 0x1c942b845c18b82 0x1c9a2b8c2bf0002)) (q (w 0x1112116c22d0462 0x3a118c3e90782 0x3041d9415182a2 0x1d9e1c882cc8e4b) (w 0x1da629d84670eb9 0xfb43b5c3bf0765 0x1dbe013876d87de 0x1dc622483430889))) (q (q (w 0x1dce16082c7082e 0x1112373c6e7029d 0xb323bac447060e 0x14ea01dc15b0076) (w 0x14642994777833e 0xc5418d85708ef3 0xc2418084848ef7 0x1dfe26784b28efb)) (q (w 0x14123b0c4350ec1 0x1b6c2c24781892a 0x15c22c2c379057e 0xb321d0c3a90742) (w 0x104236dc413081e 0xe2c3b34411881a 0x2a400e803e8ecf 0xba41f74783815a)))))) (q (q (q (q (q (w 0x1cf41014785886e 0x17402a836c8e7b 0x1e260ce803c8f0f 0xc842ac856f0b01) (w 0x126423f43218002 0x15dc15f458182f6 0x1e2e0ea84ca8aef 0x1e361f2802b07d1)) (q (w 0x1e3e1b6802706d1 0x1e3a3c8c02306e1 0xa6c3104793870a 0x1e3417983e48f2b) (w 0xda43c782f48f2f 0x1e66201875e85eb 0x1e5615282a70f29 0x9ba3cdc48b08dd))) (q (q (w 0x11fa3cec4870056 0x1e8624e879f8322 0xafa0bdc17b08fd 0xb417845738ae6) (w 0x121a3d1c47d08fe 0x1b1424347a585da 0x125429d46c588fa 0x1ea6085828c8f4f)) (q (w 0xafa3d5c3730895 0xe3c28142bf8aea 0x1eb607082608aeb 0xcaa3d7c0cf079d) (w 0x1ec626284c300be 0x1ece22383c70891 0x7023dac2d506ad 0x14ba147c28f03a2)))) (q (q (q (w 0xba41f247b78912 0x1eee24a84fc8f73 0x90a36bc1930dad 0x51c0c242438296) (w 0x62e0a3818a830b 0x14aa293c4670a4d 0x53422a452b88ce 0x9060a5824088ab)) (q (w 0x7120e0c1490381 0x5240e141c58292 0x6260a381888387 0x14a2368c4630da1) (w 0x118c252452988ce 0x129e23184a6894b 0x139a255c4630955 0x119427144e788ca))) (q (q (w 0x12a623184a889c7 0x1cba374c4370dd1 0x52c147472f8292 0xb7e15b82de851f) (w 0x5c211cc1430471 0x117426d4171827e 0x6b60a081ac89b7 0x114216ec2b705b9)) (q (w 0x39c3834451828a 0x1d6621b87588e0f 0xc823c9c4350f25 0x53438643218572) (w 0x1dee15c877a8e1b 0x21d0c2bb0741 0x156400045578aae 0x62aa80008ab3))))) (q (q (q (q (w 0x53a2aac55f029d 0x158c0a7455f8ac2 0x15862cb8578829f 0x1632000c5990001) (w 0x16542af45638b2a 0x15ce2ca85728abf 0x155a2bcc58b0af9 0x162c15f45578b16)) (q (w 0x15662b78558857f 0x3a0a3c147001d 0x534007415582aa 0x5260a4800e829b) (w 0x3a0a5c14b001d 0x1844007415382a6 0x15f630c800e8adf 0x3a2c5c61d001d))) (q (q (w 0x1684007458d8c2a 0x1e0038162801f 0x58a005c00b02c5 0xaf4228400d801a) (w 0x118422a416388b2 0x11560ca86d088a3 0xafa2cac05b0e19 0xf542cbc3f507e6)) (q (w 0x168616783688b33 0x108c1ed813b06b9 0x185618c87b48c23 0x52a0c3c021030d) (w 0x177a30cc00b000e 0x123c373461d885a 0x1aec20f448d891a 0x165c0a7448f8a92)))) (q (q (q (w 0xda402c832c8d77 0x4340d646d186de 0x14140ed84e4821b 0x1dfc319470d89fa) (w 0x4342a847b58c62 0xce415f86ef0ad6 0x10c16b82d10392 0x12cc25c841d0846)) (q (w 0x188c315835906ae 0x13c2086c3190bf2 0xaac2ad46b38d66 0xb5c16885708f7b) (w 0x1f061cb85a28f7f 0x111a3e1c5590b21 0x108a3e2c42d071a 0x13343d847c7820a))) (q (q (w 0x15962b286268f93 0x15123e5c4cf0a89 0x12be20e850f095e 0x18b4166842b0bbd) (w 0x142e28585488f9b 0x123c3e7c22b0a25 0x107c0858621091f 0x13b23e8c519074e)) (q (w 0x122c3d887d3899a 0x1f56319862f08a6 0x1b142c782cf0b31 0x11a4287844d02c6) (w 0x112c21a83730faa 0x14643e88429088a 0x1f34311862b0c5a 0x15941d384ad0c6a))))))) (q (q (q (q (q (q (w 0x7543ca85468acb 0x11343d884cd09ce 0x1666289850f0456 0x18ba3cac1d509cd) (w 0x184422782cf0d8a 0x18941d38319021a 0x10cc21a83730c4e 0xb341db84450896)) (q (w 0x114431887cd0c5a 0x940a345658aca 0x1f5620785c28fa3 0x15962b2862d059a) (w 0xb5c3ebc2d10ef5 0x1f343e0844a8fb3 0x18b416687d50aca 0x1f0e3e181628acb))) (q (q (w 0x1b023edc3f10ef1 0x3a408147dd8a32 0x1f862a684448fbf 0xb343ea87cd0aca) (w 0x135c37345658c5a 0xb441ed46e789b2 0x156c20f8577026a 0x72c10884d70a7e)) (q (w 0x14ec24484f309da 0x18cc2cc85170a42 0x18942fc86230c56 0xdcc1db87c1074e) (w 0x10cc31384350896 0x159420687cd088a 0x13b20e5c62d059a 0x18bc23e8489099e)))) (q (q (q (w 0x18442278633059e 0x114418c810d0f82 0x18941d381cb0c62 0x10cc21a83730c4e) (w 0x1f341db84450896 0x18b41668565081a 0x72e24a87a2821b 0x4323eac4df09fd)) (q (w 0xb3420687cd0fc2 0x1874086c5650c5a 0x112c1c685a28f9b 0xa723e6c10d0f9a) (w 0x34a3f0c1050456 0x1f8e0998131016e 0x13f23f2c3b307dd 0x1ede28c84dd0f6e))) (q (q (w 0x10723f3c7db0c69 0x1f9c3e647e98632 0x1fae22784b28fcf 0x15123f6c10b0845) (w 0x2f41d947ef8a32 0x136a3f8c3ed07ca 0x12243a047f38b26 0x1fd629e854e8e83)) (q (w 0x1fde182830109f9 0x1fe6281830909fd 0xd5a3fdc0ed07d9 0x156219ac3350666) (w 0xd6c1ab80450026 0x1ff61a080a4808b 0xce619c83330965 0xd623ffc5190f95))))) (q (q (q (q (w 0xc1423f48018626 0x93c1204803890e 0x201e151829f100b 0x6fc404c111053d) (w 0x1f341f887b69017 0x18a408686350716 0x1f363b384468f6f 0xf6a406c4130b85)) (q (w 0x8dc3bd82d501be 0x143c289842302c6 0x10a421382bf0b1e 0x1f9c17b810b083e) (w 0x12b42fc86230c56 0x18a431383a70a32 0xc643f642378c6a 0x8dc31883a70fdb))) (q (q (w 0x11f211bc6210c4e 0x844369480f859e 0x110c1f885329023 0xe2c409c6350a32) (w 0xe9c3f44815821a 0x1edc3188815084a 0x204a3dbc6270c52 0x123a409c6290722)) (q (w 0xe9c4098815884a 0x18d428c86270a7a 0x204a40bc2370f6e 0x18c41d387e9084a) (w 0x1ede31387b7102e 0x112a409c0df0ef5 0x1f9c1c8880d102a 0x14643db854d074e)))) (q (q (q (w 0x18a411b86270c6a 0x1ede16a83d48723 0xf6c20e81071025 0x1f9c314480d883e) (w 0x41429e829c9027 0x152420f8631054a 0x8ac3ba84250ffe 0x18a440983a70a26)) (q (w 0xe4431982370c4e 0x1aca3bac6350a32 0xad2359c4cf0726 0x149429186e70422) (w 0x1aca2a4c54b0a92 0x1664225863106e6 0x18cc28c83a70fb6 0xe4431386350582))) (q (q (w 0x1dd41a887e70a9a 0xe9c24743918c52 0xe442128519091f 0x153411b86270c6a) (w 0x135c27642378eea 0x1f04221439186ea 0x1ace3ed84448b33 0x18d431482370866)) (q (w 0xb0c18087f08eeb 0xb0c17287f08f83 0x15943e0844885cb 0x1dd43ed85df085a) (w 0x18a411b84330c6a 0xb0424b870c846f 0x132c1a48794892f 0xb40c245658986)))))) (q (q (q (q (q (w 0x90a31ac47f08fa 0x60c121c26f049a 0xeac06d83da8e1b 0x1dd624f82cc8757) (w 0xff620383fd0599 0x1e5623e83030f45 0x1e9c3f3c3c90eb9 0xd0c35a47ff892a)) (q (w 0x127c3ae46b5878e 0x137427e449f8586 0x205624d875c9027 0x5c60b885570acd) (w 0xa6c14f80bf0481 0xb0c184875c8acf 0xab411d829c902f 0x206e16087b09033))) (q (q (w 0x166240ec4250895 0xc4c261854d0c3a 0x1254229881d083a 0xb1c26e838b0eba) (w 0x18a4316849f021a 0x4322ccc3a7046e 0x11230ec2c3058e 0xafc16883db0162)) (q (w 0x5c2022c58f0b22 0x63400b825d0636 0xf6c23983570162 0x144c022816305aa) (w 0x13cc276853f0a1e 0x18ac21284270f56 0xe441d385f90c46 0xd241a2844a808b)))) (q (q (q (w 0xddc1a9880c8163 0xe9c20e85f90c56 0xf6c009835a82e3 0x1554373855105a2) (w 0x13cc2768211041e 0x147c29080b302e2 0x130c226850f0a2a 0x1242fc86230c56)) (q (w 0xe9c20e8313083e 0x4c2a687708027 0x11440a810d0162 0x1874316875d0912) (w 0x18a411b85990c66 0xddc3bd4013895a 0x1262a284ed0a3e 0x13343b1810b0c41))) (q (q (w 0x11cc05780170092 0x18bc22982d507b6 0x107c20e83130026 0x1d743198489008a) (w 0x17e4315862d0b32 0x18a430e8237095a 0x1dc40864013874e 0x1fc4316875d060a)) (q (w 0x4c31384330c3a 0x14aa009c629046e 0x1eaa00bc4a702b2 0x14242a24045884a) (w 0x1ed427680450fd2 0x18cc26786290632 0x122424a80130c62 0x187411b862d0eba))))) (q (q (q (q (w 0x10cc3f840458c52 0x12616782d50c4e 0x12423784890ed1 0x18c4022862f089e) (w 0x18a430e82370026 0x1161d387b68027 0x170a024c7671025 0x4c11b8629082a)) (q (w 0x2be226850e8027 0x107a058c06b0145 0x11f2059c3d7026a 0xc0c17a410d85d2) (w 0x42c20f417186d2 0x8de03f8370831b 0x97626f821d0a05 0xb7217ac2110ab5))) (q (q (w 0xd4e1eb83d50032 0x10721c8c10b0279 0x146429844a78626 0x1fc22adc48b0a13) (w 0xdb2170c2c305c2 0x324062459980ae 0xbd610782f4818b 0xdb22fcc33d0ea5)) (q (w 0xc8c35c46218652 0xc8e19183688c57 0xf21b4c1970a09 0x125408640218042) (w 0xbfe17f846e8c5f 0x12e2318c529079d 0x60c3d241ab8356 0x30405c87848c67)))) (q (q (q (w 0x11f418686c48d73 0x1eae0c781848f0b 0xf523dac3a707ad 0x1b6c2e147b7874e) (w 0x45c21a84490f8a 0x18b400986250c3a 0x4e2ef85a30c52 0x13f22d1c3030da1)) (q (w 0x5c22e1c2cd0692 0x5c619e83490f76 0x1b9a2efc37d0821 0x51a30ec5250a46) (w 0xfb2314c029017a 0x68c0f6462d85d6 0x204e20283ec901b 0xcb240ac1bb0545))) (q (q (w 0x1b1a40fc37106fe 0x1d6417583ed077e 0x124424986e685d7 0x81c10485548d8f) (w 0x41c08485568eb3 0x10b421582cc9043 0x81c104814e9047 0xa7c12782a2904b)) (q (w 0x3400585fc904f 0x146428748298c86 0x940fb87aa9057 0x1eae156829e83ef) (w 0x802414c0071051 0x86c0ff482d8102 0x20c60dd829e905f 0x8540ff48338a7a)))))))) (q (q (q (q (q (q (q (w 0x20de0438370906b 0x20e639e81890405 0x20ee100872f0405 0x11fa41ec21b0401) (w 0xcfc195483f82ee 0x20a2420c4cb098a 0xe1c22348298c86 0x32c087812e9087)) (q (w 0x4c405b8132908b 0x21260ca8188908f 0xa6a425c17703f9 0x1c2426c29f017e) (w 0x213e096812f03ba 0x121a428c1650405 0x1f9c29d485388a2 0x1d7400b875e8fcf))) (q (q (w 0x14ec28b850e802f 0xf9431483ec8ebb 0x215605d814a8c53 0x201a38ac71506dd) (w 0x51c10148078372 0x6540c248578292 0x97a0c2c47d090e 0xba424348598466)) (q (w 0x2176174818490b7 0x5a60b781690e4d 0x1a720b7c453098d 0x1c9e2308463021a) (w 0x217e0128027090d 0x11fa430c16d0d25 0x1d0c29d4863892a 0x21960f1800a8e87)))) (q (q (q (w 0xcfe262833f0995 0x18fa433c07b0b55 0x3841eb486190c2 0x21ae26f84c490d3) (w 0xcac00182f10309 0x21be05685ae90db 0x15ae0d685570ad5 0x1c0a4814703f9)) (q (w 0x1543e848718016 0xa623e8c1ff03fa 0x6e40a448738482 0x213642687d090eb) (w 0xa7a438c00d10e1 0x21de0d7884d909a 0x21e60be80e904dd 0x13fc282834509c9))) (q (q (w 0x21f601e810290f7 0x21fe15181d10539 0x64412682670501 0x220e176802e9103) (w 0xa6a442c80305e1 0x6440fe488784a2 0xb3c2434889832e 0xd601a81029117)) (q (w 0x22360d7873b053d 0xfb417982c30765 0x221e1268886911f 0x14123b5c76b111d) (w 0x5f4121488f8ece 0x224e228847e9123 0xd6244ac31906ad 0xb3c1ae48978632))))) (q (q (q (q (w 0x226e0be826e9133 0xfa244ec53d1081 0x1dc4218489f8766 0x14f40e14431888a) (w 0x228e16a863a9143 0x229614c80bb10e5 0x28c055834700e5 0x153c14b8202914f)) (q (w 0xa4614888889153 0x1c2455c1910401 0x6ec44e434b8696 0x22b60dd84ca913b) (w 0x118416284630f45 0x217c0c08200915f 0x5d60ba882c9163 0x224a459c08103f5))) (q (q (w 0xe4c16648938a7a 0xa410048b5871a 0x6cc43548b78046 0x83424584ee9173) (w 0x22f601c81029177 0x125e1618767092d 0x13fa409c4331025 0x1d40ff48bf892a)) (q (w 0x230e18c84209183 0xbca462c3950599 0x231e1d987f1000a 0xdb224ec49d08fd) (w 0x232621a8387010a 0x12aa465c44f08e9 0xb1c1cd48cd8612 0xe9c21148cf8586)))) (q (q (q (w 0x234e02b81fc91a3 0xf246ac3c30765 0x234c10048d78616 0xb0436d86e491a7) (w 0x66c0ca82008dcb 0x236e250887a91b3 0xa7414f81b910a9 0x23761fd844890ab)) (q (w 0x1ee246fc07b0c75 0x14f440547b9886e 0x211615688449017 0x20d230cc00d0c31) (w 0x3c444d48e18366 0x165623085949137 0x127a3e0c3070f81 0x10dc170449f858a))) (q (q (w 0x1db62a6876c85c3 0x236a2b5c1410ad5 0x117437348db82ae 0x1b1e22d86c68dcf) (w 0x5a222ec45d0c39 0x116c2464169827e 0x234001808e88b7 0x23e20382e0811b)) (q (w 0xbaa170c009100d 0x113c23842eb886e 0xb423d8848880f 0x17c0ea81c488f7) (w 0xb0427241c5897a 0x12f616a8472891b 0x1ec230ec33b0655 0x1184403c2c908ca)))))) (q (q (q (q (q (w 0x118c23284fe91c7 0x239e0d9845091cb 0x1f42246c48d0951 0x200c25548e980b6) (w 0x17c0e0480388fe 0x1caa0e0c4c50986 0xcfc273472b8112 0x122c35748eb898a)) (q (w 0x3442b48ed8d4e 0x2c006858a90af 0x121a477c6a5000e 0xca42a94885910a) (w 0x1ed434048f18006 0x23d618c842291e7 0x44a47bc3190971 0x6cc0fe48f98172))) (q (q (w 0xa64450829c91f7 0x13fa450c0090172 0xe9c28744bb8976 0x23fe28c86a491fb) (w 0x2c00685190b15 0x532480c8ff000e 0x1184003800b001a 0x241611d86189207)) (q (w 0x14aa483c00d028d 0x113c3cd43c38786 0x242e1e480169213 0x2132486c48b0a61) (w 0x114a487c53d0376 0xabc48249118302 0x80a489c2a3053e 0x5fc22949158102)))) (q (q (q (w 0x246629e84c4922f 0xfa41f783030ea5 0x246e44385668ea7 0x131248ec17d0405) (w 0x21ea48fc8eb03b6 0xfd4297448d891a 0x240a373c6e70d8e 0x1632490c8871112)) (q (w 0x1a7c006800b000e 0x3400381489247 0x2c0038604924b 0x12da493c677001a) (w 0xc6433949298352 0x24b607085cc9257 0x24be31b81a90c8d 0x2c00680070c15))) (q (q (w 0x4bc02780709263 0x42c2f140718266 0x24b649685c49267 0x24c2007c00b001d) (w 0x1c2b749318d22 0x24d634e800b001a 0x141249bc16d10b1 0x1ec1ae49398712)) (q (w 0x98a49ec2d51277 0xe24280493f81c2 0x25061a684e68a03 0xe424a1c07b0ce5) (w 0x26401e439180f6 0x118c29d49458616 0x134432446788ce 0xc64353486580ae))))) (q (q (q (q (w 0x251e1ad835905aa 0x1b6a4a4c1970445 0x101434285e9085a 0x2940cc82229297) (w 0x9f449341998152 0x5743ad494d84f6 0x253e21281308eb7 0x1ef24a8c5190a8d)) (q (w 0x85c30347bd8552 0x6043d249538426 0x255611e829c8f4b 0x255e23f88d91005) (w 0xa724acc10f0dc5 0x1504277495b821e 0x20c38945418a62 0x257e0de81fe92bb))) (q (q (w 0x7fa381c07d0e05 0x217c4424961810e 0x25960be820092c7 0x1fca24ec1770939) (w 0x75443d455f8abe 0x133c25a47f3917e 0x151c244871692cf 0xe1c22447178a62)) (q (w 0x42c1444969886a 0x25b6119896b854e 0x10ac45a463d8c7a 0x1b6c224896f888a) (w 0x16b42f489718f8a 0x18f631e865092e7 0x173434289730d01 0x25d6212844292e7)))) (q (q (q (w 0x15424bbc16503f9 0xdf436d497981ba 0x2126012884886fb 0x112a4bdc59102c5) (w 0x25dc42c497d916a 0x103422248598346 0x103c45a440d8f9a 0x24a24bbc445088e)) (q (w 0xd2416649298632 0x25e2385c5030e16 0x59c11640d981b2 0x6960d281a702d6) (w 0x112236fc4350dbd 0x10ac21681170822 0x1124216841092f3 0x1474288497f888e))) (q (q (w 0x14762c7814f02c6 0x1c2a4c0c20503dd 0x76c264470b878e 0x13843ba4983839e) (w 0x23123bac5030a0a 0x1dd63ba88c5871e 0x261610f821d0c0d 0x259a4c3c06b0151)) (q (w 0x113c28a4967889e 0x6e00d85569313 0x1cfa0bdc19f02f5 0x122c279473f872a) (w 0x254626689509317 0xb324c6c1a90515 0x164195498f8946 0x264e20884449323))))))) (q (q (q (q (q (q (w 0x2656153871b0d19 0xe1422384250ca2 0x10424cbc681086a 0xe14223899702e2) (w 0x1a0434284350dbe 0x265e08080ac82e3 0x146429749998436 0x1a3434280490912)) (q (w 0x12436786888093 0x1b44cc862700f6 0xfc420a840f0db6 0x19440b886710d0a) (w 0x16b41cb85cd0bd2 0x13342a540498d02 0x9c44c281718ff2 0x1094215842d059a))) (q (q (w 0x17341cb80490896 0x18f434285e90b5a 0x12632882a70d02 0x266434489290c4d) (w 0x1a1436d806d09ba 0xe5c28184cd0ca2 0x5c416647f98d02 0x112c212842b085a)) (q (w 0x16b42e683970ff2 0x25cc21a86710bd2 0x1a141538049040a 0x254a024c6810ca2) (w 0x1b6c036899704e2 0x19420b8c6850896 0x9ac08147f98da6 0x744040894503fa)))) (q (q (q (w 0x181c03581330e76 0x22d4067827504e2 0x8343138171087e 0x18f434287f9040a) (w 0x16b42f480490d16 0x12634089730b9a 0x109432882791329 0x12631e85cd0092)) (q (w 0x144a0b8c3a70e59 0x6e4404463d874e 0x1fe608889128ca3 0x9ba404c165127d) (w 0x34003800b028e 0x126449c4929920a 0x77c0ea829e932b 0x26662148576932f))) (q (q (w 0xf6a4cdc2751261 0x4a4cec2b70576 0x5940f3899f8402 0x1ed24d0c20500ea) (w 0x6ec48a49a387e2 0x269611587ac922b 0x269e0ef81d7117d 0x1bc24d4c0890405)) (q (w 0x9e431f46f18a9a 0x128410f85049357 0x84c0ff49ad8712 0x8024d8c1af135f) (w 0x24924d9c21702e6 0x5b40f749258016 0x15ee2bd82dc936b 0x26de13a82711251))))) (q (q (q (q (w 0x9d44dcc2711261 0xa6c37881c29377 0x15342b349bd8a9a 0x265e2a68996937f) (w 0x7c21f5c2f307d5 0x8b24e0c141027e 0x41c2b841a7834e 0x2036406829e845b)) (q (w 0x24fa4c3c21d130d 0x9ec48149c382da 0x271e0da829e938b 0x3a404181831105) (w 0x153440c48838062 0x256608889589033 0x15344cb81b70989 0xa7c0e9812a9393))) (q (q (w 0x271a4e5c54d055e 0x3a4e3c54d055e 0x462007c007001a 0x261a4e6c003000a) (w 0x8743ea49cf8712 0x2746036812c8fab 0xb7a4e9c0390159 0x1c7c0f842df85f2)) (q (w 0x1264282471f84be 0x38e2ae80e293ab 0x9ec05581cf000d 0x125434b84f306e6) (w 0xbb413e84850912 0x52434980830062 0x1bc40b2816d021e 0x8ac131829d0536)))) (q (q (q (w 0x1a442a680e104c2 0x16bc15985eb1356 0x1a0400982a50872 0x4144cb455d8d32) (w 0x87403a8503027a 0x1a5c4d5c389139e 0x9f415a8931041a 0x1a64009843904f6)) (q (w 0x17ac2d7868101c2 0x1a6413c855d0c7e 0x265610f89948abb 0x202c305823f12b5) (w 0x12fc4de495b8a9a 0x1a5c1c489ab06d6 0x121c24284890a82 0x4f4305807505da))) (q (q (w 0xa7414d8105021e 0x153415282b30de2 0xdae11585eb0b5e 0x208449882451049) (w 0x1a5c09e89ab132a 0xdac15a820d03ce 0x5940b5816d0d26 0x4c21c8261127e)) (q (w 0x16bc33286090d1e 0x1a0431f80e10bd6 0x1adc2a041e78aba 0x43c30542458a5a) (w 0x222c1ed436b8222 0x7b41d381650272 0xa7c0d1845103d6 0x1534441895b06d6)))))) (q (q (q (q (q (w 0x24e401c84a8897f 0x9d4035821d10de 0x1a5c1c482711336 0xa9415984bf048a) (w 0x79c2f585af0a5a 0x916340855d0026 0xad225fc6c709e5 0x1bc6009855d841a)) (q (w 0x140c041836b132d 0xad44988205139e 0x1a5c1c4827504e2 0x17ac2d782450de2) (w 0xacc40641e783ce 0x10e2122c54d054a 0x95449841e783ce 0xa240d282628de3))) (q (q (w 0x4c0d2c2a70516 0x42c33286090d1e 0x1a0431f80e10c7e 0x1b4a406c1e70ca6) (w 0x9744dd488b841a 0x1a5444586970712 0x4c153828b0352 0x18c052488b8216)) (q (w 0x203444585ae9273 0x79e21c81e70ca6 0xc6c1ac82df06b9 0x15fc06cc13d01b2) (w 0x9143de8555020a 0xad403d82a90556 0x1a3c0f7816b02ce 0x26d41e886650c12)))) (q (q (q (w 0x10dc339863f00f6 0x1faa0b3c01303ce 0x1e042818693099a 0x19cc495835906e6) (w 0xaae2a6871e848b 0x9f43d387d50de1 0x9f449842df892a 0x5b415582af055a)) (q (w 0x91434a82df0d26 0x91600984370816 0x40c437838f0d7d 0x24c4090811d006e) (w 0x68c15782ad0546 0x7c4155822b01ae 0x1a442a6825f04c6 0x17ac21b867300f6))) (q (q (w 0x6dc26f81e2823b 0x208406c412180d6 0x1ec41287590af2 0x364292871681b3) (w 0x1a6408e816b02da 0x16bc15985eb048a 0x59c102820d0d2e 0xf4433286090d1e)) (q (w 0x79c21b867300f6 0x366329863f0026 0x1134235847f0d25 0x146429885110912) (w 0x9bc11582790d32 0x19cc03d81ef02ca 0x79c0768013086e 0x59e1b98896823b))))) (q (q (q (q (w 0x24208ec11d01b1 0x2a44cb801d0222 0x59c0358503015a 0x17ac15781210d2a) (w 0x81421b867300f6 0x83434b85af136e 0x79c0768013023a 0x36632980d90d22)) (q (w 0x36208ec19f0f3d 0x3740d341678da6 0x1a3c0d2828b0512 0x81c15386650c12) (w 0x157c2a340dd8412 0xa2421481a9045e 0x1a6428c871b0516 0x82406e863f04f2))) (q (q (w 0xa9c0b3820d040e 0x42c00986090d1e 0x153442040d981b2 0x59e0b281ea81bb) (w 0x11d20d2c4dd0ae9 0x133c33e41a785aa 0xab449341e78cf6 0x342be42078bce)) (q (w 0x2a2104c00b000e 0x61a122c20500ea 0x77409641878326 0x260405541938562) (w 0xb7e0d487a88557 0x108a059c3a70165 0x2492235c109063e 0x113c47b4525839e)))) (q (q (q (w 0x157e01481028aab 0xa2a2bac07b03d9 0x201c49245798216 0x15fe481854d01ba) (w 0x3a104c6a10411 0xf2c069400f8b66 0x182069c12b0262 0xca411b46f1867a)) (q (w 0x1e1417286c4846f 0x1c5e23482e90e4e 0xfb238fc7790cfd 0x6fc265475985d2) (w 0x2c00389068f0b 0x12fe25f84f08f3f 0x28c054830b007d 0x7600e8944807f))) (q (q (w 0x271a0f0c1e11281 0xb1424b47a98222 0x1f5605d88a0892f 0x1c22090c21d0241) (w 0xb1440b470991ca 0x201e21a89788fd7 0x1c5a3bac15f0ee9 0xb143724717886e)) (q (w 0x4861578120858b 0x1c2a183c3070fd5 0x8743ba46e591ca 0x1dd60ea89248e17) (w 0x1a523f5c1cf0385 0x1ecc20b480d899e 0x103c3e644178892 0x168c20b440f888a))))))))) (q (q (q (q (q (q (q (q (w 0x198a2d1c7730892 0x77c4754773933a 0x340a388848f67 0x1f3648180070016) (w 0x200a40bc23f0295 0x1234384482182fe 0x20960d1828a891b 0x8c2420c1f506d9)) (q (w 0x8c61c688b507f6 0xb7a11cc5210471 0x6bc49242df8456 0x21be03e895e8a43) (w 0x222e0ff81d3007d 0x7aa450c8e703f9 0x3bc3b24907841a 0x1fc4784941847e))) (q (q (w 0xa7411f814891e3 0x1fc3104945853e 0x50c0a285148c43 0x166602f859892b7) (w 0x26224afc07d105d 0x1dac3a54979874e 0x8640b981fc8ed7 0x128c01d83109303)) (q (w 0x17402a85528077 0xd8e1b1832a8623 0x8a2251c3890c41 0x8c1214989832e) (w 0x65c2904995804a 0x1dba290c2010406 0x88c053476f800a 0x118c23284fc9357)))) (q (q (q (w 0x271e10684ee9377 0x200a485c90b0ebd 0xf9a0a8c14702a2 0x76403949d785ce) (w 0x25d2039c0a50156 0x56c13f497587e2 0x12543ca49d982c2 0x276e26784b68f2b)) (q (w 0x236a4eec4cf0cb5 0x6e441c48db831e 0x278615282b493bf 0xfb23e1c2bd0f85) (w 0x7c24f1c0270046 0x2ec1f549e582da 0x119c3af43eb800a 0x203640686968ebf))) (q (q (w 0x11224f3c3190efd 0x118c31a49e98726 0x40a31ac46102b6 0x17ca4f5c0c701ce) (w 0x10742f389ed8632 0x16d40b685a493df 0x20b60c0882c93e3 0x44408781490fa1)) (q (w 0x18c03581c293e7 0x27de202844893eb 0x27e61778181090d 0x1816088810f0c09) (w 0x27ee1e083c70f2d 0x164a4fec86703d9 0xe5c2ce45638ac6 0x27ec46345938892))))) (q (q (q (q (w 0x146433f47978f2e 0x226c077814893f7 0x221c494489b84de 0x8c48e49298a9a) (w 0x27fe0ff8012923b 0x1ec2500c0250311 0x7fa27ac38b09ea 0x1a22424c1fd1092)) (q (w 0x251e1ac8319128e 0x280e2f382d50be1 0x1dba502c2d50dc1 0x9541e1476f8046) (w 0x18c0964a078f4e 0x14f446d88929413 0x239c4424893892a 0x236e109882d03fa))) (q (q (w 0x1c12372c6e50891 0x3c431640ef81de 0x1ec1ad462d886e 0xfac21b83e88e0b) (w 0x1eec0ed878087d7 0x1d6621b87588f77 0x239e08186b50159 0x4ca505c1230149)) (q (w 0x41409e4a0d813e 0x53c05a801a941f 0x9241eb83d904c6 0x98429a85330926) (w 0x2d61a284c88037 0x24e20a7c2a70a91 0x77c099454980fe 0x23a249cc4e703c2)))) (q (q (q (w 0x20b44f948e98012 0x4b407e80ac93e7 0x1b6c2254a1180da 0xd8e19d83629427) (w 0x52a50ac17d0d91 0xdc20a5c9a9010e 0x14f440a47158e2a 0x285e0bf8486902b)) (q (w 0x1e7250cc02d0e29 0x114c27a479d8306 0x153445f84ff0a06 0x12841b444f5886a) (w 0x75c0ee80ac86d3 0xcae19e832a8943 0x215a3c2c53d0f09 0x238442bc00b000e))) (q (q (w 0xcb442081c291c3 0x1a2a420c1cf0b32 0x9441044a1b874e 0x9f413d8924943b) (w 0x28860fe8012943f 0xa32511c2030025 0x244274a258456 0x7340e4828a909f)) (q (w 0x73646383b08393 0xec6211813b07b5 0x1ec2463c4670ecd 0x21da513c4c30676) (w 0x27ec2874a29842a 0xc0423e4a2b874e 0x113451547a38f46 0x5fc49f863a945b)))))) (q (q (q (q (q (w 0x8342784a2f82ca 0x10cc51686709463 0x4742554a2d886a 0x10cc51687a30612) (w 0x113c515411d886a 0x19e421986710cf6 0x289a515c435023a 0xdcc2a68a2b0fa6)) (q (w 0x19f408e86790916 0x47422984350cfe 0x14d41fa845c823b 0x180c33082110a62) (w 0x10cc33f848b0ce2 0x19fc24584ed086a 0x3944db445d886a 0x14c412486ba8fa7))) (q (q (w 0x18ec07082610036 0x134418f85cb0fa6 0x19ec25a84b909d6 0x6e40d781bb0292) (w 0x180c33086750346 0x83c108867f0cee 0x19c45178885089a 0x834312882d0866)) (q (w 0xa2a00dc205086a 0x6c327810b0566 0x189451781fd0346 0x10cc1028671041a) (w 0x10d422e8679086a 0x404411844a8037 0x52603580ad0072 0xad41f982a9097d)))) (q (q (q (w 0x19fc30186610e3e 0x19f400d84330ce2 0x27ec247401b886a 0x10cc2a684250ce2) (w 0x42c37d420f886a 0x1094107864f0423 0x83e21a84330ce2 0x10d421983a70ce1)) (q (w 0x1b041de841e8553 0x15842a883530212 0xbe42c283790b06 0xf5c1ea80db01be) (w 0x284c225832f07e2 0x6c10782a90b96 0x19dc30186610cea 0x10cc33f86710cfa))) (q (q (w 0x16aa00dc11d086a 0x11fa00dc01b086a 0x476401896311b2 0x1cc2107c2790b95) (w 0x83c31d82a981c2 0x193c00d84330ce2 0x6cc4d7431f886a 0xd4e20a85ca865f)) (q (w 0x113c49c87b10cf5 0x179c28782c7079a 0x145c12a852b0fce 0x114c1d383530a76) (w 0x19c433b854d0cf2 0xd4e00d84350866 0xde623e844d0eb9 0x3841bc82cf07b5))))) (q (q (q (q (w 0xe9c20a82790c76 0x172c21a84330ce2 0xd4e1a9801b086a 0x179a1bcc27b0b95) (w 0x83c31d445d855e 0x117414d822b0f5a 0x19c41bc8927036e 0x67c2a684330036)) (q (w 0xde618f843506a6 0x6bc0f389c70025 0x172c4a6845d0536 0xc7c00d867d0a9a) (w 0x10d41bc83530912 0x19c407082610456 0x10d431d84350866 0x6e21a801b041e))) (q (q (w 0xd72107c54d10fd 0x8b218fc13d07a6 0x10a4213842308d6 0x18443f482d705a2) (w 0x1164287422d8632 0x51425c435388be 0xadc11643798282 0xde41d3861106a6)) (q (w 0x1ec09e422d8632 0x4f41aa83da86a7 0x244448a43558846 0x20c44058959113a) (w 0x114c44e43798092 0x181c425886f07a7 0xde415682af12a6 0x2aa1bcc0490376)))) (q (q (q (w 0x255222ec0810062 0x194422e86e312b2 0x67c492448f8436 0x1a14426848f1452) (w 0x25ca247c21b0a0a 0x123e2f4848f0a9a 0x7f41a681bb09c9 0x181c01b8195015a)) (q (w 0x123c0ef85e9055a 0x65610d85050a06 0x1240ca83970d01 0x48c50941958b9a) (w 0x26f401881a5015a 0x1c8c128824d12b2 0x524282819f0c0e 0x25cc2a680d9072e))) (q (q (w 0x173402481950d0a 0x1eac30341958bd2 0x2b4054803700ae 0x10ec081405780c6) (w 0xc404a80230266 0x284c0918722812b 0x25405281a580da 0x3342a682ad0062)) (q (w 0x25640d2812a812b 0x15342e680cd012a 0x6544c282ad0d0a 0x1a044b983970092) (w 0x24c08140958bd2 0x12da049c8550256 0x181c26788890346 0x2543458093055a))))))) (q (q (q (q (q (q (w 0x1b6a049c5e90092 0x24a0cac43b13a2 0x2441bc86890632 0x1b8c06389cb0a9a) (w 0x1244b985e90b9a 0x93621689d08127 0x208c21e895313a5 0x1a14095812d055a)) (q (w 0xe442a810286f3 0x22aa216c8230252 0x10b4422860712a6 0x1244e5854d06f2) (w 0x10d434281950126 0x31c4b980950036 0x10b62f485cd0dc6 0x31c247c9e1025d))) (q (q (w 0xe43ea8102897f 0x272c25f88230252 0x1b8c06381950092 0x83434285e90b9a) (w 0x25cc21686270d16 0x10f40cc44bf812a 0x24c21684bf025a 0x1b8c06389cb032a)) (q (w 0x6c2f480490d0a 0x17344b98435012a 0x10f44a480568127 0x153404a812d06f2) (w 0x17a43d480630b9a 0x25220ccc9730092 0x22d43038057042e 0x1ea40cc80cf019a)))) (q (q (q (w 0x12404a86850126 0x25cc2e6854d0bd2 0x22d407f844a80af 0x17a42e680cf0127) (w 0x73c4a440ff8d0a 0x20407f8127053e 0x12404a80a5015a 0xc400289730a9a)) (q (w 0x173406788b500ae 0x284a07fc6850bd2 0x22d407f806d024a 0x17342f48685019e) (w 0x83421e848e81ff 0x14840cb86270156 0x1c8c01480230c0e 0x3fc4e581950206))) (q (q (w 0x15342e680570062 0x254345868512e6 0x4ca02bc5e90092 0x22dc290809f055a) (w 0xa401183530026 0x1a1421f810301ae 0x25cc04a801b020a 0x15c4ac85cd0062)) (q (w 0x252207fc0490bd2 0x2b40998081055e 0x3fc509806d014a 0x173401880950d0a) (w 0x1242f4805712b2 0x40c01180a4812b 0x2544a5843d0246 0x25642e6803112e6))))) (q (q (q (q (w 0x25602485e900ae 0x254067811f0125 0x17a434280570b9a 0x208c20740578d02) (w 0x15c2d64093858a 0x46c011810280af 0x25601880ad0156 0x3fe036838f0159)) (q (w 0x2aa08dc0c70259 0xf2c06a411f832e 0x49e01382f081ab 0x7f20cac4cf0a8d) (w 0x9020ccc1ff1402 0x104c4f441cf8186 0x23dc28684228483 0x6044d442c58632))) (q (q (w 0xe3e18c84b686f3 0x49a1e5c1f91099 0x275410084810602 0xdba093c49902ee) (w 0x122428441f783ee 0xabc1568870881f 0x12061d388f4885b 0x17e21ecc2d507b1)) (q (w 0x123e1b6836f0606 0x287225bc54d12e1 0xabc2fa44bf82e6 0x9c42ec44bf897e) (w 0x99c14c44d18412 0x12fc0b984d1035e 0x43c088857c82e7 0x5f40b985f504cf)))) (q (q (q (w 0x22240eb820882e7 0x16e225fc25103fa 0x5cc0dc820300fa 0x148404085b889a3) (w 0x15f4350823b02e6 0x822268c4d1047e 0x9ba272c27104ea 0x17620b9c17309a2)) (q (w 0x15447c44d189ca 0x12fc48e829904ce 0x9a413586a10a42 0x13440d7815d02e6) (w 0x9a6116868a82e7 0x15a135c48f088d 0x10141f884250166 0x12fe21a897712d2))) (q (q (w 0x4a268c0e104c9 0x8cc14644e5842a 0x13ae10c884a851b 0x6f619481bd0995) (w 0x1b22194c33b0ff9 0x63e0dd81ff031e 0x21403e884b07a5 0x14860c781bb042e)) (q (w 0x4aa02cc05906c5 0x85430c4363821e 0x153c14a82028c07 0x189e3a289fc8c4b) (w 0x19d62a68711144d 0x19ec33c89790ce1 0x1b8e38086928d77 0x264a380c20d0e9d)))))) (q (q (q (q (q (w 0x70a38fc8230f8a 0x2d2053c0a703a6 0x14f443540b58676 0xc9e19384c88ebb) (w 0x17ac2d781111411 0x1eb605185ae8f57 0x1960018065007d 0x28923eac1bb1231)) (q (w 0x19dc16647e78346 0x13ca3fec393070e 0x84c0094831841a 0x16c37e831090d7) (w 0x21fe1b984f28623 0x1dd2447c98f111d 0x14f4456477588ca 0x1d760db875c9157))) (q (q (w 0x25023fec38d0ff9 0x55c03248ad800a 0x1d5e4dd875680cb 0x23721f5c0c307d5) (w 0x15418848b78866 0x8c621982308623 0x49a01dc2c30075 0x119c00b41278432)) (q (w 0x222e0ab888a802f 0x52246cc4671215 0x6ec0ff414982be 0x2ee05d83ea91bb) (w 0xea188c0030621 0x84c445403b872a 0x236046802e872b 0x9ba1f5c8350025)))) (q (q (q (w 0x1e7c003861901e6 0x238c00540f3801a 0x253a445c54d0afe 0x238e211841d020a) (w 0x19247ac1b701b9 0x1b8c23848f980aa 0x1cdc0c744718d26 0x139c3d8490b913a)) (q (w 0x1cdc48f81fe89cf 0x246609785bc9223 0x46408a804f0265 0x4560c9812e809f) (w 0x64e41f819b1095 0x193a41fc9b10025 0x6cc0cc484b8216 0xd0426149419116))) (q (q (w 0x3721a0c54d069a 0x4621a6c54d1222 0x6c4101491180aa 0x24045483b9076) (w 0x20341c7494b800a 0xd62406c6730d2a 0x4c42f5494f826e 0x1a6435b853092a7)) (q (w 0x85c0ba49598d2e 0x258e35f89ea82eb 0x4ba4b9c2a70bc5 0x864301404f809e) (w 0x52e0a582028c07 0x1dd626187750995 0x10063ab84010885 0x114c28a822b0dd9))))) (q (q (q (q (w 0x26ec0494985889a 0x19160708644931f 0x170e1e386b50b85 0xf5443488a30c89) (w 0x14640ca48a387ae 0x25fc1c9871e9327 0x25dc12085f88e3f 0x17e621a88c912d2)) (q (w 0x1f2a1b1c0c706c5 0xfec4b749af8a2e 0x223a4b7c7c5116e 0xe5c07f8a130856) (w 0x170c3ff488f806e 0x10544b445c3892a 0x24223ffc59d0b7a 0x94c081490985aa))) (q (q (w 0x1d403d89fe9377 0x271e1cb8a12937b 0xe824e5c1650909 0x143a03bc07700f2) (w 0x2f41da407982c6 0x274e0cb80ac8743 0x271c2ce49d5806e 0xc7c21149c78b7a)) (q (w 0x144a18fc07b0632 0x1f861d386fb0fc2 0x8922bac1a30ae9 0x1ab24f0c1d9014a) (w 0x9a6106867d04d2 0x27a639d827110ad 0xcc619883370965 0x22fe45f83450f01)))) (q (q (q (w 0x27f612881df1261 0x196e32d844f0cb1 0x15c20d4c1a90d95 0xe9447b804705b2) (w 0xd7419882f9075a 0x225c3f4844f1186 0x241413742f98632 0x1b2e43f844a8663)) (q (w 0x21fe2da89b50b49 0x118c24488230d95 0x219c43f46cb882a 0x126c4bf8279086a) (w 0x16bc2ce86cb0612 0x1b2e23185b90e8a 0x21fe2cd85b30125 0x14922afc0310abd))) (q (q (w 0x22450a49ff84e2 0xefe1df81029403 0x1a5c34a86e30efd 0x29e3f580a6942b) (w 0x18ce31987f508a1 0x1294254830d0dbd 0x14e44038444861b 0x118c2d7859d061a)) (q (w 0x1a0a186c633033e 0x117e22f845911fa 0x1502252c1710b75 0x16ec2da85398916) (w 0x201c2ef84448a83 0x9e42e985df92fe 0xad42dc859d0a82 0x150631987450b5e)))))))) (q (q (q (q (q (q (q (w 0x26a410081af1311 0x1504009808902fa 0x16d44bc85b68a83 0x15041c285ae8c67) (w 0x262643f859c8d07 0x141427e81db0e39 0xc362a0830d0d06 0x1c54015862504dd)) (q (w 0xc34044817d1402 0x10d42d7430d8006 0x67c482430d861a 0x173a2a0c46304de) (w 0x1a0e1868625870e 0xb4c19b851b0b09 0x8344c588bb0d82 0xcdc2c2451b8f6e))) (q (q (w 0xfcc106898b1176 0x17342e485d907ea 0x176c2e485d90a36 0x4c22f80570baa) (w 0x10d4135433786a2 0x20c2e985cf0dbe 0x9ae3418337061a 0xe9c468813507b5)) (q (w 0xe241b782cf0626 0xc3404183890f1e 0xcde13580d90d02 0x1e4c4c7832900e5) (w 0xc1c48337086a 0xc3413580310106 0x27840ad822280e7 0xcde1c380ab097e)))) (q (q (q (w 0x2ac4f082750445 0xc3403980830062 0x1adc279451b84d6 0xdcc2c2c697041a) (w 0xc403983370a36 0x4c186808304d6 0x1cc441862480e7 0x10d42e7426b861a)) (q (w 0x1cc441826b0e26 0xcc2039c30d0106 0x10d4420872b0592 0x26cc48a89a9070e) (w 0x20c4d8817d0402 0x9ae039830d0b9e 0x10d446483291081 0x58449842c9870e))) (q (q (w 0x9ac01882c913fe 0x24544d982011362 0x20c039817d1352 0x9ae13c8073861a) (w 0x173c2de84350e3d 0x174c1358073061a 0x14448407384d6 0x174c2ef85bc84d7)) (q (w 0x173a164c279086a 0xb26164830d84f2 0x33c08183c71419 0x1ac0eb80a50706) (w 0x9d400343298162 0x17ac34882710652 0x3a42d780830062 0xcc61e283be8653))))) (q (q (q (q (w 0x277a194c3290b9d 0x8c219bc003010e 0x10cc2ce84490bde 0x8c62f585bd080a) (w 0x27da1dfc5bd01da 0x11242f543c78866 0x17bc25f85ea8a37 0x1822efc59d0b7a)) (q (w 0x1e1c19280670b32 0x2044373406780fe 0x253c21043258a8e 0x1a0e2ef85e68d03) (w 0x255a0acc1590ea9 0x12aa373c85f0302 0x15120d0c30f0342 0x15dc29185330772))) (q (q (w 0x13bc24882b50f7a 0x1b1c123851c89df 0x1464298890d0926 0x1fbc26b82bf09b2) (w 0x17942ee85ed0e36 0x17da123c5190f96 0x124429842bf8ef2 0x17a4219843089b3)) (q (w 0x136412383b707e6 0x17dc28c82bf07e2 0x109c4cc42478bd6 0x14c424884930f7a) (w 0xafe2f285dd0bda 0x184416786c51405 0x130c3d883130582 0x17a41d3850f089a)))) (q (q (q (w 0x153421a801b0866 0x133435984e90bde 0xafc0ca85470be6 0x14642f58247084a) (w 0x1ecc26241958bee 0x111c1be8444848f 0x1e7c4818862857f 0x216c27d81f686fb)) (q (w 0x11220fbc2e9021a 0x147c03c44318806 0xc642ab877b0b1e 0xdcc3a040798636) (w 0x51447b86128923 0x247c48744938282 0x91e29e81bb048e 0x111a262c2cf1395))) (q (q (w 0x14f42b344d98dca 0x10d424784488a3b 0xea406d8354891f 0x13ac24c84ba86ab) (w 0xd9c2654127824e 0x49a1d4c54d03fe 0x17c38a41278432 0x12543f9405f86e2)) (q (w 0x80423d836e8933 0xd9423e447b8a0a 0x24521b2c781092a 0x264426344bb8302) (w 0x140c23c838b070a 0x13dc42444cb89fe 0x13fe18c835c89ef 0x16f2291c7f70fe1)))))) (q (q (q (q (q (w 0x14ce2e9859b12de 0x113c4f345dd8866 0x1bdc20c85128bcb 0x106628c82330e36) (w 0x13d2218c4330861 0x43c2fb44f589be 0x162c08885f68bd3 0x22ac35745ed86f2)) (q (w 0x59416784531196 0x21c02e8203106e 0x28644d446138d56 0x2142dd46b38112) (w 0x8fc11e82808d8f 0x23bc363873a847f 0x222411f829904a2 0x2240a9423f8bd2))) (q (q (w 0x23bc0eb873b12c2 0x8fc4448827053e 0x23bc15685f68bd3 0x8fc3e8888903ae) (w 0xa6c440814a8d8f 0x52e11f85e90d8e 0x184a2f4c6b30b15 0x153429e85e90bda)) (q (w 0x1ac22f6c23f0296 0xdbc1c283130efe 0x232c1678699106e 0x184e04386ab089e) (w 0x11f41b784fb1199 0x18404f85ba8d67 0x11444b086b306be 0x5942f686131112)))) (q (q (q (w 0x8fc2f480870406 0x52c2a6853d0d5e 0x10744ba869880c3 0x1841b6831307aa) (w 0xb3c174868d074e 0x80c0b286130d66 0x11442f4808712c2 0x52c2a6853d0d5e)) (q (w 0xa0a030c889047e 0x225c357414b81da 0x23bc13a85da847f 0xba60be81fb03ae) (w 0x93c17480810b75 0x80a127c005100a 0x1a341cf876f0ea2 0x1abc22789790a2a))) (q (q (w 0x93c14f88330a9a 0x2302127c22b0d56 0x14fc35882f90c06 0x186c351866f0bca) (w 0x12cc11585110d4a 0x19fc174c44f0632 0x1aac127858b047a 0x18444e86af00c2)) (q (w 0x257c2dd424f88a6 0x14f435785e50d62 0x91a17cc0610cfe 0x1abc39b890b11c2) (w 0x18433f86a505d2 0xbe4413845305f2 0x143a127c24f0d56 0xc6425987e90a7e))))) (q (q (q (q (w 0x15cc17f889485d3 0x6b42b5856905b2 0x10020d6c3190972 0x8fc212869906e6) (w 0x6b402380431186 0xeb41d383a50d1a 0x133426984d505d2 0x12e42f284b30d62)) (q (w 0x1abc2a6844f0632 0x1aac12788150546 0x79414286a30cde 0x2112021c0610cfe) (w 0xab4065812b0696 0x11e2ce815d021e 0x186144850b083d 0xad2065c3190d01))) (q (q (w 0xd320d6c57705ea 0x9a415a423f8366 0x4b415288e90026 0x10cc03180cf0266) (w 0x93e21a8397087a 0x17d451884cf0be5 0x1e8c03d894685b3 0x10cc2fa88310912)) (q (w 0x10d400d845106e6 0x7fc0d88a1e85f3 0xe5c12782f90026 0x6c621f8467116a) (w 0xbfe10b821310ad 0xbfc009839705f1 0xd2e21f84670136 0x33c09981d71291)))) (q (q (q (w 0x27c04d82ff0696 0xe5c21f8467087a 0x1f4009409b84f6 0x26c12781b105f2) (w 0x10fc2338397116a 0x1cec0e981328363 0x9e407a41d383fe 0x252c00e81030046)) (q (w 0x3d60e98870803b 0x4c43389470b55 0x1674067801d01ea 0xdcc21984510396) (w 0x9ec1618467087a 0x10fc21a88cf04fa 0x3d427a888a81eb 0x10d4467827d04f6))) (q (q (w 0x75c099859c81eb 0x74e21e822103b2 0x740e9883510ad 0x13ec292853b079a) (w 0x9ec467827d01ea 0x10fc2338433086a 0x3d621f88c6803b 0x1da20e9c93f0b49)) (q (w 0x20ea127c01d087e 0x26fc0e9891102ca 0x21f21a5c43300ae 0xd2c00280b9016e) (w 0xcec2a684c9087e 0x10d4184839b068a 0x2dc098859c816f 0x1494112822903ae))))))) (q (q (q (q (q (q (w 0x10fc233843d04f6 0xc241cd83470336 0x10d400e80f5049e 0x1b2c00940b784f2) (w 0x22c40c088a0844b 0x2dc2338007044a 0x1da407a827d04f6 0x74a112c01d087e)) (q (w 0x15c469822982ca 0x8a4100424f8866 0x15c21a824f0116 0x13cc2dc408b8866) (w 0x89404580130e8a 0xdcc3b4848901ea 0x9e405b801d087e 0xc1c07a80168117))) (q (q (w 0x7621f801d0116 0x251a045c55f0311 0x10d44a0820100ea 0x1dd44a340b78866) (w 0x10cc2a6807500b2 0x280c1ab40f586e6 0x289c3ba89390626 0xe3421e83730a9a)) (q (w 0x89621a83970036 0x1ec04d80b70025 0x9f40458225128e 0x9ec229801b06e6) (w 0xe4c00b875f079a 0x15c00e8397087e 0x23f200bc2790866 0x145c29b87a3089a)))) (q (q (q (w 0x10cc02b8017086a 0x4c41885f48117 0x277427640b78912 0x68c4b985f50af2) (w 0x26405b832f03fe 0x83c08181150142 0x73c06080bd001a 0x14ec1e78489076a)) (q (w 0x119c21e83730116 0x10fc13e801d072e 0x22e219827904f6 0x4c43888b102a5) (w 0x11440d8809b05f2 0xb3404580c9019e 0xe5c00b827d04f6 0xe4c1c6843f08ce))) (q (q (w 0x76c4374099803a 0x1dd4513861d10da 0xe341c984330a9a 0x2da04dc4351116) (w 0x222c04d847911b6 0x33c1e6853b0132 0x9e413d82cd0116 0x119c1b98433086a)) (q (w 0x741cb838d0726 0x5e21f801704fa 0x76430e805d0261 0x10f421a854d1306) (w 0x10cc21a87cc803b 0x10cc079827e8117 0x26e00b859a8133 0x10d4445822d1245))))) (q (q (q (q (w 0x187402c80648143 0x122441885d880b3 0x3d437587a30026 0x9fc00d83730866) (w 0x75c1cb843502ae 0xabc2de406583a2 0x1436b801f0486 0x75c032803f0146)) (q (w 0x11440ab827f03ba 0x2de4b2839480cb 0xdcc36b80b105b1 0x2de05b8013072e) (w 0x7c13782931399 0x2c409881e3007e 0x16f40ab843d00d6 0xe5c1c684e3016e))) (q (q (w 0x54c3ce875e807f 0x4cc4888293079a 0x16f43f188470262 0xfc04b886503c6) (w 0x9fc21f8467087a 0xe34271845102ae 0xc1c04d8065072e 0x13cc2ec403f802e)) (q (w 0x4cc1e6853b0912 0x10fc21e83730fc6 0x81404f85bd002e 0xe5c1838065007e) (w 0x16f201fc0170136 0x7600b81d7003a 0x8ac28a84ed1435 0x12240f1829b099a)))) (q (q (q (w 0xf3408c853b036e 0x211c098813311f2 0xdcc21985bd00d6 0x11343878397087a) (w 0x7402c8775116a 0x153401f8435002e 0x26c21f846702ae 0xfe3828012803b)) (q (w 0x121416782f1105a 0x166219843508a6 0x251c03a807b133d 0x65c02c84e70f42) (w 0x7404c819f0322 0x26c1cb838d0036 0x10cc21a854d060e 0x5c21f846706e6))) (q (q (w 0x16611686ac803b 0x2462032c22d0c8d 0x22d41e783b50182 0x9441298467087a) (w 0x7412a80170866 0xe6a00bc09b087e 0x4f200ec06f00d6 0x24fc369810b1342)) (q (w 0x10cc02480e10b4e 0x8bc213832480df 0xa9c08585130df6 0x167c2d385a90a32) (w 0x1241d385bb0b72 0x19da04bc0170866 0x5840ad815f0142 0x10d404b87670133)))))) (q (q (q (q (q (w 0x26204bc4330092 0x285c0094099886a 0xed4060884e8137 0x3440388259079e) (w 0x9ba04fc2c702ba 0x8613a81030042 0x1d441a82710561 0xe4409e804f0026)) (q (w 0x33c01080d701ca 0x233c161843f087a 0xa24115828b0346 0x25c085859b054e) (w 0xb2c21e89c7086a 0x10d404b88cf058e 0x862d384350b56 0x86010806f0b49))) (q (q (w 0x16dc1c785430195 0x80c36482b50346 0x15c0e981651342 0x4c03a85ab0866) (w 0x841b9843510ce 0x1dec1f983d680df 0xb4416b841b020e 0x1bc1ad8359027a)) (q (w 0x16c400b85bb06e6 0x3842cf84350b56 0x1be21980570b4a 0x81a04bc1b70a39) (w 0x10f4067807104ea 0x1d9c1c5806f0042 0x1c621a86770036 0x18c2058c4350bcd)))) (q (q (q (w 0xabc097810f076a 0x2c403880cf02ba 0x19dc00d87670b96 0x10fc21e8433086a) (w 0x1f7a038c021002e 0x43c00e81530616 0x76157812f0266 0x4c3a381a302cd)) (q (w 0x153443c829b04de 0x31c0a987cf01d2 0x10fc21e8435003a 0x843d482af00de) (w 0x4bc06083b4803b 0x16ea058c0cf0f5e 0x1d9c00e80b78a32 0x10fc21e82af0162))) (q (q (w 0x57429484330042 0x6542fa401d802e 0x17cc057875c8163 0x2bc28c85f6815f) (w 0x5c010801d0162 0x1c411683a70132 0x27c13a80a0803b 0x1bc21f843d0866)) (q (w 0x2642ce876700e2 0x9b43be409f803a 0x2d41cd85950546 0x26dc074814d037e) (w 0x16dc33a84530fa6 0x8b400e809f0e22 0x1bc01084350a9a 0x10cc02b809900e2))))) (q (q (q (q (w 0x1e2c33a401d8b36 0xd644a38313144e 0xdcc21984350a9a 0x8600e83970036) (w 0x2002038c8ed0d59 0x7540ed8775137a 0x289c33a815d02ae 0x6c1b984350a9a)) (q (w 0xa2a04fc01d072e 0x68c057c10b054e 0xbfc4d881ff0cb6 0x8407a807b0026) (w 0x5740ab88cd0f46 0x26400b8433086a 0x741cb801b013e 0x1c425e86a6816b))) (q (q (w 0x34618c89da8193 0x1c406489a109e5 0x5c1b9802101a2 0xe5c00d809f00b2) (w 0x4744fa40c9803a 0x66c0518051114e 0x68422a82f1004e 0x3243d186c50956)) (q (w 0x5c21984350346 0x26400e8393072e 0x26f41ad4027813e 0x1b1425582cf0336) (w 0xdcc21984350f46 0xe5c00d8393002e 0x12c447640a3803a 0x26f410284f109e6)))) (q (q (q (w 0x9c05180210192 0x26404f8059016a 0xe5c00d801706e6 0x862198057003a) (w 0x1a2c4f3809f0d11 0x741cb801b0866 0xe9c41540278042 0x8400b86af0147)) (q (w 0x28c35540b5804e 0x26f410b88cd0f46 0x23dc03d81a30026 0x10cc21a8615112e) (w 0xe5c00d801706e6 0x2d40138021003a 0x135c2a24021813e 0xc6c21140278852))) (q (q (w 0x41c1aa409f8212 0x32622680a2816b 0x1dec2ac89990839 0x186c1d380b5013e) (w 0xb4416b80c90d46 0x2bc32f40d1856e 0x1bd422680a3002e 0xcbc38884c90346)) (q (w 0xd6c03a87050026 0x3441ab83130a9a 0x8423088b5076e 0x5c00e83970036) (w 0x1f641ac401786e6 0x10cc00b8056803b 0xbc02108a2 0x0))))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14499438098204019736582),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,98967590600848),(9,1425454),(11,15101321425),(13,131956496654414),(14,2028456387322396745344969280208910),(19,7785553997),(26,7969898747490334834823),(29,72845750544066088493457553),(31,95662880972870),(33,74961887160650264221007992),(34,56630755123279),(35,842272645986779274),(36,14362820694),(39,8117414171427267051666),(40,792727552393306248),(43,1753174),(44,1080992560946274383),(47,8634076139426088837262),(48,50581561892890),(50,1053942374201942070),(51,8191291231262745960587),(55,1013432525732102288),(56,9150666053128802877545),(57,963884132261617799),(59,247614305056168015556996513807),(60,16949685390264088041641595269128798214),(69,69823878811474970180681896),(70,510091144433862215064691474567),(71,136903627759817),(73,8892357587953001930905),(74,534852967607865303783185719431),(75,8670816494189987397805),(76,125909182701655),(77,1040455772025577518),(79,5503574027),(80,68010305411922267738923087),(81,8120975447),(83,579418808948415062281202778248),(88,16644964508),(89,6174736471),(90,5839118355),(91,16644178037),(93,8486475169636828995731),(98,64383048328715367900954771),(100,15234703447),(101,58830046756943),(105,56826155056903920744022156),(106,995394484165582994),(108,123160269013145),(110,8670987650768647307402),(113,14462634693044599930886),(119,8191327264458348617875),(127,8892253978219175354504),(134,1044962122311327951),(138,8117405160929477476500),(139,1026944424327389391),(141,8117274542246364078220),(143,936841640957558920),(144,8892389092256384262289),(147,72846451641945226757922985),(163,91819019944070),(164,68009751991586206961049745),(165,9150553435097217171607),(166,124804368777350),(167,299615645351229325294250188834),(168,74962256293718157952106630),(170,99515601338502),(172,131953543487632),(177,194620672491619),(180,2089335797133173826439968242941962),(183,1062978720112394410),(184,8120885298),(185,1080966727188471920),(186,96218610016391),(189,127008761110697),(194,8523413684433464967302),(195,126455515504777),(196,1035927981128999046),(197,1035927981531652230),(198,6174687291),(199,1058448728514699406),(201,1040455770481967273),(202,16644276337),(204,8486322025807343861928),(210,41542999814804142330039236450602590349),(211,463924643528040486),(212,3948067134974747607087),(213,481939041164943371),(214,2292159898610742275262896822190114),(222,9224430507025914781835),(224,75566571647587284057178284),(225,1053937981860438154),(226,130305752514731),(228,59927343505434),(229,75264524642109967228846280),(230,69521425955103986492752072),(240,16108069005),(243,1080992567254687822),(251,596756922740564275981603750065),(259,7600909841513789587534),(260,1080962878159519856),(261,544997684566941737),(264,6174728251),(275,14832787602),(278,7181361231),(280,14429683862),(283,8670969627573507727499),(284,11289934326156109438994),(287,72544220164528519129718957),(288,1013431975439179921),(289,837770147146154130),(290,936828446481719311),(291,1080993118353318063),(294,8301958157414907936913),(299,1044962120432017583),(302,1085496716772614289),(307,8855279414832968810608),(308,8855491115354958471215),(309,837770147750133895),(326,32439284351002),(327,851278747542053002),(328,1130507422869610665),(340,5838954551),(341,62869492815328009886416910),(351,8412728729588270227609),(354,481928594260836378),(356,16711803063),(366,12027736546106405347334),(367,98413471817775),(368,9224214310052397531275),(370,1040453574210543817),(372,58830449426511),(373,8412683685340961161351),(378,15089945614031377539106),(387,16711819465),(390,16711942327),(392,67103279127421206809239691),(399,481932994186436634),(400,262466865186225991416331452422),(401,8670969628123868012742),(403,9224435015573210218635),(404,123159195345031),(405,121509860958346),(407,1058442131310518414),(408,959382729375531144),(410,51132592922694),(411,8486434621845811880075),(412,58830449516621),(415,1126029114627170474),(416,1058470172212961421),(425,43433863626774),(433,6936818031167041331340),(434,75264524642109966758838415),(436,136905372598441),(437,1008909131405549702),(444,1040445325121503367),(446,75264524642111064458494120),(449,1026937277300465809),(456,43434669105174),(462,1080987070167130256),(464,14363025559),(468,71032730835097308901007530),(469,5839044627),(472,391858252524601359),(479,14429905052),(481,16443400372),(483,123709488234649),(485,75564800543955937297490063),(489,8671005655820032925834),(492,463919145969901590),(501,1085462629361762350),(509,1026944424662982860),(510,1121521666105204940),(515,58830852251686),(518,9187564041576979874012),(519,1908857),(520,1121521666642092236),(523,74961702850856957110714520),(524,66524480495671),(534,68915745429563624255717533),(536,136904298914000),(552,1917155),(553,1884387),(557,2454431560583041301546289728946210),(558,7674638264415126954119),(559,1753189),(563,16711983320),(565,7181320203),(568,1053968771675127846),(573,596754201993319784273983955086),(576,58829711204378),(582,74962293200719305290121384),(583,8412728729037709107342),(584,132498466873425),(585,15704121379),(587,1085496168560730313),(588,9187564044875917033643),(590,1121523315976298665),(591,136905372664009),(592,936852637952909448),(593,8892389111500119351435),(594,136349106233394),(595,13623853138),(596,1117020816129196200),(599,63778855813202),(603,9261292469422830854289),(605,8671010148973494280327),(606,468430991934480422),(607,1026944423991386257),(610,127558851551271),(613,4888645093211510583189242364878991),(616,47832447205414),(620,1085491220154286256),(621,13429734148749316948012),(626,132503030833198),(629,1085494515534741673),(631,2454451369135417437959333020500002),(635,72846525437937515333279914),(639,58829174259726),(640,8892393620597305114769),(644,991336),(653,122060287901852),(656,1058448728514699409),(657,72846488494902077646602441),(658,1026919682966642856),(659,16645005524),(660,16645005492),(661,16443408564),(665,123709958054040),(668,544997684231512112),(672,8597025012095827361942),(676,7674777866107433869448),(680,14351864145614343323654),(681,69521425946094037854437510),(682,58830784946218),(683,14942159955973048975366),(684,15089733908562725388294),(685,8121098343),(686,7583793199),(687,7969745625102869995655),(688,3187015),(689,2990435),(690,9224453029973129404618),(691,9224218816401273946282),(695,1035908187906162790),(696,2028448957264014187361744988487686),(698,94013546168367),(701,14462706763836066160646),(702,1080944184179867760),(703,71032620078056829302931594),(704,1085494518957400233),(706,9150666050929376755759),(710,1053922586415644778),(713,1085491220154351772),(715,122408203798455938494070850),(716,999913480378474635),(720,999913480378728519),(721,614088989948030822104964915352),(736,83572682735750),(737,9187564043226448634056),(750,15101255832),(751,1695900),(754,62129588461647),(764,8412728721338912678033),(766,819735405792378934),(768,837749804301860922),(769,8892357563211104788655),(770,7600900817820719300686),(771,963869287847886934),(773,123155101335686),(776,391858252860178502),(778,481941790816600143),(780,1026919683100868776),(784,8670969628123867521163),(786,114912857882769),(787,1080977169930641450),(788,8191327264457341853834),(789,8670969627573977489550),(790,972895730905047175),(791,9187564043226314367183),(793,1053968766306279474),(794,127008962429102),(798,7785340978),(802,1035927976699158551),(808,9224218816400803995787),(833,1278030),(858,125359158403281),(859,1117019166458388585),(860,1040449725315375251),(861,8634112172071934607410),(862,15033909275),(863,1026940026482163865),(864,544999334170386520),(865,126456320278555),(866,74962256293719262832951494),(868,1058448728514674830),(870,1126003273486385179),(871,481917598943272974),(872,8634076139976448901318),(873,483376),(874,132506722082992),(876,68916963067816319242608790),(877,1026944424662892697),(878,1044962122311065775),(879,132506252411087),(880,5839044630),(881,128658297323619),(883,9150666051479267565703),(884,1040449725382910154),(885,1040432131049119914),(886,1040432131183337622),(887,14315123807345938333762),(888,66800715464475091397607563),(889,1058448728581857446),(891,32989308706842),(892,16779059407),(893,6174728218),(894,1040432130981970062),(895,544997684231585830),(896,62129588273199),(897,842269899086766219),(898,43985767284783),(899,999917329071677587),(900,9150670557827942449320),(901,1121528812594897041),(902,8523233532199885226119),(906,8634076139426088599690),(907,9150666051479267893455),(908,1085496164869308585),(909,8120926268),(911,9187505493132354756753),(912,7969930299079226892424),(913,137451504312474),(914,14228807835),(915,125908511481958),(916,481917598876090382),(918,8120844338),(919,1053944579265749130),(920,3959873558),(921,463924642386993199),(922,1126029114626760843),(923,1126029114626662539),(924,53881573171255),(926,96218677321870),(927,1085497268072161425),(929,9187577545770603921478),(930,131951059410991),(931,131953073455153),(932,62129588371516),(933,69521425950599287017750662),(934,14228807815),(935,62129588273200),(937,68916963067816319242567830),(939,9150670557827942711496),(940,1040450275608486038),(941,16644415640),(943,9187577558973267247304),(944,1085491219147604166),(945,1062978719843958971),(946,8486326530506415587462),(948,136904768684244),(949,69521425950597084236365958),(950,1130521717258764434),(951,122060220260487),(952,123709958062285),(953,14361845782),(954,9224430507025579278504),(955,136905573990569),(956,991320),(957,247613398214211335395356065798),(959,62129588420682),(961,62871522110316104501043340),(962,1058470170803527819),(964,109960827576454),(966,999917878962176135),(968,8191286724913869807751),(970,75264524642109967430238414),(971,69521425977624183921295560),(972,616567892894588977933727752392),(973,544997684231815238),(975,1026919682631073959),(978,1040455772629491847),(979,1121530463808970968),(981,1008927275360616587),(982,1008903083084841096),(983,73752592536779443454320793),(984,9224435015574619799756),(986,5906292758),(987,5906292806),(988,1040450275608510671),(989,1121528813870252205),(991,16617114724944771795730637837180223498),(992,122060220801225),(993,32040297801453765893636102),(994,1013431975707648145),(995,10402545738),(996,9224430507025847910509),(1000,792729753094414482),(1002,1062978719843836079),(1003,2028456387322359833842423351623686),(1005,1777785),(1006,66528037625944),(1008,9224218816396844040279),(1010,8191322759208446902418),(1011,98417766785050),(1012,58830046773327),(1013,1053939631262097546),(1014,58829375660091),(1015,8121057372),(1016,999917878962192582),(1018,15772401851),(1020,619038935314314707081465405579),(1021,8191327264457341984921),(1022,1013426478417846350),(1023,136904298848412),(1025,9150666051479267508390),(1027,9187505493132288057501),(1028,11207893047),(1029,1058449279075721355),(1030,1080992568463441962),(1031,127558852821063),(1033,1013428126947156118),(1034,1058448728716075162),(1035,842273747645841542),(1036,8228090130622240235674),(1037,9224435015574619799753),(1038,123709555343453),(1039,579423041480217957366827696266),(1040,74962256293718160435437736),(1041,1026944424931295389),(1042,94012271190042),(1043,1126002723327918234),(1044,819754099772031030),(1045,8120975442),(1046,1040428282691068039),(1047,1085463728873414798),(1052,8486322025257252274310),(1054,1085463728604979342),(1055,842268247806033966),(1057,1013431976714690705),(1059,990895282651816076),(1061,113262180548635),(1062,9224218816400871252138),(1064,96218677100583),(1065,128658364219558),(1066,75564800543955386132258950),(1067,8412526041763293757582),(1068,792729745644511275),(1069,1040455773166624934),(1070,69823804979453883109982342),(1071,127008760782983),(1072,1035951071811723303),(1073,1121528813870399654),(1075,113259361722383),(1076,48384350765111),(1077,97318390079534),(1079,1058442681200550027),(1080,8412526042313250930856),(1081,56826413423925238221193362),(1082,842269349062525062),(1083,9224218816400871252141),(1084,824256600088977543),(1085,1085496168627437740),(1087,1085491220153868432),(1088,16644464807),(1090,8523413693231168536710),(1091,137451504312490),(1092,11745444009),(1094,9224214306203972616334),(1095,596756016009098885987321454737),(1097,9261387053816064991401),(1098,58829241442374),(1100,109406709170190),(1101,64986515114354248252702858),(1102,8670987641421523443850),(1103,8191327264458281238674),(1105,8486430115491096485970),(1106,56826413423925238221193367),(1108,8191196638075767971982),(1109,1058470170803527855),(1110,8486470650642897944723),(1111,127008962691278),(1113,6494042137350181625991),(1114,1026944424327389329),(1115,1026944424528707788),(1116,9224457533572756398253),(1118,7969898747490334834833),(1119,1121528813870227632),(1120,96768768688143),(1121,58830046748698),(1122,1085492868750647441),(1127,1080981022584717456),(1128,5839077402),(1130,16443400338),(1131,941344690761965702),(1132,9187559539076595646664),(1134,1058448728581857422),(1135,927841582420713487),(1137,846763051004346442),(1138,16175112368),(1139,4624936612328326437093035213947016),(1141,9224453029973129003178),(1144,71032878404550149320876171),(1145,123159664328726),(1146,71032730835096759883374730),(1149,1058442681200779430),(1151,16644874357),(1152,1116991675178483829),(1154,8412557571359201657000),(1155,62125561430054),(1156,4464621031426389368911),(1157,75566534713555744942579881),(1158,66528239034471),(1159,1058449279075877039),(1160,102264984453263),(1161,619038935314314707081465405594),(1163,124806852108455),(1165,1126003273486483626),(1166,824254950485975175),(1167,9224453029973129044138),(1168,9224394456786271568042),(1169,1053941280395296874),(1170,1026919682631098536),(1171,927840490828922958),(1172,564568062428483457799081492630),(1173,123159127613515),(1174,117659959230487),(1175,8633913996085943459883),(1176,123157383315624),(1177,12483526683),(1178,1035926881885814886),(1179,56628808704047),(1181,43435675926575),(1182,463918595677175855),(1183,5838921766),(1185,123159127121935),(1186,75564800543959784178663558),(1187,8634112172063478898702),(1188,131953275027628),(1190,1121509568456892494),(1192,15905792060),(1193,1008927275427774604),(1194,9224218816401206624403),(1196,1117024664420089972),(1197,671779),(1198,8523395675534191108231),(1200,932341891634380939),(1201,68916704736806203980669064),(1202,824255500577259655),(1203,62129588461610),(1204,123709555335313),(1205,483378),(1206,483383),(1207,8412728729587934273681),(1208,8412728729584041926801),(1209,12483526717),(1211,8412728729588269785233),(1212,58830785011762),(1213,224307486441571),(1214,8412728728488490205329),(1215,9187505493132355174557),(1216,1085468127255675049),(1217,1126029113016328365),(1218,1022417732472324178),(1219,8892267487368790024334),(1220,132506252460176),(1222,481918149437284378),(1225,66528037658684),(1226,837770145803919495),(1227,1067475719784079514),(1229,1008906933925937305),(1230,5839020054),(1233,14563336214),(1234,12013199415),(1235,1121528813870096557),(1236,932341341542989959),(1237,4868293340527363209823885051658376),(1238,1121528812259319953),(1239,134697758580828),(1241,824254950418817166),(1242,463901001410535438),(1243,8412557571358731739286),(1244,1008906933389033625),(1245,972877035583225992),(1246,96768432398351),(1248,3154403342),(1249,56630687752239),(1250,1121521113329107097),(1252,8670987650767372263578),(1254,12483518599),(1255,8892262983769162653838),(1256,8117490716677812420753),(1257,936841640957542536),(1258,936841641494454412),(1259,67103352950441143818174599),(1260,15369420952),(1264,72543223819645216823033992),(1265,999917878961627271),(1266,463901001343385614),(1268,68915745411548675520536718),(1269,7969961800084342595720),(1270,128653330079819),(1271,1053955572972093522),(1272,1035927979517403175),(1273,69822365957758154433585297),(1275,1013431976379154585),(1276,1040455773166362759),(1277,136353267228750),(1278,130307161825448),(1282,56630687948822),(1283,1121528813870317779),(1284,8117274542246028517515),(1285,66800826086393288456257672),(1287,10402054158),(1288,4462667441652123926058495919726737),(1289,8412728728487953268889),(1290,1080992568866242634),(1291,1040455772025577647),(1295,1121521663084945561),(1296,96768433111086),(1297,93469629595694)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2500204,get4 s2500204 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2500204 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x992010c21511f5 0x2be146823303d2 0x1be222806f0895 0x1da2068c1570e31) (w 0x14d2079c3e9075e 0x113c25a40f587e2 0x126208cc6790cf6 0x101a08ec86303e6)) (q (w 0x24b43da41538916 0x100c20a805702cf 0x6461f887db0c96 0x3f4052419b8c7e) (w 0x67e0c8844a81fb 0x686509801712ed 0x25f20d8c24d0db5 0xac20dfc0cf024a))) (q (q (w 0x25c42f041cf83ae 0x27450941d38c86 0x27601c882300da 0x74e2d281d30c7d) (w 0x76e0e984350c7d 0x18da08fc037023d 0x40c17b8855029e 0x48c41181290c96)) (q (w 0x24413e81bf084a 0x18c32486db0342 0x65c056888f00da 0x153431c85fb0c82) (w 0x5c08f803703b6 0x190c2f0863f03a6 0x1b6c0df81028247 0x8c4e9812980da)))) (q (q (q (w 0x190c01b811f0246 0x74c31f80170bc2 0xe9c471411f8b4a 0x15c2a689830626) (w 0x16942f0806b0866 0x48e0e9863f03ae 0x191c49786cd063d 0x15340f681a30246)) (q (w 0x18ec102843300ae 0x74c31f81db11be 0x47c274822303ae 0xe4431b41238c3e) (w 0x208c45e80d7110e 0x5c2a686430896 0x18fc2f080cd0b4a 0x6440ed863b03a6))) (q (q (w 0x87441481ed0346 0x187c46f81230c92 0x169408f863f03b6 0x7d45054123840a) (w 0x53c31b8723110e 0xbdc01c827b0c96 0x66c22584251046 0x84c10d88290c92)) (q (w 0x18e42fd86410246 0x5c2a685e10c86 0x169408f81d30c7e 0xa9c08580608247) (w 0xe405681a50c6e 0x66c22584251046 0x5c2a685e10c86 0x48c2d281d30c7e))))) (q (q (q (q (w 0xe4411819e80c3 0x184414806b015a 0x5c08f85a50246 0x178432181d30c7e) (w 0x58c05140618b8a 0x48e075860a823f 0x53e1d183bd0a1d 0x11740548063028d)) (q (w 0x97a0c8c21b107a 0x8cc14681a310a2 0x12ec0a6889c8337 0x58c2b184da833f) (w 0x72c3ca849e834b 0xb0c24d8768837f 0x141c1cb800e83a7 0x57c0ad8161040a))) (q (q (w 0x834350846508c6 0x78e13c85d283bb 0x28a0f4c7f50d3d 0x2640f481ff889e) (w 0x181c49a81e30d4a 0x2660ad816102be 0xc4c0b781ff0d3d 0x119414581a311a2)) (q (w 0x195c08582a7126a 0x56c0b0815f0c0e 0x2660f186a50132 0xe5c28182050569) (w 0x5840ad8465001e 0xbec3cd400f82be 0x1b041d2850d035a 0x240421184210852)))) (q (q (q (w 0x119422b816f0626 0x57c49a86670c1a 0x5be352816102b6 0x54c0b2814b04dd) (w 0x3c350816f0d3e 0x1a94144822f0456 0xa9c49a828b0346 0x42c0af816102b6)) (q (w 0x3e04c81e30cae 0x5841f484050505 0x174a0a5c43302b6 0x22b41d9814b01da) (w 0x78c23282cb0faa 0x3e230800f0132 0x1e6c16780f50fe1 0x122c007869f089e))) (q (q (w 0x10cc0f186a50596 0x56c0af89350132 0xe5c4fb400f82c2 0x10cc2f7887f0ba6) (w 0x26400786a101eb 0x23941cb8220801f 0x118c0af815b09fa 0x1314382409988ca)) (q (w 0x16cc3fe807b03de 0x4c0ee82cb06e6 0x52e23084630dba 0x1ec0f7816508fd) (w 0xec20b7c46308c2 0x1d41b68313074e 0x181c0b282cf03de 0x6c086847f08fa)))))) (q (q (q (q (q (w 0x2640a5816f0cee 0x3c36e801303ba 0x5840ad846308c2 0x24fc321400f82be) (w 0x5840ad810d0c0e 0x11fc0b2800f02be 0x230a04cc46108c6 0x174c09d8405103a)) (q (w 0x1a7c44a837304c6 0x42c37b410d8c86 0x1f544b686568277 0x4340a5c46508c2) (w 0x190c04c8677115e 0x3c31a847f02ca 0x1184407846108c6 0x204c2e9409988c6))) (q (q (w 0x436321826301ae 0x5be4ec841508cd 0x1c9c04c84ff0ced 0x52c31a40998d3a) (w 0x1bfc34e80990d3e 0x43416780f50d42 0x5bc352893f0d0a 0x14c204cc00f0c86)) (q (w 0x120c49a846d11fe 0x5841d383db059e 0x118c0af815b08c2 0x181c07081650d4a) (w 0x5bc0ad816102be 0x43604c800f0c86 0x2404486847f0d39 0x5840ad846308c2)))) (q (q (q (w 0x1a9404c816502be 0x43407a86a102de 0x283a007c691001e 0x182a04cc07501ae) (w 0x166a07ac5af00fe 0x2f42e0410d81da 0x52e07683df0c5a 0xdba0adc4490b9d)) (q (w 0x1fc07684370c4a 0x4361d0814b021a 0x14e029805d0259 0x43608683e30741) (w 0x173c05e81230741 0x10dc2d782370297 0x25820afc3a107c6 0x21740fb808700be))) (q (q (w 0x20e20b0c451086e 0x5840c5808700be 0x17aa0b0c4370c52 0x1fc1b8805d1412) (w 0xa43688161073a 0xb1c0af810d0c52 0xf8c3f883c1078a 0x5861d0843707be)) (q (w 0x21e043805f0405 0x4b4029804d06e1 0x4f40578652809b 0x136030804d1266) (w 0x13402a805d06e1 0xf1406b80870026 0xf7c1f187f10782 0x57c1d08161086e))))) (q (q (q (q (w 0x113c39c404d821a 0x14e2c6856f0c02 0x17f202ac4370f21 0x134196805500a6) (w 0x1fc416380bd073e 0x216c21b83df07c6 0x57c22883a102c2 0x1eac0a5404d821a)) (q (w 0x1fc41e283c1009a 0xe841f183df086e 0x10dc1138442809b 0x2f402683a107be) (w 0x156260854e80a7 0xe1c08b83c100dd 0x1341d083df00a6 0x4c2026c00f021a))) (q (q (w 0x25ba029c0690de2 0x1374246405d801e 0x1a638484e10e12 0x1afa037c00f0599) (w 0x3c36c4087801e 0x2f60078116815f 0x1b12086c00f07f5 0x3c3cc4117801e)) (q (w 0x57e00784108297 0x320b0c00f0db5 0x3c005400d801e 0x1e00780068017) (w 0x1ad20b7c00f07f9 0x3c175418b801e 0x7760078618835b 0x21c20f1c00f1169)))) (q (q (q (w 0x3c48241e9801e 0x7fe007891283ef 0x201a107c00f0ea5 0x3c4bf4215801e) (w 0x89600789708443 0x2492113c00f136d 0x3c4114229801e 0x8de0078a1e8467)) (q (w 0x24a2126c00f1189 0x3c473424f801e 0x956007885684a7 0x10b20d0c00f0341) (w 0x3c0494259801e 0x98e00784b68127 0x12fa132c00f116d 0x3c292426d801e))) (q (q (w 0xa0e007838284ff 0x1e7a165c00f0ff1 0x3c44742cd801e 0xbae007871e85b3) (w 0x17e2178c00f0c05 0x3c4f442f7801e 0xbfe007848e85f3 0xdf2184c00f0b85)) (q (w 0x3c15f431b801e 0xc7e007840c857f 0x6c2045c00f0115 0x3c04e41b1801e) (w 0x4a60078128813b 0x1232007c00f12c5 0x269414e432581a2 0x741ad432d854a))))))) (q (q (q (q (q (q (w 0x198c0708772803b 0xaec15e882a8677 0x1ee40268758868b 0x68c460835c809b) (w 0xaf415c82b70972 0xd3610d85a88697 0xadc49d434b8696 0xd2c00983558572)) (q (w 0x3844ce434b8cc2 0xd7e1a2866e86b7 0xd2c1ad86630c5e 0x198a1a5c4ad08a2) (w 0x10d421986610c22 0xaec15c82b70cca 0xaec15e873886b7 0xe0e07083da86fb))) (q (q (w 0xd6c1a587f50cd5 0x14121a5c37d0c9a 0x6ec3ea84f7069a 0x114c12d837d0c9a) (w 0xdf4326434d8696 0x13e4485819886b7 0x6ec45587d506c2 0x96c2a6837d0c9a)) (q (w 0x6661a6834b08a6 0x6660cc87f506b5 0xadc0cc87330c45 0x6661a58669057a) (w 0x11bc1ab84910965 0x19a415e82b9056e 0xd360cc866b0696 0x122427e83850cc9)))) (q (q (q (w 0x12cc26682b708de 0x19a40cc866b057a 0xd3433082b90696 0xaf415b87328333) (w 0x102c20185ce856f 0xcec15b8669009a 0xd7c31183550cc2 0xae43e38814856f)) (q (w 0x1dfc335433b8576 0x19b415e82b90676 0x14520ccc2b70332 0xaec15e81990456) (w 0x62c374419986b6 0x202c4a242b7809a 0x19bc13c85c88573 0x6660cc8639068a))) (q (q (w 0x114215dc2ad12a9 0x75c11142bd8a7a 0x9dc00342238f06 0x15c24085d68677) (w 0xd2e03983458b96 0x19721a6c2131165 0x63c0c4435582e6 0x209c12a41898d92)) (q (w 0xd5e0dd818f111a 0x3121adc5330b9d 0xf0410740c5875e 0x5c1b4420f885e) (w 0xae629e82b886bf 0x223443a82bb03b9 0xcea14ec29d053e 0xcd42b8436184e6))))) (q (q (q (q (w 0xd7420e84230082 0xe9c1fa83f30ef6 0x69c30740418332 0x820d3c13f028a) (w 0xcd62a688b9122e 0x1a9c33c822d0d0d 0xee421486ee86d3 0xb5c2a88079083a)) (q (w 0x2d404f83db05a2 0x1a1c1d388a30c8a 0x1a6c30786930866 0x1efa1bec19906a2) (w 0xfc4225438b8332 0x10a41c583d5071b 0x1a6c3078425084e 0x1aaa1c7c09f016a))) (q (q (w 0x15fc266835f0fde 0x27243c288190986 0x107408286590626 0x17c41c786fb031a) (w 0x5c2198687074e 0xdf422983510a9a 0x152c152813086bf 0x1d8c2b281e1099a)) (q (w 0xdf629e845306be 0xe3e2dc82630d2d 0xe4e202819d13d5 0x4a204bc2af012d) (w 0x104c119409d813a 0x761b9801c8253 0x2f2094c129057d 0xe5622484450856)))) (q (q (q (w 0x8942dc41298252 0x22f4119439d8bb2 0x75c0a443a18896 0x6c442382670562) (w 0x5c13883a10876 0x31c072809d073a 0x6c600285b90bb2 0x6c432483f110d1)) (q (w 0x28c35841b1874e 0x1594226845303a6 0x6c422582330656 0x5c21a868b00b2) (w 0x98c00484330036 0x1bea02cc5b9044a 0xc2c13241b1884a 0x27ac1c9803d0582))) (q (q (w 0x16602c85d8807b 0x1720ebc4351085 0x1642fa405d8866 0x98e0cc859680b3) (w 0x1562132c1990aad 0x66437742678332 0xcae0cc85508563 0x5a2000c1990001)) (q (w 0x66422d41698332 0xe860cc84ee873b 0xd5a03cc19900f1 0xaf449041998a7a) (w 0xafe21a82be86af 0x11a04bc15d012d 0x26242d740478012 0x167417b85bc8747)))))) (q (q (q (q (q (w 0x1e2419842f78bd6 0xec619582b0875f 0xed60bf80851079 0xef603584a101a5) (w 0x2921e2c0051329 0x84c4f043cf813a 0x9d413880ab000e 0x17521ebc0170062)) (q (w 0xf7e15a85db0a72 0x81410689650025 0x1d1a1efc5d907be 0x25ac369822b10f2) (w 0xf141ef83d70b4e 0xf8e002870c87bf 0x4c15388250405 0xf141f180d706a6))) (q (q (w 0x6c1f1c10b0306 0xf5c2d343df87be 0xf5e1e283df0b8e 0x172a1efc0e90e19) (w 0x141ef843507c6 0x22c4c385a687bf 0x178c2e3827504e2 0xf5c1e2801707be)) (q (w 0x16ac25e85b487bf 0xf8e28280ab0912 0x2942e5809d0bcd 0x8140f7886700f6) (w 0x5940c3802907c6 0xa621a81e5002e 0x3a404ec031079d 0x5c2e585e70b56)))) (q (q (q (w 0x8ac4b543cf886a 0xe4406b824287c7 0xf5c0028029079e 0xf7c2198049078a) (w 0x90e138859a8053 0x80441e821904fe 0xa4009817d0406 0x169a014c3d7078a)) (q (w 0x171c07485e3013a 0xa61e280170052 0x1ec155409d84f2 0xf1400b85cb0b36) (w 0xaae04e843502ca 0xaaa1e2c09d0b79 0x9ba155c013030e 0x2742e382ab07c6))) (q (q (w 0x9ae002826b0e1a 0xa2139c2730051 0xef42cd40298676 0x7c1e282730052) (w 0x273400b800504d6 0x88c069401f813a 0x141de806b0066 0x8b43e1402982ba)) (q (w 0x2d404f85150c36 0xce1d3863d0a32 0x10d401981710cfd 0x9e4074826f0456) (w 0xce0c184690022 0x58c28782390a29 0x99c13285910ada 0x8b405a809f0b7e))))) (q (q (q (q (w 0xa14008825b074e 0x172c0198469003e 0x10cc02b84350066 0x15c50285ca8023) (w 0x175204ec3690067 0x10cc06b80e90066 0x26aa019c4350022 0x3a60c38179004a)) (q (w 0x25240fb819d0159 0x1d5c31380e904de 0x15343d882c10682 0xcc0f2801f002e) (w 0x4422980dd0346 0x34a056c4350006 0x9d428285bd03c2 0x7dc1478293032e))) (q (q (w 0xc13785410476 0x79400f8017000a 0x2ac43340d38066 0x7ac0f8820501d3) (w 0x34c0b28187004a 0xc06e81a3015a 0x4422981e5002e 0x4d41a240ad886a)) (q (w 0x70c1278275013a 0x79400f8003015a 0x10d400884330066 0x44c0a480b6813b) (w 0xa9402b829f0c7a 0x15340028003056a 0x2743ad801f002e 0x10cc019826f0456)))) (q (q (q (w 0xc3c04a808c815b 0x12a40b08113060a 0x140c2828069132e 0x10d400b80050006) (w 0x15d4056406982ae 0x79400f806904d2 0x8ac35d809d0eb6 0x10d4219803304de)) (q (w 0x12c0b440698022 0x24f41d581ed03de 0x18f416a824b00f6 0x1a410282b500ae) (w 0xcc137822b0d76 0xda404e81c708be 0x1a621a80110866 0x7640f780a510cd))) (q (q (w 0x23621a8017040a 0x10d400b80e903dd 0x10d400b80e8812b 0x2ae00b80aa815b) (w 0x140c0ef88810535 0x7c40d180ab0e8a 0x940468095015a 0x15340348165030e)) (q (w 0x440f2801f002e 0xc04e88f5013a 0x44229801f086a 0x61c01280a680d3) (w 0xa42de40258006 0x9413782790526 0x1fac0ea85030c4e 0xcc0f280170346)))))))) (q (q (q (q (q (q (q (w 0x1a41b088f504ee 0x10d400f801108a6 0x4141a540258006 0x153413c85bd03fe) (w 0xd8447a82770866 0x7c008845300d2 0x960128003086a 0x9bc115863300ad)) (q (w 0x5f40d7891d069a 0x10cc00f80250026 0x25e42eb40298022 0x35c13782270456) (w 0x1a22019c17d140a 0x6c1aa80330bca 0xda40128013050a 0xa400884350866))) (q (q (w 0x20441e4033803e 0x864121825480d3 0x1a60be80690402 0x9bc192823b05e1) (w 0xd8401980690046 0x5f4008801f0052 0x4c1e980250026 0x10d400f8011004a)) (q (w 0x3c40d640118006 0x8e18e81aa803f 0x16e434b82250bb1 0x1bdc03040258bea) (w 0x1a6413c80608053 0xd72019c71b0dee 0x5bc3d3406985aa 0x9d40f4408d917e)))) (q (q (q (w 0x4071409584e2 0x55403e8190813b 0x1a54162825e814f 0x17aa055c63f0346) (w 0x24c405581050576 0x1b8c41681770c16 0x59434a83190972 0x16bc0d181af0372)) (q (w 0x1d44de820111ba 0xf2c14e40ab8a9a 0x15340bb818104b2 0x121c18c8898815b) (w 0x2b437984510d2a 0x42c42c828c815b 0x2de21985cf01b2 0x12e437189f30159))) (q (q (w 0x68c34a83190156 0x19cc2a6884d121e 0x16bc2f585cf01b2 0x2b40688a1481a7) (w 0x2ac34a836b0632 0x34c12c852102ea 0x17ac2d780b70ca6 0x173c06c867304b6)) (q (w 0x1a62055c433086e 0x109c2148279073a 0xcc06e8471045e 0x114c34981650512) (w 0x71c0e886eb03fa 0x194c138810b1262 0xa9417c825900fa 0x9d41df80d90c12))))) (q (q (q (q (w 0x18fc2d784370b9e 0x27203ec4330156 0x26f409e835d0032 0x1b8c2aa80230346) (w 0xc6408586090d26 0x1bac3f386ec8033 0x1fb41d680188047 0x6cc49840198d2a)) (q (w 0x6443780dd04e2 0x364339802308a6 0x42c31f85af0b9e 0x194c43b82268033) (w 0x3b413a807d0032 0x15341e880ab0c7e 0x10cc21b85cf01b2 0x16bc10989b88033))) (q (q (w 0x10cc2e780d904ea 0xa9c37b40238032 0x42c011806100fb 0x2ae10985ae813b) (w 0x48a056c2170b5d 0x7cc01740b781ce 0xc44dd891b07c2 0x194405b80230102)) (q (w 0x27432982ad0a9a 0x2b449885af0bd6 0x173c00c80d90156 0xaec30540238866) (w 0xab4328802306d6 0x24c42f5809d0ca6 0x36400c80ab015a 0x66219854d0b9e)))) (q (q (q (w 0x8e07580311375 0x1a62017c71b0d31 0x643b740818832 0x2ae3e08232813b) (w 0xd620480eb0069 0x2b61f480cf0765 0x1c8205bc3310765 0x1ac037800705ce)) (q (w 0x278c052400780da 0x16ba068c0190062 0x56c00c80d10892 0x640ad40d18032) (w 0x8cc092803481a7 0x33c00340358896 0x16bc01880230206 0x34406980eb006a))) (q (q (w 0x292003c0190a36 0x21c0368031013a 0x1c20285af0bd6 0x8e2ee85ce800f) (w 0x8cc2224007800e 0x166c2d7859d080a 0xd6003830b0032 0x2762e7805d0b79)) (q (w 0x9fa018c0350062 0xd61008203032e 0x111411983b313ad 0x40c0028019019e) (w 0xc42ee840501d6 0x34406a844481a3 0x3ac20289bb0206 0xc400280190bba)))))) (q (q (q (q (q (w 0x33c3a6878c81a3 0x173c01880eb0206 0xc606880190bd6 0x1f7434982ef0fc9) (w 0x1a641f880eb000a 0x6412680250816 0xc400385af07fe 0x73a003c0d10b9e)) (q (w 0x18c5048131019a 0x43405584448063 0x6422440ab8032 0x18409d85e281a3) (w 0x17602e8973077e 0x235a02cc0590af9 0x101400389eb0726 0x643b8839a81a7))) (q (q (w 0x2dc1f340d5880a 0x6406a83010616 0x35c39840b7880a 0x24c2d380b701ab) (w 0x642cd859d01a6 0x3b444f40b780ba 0x24c46780b700c2 0x166c2ce840501a6)) (q (w 0xeca02ec01900ba 0xb1c1a183470236 0x33c504860a816f 0x2dc037820f01de) (w 0x16bc2f580070032 0xfa069c5cf01da 0x182c488805b0dfa 0x19cc1b980d30182)))) (q (q (q (w 0xc0400382f3059e 0x1a6201fc3dd00ba 0x16e1f8840b0ef2 0x64076803f07d2) (w 0x20201fc05d0b9e 0x1062040c5cf0816 0x34e0308653054e 0x194c01f80d500c1)) (q (w 0x1c9405b40dd80ba 0x281c1cc82c7016f 0x34c34c80dd07d2 0xbcc2f585cf0032) (w 0xa9c0408301000e 0x174329803f00c2 0x2dc00c83ee807f 0x173c04383ff0bd6))) (q (q (w 0xad410287ac8103 0x13c09682a51222 0x20407d80e701ee 0xd1c0c5803f0bd6) (w 0x20602e85cf010e 0xfb205bc0190ff5 0x184329801901aa 0x173c01f8081016e)) (q (w 0x1cc4030403f80ba 0x20606b80ed00bb 0xa9c37b827903b5 0x1bfa05bc5cf0216) (w 0x16240b283f705f6 0x9240d182f503f6 0xacc144828b0a6a 0x13cc2988085040a))))) (q (q (q (q (w 0x1a642c286b70026 0x1a3c34b810b016e 0xedc02686930c12 0xdfc1c48283010e) (w 0xf442e785af0ca6 0x1672026c03f06e6 0x1341c3859b0252 0x16ba01fc019007e)) (q (w 0x13600c859b13ee 0x4a05bc03f01a1 0x71441740d1810a 0x1cba069c0850eae) (w 0x804101859900aa 0x64026808506da 0x9437f8165007e 0xdb41b782cf01a6))) (q (q (w 0x6401f804d010a 0x15605b86930d32 0x18205dc0bb0ec9 0x2ee07380bb126e) (w 0x4c349800701ea 0x4c00380ba81a7 0x3b416f87648177 0x1a5410281a903b6)) (q (w 0x182c03186210152 0x15400980d30176 0xfc02680070032 0x2dc34986530bd6) (w 0x1524007860a80ab 0x17ac02a82c10072 0xfc0268007016e 0x1c1f1876480ab)))) (q (q (q (w 0x19c30580e70ca6 0x1bc01f804d0032 0x1014003840907fe 0x1b541c740bb80aa) (w 0x814244844d067e 0x1bfc23984750346 0x1d416789e5136a 0x34e0b6862b0646)) (q (w 0x1a540d482450e51 0x2ec030816d01a6 0x1a4c32980190026 0x10241ff806f00da) (w 0x1a642f5803f009a 0x9205dc055080a 0x214054821b0fba 0x1a4c1f880190176))) (q (q (w 0xffc037806d0d32 0x17ac01f804d0812 0x13404e8055080a 0xfc1e3404d807e) (w 0x243434940558046 0x27602a86990a32 0x151a05dc81b0ead 0x92069c519054e)) (q (w 0xfc00c809d0176 0x13406984cd08a6 0x27602a86530d32 0x643ab82c30a45) (w 0x2ec48680248177 0x133428c803f0032 0x194c34c869301a6 0xe7429840bb80aa))))))) (q (q (q (q (q (q (w 0xba428883a5045e 0x124c22784d309aa 0x27434c85190d2a 0x19cc349869901a6) (w 0x13602a8653009a 0x10243608757071d 0x133402680bb07e2 0x8c01f851901a6)) (q (w 0x1a4c34c86530bd6 0x26bc012404d80aa 0xe400589cf0ebe 0x18842a48695006e) (w 0x16bc2f585cf00fe 0x9ec0064055884a 0x1fe00c87070e16 0x1fc305827b00a9))) (q (q (w 0x6404788d9135a 0x173c20585af000e 0x2043b540558862 0xb0401c800f00ff) (w 0x1c00c80550f2e 0x173c20585af0bd6 0x6403f40398862 0x22f40e64055800e)) (q (w 0x39c06387070e96 0x17ac003801900aa 0x1562e7840b0b5e 0xfa403780c113a1) (w 0x6407380c70e0e 0x2354167874280ff 0x3e400c83e907da 0x18842a48695089e)))) (q (q (q (w 0x154047807f0c16 0x16bc2f580070032 0xe42e7840b0d26 0xfc02684310ca6) (w 0x73c48880a88073 0x136031804f1412 0x1a54263847701e5 0x24437682810fd2)) (q (w 0x340e781d10152 0x304061812b04a2 0xfa41f68037073e 0xfc003801913d6) (w 0x31c07380090072 0xcf415b805b0ce6 0x8cc037806d0692 0x109400c80390e0e))) (q (q (w 0x20620488bc80ab 0xd72047c4cd01a5 0x1bb401440919286 0xd3c18980910026) (w 0xfbc33982cf011e 0x1ae415286530d32 0x102c08280c1017e 0x1fc0968133080a)) (q (w 0x204037805500da 0xe438380e7007e 0xf2014c0c70032 0x1c01485af080a) (w 0xca014c0e70462 0x194c15384250216 0x2b40994033816e 0x1bdc39882a501ae))))) (q (q (q (q (w 0x194c030810b0032 0x1c014860b00c6 0x2dc01985af0bd6 0x13c128804c8073) (w 0x3b41f483b3019e 0x16bc2f5803f0032 0x1c01480b70c16 0x4a019c0390066)) (q (w 0x244407e40398436 0x16bc2f589530266 0x1094153871a807b 0x1a64329803f007a) (w 0xa430580630816 0x10142d785eb000e 0x109438d403d8066 0x1340188a10809b))) (q (q (w 0xfc48885af0bd6 0x1a641ff840900de 0x1c014860b0816 0xf41528033080a) (w 0xc408080a48063 0x17ac2d7860b00c6 0x1c0148033080a 0x4aa011c023007e)) (q (w 0x13fa014c0cd055a 0x14c167867300ea 0x1db434a80af00ce 0x3b415c83b3085e) (w 0x4ac06788730596 0x182c08881b50262 0x55c03582af06c6 0x8c003801902ba)))) (q (q (q (w 0xc62d785eb0b9e 0x8c014827510e5 0xf610f80fe8067 0x151a01fc05b0b9d) (w 0x1a5429e8327099a 0x1a62026c5191326 0xf434b804d0eee 0xc400585cf006e)) (q (w 0x14ac01185eb0b5e 0x1094017403d858e 0xbe2e787ab04fa 0x33c037830113a9) (w 0xa9401f803d005e 0x24018800b0066 0x17ac08880290b5e 0x2562026c0230b9e))) (q (q (w 0x64296851905ca 0x13c13e8698809f 0x33c037804d0076 0xa9401f803d005e) (w 0x2c00485af0066 0x173c2f581110052 0x142004c0310046 0x2c01b8009032e)) (q (w 0x173c01181110052 0x2601885af0bd6 0x3401b819704a5 0x39c0638029025a) (w 0x1c004860b021e 0x16bc2f585cf0046 0x8f406240098062 0x22f401b806f001a)))))) (q (q (q (q (q (w 0x3c08780e7018e 0x18c036860b010e 0x17ac2d780310012 0x1e01180070b9e) (w 0x4a420289690b39 0x26003801906b6 0x17cc276853d0f91 0x32c1f2848908ee)) (q (w 0x179c058814b0a76 0x9040f183c10792 0x8c2ce85930bea 0x11141b984250ee2) (w 0x641ad84050892 0x1dc40558009000e 0x641ad84050892 0xbb440f4007800e))) (q (q (w 0xb72001c00312ba 0x4a004c2b10ac2 0x6421c400b835e 0xa943f085c6801f) (w 0x1c6c1d3818d0a32 0x112c212854d0bb6 0x15c2e783f1002e 0x74c1be40238032)) (q (w 0x175c1898a050466 0x41409a85bd0b8e 0x1bec0c6822d083a 0x10d401185cb074e) (w 0x112c212801900ae 0x8e1f885cf002e 0x4a014c6e70025 0x63c12a402f8332)))) (q (q (q (w 0x1f5a018c8ab06ce 0x2cc21187b7084e 0x1ed406d80df026a 0x16fc2e88023074e) (w 0x10d42e580190b9a 0x9c413f40238b9e 0x5fc37e89b30402 0x214a019c0850046)) (q (w 0x194c0b282cf0d92 0x38449f873107b6 0x364042803303b6 0x3c1d385af0046) (w 0x2082019c01900ae 0x247c1d4403782f6 0xf604a80228077 0x8a01fc94d0045))) (q (q (w 0x6cc01d404d84ea 0xd9c12a403b8a9a 0x8c138804d0eea 0x22e401d404f8a9a) (w 0x3642a6800f009e 0xee01984530046 0xd434c816502a5 0x36434b827104f2)) (q (w 0x1a5401986930046 0x273c01e40358076 0x3c04280350436 0x8c06c85eb0b5e) (w 0x194c35e819a806b 0x3c042803500c2 0xee2d7802301b2 0x62401880cd0abd))))) (q (q (q (q (w 0x214011832f0d92 0xc5c19c841c8063 0x8d419583bb0562 0x1b8c4bc846b0a1e) (w 0xb6c01d80310d2a 0xe9c1f883db05a6 0x16bc070800f11e6 0x114c01180d90bd6)) (q (w 0x182401a806100ae 0x6401986930d1e 0x9d4138808a801f 0xce10f82d88063) (w 0x12402682710141 0x8c00c8247047e 0x14ba01ac01b086a 0x27ec33f8233071a))) (q (q (w 0xee21a80170bce 0x113c287827913f5 0x64338867b074e 0x7ba024c4350046) (w 0x136009807b04d2 0x112a000c0010af5 0xf6c1f881350362 0x16ea027c3a70f6e)) (q (w 0x28c07285f7014e 0x11344c2808b092a 0xcd450b812704ae 0xe9c00884350046) (w 0x6402b804f059e 0x10a41bd4051802e 0x1e42c1841d06b2 0x109c1c540538656)))) (q (q (q (w 0x270403c841d0852 0x14402ac01300f6 0x13c04f82d705a2 0x117c00b83a7016a) (w 0x3c234801900ae 0xd7c16a804e80a3 0x5c00c805700a2 0xc40114051801e)) (q (w 0xf2018c01704ba 0x10940d0403d8436 0x193c0e0818d09ba 0x97421a80230a9a) (w 0xcc103405b802e 0xf402d86050572 0x9741d3803108a6 0x4402885ab0bce))) (q (q (w 0x5c21a801900ae 0xfe2011c023001e 0x147c3da832b0b0e 0x145428780d70286) (w 0xd422689850146 0xb5c1688055074e 0xe9c05a804f013e 0x6402b845f002e)) (q (w 0x5c02782d50036 0x8c00d801900ae 0x4dc0294023801e 0xb5c168807911a2) (w 0x124c05a809f05aa 0x122401d4031874e 0x19e423e8497037e 0x117c27480310092))))))))) (q (q (q (q (q (q (q (q (w 0xb3c21a802308a2 0x5c00c8057009e 0x5940264031801e 0xb543538885142e) (w 0xb3c018801b045a 0x8c2288011009e 0x5c21a801900ae 0xb5c03c4011801e)) (q (w 0x256c3da82fb140a 0x97401f4023874e 0xcb438d867f0036 0x41c01185ab1096) (w 0x109437d841d020a 0x13c3da83f10896 0x184070854d074e 0x6402b845f0022))) (q (q (w 0xc60078017086a 0x8cc257849f13f5 0x41c011801b0cf6 0x10944f786fb083a) (w 0x13c3da83f10896 0x6402b845f074e 0x3840188017086a 0x6402b801100c2)) (q (w 0x2fc08a400f801e 0x28c0e481a48023 0x1fb4211831501a6 0x194c34c83a70216) (w 0x13a4234800700ae 0x99c2c8811e802f 0x2ca00dc0df0033 0x1124011c42507e2)))) (q (q (q (w 0x15c1d18397088e 0x5e0078017000e 0x172c33980930bcd 0x24c2e34031801e) (w 0x1402019c00f0ca6 0x3426f821d081e 0x2574251860b04e2 0x1a642e782750712)) (q (w 0x263434a4035801e 0xed400982a7006a 0xa9c4a8873e806b 0xd404985db082e) (w 0xe2400380330216 0x5c01885df0746 0x1af403e4033801e 0x109410840358ca6))) (q (q (w 0xd413684470b8e 0xe8c1c4800700ae 0xcc03080170062 0x3c0128017801e) (w 0x35c1c583da8067 0xdc2268985029e 0x145201dc00700ae 0x37c143826712f6)) (q (w 0x8341a9855d03da 0x11a401d80131286 0x1c347860900ae 0xfe1548060807b) (w 0x1fb404f8315007a 0xe9c37d80b50846 0x5c33986530d7a 0xf6019800700ae))))) (q (q (q (q (w 0x98c13282d70f6d 0x2d404f81630b1e 0x146411680a3004e 0x19542ff864f0cbe) (w 0x6c1c84049874e 0x1fb404f803b0026 0x11a42d585bb016a 0xe9c211833312b6)) (q (w 0x42c00380570df6 0x17dc11285da8037 0x32401b403b801e 0x541f98008809b) (w 0xf6c3da813d05f6 0xe9c211833306a6 0x12c00c40098df6 0x37c06d81ed0d9e))) (q (q (w 0x4c10680090272 0x256c00d803b009a 0xe9c00b842308be 0xcc01e80490216) (w 0x56234800700ae 0x15c07087310091 0xcc00a8061000e 0x12c190401588d2)) (q (w 0x37c06d86cf03da 0x4c10680090272 0x1bec211804d0666 0x1c02b83a708d2) (w 0x1a6432983510013 0xfc34b868f0c12 0x15c00b86530d7a 0x176200cc015000e)))) (q (q (q (w 0x171a00dc5b904da 0x13a019c5a704da 0x242dd83870b42 0x108c22f895b0626) (w 0x1c02b83a706a2 0x6400d80330216 0x260078017002a 0x3c2d382250b8d)) (q (w 0x184070868300ba 0xd4400380570012 0x153a004c019002a 0xdc0094015801e) (w 0x194c01f8056802f 0x241c30b4019800e 0x75c2cd401b827e 0xee0078129006f))) (q (q (w 0x3c2f880930ba9 0x37c020403d8d26 0x11416a80b5140a 0x1d941388010807f) (w 0x182c04280c701ca 0x173c00388f10aa6 0x3c19485af0bd6 0x10637180a28023)) (q (w 0xc4c01f86730022 0x6437d842511a2 0x182434c80090d26 0x1af400380570d1e) (w 0x212c50286c28023 0x660038057026a 0x13c1dc81390039 0x1bec50280b5008a)))))) (q (q (q (q (q (w 0x186c355867f05aa 0x76003845f00ae 0x16d42f882250ba9 0xfc00780090022) (w 0x1c22f8057034e 0x240088019003a 0xc42ad867c808b 0x6400e80450cf2)) (q (w 0xca004c0090022 0x6600480110216 0x1bec21282bf006d 0x2400c800700ae) (w 0x9b41d140098022 0x3c0124011801e 0x5bc1e183e88033 0x9600788bf011a))) (q (q (w 0x4a2019c2cf0dc1 0x21423d4037801e 0x1122022c00f0712 0x3c1b74049801e) (w 0x13600784448097 0xdc2028c00f088d 0x3c3e24053801e 0x16e00786d080ab)) (q (w 0x22a202ec00f0fe9 0x3c4ae4063801e 0x1ae007822080cf 0x105a037c00f0449) (w 0x3c2d1407b801e 0x1fe00784a280fb 0xc42040c00f0e29 0x3c1754085801e)))) (q (q (q (w 0x22e007831e810f 0x136202fc00f00bd 0x3c1ca408d801e 0x24600783a2811f) (w 0x542001c00f0005 0x6ec009400f829a 0x2560be80128127 0x4a044c0890025)) (q (w 0x6e4009409d8302 0x2860bf8012813f 0x4a052c1f90025 0x85c00940a783ea) (w 0x2ae39e80128153 0x4a056c8390025 0x7940c240af85c2 0x18e0318012816f))) (q (q (w 0x4a05dc7d10025 0x227400940bf9112 0x30e14880128183 0x4a062c3570025) (w 0x260400940c79352 0x33624e80128197 0x4a067c9f90025 0x95400940d39136)) (q (w 0x36640a801281ab 0x4a06dc1730025 0x6f400940dd8faa 0x396275801281c7) (w 0x4a073c3790025 0x1c0c0094085810a 0x3ae178801281d3 0x4a076c1930025))))) (q (q (q (q (w 0x91c00940ef866e 0x10e021801281e3 0x4a010c0210025 0x1e9400940f390ea) (w 0x3e60cf801281ef 0x4a07dc11d0025 0xed400940fd85ee 0x4e022801281ff)) (q (w 0xec2022c00700ad 0xbfc028410187ea 0x166c02a85bc8207 0x169a02ac41502be) (w 0xea085c5e3010e 0x25b4085410d842a 0x14a01ac009006a 0xe400940538626))) (q (q (w 0x9f413d831a8027 0x44e08680fc8217 0x4562f980870b6d 0x50400d411b845a) (w 0xe5c01c808c8037 0x125c184808a823b 0x40e1c281028117 0x2208fc03500c1)) (q (w 0x1ffa08fc11f061a 0x27ec298410d821a 0x16f2091c48b1212 0x166a092c08704f2) (w 0xd4030800904f2 0x49c092811e824f 0x2601a80610012 0xd635780710a11)))) (q (q (q (w 0x22038c2ad0011 0x6dc004411f8a7a 0x24e0498008824b 0x22088c1110011) (w 0x43c0044127852e 0x4a614d8008821f 0x22095c2a10011 0xa64004412d8546)) (q (w 0x2e00580088263 0x2204fc09f0011 0xabc0044133852a 0x17602e8008826f) (w 0x22057c0af0011 0x2294004406380c6 0x30606080088277 0x22061c0c30011))) (q (q (w 0x314004413f83ee 0x50641f8008818b 0x22090c1210011 0x1814004414386d6) (w 0x52e2b380088293 0x2206cc0d90011 0x36c004414d9126 0x37606e800881b7)) (q (w 0x22074c0e90011 0x3bc004414f8a82 0x3c6078800881df 0x22039c0730011) (w 0x209c00440438086 0x11e023800882a3 0x22079c0f30011 0x205c00440f981f2))))))) (q (q (q (q (q (q (w 0x55e15e800882a7 0x22017c02f0011 0x25c004415b8572 0x261b18008812f) (w 0x7a055c0ab01a9 0x20200fc0730112 0x24c406402d805a 0x49c00a40d58346)) (q (w 0x47c39a80c0824f 0xce019808082bf 0x2060af80af0181 0x3c2057c1e70231) (w 0x344019411988a6 0x1da019c04501de 0x1a430882fd06ea 0x24ac16a861507b2))) (q (q (w 0x1a542d780330ce6 0x182402280e10232 0x18fc34b86930d1e 0x47c22980808067) (w 0xcc00985ae80d3 0x19cc0708a048067 0xcc02280610d26 0x46406589fc8067)) (q (w 0x7c07181530252 0x374049811f0066 0x1cdc017407788a6 0x114c03b80c102be) (w 0x28c0224077823e 0x1de03b86990dc6 0x206088810f02a9 0x1da060c0d10281)))) (q (q (q (w 0x1842019c0330592 0x19cc16a83a70632 0xcc02286950d26 0xb4063403380ba) (w 0x312016c0ef015a 0x268c0474077826e 0x1644b385b4815b 0xb3c02f808901a2)) (q (w 0xd407083a707b6 0x68c0778061008a 0x234053810280b3 0xcc02e8059070a) (w 0x22601b859a80b3 0x16401680d10b3a 0x1f2016c05d0066 0xec04780370882))) (q (q (w 0x4740484037800e 0xd411680ae8077 0xb402280330076 0x8b433c405980ba) (w 0x11401a80190246 0x10c016805d006b 0xcc01d80590346 0xec01a801c8087)) (q (w 0xb40198043020a 0x8b4353402d80ba 0xb201ac0af140a 0x1d22021c0330226) (w 0x6408a874f0566 0x134212804906e6 0x10c034803b009b 0x59a021c033005a))))) (q (q (q (q (w 0xb402183f1082a 0xb600380450066 0x248c10485e5124d 0x27b44684043926a) (w 0x44c01b85de80b3 0x1e2034c05d0066 0x108c00e8377007e 0x4e409a80df128e)) (q (w 0x124c0228035074e 0x16b201ac45f015e 0x2d401a403f894a 0x51a01ac0af008a) (w 0x1c01a4079812a 0x17403480330346 0x10a01ac02d01b6 0x2c403881370186))) (q (q (w 0x4fa021c12d0262 0x54a03ec0a910d6 0x1f40748a21012a 0x1c021822b007e) (w 0xb402e8069006a 0xcc02a804c806b 0xec01a803f80ba 0x26403140358066)) (q (w 0x43c088807904de 0x10e01680350162 0x7c0a980070109 0x7e0168043006a) (w 0x1141d3872d0039 0xcc021822b003e 0xcc01d8035020a 0x76019803b007e)))) (q (q (q (w 0x18fc00fc3a70705 0x294243402d80ae 0x1c5c01682cf00be 0xce00e80d908a2) (w 0xcc01ac03701f9 0x8b42db403381b2 0x7401480f2806f 0x221201fc0d908a2)) (q (w 0x1c02280611012 0x74228803f000a 0xb32002c0d90066 0x2c4019c13700e2) (w 0x4c40ab80ed1006 0x1600e8005025a 0xfe00281330029 0x114400e88811005))) (q (q (w 0xfc05f805d000a 0xfe032863a800b 0x16bc009822d0061 0x4e022803b0d2a) (w 0x17aa021c0050126 0x25c01084df0996 0x3640a881dd01d6 0x14072811f005e)) (q (w 0x140098043003a 0x3a009c127000b 0x3e00e810f0222 0x1742ef80350285) (w 0x4c002801d01ce 0x56403b814a8043 0x4440af80bb01f2 0xbe08f801d021e)))))) (q (q (q (q (q (w 0xbc07880c90bed 0x840228013000a 0x74014800e805f 0xa602c85e6801f) (w 0x11440078045020a 0x3e002802f0042 0x4440a484810b19 0x16ba010c105021e)) (q (w 0x43c05d402f8076 0xec01785eb0072 0x160098005001e 0x5c007c1570029) (w 0xba009c01d000a 0xac069888501fe 0x11fc04d813f029e 0x2c04f84510b02))) (q (q (w 0x1400980a10126 0xe40174017803a 0x4c05080171442 0xfa002c01d000a) (w 0x121c02b82cf003e 0x7404e80f7019e 0x173a009c09308a2 0x5e002811304f6)) (q (w 0x21c08a822d0d05 0x11400b804701aa 0x334114801301e6 0x74002809308a2) (w 0x134401f400b8016 0x3c42f40138456 0x2aa007c09d1446 0x16ba00fc0c101a2)))) (q (q (q (w 0x7e002801f0226 0xcc009c0130261 0x17aa015c04502ca 0xac017c5e70236) (w 0x1144076801f110a 0x3c022800700ba 0xae00e80050016 0x17400f80210051)) (q (w 0x3c022802b020a 0x4a00fc01d0016 0x22140b2804500e2 0x742288007002e) (w 0x7c0228017005e 0x1400e800b001e 0x9ec2de401380ba 0x3c00f80130102))) (q (q (w 0x2e00e80050016 0x9409d80b90175 0xfac18383650396 0xc6c3dd89a709ca) (w 0x5422880fb029a 0x16ba007c01d00ba 0x57443d80390116 0x2c24a805d001e)) (q (w 0x166a005c01d000a 0x1413c85cf010e 0x1413c85bd0016 0x24fc02240058016) (w 0x21c2f8400b82da 0x140b689f110c2 0x4e08a8694801f 0x184022800f127d))))) (q (q (q (q (w 0x1144e18060801f 0x65200ac03d000a 0x1aa42ea800f00de 0x2c00a86930b6a) (w 0x1a52005c00500c2 0x19cc007c22d00ba 0x1ac2f34017808a 0x4c380822d06e6)) (q (w 0x5c022801900ba 0x8b42eb4013800a 0x1bc01b4019808a 0x2c402e80450032) (w 0x172a00cc0170026 0x2c400c85ab00de 0xc2009c0170026 0x122007c045001e))) (q (q (w 0x3c1cb80510046 0x3e02280130122 0x47c09281370255 0x271411b88ea8027) (w 0x9f4130822b0026 0x14a009c11f00c2 0x5e09e842300ea 0x114405b80830005)) (q (w 0xb3c00b81050026 0x3c03080e107b6 0xe9c2e785eb0b5e 0x173c13c8045000a) (w 0x82c10683a08007 0x1a5428c84cf004e 0x1a5c00d845f00ba 0x1c00280030d32)))) (q (q (q (w 0x3c08680b08007 0x18407080ac8027 0xc009800f008a 0x166c1d787ae8033) (w 0x35c1f88387017a 0xf6c1ea804f0466 0xe9c00782cf05c6 0x47c37c401b808a)) (q (w 0x4ba00ec00f0006 0x149c29483cd00e2 0x434171801b0466 0xe0402d401f801e) (w 0x14a2010c1170582 0x8400d801f0102 0x4c086801d08a2 0x1c00780730006))) (q (q (w 0x9e400580038032 0x156c34c400b8b9e 0xc34986970016 0x2cc21281d68007) (w 0x224022808f07e2 0xe00780030026 0x2e1c487bb0215 0x424083816b0001)) (q (w 0xbec4ad8017127e 0x1c01687b5059e 0x18407083a706a2 0x3c2348005008a) (w 0x182c138800c8003 0x173c2f5812100fe 0xf5406f8100800b 0x22006c3db0756)))))))) (q (q (q (w 0x16c01980f500da 0x3416784870096 0x11ac25784270852 0x28c226814508b2) (w 0xe9c03385cf0bd6 0x1434a8519008a 0x2c34c800104ea 0x3c048838900ce)) (q (w 0x54000c5cf0006 0x1c44cd40058006 0x1040a1812102b6 0x1419482790d32) (w 0x1142f585cf0002 0x60018091001e 0xc0c3b083a7094d 0x434028807b084a))) (q (w 0xe2400080110dbe 0xc02280070122 0x1e 0x0) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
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
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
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
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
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
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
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
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h15 h16 h31 h32 h45 h55 h57 h59 h61 h62 h79 h92 h95 h96 h97 h109 h119 h123 h126 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u14 := (R u32 (R u16 (R u15 Z780 15) 16) 32)
  have u12 := (R u32 (R u16 (R u15 Z783 15) 16) 32)
  have u8 := (R u32 (R u16 (R u15 Z785 15) 16) 32)
  have u48 := (R u32 (R u16 (R u15 Z787 15) 16) 32)
  have u18 := Z883
  have u82 := Z884
  have u28 := (R u92 Z1394 92)
  have u34 := Z1712
  have u98 := Z1713
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u62 (R u32 Z3268 32) 62) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u45 (R u15 Z2398 15) 45) 63)
  have u191 := (R (R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63) u64 64)
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u214 := (R u191 Z3885 191)
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u143 := (R Z3465 u213 213)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u167 := (R Z3684 u211 211)
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2500204 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z1180 u95 95) u119 119),Z2254,Z3986⟩,⟨Z332,(R (R u92 Z1442 92) u96 96),(R Z2643 u119 119),(R Z4115 u48 48)⟩,⟨(R u92 Z611 92),(R u98 Z1826 98),(R Z2908 u119 119),(R u92 Z611 92)⟩,⟨Z962,Z2042,Z3670,Z962⟩⟩,⟨⟨(R u65 Z117 65),(R Z1229 u96 96),(R (R (R (R u45 Z2300 45) u47 47) u61 61) u173 173),Z4018⟩,⟨Z398,Z1498,Z2691,Z4146⟩,⟨Z705,Z1875,(R u62 (R u57 Z2972 57) 62),Z705⟩,⟨(R u82 Z1012 82),(R u45 Z2065 45),(R Z3899 u8 8),(R u82 Z1012 82)⟩⟩,⟨⟨(R u1 Z205 1),(R Z1285 u121 121),Z2472,Z4042⟩,⟨(R u65 Z450 65),(R u98 Z1735 98),Z2746,(R u65 Z450 65)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1938 98),(R u62 Z3195 62),(R u18 (R u1 Z836 1) 18)⟩,⟨Z1070,(R u98 Z2148 98),(R Z3921 u12 12),Z1070⟩⟩,⟨⟨Z244,(R (R (R (R Z1364 u28 28) u31 31) u59 59) u155 155),(R u98 (R u82 Z2577 82) 98),Z4079⟩,⟨(R u15 Z531 15),Z1777,Z2795,(R u15 Z531 15)⟩,⟨(R u82 Z914 82),Z1986,Z3491,(R u82 Z914 82)⟩,⟨(R u82 Z1121 82),Z2201,(R Z3944 u14 14),(R u82 Z1121 82)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u32 Z1187 32),Z2258,(R Z3999 u48 48)⟩,⟨Z345,(R (R (R Z1470 u31 31) u61 61) u157 157),Z2647,Z4119⟩,⟨(R u45 (R u15 Z633 15) 45),(R u98 Z1837 98),(R u57 Z2920 57),(R u45 (R u15 Z633 15) 45)⟩,⟨Z967,Z2047,Z3732,Z967⟩⟩,⟨⟨(R u65 Z128 65),(R Z1234 u96 96),(R u62 (R u45 Z2337 45) 62),(R Z4025 u48 48)⟩,⟨(R Z403 u80 80),(R u62 (R u32 Z1513 32) 62),Z2697,Z4154⟩,⟨Z717,Z1894,(R (R Z3013 u121 121) u126 126),Z717⟩,⟨Z1038,(R u45 Z2077 45),(R Z3904 u8 8),Z1038⟩⟩,⟨⟨(R u1 Z212 1),(R u18 Z1297 18),(R (R Z2486 u80 80) u128 128),Z4046⟩,⟨Z489,(R u98 Z1740 98),(R Z2750 u119 119),Z489⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1948 98),(R (R (R u62 (R Z3200 u61 61) 62) u64 64) u190 190),(R u82 (R u65 Z862 65) 82)⟩,⟨(R u18 Z1083 18),(R u98 Z2160 98),(R Z3926 u12 12),(R u18 Z1083 18)⟩⟩,⟨⟨Z282,(R u92 Z1370 92),Z2594,Z4091⟩,⟨Z546,Z1789,Z2859,Z546⟩,⟨Z924,(R Z2005 u119 119),Z3521,Z924⟩,⟨Z1141,(R Z2219 u123 123),(R Z3950 u14 14),Z1141⟩⟩⟩,⟨⟨⟨Z88,(R u32 Z1200 32),Z2266,Z4006⟩,⟨(R Z352 u79 79),Z1482,Z2664,(R Z4134 u48 48)⟩,⟨Z652,Z1850,(R (R (R (R u57 Z2934 57) u59 59) u61 61) u185 185),Z652⟩,⟨(R u92 (R u82 Z998 82) 92),Z2054,Z3774,(R u92 (R u82 Z998 82) 92)⟩⟩,⟨⟨Z172,Z1247,(R (R Z2380 u109 109) u126 126),Z4029⟩,⟨(R u1 Z420 1),(R (R Z1548 u96 96) u126 126),Z2707,Z4163⟩,⟨(R Z721 u80 80),(R u34 Z1906 34),(R (R (R (R Z3093 u28 28) u59 59) u64 64) u188 188),(R Z721 u80 80)⟩,⟨Z1052,(R (R (R Z2111 u97 97) u109 109) u121 121),(R Z3910 u8 8),Z1052⟩⟩,⟨⟨(R u65 Z226 65),(R u92 (R u82 Z1325 82) 92),Z2511,Z4054⟩,⟨Z504,Z1751,Z2756,Z504⟩,⟨(R u82 Z901 82),Z1958,Z3317,(R u82 Z901 82)⟩,⟨(R u82 Z1107 82),Z2170,(R Z3932 u12 12),(R u82 Z1107 82)⟩⟩,⟨⟨(R Z296 u66 66),(R u92 Z1423 92),(R (R (R Z2616 u55 55) u59 59) u179 179),Z4103⟩,⟨Z558,(R Z1794 u97 97),(R (R (R Z2883 u55 55) u64 64) u184 184),Z558⟩,⟨Z938,(R Z2010 u119 119),Z3632,Z938⟩,⟨(R (R (R Z1155 u31 31) u55 55) u151 151),Z2223,(R Z3955 u14 14),(R (R (R Z1155 u31 31) u55 55) u151 151)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1215,(R u45 Z2283 45),Z4010⟩,⟨Z386,(R Z1494 u95 95),Z2680,(R Z4139 u48 48)⟩,⟨(R (R Z670 u79 79) u109 109),(R u45 Z1866 45),(R u62 (R u57 Z2966 57) 62),(R (R Z670 u79 79) u109 109)⟩,⟨(R u82 Z1008 82),Z2058,Z3868,(R u82 Z1008 82)⟩⟩,⟨⟨Z185,Z1256,(R (R Z2430 u79 79) u109 109),Z4036⟩,⟨(R u65 Z443 65),(R u34 (R u1 Z1666 1) 34),(R (R (R Z2726 u55 55) u61 61) u181 181),(R u65 Z443 65)⟩,⟨(R u16 (R u15 Z729 15) 16),(R u34 Z1922 34),(R u92 Z3117 92),(R u16 (R u15 Z729 15) 16)⟩,⟨Z1063,(R u34 Z2128 34),(R Z3914 u8 8),Z1063⟩⟩,⟨⟨(R u65 Z233 65),(R u82 Z1332 82),(R u34 (R u18 Z2551 18) 34),Z4059⟩,⟨(R u15 Z524 15),Z1765,(R u62 Z2768 62),(R u15 Z524 15)⟩,⟨(R u82 Z907 82),(R (R (R Z1982 u47 47) u55 55) u167 167),Z3327,(R u82 Z907 82)⟩,⟨(R u82 Z1114 82),(R (R (R Z2195 u47 47) u59 59) u171 171),(R Z3936 u12 12),(R u82 Z1114 82)⟩⟩,⟨⟨(R u15 Z318 15),(R u92 Z1430 92),Z2624,Z4108⟩,⟨(R u92 Z599 92),(R u34 Z1800 34),Z2901,(R u92 Z599 92)⟩,⟨Z951,(R (R Z2033 u8 8) u48 48),Z3642,Z951⟩,⟨Z1167,(R (R Z2249 u12 12) u48 48),Z3981,Z1167⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1181 u95 95) u119 119),Z2255,Z3993⟩,⟨Z333,(R (R u92 Z1446 92) u96 96),(R Z2644 u123 123),Z4116⟩,⟨(R Z613 u80 80),(R u98 Z1827 98),(R (R Z2909 u119 119) u128 128),(R Z613 u80 80)⟩,⟨Z963,Z2044,Z3689,Z963⟩⟩,⟨⟨(R u65 Z125 65),(R Z1230 u96 96),(R (R (R (R u45 Z2302 45) u47 47) u61 61) u173 173),Z4020⟩,⟨(R Z400 u80 80),(R Z1499 u95 95),Z2692,Z4149⟩,⟨Z706,Z1881,(R u62 Z2977 62),Z706⟩,⟨Z1023,(R u57 Z2067 57),(R Z3900 u8 8),Z1023⟩⟩,⟨⟨(R u1 Z206 1),(R Z1286 u121 121),(R Z2482 u128 128),Z4043⟩,⟨(R u65 Z452 65),(R u98 Z1736 98),(R Z2747 u119 119),(R u65 Z452 65)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1942 98),(R u62 Z3197 62),(R u18 (R u1 Z838 1) 18)⟩,⟨Z1072,(R u98 Z2151 98),(R Z3922 u12 12),Z1072⟩⟩,⟨⟨Z275,(R (R (R (R Z1366 u28 28) u31 31) u59 59) u155 155),(R u98 (R u82 Z2583 82) 98),Z4081⟩,⟨(R Z536 u12 12),Z1778,(R Z2800 u126 126),(R Z536 u12 12)⟩,⟨(R u82 (R Z916 u66 66) 82),Z1988,Z3495,(R u82 (R Z916 u66 66) 82)⟩,⟨Z1126,Z2211,(R Z3945 u14 14),Z1126⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1189,Z2259,(R Z4000 u48 48)⟩,⟨(R Z348 u79 79),(R (R (R Z1471 u31 31) u61 61) u157 157),Z2652,Z4120⟩,⟨(R u45 (R u15 Z634 15) 45),(R u98 Z1838 98),(R u57 Z2922 57),(R u45 (R u15 Z634 15) 45)⟩,⟨Z969,Z2051,Z3756,Z969⟩⟩,⟨⟨(R u65 Z129 65),Z1235,Z2368,Z4026⟩,⟨(R Z404 u80 80),(R u62 (R u32 Z1515 32) 62),Z2699,Z4156⟩,⟨(R Z718 u80 80),(R (R Z1900 u97 97) u109 109),(R (R Z3016 u121 121) u126 126),(R Z718 u80 80)⟩,⟨Z1043,(R u57 Z2080 57),(R Z3906 u8 8),Z1043⟩⟩,⟨⟨(R u1 Z213 1),(R u18 Z1306 18),(R (R Z2487 u80 80) u128 128),Z4048⟩,⟨Z491,(R u98 Z1742 98),(R Z2752 u119 119),Z491⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1949 98),(R (R (R u62 (R Z3201 u61 61) 62) u64 64) u190 190),(R u82 (R u65 Z864 65) 82)⟩,⟨(R u18 Z1089 18),(R u98 Z2161 98),(R Z3928 u12 12),(R u18 Z1089 18)⟩⟩,⟨⟨Z287,(R u92 Z1375 92),Z2598,Z4093⟩,⟨Z547,Z1790,Z2872,Z547⟩,⟨Z934,(R Z2007 u119 119),Z3524,Z934⟩,⟨(R (R (R Z1151 u31 31) u55 55) u151 151),(R Z2220 u123 123),(R (R Z3952 u14 14) u48 48),(R (R (R Z1151 u31 31) u55 55) u151 151)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1211,Z2267,Z4007⟩,⟨Z380,Z1490,Z2665,(R Z4135 u48 48)⟩,⟨(R (R Z666 u79 79) u109 109),Z1852,(R (R (R (R u57 Z2935 57) u59 59) u61 61) u185 185),(R (R Z666 u79 79) u109 109)⟩,⟨(R u82 Z999 82),Z2055,Z3813,(R u82 Z999 82)⟩⟩,⟨⟨Z174,(R u57 Z1248 57),(R u127 Z2414 127),Z4030⟩,⟨(R u1 Z423 1),(R u32 (R u16 Z1620 16) 32),(R (R (R Z2721 u55 55) u61 61) u181 181),(R u1 Z423 1)⟩,⟨(R Z723 u80 80),(R u34 Z1910 34),(R (R (R (R Z3094 u28 28) u59 59) u64 64) u188 188),(R Z723 u80 80)⟩,⟨Z1053,(R (R (R Z2115 u97 97) u109 109) u121 121),(R Z3911 u8 8),Z1053⟩⟩,⟨⟨(R u65 Z227 65),(R u92 (R u82 Z1328 82) 92),(R (R Z2538 u97 97) u121 121),(R Z4056 u48 48)⟩,⟨(R Z509 u66 66),Z1754,(R u62 Z2761 62),(R Z509 u66 66)⟩,⟨(R u82 Z902 82),Z1959,Z3318,(R u82 Z902 82)⟩,⟨(R u82 Z1108 82),Z2185,(R Z3933 u12 12),(R u82 Z1108 82)⟩⟩,⟨⟨(R Z298 u66 66),(R u92 Z1424 92),(R (R (R Z2619 u55 55) u59 59) u179 179),(R Z4105 u48 48)⟩,⟨(R Z560 u79 79),(R Z1795 u97 97),(R (R (R Z2884 u55 55) u64 64) u184 184),(R Z560 u79 79)⟩,⟨Z948,Z2011,Z3635,Z948⟩,⟨Z1156,Z2226,(R Z3956 u14 14),Z1156⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1218,(R u45 Z2294 45),Z4013⟩,⟨Z389,(R Z1495 u95 95),Z2681,Z4141⟩,⟨Z702,(R u45 Z1867 45),(R u57 Z2968 57),Z702⟩,⟨(R u82 Z1009 82),Z2060,(R (R Z3895 u8 8) u12 12),(R u82 Z1009 82)⟩⟩,⟨⟨Z186,Z1262,Z2462,Z4038⟩,⟨(R u65 Z446 65),(R u34 (R u1 Z1668 1) 34),Z2733,(R u65 Z446 65)⟩,⟨(R u15 Z735 15),(R u98 Z1932 98),(R (R Z3118 u123 123) u128 128),(R u15 Z735 15)⟩,⟨Z1064,(R u34 Z2131 34),(R Z3916 u8 8),Z1064⟩⟩,⟨⟨(R u65 Z237 65),Z1341,(R u34 (R u18 Z2557 18) 34),Z4060⟩,⟨(R u15 Z525 15),Z1766,Z2776,(R u15 Z525 15)⟩,⟨(R u82 Z909 82),(R (R (R Z1983 u47 47) u55 55) u167 167),Z3328,(R u82 Z909 82)⟩,⟨(R u82 Z1115 82),(R (R (R Z2196 u47 47) u59 59) u171 171),(R Z3938 u12 12),(R u82 Z1115 82)⟩⟩,⟨⟨(R u15 Z320 15),(R u92 Z1436 92),Z2630,Z4109⟩,⟨Z600,(R u34 Z1801 34),Z2904,Z600⟩,⟨Z952,(R (R Z2037 u8 8) u48 48),Z3644,Z952⟩,⟨(R Z1176 u95 95),Z2250,Z3983,(R Z1176 u95 95)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1182,Z2256,Z3994⟩,⟨Z336,Z1447,(R (R Z2645 u119 119) u123 123),Z4117⟩,⟨Z618,(R u98 Z1828 98),(R (R Z2910 u119 119) u128 128),Z618⟩,⟨Z964,Z2045,Z3691,Z964⟩⟩,⟨⟨(R u65 Z126 65),(R Z1232 u96 96),Z2329,Z4022⟩,⟨(R Z401 u80 80),Z1500,Z2695,Z4150⟩,⟨Z715,Z1882,(R u62 Z2978 62),Z715⟩,⟨Z1025,(R u57 (R u45 Z2070 45) 57),(R Z3901 u8 8),Z1025⟩⟩,⟨⟨(R u1 Z207 1),Z1288,(R (R Z2484 u80 80) u128 128),Z4044⟩,⟨Z455,(R u98 Z1737 98),(R Z2748 u119 119),Z455⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1943 98),(R (R (R u62 (R Z3198 u61 61) 62) u64 64) u190 190),(R u18 (R u1 Z840 1) 18)⟩,⟨Z1074,(R u98 Z2152 98),(R Z3923 u12 12),Z1074⟩⟩,⟨⟨Z276,(R (R (R Z1367 u31 31) u59 59) u155 155),(R u98 (R u82 Z2586 82) 98),(R Z4085 u48 48)⟩,⟨Z541,Z1780,(R Z2804 u126 126),Z541⟩,⟨Z917,Z1991,Z3496,Z917⟩,⟨Z1129,(R Z2217 u123 123),(R Z3947 u14 14),Z1129⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u32 Z1191 32),Z2261,Z4002⟩,⟨(R Z350 u79 79),(R (R (R Z1473 u31 31) u61 61) u157 157),Z2655,Z4122⟩,⟨(R u45 Z637 45),(R u98 Z1839 98),(R u57 Z2932 57),(R u45 Z637 45)⟩,⟨(R u18 Z971 18),Z2052,Z3769,(R u18 Z971 18)⟩⟩,⟨⟨(R u65 Z130 65),Z1236,Z2370,Z4027⟩,⟨(R Z405 u80 80),Z1532,Z2700,Z4158⟩,⟨(R Z719 u80 80),(R (R Z1903 u97 97) u109 109),Z3071,(R Z719 u80 80)⟩,⟨Z1044,(R u57 (R u45 Z2083 45) 57),(R Z3907 u8 8),Z1044⟩⟩,⟨⟨(R u65 Z221 65),(R u92 (R u82 Z1316 82) 92),Z2488,Z4051⟩,⟨Z497,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2753,Z497⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1950 98),(R u127 Z3255 127),(R u82 (R u65 Z866 65) 82)⟩,⟨(R u18 Z1094 18),(R u98 Z2163 98),(R Z3929 u12 12),(R u18 Z1094 18)⟩⟩,⟨⟨Z288,Z1381,Z2604,Z4095⟩,⟨Z548,Z1791,(R (R (R Z2880 u55 55) u64 64) u184 184),Z548⟩,⟨Z935,(R Z2008 u119 119),Z3560,Z935⟩,⟨(R (R (R Z1153 u31 31) u55 55) u151 151),(R Z2221 u123 123),(R Z3953 u14 14),(R (R (R Z1153 u31 31) u55 55) u151 151)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1212,Z2268,Z4008⟩,⟨Z382,Z1491,Z2678,(R Z4136 u48 48)⟩,⟨(R (R Z667 u79 79) u109 109),(R u45 Z1854 45),(R (R (R (R u57 Z2938 57) u59 59) u61 61) u185 185),(R (R Z667 u79 79) u109 109)⟩,⟨(R u82 Z1000 82),Z2056,Z3854,(R u82 Z1000 82)⟩⟩,⟨⟨Z176,(R u57 Z1251 57),(R u127 Z2416 127),Z4032⟩,⟨(R u1 Z426 1),(R (R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64) u160 160),(R (R (R Z2722 u55 55) u61 61) u181 181),(R u1 Z426 1)⟩,⟨(R u16 (R u15 Z725 15) 16),(R u34 Z1916 34),(R (R (R (R Z3096 u28 28) u59 59) u64 64) u188 188),(R u16 (R u15 Z725 15) 16)⟩,⟨Z1057,(R (R (R Z2116 u97 97) u109 109) u121 121),(R Z3912 u8 8),Z1057⟩⟩,⟨⟨(R u65 Z231 65),(R u92 (R u82 Z1329 82) 92),(R (R Z2539 u97 97) u121 121),Z4057⟩,⟨(R Z510 u66 66),Z1763,(R u62 Z2762 62),(R Z510 u66 66)⟩,⟨(R u82 Z903 82),Z1971,Z3319,(R u82 Z903 82)⟩,⟨(R u82 Z1109 82),(R (R (R Z2191 u47 47) u59 59) u171 171),(R Z3934 u12 12),(R u82 Z1109 82)⟩⟩,⟨⟨Z300,(R u92 Z1428 92),(R (R (R Z2620 u55 55) u59 59) u179 179),Z4106⟩,⟨(R Z564 u79 79),(R Z1796 u97 97),Z2897,(R Z564 u79 79)⟩,⟨Z949,Z2014,Z3639,Z949⟩,⟨Z1158,Z2231,(R Z3957 u14 14),Z1158⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1224,(R (R (R (R u45 Z2297 45) u47 47) u61 61) u173 173),Z4014⟩,⟨Z392,(R Z1496 u95 95),Z2682,Z4142⟩,⟨Z703,Z1868,(R u57 Z2969 57),Z703⟩,⟨(R u92 (R u82 Z1010 82) 92),Z2063,(R (R Z3896 u8 8) u14 14),(R u92 (R u82 Z1010 82) 92)⟩⟩,⟨⟨(R Z190 u66 66),Z1267,Z2463,Z4039⟩,⟨(R u65 Z447 65),(R u34 (R u1 Z1669 1) 34),Z2736,(R u65 Z447 65)⟩,⟨(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143),(R u98 Z1936 98),(R u127 Z3165 127),(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143)⟩,⟨Z1065,(R u34 Z2134 34),(R (R Z3918 u12 12) u14 14),Z1065⟩⟩,⟨⟨(R u65 Z238 65),Z1355,(R u34 (R u18 Z2560 18) 34),Z4061⟩,⟨(R u15 Z529 15),Z1769,Z2782,(R u15 Z529 15)⟩,⟨(R u82 Z910 82),(R (R (R Z1984 u47 47) u55 55) u167 167),Z3424,(R u82 Z910 82)⟩,⟨(R u82 Z1119 82),Z2198,(R Z3941 u14 14),(R u82 Z1119 82)⟩⟩,⟨⟨Z329,(R u92 Z1440 92),(R (R Z2641 u119 119) u123 123),Z4110⟩,⟨Z606,(R u34 Z1810 34),(R (R Z2906 u119 119) u128 128),Z606⟩,⟨Z960,Z2039,Z3649,Z960⟩,⟨(R (R Z1177 u95 95) u119 119),Z2252,Z3984,(R (R Z1177 u95 95) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u32 Z1184 32),Z2257,Z3996⟩,⟨Z342,Z1452,(R (R Z2646 u119 119) u123 123),Z4118⟩,⟨(R u45 (R u15 Z631 15) 45),(R u98 Z1836 98),(R Z2911 u128 128),(R u45 (R u15 Z631 15) 45)⟩,⟨Z966,Z2046,Z3725,Z966⟩⟩,⟨⟨(R u65 Z127 65),(R Z1233 u96 96),(R u62 (R u45 Z2335 45) 62),Z4023⟩,⟨Z402,(R u62 (R u32 Z1504 32) 62),Z2696,Z4153⟩,⟨Z716,Z1888,(R (R Z3012 u121 121) u126 126),Z716⟩,⟨Z1037,(R u57 (R u45 Z2076 45) 57),(R Z3902 u8 8),Z1037⟩⟩,⟨⟨(R u1 Z211 1),(R u18 Z1293 18),(R (R Z2485 u80 80) u128 128),Z4045⟩,⟨Z486,(R u98 Z1739 98),(R Z2749 u119 119),Z486⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1944 98),(R (R (R u62 (R Z3199 u61 61) 62) u64 64) u190 190),(R u82 (R u65 Z859 65) 82)⟩,⟨Z1076,(R u98 Z2154 98),(R Z3924 u12 12),Z1076⟩⟩,⟨⟨Z277,(R u92 Z1369 92),(R u98 (R u82 Z2587 82) 98),Z4088⟩,⟨Z542,Z1781,(R Z2805 u126 126),Z542⟩,⟨Z922,Z1999,Z3505,Z922⟩,⟨Z1135,Z2218,(R Z3949 u14 14),Z1135⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u32 Z1197 32),Z2262,Z4005⟩,⟨(R Z351 u79 79),Z1478,Z2656,(R Z4133 u48 48)⟩,⟨Z650,(R u98 Z1841 98),(R (R (R (R u57 Z2933 57) u59 59) u61 61) u185 185),Z650⟩,⟨(R u82 Z997 82),Z2053,Z3773,(R u82 Z997 82)⟩⟩,⟨⟨Z139,(R u57 Z1242 57),(R (R Z2376 u109 109) u126 126),Z4028⟩,⟨(R u1 Z417 1),Z1534,Z2706,Z4160⟩,⟨(R Z720 u80 80),Z1905,(R (R (R Z3092 u59 59) u64 64) u188 188),(R Z720 u80 80)⟩,⟨Z1051,Z2094,(R (R Z3909 u8 8) u48 48),Z1051⟩⟩,⟨⟨(R u65 Z225 65),(R u82 Z1319 82),(R u57 Z2499 57),Z4053⟩,⟨Z498,Z1746,(R u62 Z2755 62),Z498⟩,⟨(R u18 (R Z900 u2 2) 18),Z1955,(R (R u127 (R (R (R Z3263 u95 95) u119 119) u123 123) 127) u128 128),(R u18 (R Z900 u2 2) 18)⟩,⟨(R u82 Z1103 82),Z2166,(R (R Z3931 u12 12) u48 48),(R u82 Z1103 82)⟩⟩,⟨⟨Z293,(R (R Z1393 u95 95) u123 123),(R (R (R Z2615 u55 55) u59 59) u179 179),Z4099⟩,⟨Z554,Z1792,(R (R (R Z2881 u55 55) u64 64) u184 184),Z554⟩,⟨Z936,(R Z2009 u119 119),Z3613,Z936⟩,⟨(R (R (R Z1154 u31 31) u55 55) u151 151),(R Z2222 u123 123),(R Z3954 u14 14),(R (R (R Z1154 u31 31) u55 55) u151 151)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1214,Z2273,Z4009⟩,⟨Z383,Z1493,Z2679,(R Z4137 u48 48)⟩,⟨(R (R Z668 u79 79) u109 109),(R u45 Z1860 45),Z2965,(R (R Z668 u79 79) u109 109)⟩,⟨(R u92 (R u82 Z1007 82) 92),Z2057,Z3866,(R u92 (R u82 Z1007 82) 92)⟩⟩,⟨⟨Z184,(R u57 Z1254 57),(R u127 Z2425 127),Z4034⟩,⟨(R u65 Z437 65),(R u34 (R u1 Z1663 1) 34),(R (R (R Z2724 u55 55) u61 61) u181 181),(R u65 Z437 65)⟩,⟨(R u16 (R u15 Z726 15) 16),(R u34 Z1917 34),(R u92 Z3112 92),(R u16 (R u15 Z726 15) 16)⟩,⟨Z1058,Z2117,(R Z3913 u8 8),Z1058⟩⟩,⟨⟨(R u65 Z232 65),(R u82 Z1331 82),Z2541,Z4058⟩,⟨Z512,Z1764,(R u62 Z2767 62),Z512⟩,⟨(R u82 Z906 82),(R (R (R Z1979 u47 47) u55 55) u167 167),Z3325,(R u82 Z906 82)⟩,⟨(R u82 Z1113 82),(R (R (R Z2193 u47 47) u59 59) u171 171),(R Z3935 u12 12),(R u82 Z1113 82)⟩⟩,⟨⟨(R u15 Z315 15),(R u92 Z1429 92),Z2623,Z4107⟩,⟨Z595,Z1799,Z2898,Z595⟩,⟨Z950,Z2017,Z3641,Z950⟩,⟨Z1161,(R (R Z2245 u12 12) u48 48),(R Z3959 u14 14),Z1161⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1227,(R (R (R (R u45 Z2299 45) u47 47) u61 61) u173 173),Z4017⟩,⟨Z395,(R Z1497 u95 95),Z2690,Z4144⟩,⟨Z704,(R u45 Z1872 45),(R u62 (R u57 Z2971 57) 62),Z704⟩,⟨(R u92 (R u82 Z1011 82) 92),Z2064,(R Z3898 u8 8),(R u92 (R u82 Z1011 82) 92)⟩⟩,⟨⟨(R Z191 u66 66),Z1273,Z2466,(R Z4041 u48 48)⟩,⟨(R u65 Z449 65),(R u34 (R Z1729 u2 2) 34),Z2745,(R u65 Z449 65)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1937 98),(R u62 Z3194 62),(R u18 (R u1 Z833 1) 18)⟩,⟨Z1069,(R u98 Z2145 98),(R Z3920 u12 12),Z1069⟩⟩,⟨⟨(R u65 Z239 65),(R (R (R (R Z1363 u28 28) u31 31) u59 59) u155 155),(R u34 (R u18 Z2561 18) 34),Z4063⟩,⟨(R u15 Z530 15),Z1770,Z2783,(R u15 Z530 15)⟩,⟨(R u82 Z912 82),Z1985,Z3488,(R u82 Z912 82)⟩,⟨(R u82 Z1120 82),Z2200,(R Z3943 u14 14),(R u82 Z1120 82)⟩⟩,⟨⟨Z330,(R (R u92 Z1441 92) u96 96),(R (R Z2642 u119 119) u123 123),Z4112⟩,⟨(R u92 Z607 92),(R u34 Z1811 34),(R (R Z2907 u119 119) u128 128),(R u92 Z607 92)⟩,⟨Z961,Z2041,Z3651,Z961⟩,⟨(R (R Z1179 u95 95) u119 119),Z2253,Z3985,(R (R Z1179 u95 95) u119 119)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
