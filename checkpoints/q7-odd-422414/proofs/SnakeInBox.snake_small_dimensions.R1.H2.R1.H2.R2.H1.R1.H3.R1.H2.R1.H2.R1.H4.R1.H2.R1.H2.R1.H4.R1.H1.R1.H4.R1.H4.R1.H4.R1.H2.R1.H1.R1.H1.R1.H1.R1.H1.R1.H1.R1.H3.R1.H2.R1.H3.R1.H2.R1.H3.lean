import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1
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
private def s1091260 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 4094124061) (lf 139104933028021) (lf 9518817198302440800262)) (node (lf 118209782161559) (lf 50033618231379) (lf 3506491) (lf 118209782161559)) (node (lf 127005875298439) (lf 14832853197) (lf 133051108442136) (lf 127005875298439)) (node (lf 1080961228892078224) (lf 1925227) (lf 14362124374) (lf 1080961228892078224))) (node (node (lf 110511187435657) (lf 11953940565911115726914) (lf 139104664527037) (lf 110511187435657)) (node (lf 50031738724379) (lf 14832804051) (lf 3473751) (lf 50031738724379)) (node (lf 15637749897) (lf 14967087265) (lf 12215148598) (lf 15637749897)) (node (lf 12416622771) (lf 1941613) (lf 15436914790) (lf 12416622771))) (node (node (lf 918828892453707914) (lf 126457260597382) (lf 3514795) (lf 918828892453707914)) (node (lf 19193348118) (lf 1777753) (lf 3441003) (lf 19193348118)) (node (lf 8633859947400709554314) (lf 1876195) (lf 102266258800686) (lf 8633859947400709554314)) (node (lf 101167352135846) (lf 16175194287) (lf 16644915306) (lf 101167352135846))) (node (node (lf 3422773267) (lf 119860459298954) (lf 3309867) (lf 3422773267)) (node (lf 1482921) (lf 1794139) (lf 95667175669776) (lf 1482921)) (node (lf 1360113478899417102) (lf 1044962122311188646) (lf 16644489270) (lf 1360113478899417102)) (node (lf 833265998702641304) (lf 1666395090623021106) (lf 833265998702641304) (lf 833265998702641304)))) (node (node (node (lf 1204363) (lf 103916399599773) (lf 9150688575524852891828) (lf 1204363)) (node (lf 963870386017198226) (lf 50033618214931) (lf 3522881) (lf 963870386017198226)) (node (lf 8486322021408760414342) (lf 16980353237) (lf 95667980976156) (lf 8486322021408760414342)) (node (lf 63225878470707) (lf 1630361895557480490) (lf 16107880534) (lf 63225878470707))) (node (node (lf 2885804043) (lf 1745101) (lf 139104597409980) (lf 2885804043)) (node (lf 981870491076804746) (lf 16443482325) (lf 3440987) (lf 981870491076804746)) (node (lf 58827831877675) (lf 122060556402848) (lf 14631067738) (lf 58827831877675)) (node (lf 12685090997) (lf 132507057873069) (lf 16242221170) (lf 12685090997))) (node (node (lf 3154255887) (lf 14564270279) (lf 3522841) (lf 3154255887)) (node (lf 88521223381137) (lf 14564384969) (lf 3342701) (lf 88521223381137)) (node (lf 11879686315) (lf 1892455) (lf 126455514972206) (lf 11879686315)) (node (lf 100617260679318) (lf 1080995317913796782) (lf 2064624) (lf 100617260679318))) (node (node (lf 12013756563) (lf 630859) (lf 3506479) (lf 12013756563)) (node (lf 1876149) (lf 1558295504352788506) (lf 126453501706256) (lf 1876149)) (node (lf 1071953480082866318) (lf 1621353596925313064) (lf 15369453626) (lf 1071953480082866318)) (node (lf 1414163272303001642) (lf 133605898215603) (lf 1414163272303001642) (lf 1414163272303001642)))) (node (node (node (lf 1543626759) (lf 139100905906333) (lf 136905641238713) (lf 1543626759)) (node (lf 101715631349911) (lf 133604958691475) (lf 3293509) (lf 101715631349911)) (node (lf 11879653543) (lf 16980353181) (lf 15369207836) (lf 11879653543)) (node (lf 133602945163411) (lf 130307900334251) (lf 14630559834) (lf 133602945163411))) (node (node (lf 11476787339) (lf 1630279) (lf 1958111) (lf 11476787339)) (node (lf 121506840682651) (lf 1540279456911376406) (lf 3318163) (lf 121506840682651)) (node (lf 58827831861259) (lf 1859683) (lf 1966243) (lf 58827831861259)) (node (lf 16443154581) (lf 139104396091597) (lf 2064613) (lf 16443154581))) (node (node (lf 1187857) (lf 15638012041) (lf 3408159) (lf 1187857)) (node (lf 88521156264080) (lf 16711885013) (lf 3473779) (lf 88521156264080)) (node (lf 11879686285) (lf 1612345848116068390) (lf 16644423726) (lf 11879686285)) (node (lf 3825655833) (lf 1085498367919587504) (lf 3825655833) (lf 3825655833))) (node (node (lf 86321931657363) (lf 15906480331) (lf 3424567) (lf 86321931657363)) (node (lf 56628003282983) (lf 122610245066955) (lf 16912613392) (lf 56628003282983)) (node (lf 3288719405) (lf 136904835915977) (lf 133053390143546) (lf 3288719405)) (node (lf 103916399648923) (lf 133605831098546) (lf 103916399648923) (lf 103916399648923)))) (node (node (node (lf 13355901063) (lf 466993) (lf 136905573990584) (lf 13355901063)) (node (lf 7969822190145161560200) (lf 1089988771796639890) (lf 3490127) (lf 7969822190145161560200)) (node (lf 11879653513) (lf 1827035) (lf 133051376877596) (lf 11879653513)) (node (lf 8929043885775664726162) (lf 1071986469458690218) (lf 16107913306) (lf 8929043885775664726162))) (node (node (lf 13624500363) (lf 127008023060679) (lf 3293443) (lf 13624500363)) (node (lf 8117414155484147122316) (lf 999917878962176198) (lf 3457383) (lf 8117414155484147122316)) (node (lf 129205167038635) (lf 1089997568963535010) (lf 2031779) (lf 129205167038635)) (node (lf 1396146674501730326) (lf 8855504637150434525356) (lf 16644882534) (lf 1396146674501730326))) (node (node (lf 792721505079378060) (lf 7181393995) (lf 3522847) (lf 792721505079378060)) (node (lf 1466531) (lf 14564270233) (lf 3449251) (lf 1466531)) (node (lf 15906218125) (lf 131407143526567) (lf 15369420854) (lf 15906218125)) (node (lf 136901614297257) (lf 1990771) (lf 136901614297257) (lf 136901614297257))) (node (node (lf 5838675991) (lf 183623408467982) (lf 3359035) (lf 5838675991)) (node (lf 100617059377319) (lf 999919527894007962) (lf 15369175064) (lf 100617059377319)) (node (lf 132503030849705) (lf 132506789159081) (lf 14630469699) (lf 132503030849705)) (node (lf 103366643761306) (lf 136905641320629) (lf 103366643761306) (lf 103366643761306))))) (node (node (node (node (lf 1138823) (lf 4094074909) (lf 136905641074869) (lf 1138823)) (node (lf 118209782145171) (lf 63227757764691) (lf 3522875) (lf 118209782145171)) (node (lf 6715398561535624495238) (lf 16980353243) (lf 16644243480) (lf 6715398561535624495238)) (node (lf 1466419) (lf 1630362445917470794) (lf 15369683030) (lf 1466419))) (node (node (lf 110512261243017) (lf 1679561) (lf 139104664395965) (lf 110512261243017)) (node (lf 6107389979) (lf 16443416787) (lf 3490135) (lf 6107389979)) (node (lf 1400875) (lf 14967054497) (lf 12483584058) (lf 1400875)) (node (lf 12685058227) (lf 1639370194458083372) (lf 15705350250) (lf 12685058227))) (node (node (lf 1171471) (lf 126458200121478) (lf 3547567) (lf 1171471)) (node (lf 19193348110) (lf 48934106603545) (lf 3457387) (lf 19193348110)) (node (lf 8633913990596238000266) (lf 1908965) (lf 117659421818926) (lf 8633913990596238000266)) (node (lf 101167352135830) (lf 16040943847) (lf 16913350762) (lf 101167352135830))) (node (node (lf 12013707411) (lf 128656552321162) (lf 3408175) (lf 12013707411)) (node (lf 1876137) (lf 1558296054712647754) (lf 100065222246416) (lf 1876137)) (node (lf 1360113478899384334) (lf 1071984270166769830) (lf 16912924726) (lf 1360113478899384334)) (node (lf 1116994424494424216) (lf 134706483716307) (lf 1116994424494424216) (lf 1116994424494424216)))) (node (node (node (lf 1335435) (lf 139100906021037) (lf 9298262528114529304756) (lf 1335435)) (node (lf 963870385950048390) (lf 63227757748243) (lf 3547567) (lf 963870385950048390)) (node (lf 1384489) (lf 14832803997) (lf 102265050841116) (lf 1384489)) (node (lf 133602945179827) (lf 131407546245323) (lf 133055269191766) (lf 133602945179827))) (node (node (lf 11476770955) (lf 1876173) (lf 139104597278908) (lf 11476770955)) (node (lf 10478164998020038606868) (lf 16443416725) (lf 3473755) (lf 10478164998020038606868)) (node (lf 32438747488267) (lf 14899970208) (lf 15436374118) (lf 32438747488267)) (node (lf 16443187381) (lf 139104127639757) (lf 2031717) (lf 16443187381))) (node (node (lf 3154239499) (lf 15638012103) (lf 3391773) (lf 3154239499)) (node (lf 10805813401) (lf 16711885015) (lf 3482023) (lf 10805813401)) (node (lf 12684992683) (lf 56631493189671) (lf 128654538260526) (lf 12684992683)) (node (lf 1515577) (lf 132507192107185) (lf 16644980850) (lf 1515577))) (node (node (lf 14161240211) (lf 7315497035) (lf 3522863) (lf 14161240211)) (node (lf 1026919682631073954) (lf 122610379350227) (lf 16107307024) (lf 1026919682631073954)) (node (lf 1071953480082833550) (lf 136905372803303) (lf 126456320278586) (lf 1071953480082833550)) (node (lf 1414163272303001626) (lf 134156727894226) (lf 1414163272303001626) (lf 1414163272303001626)))) (node (node (node (lf 2617368583) (lf 851282596235411612) (lf 136905641107641) (lf 2617368583)) (node (lf 119307817394327) (lf 133605361377491) (lf 3408207) (lf 119307817394327)) (node (lf 12416524455) (lf 139103053717661) (lf 126454307012636) (lf 12416524455)) (node (lf 133603213598867) (lf 131407411962027) (lf 15369715802) (lf 133603213598867))) (node (node (lf 13624270987) (lf 5839069255) (lf 1949918) (lf 13624270987)) (node (lf 121508719730843) (lf 1540278906820018198) (lf 3514795) (lf 121508719730843)) (node (lf 90067113590792198824411146) (lf 63229100089443) (lf 16241279011) (lf 90067113590792198824411146)) (node (lf 31339772698647) (lf 139104396091565) (lf 128658296356966) (lf 31339772698647))) (node (node (lf 3288473613) (lf 1044953874296258696) (lf 3440927) (lf 3288473613)) (node (lf 352291) (lf 14564368537) (lf 3506547) (lf 352291)) (node (lf 15906250925) (lf 1612345298024710182) (lf 16912859182) (lf 15906250925)) (node (lf 3825639449) (lf 132507124990128) (lf 3825639449) (lf 3825639449))) (node (node (lf 954862087519248530) (lf 15906611405) (lf 3473719) (lf 954862087519248530)) (node (lf 30239724199943) (lf 999920078253867210) (lf 95667712540696) (lf 30239724199943)) (node (lf 3288719401) (lf 136904835915945) (lf 16644522042) (lf 3288719401)) (node (lf 102816351084699) (lf 2007157) (lf 102816351084699) (lf 102816351084699)))) (node (node (node (lf 13356032135) (lf 175925887434800) (lf 136904768684216) (lf 13356032135)) (node (lf 1269787) (lf 1089990970819895442) (lf 3244369) (lf 1269787)) (node (lf 15637815465) (lf 1827031) (lf 16644276252) (lf 15637815465)) (node (lf 8929061900174174208146) (lf 1071986469458493610) (lf 133055537627226) (lf 8929061900174174208146))) (node (node (lf 9887797121270329483274) (lf 118210990497927) (lf 3350935) (lf 9887797121270329483274)) (node (lf 8117414157133615890572) (lf 999917878962176150) (lf 3506535) (lf 8117414157133615890572)) (node (lf 129205167055019) (lf 1089999767986790562) (lf 2064419) (lf 129205167055019)) (node (lf 1396146124410372118) (lf 9298226494919463764140) (lf 16913317990) (lf 1396146124410372118))) (node (node (lf 792721505079361672) (lf 6107521035) (lf 3178789) (lf 792721505079361672)) (node (lf 1859747) (lf 16711884953) (lf 3187075) (lf 1859747)) (node (lf 8707709976289488486540) (lf 1071984270166999238) (lf 126456051843126) (lf 8707709976289488486540)) (node (lf 136901614297241) (lf 1666395641519816786) (lf 136901614297241) (lf 136901614297241))) (node (node (lf 47832447000599) (lf 630801) (lf 3391803) (lf 47832447000599)) (node (lf 127005338443943) (lf 1810525) (lf 126454038577176) (lf 127005338443943)) (node (lf 132503030849681) (lf 136904835670185) (lf 1966147) (lf 132503030849681)) (node (lf 846779546229620890) (lf 139104664576213) (lf 846779546229620890) (lf 846779546229620890))))) (node (node (node (node (lf 1204359) (lf 103916399665309) (lf 139104664330421) (lf 1204359)) (node (lf 118209782145159) (lf 63228026200147) (lf 3375425) (lf 118209782145159)) (node (lf 8486322024707362447522) (lf 14832853149) (lf 16912678936) (lf 8486322024707362447522)) (node (lf 32439284441139) (lf 1630362445917470762) (lf 126458199326806) (lf 32439284441139))) (node (node (lf 756688309946753158) (lf 1745097) (lf 139104127525053) (lf 756688309946753158)) (node (lf 102814874558611) (lf 14832836821) (lf 3539287) (lf 102814874558611)) (node (lf 32438747504683) (lf 14832836769) (lf 14362001443) (lf 32438747504683)) (node (lf 12148170901) (lf 139104396091627) (lf 1966181) (lf 12148170901))) (node (node (lf 3154255887) (lf 1646665) (lf 3178765) (lf 3154255887)) (node (lf 19193315342) (lf 14564384981) (lf 3539307) (lf 19193315342)) (node (lf 1417261) (lf 1941733) (lf 119858445107246) (lf 1417261)) (node (lf 828762948696850582) (lf 16040943791) (lf 16242311282) (lf 828762948696850582))) (node (node (lf 12013723795) (lf 128657491845258) (lf 3440943) (lf 12013723795)) (node (lf 1482925) (lf 1558296054712647706) (lf 102264245534736) (lf 1482925)) (node (lf 792729753094504590) (lf 1071983720075411622) (lf 117660227125306) (lf 792729753094504590)) (node (lf 1531963) (lf 134706483716275) (lf 1531963) (lf 1531963)))) (node (node (node (lf 1335443) (lf 139100906021021) (lf 9298276040562678857908) (lf 1335443)) (node (lf 10330573028832560988180) (lf 133605092925651) (lf 3178821) (lf 10330573028832560988180)) (node (lf 7046766631) (lf 16980353229) (lf 117658213859356) (lf 7046766631)) (node (lf 133603213615283) (lf 131407546245291) (lf 16644751446) (lf 133603213615283))) (node (node (lf 13624254603) (lf 1876181) (lf 139104060407996) (lf 13624254603)) (node (lf 10478164998020038606860) (lf 1540279456911474758) (lf 3490139) (lf 10478164998020038606860)) (node (lf 58827831894059) (lf 14899937440) (lf 15704809578) (lf 58827831894059)) (node (lf 12685058197) (lf 139104127639725) (lf 2031845) (lf 12685058197))) (node (node (lf 3154239495) (lf 13490512009) (lf 3522845) (lf 3154239495)) (node (lf 10805813393) (lf 14564384921) (lf 3391859) (lf 10805813393)) (node (lf 15906218155) (lf 1612345848116297798) (lf 16107552814) (lf 15906218155)) (node (lf 3825655861) (lf 132507057856689) (lf 16913416306) (lf 3825655861))) (node (node (lf 14161436819) (lf 630797) (lf 3359031) (lf 14161436819)) (node (lf 1368103) (lf 121510733439179) (lf 133050571571216) (lf 1368103)) (node (lf 1071952929991475342) (lf 132506789404873) (lf 128655343566906) (lf 1071952929991475342)) (node (lf 1414163272302936090) (lf 134156727894194) (lf 1414163272302936090) (lf 1414163272302936090)))) (node (node (node (lf 11208351879) (lf 1135011022027194524) (lf 136905574121688) (lf 11208351879)) (node (lf 7969822190145161576596) (lf 133605092909203) (lf 3440975) (lf 7969822190145161576596)) (node (lf 15637749927) (lf 139103053652125) (lf 128653330300956) (lf 15637749927)) (node (lf 6863008549520194945170) (lf 131407411765419) (lf 126458467762266) (lf 6863008549520194945170))) (node (node (lf 11476885643) (lf 6912925767) (lf 3162371) (lf 11476885643)) (node (lf 121508719763613) (lf 122610110882003) (lf 3408231) (lf 121508719763613)) (node (lf 102816082665643) (lf 133606435250403) (lf 16241680498) (lf 102816082665643)) (node (lf 1396146674501828646) (lf 132507057627309) (lf 16108011622) (lf 1396146674501828646))) (node (node (lf 97317584773261) (lf 1663051) (lf 3473695) (lf 97317584773261)) (node (lf 1368227) (lf 136903762026649) (lf 3539315) (lf 1368227)) (node (lf 12684992653) (lf 131407277777123) (lf 117659958689846) (lf 12684992653)) (node (lf 136901614297269) (lf 132507124957360) (lf 136901614297269) (lf 136901614297269))) (node (node (lf 1237015) (lf 15906480269) (lf 3506487) (lf 1237015)) (node (lf 56628540203047) (lf 999920078253867162) (lf 100065759117336) (lf 56628540203047)) (node (lf 3288719377) (lf 136905372803273) (lf 16912957498) (lf 3288719377)) (node (lf 103366643826858) (lf 139104933028083) (lf 103366643826858) (lf 103366643826858)))) (node (node (node (lf 7305658333200028598407) (lf 581699) (lf 1121530463204868280) (lf 7305658333200028598407)) (node (lf 3959660571) (lf 7852433491) (lf 3408215) (lf 3959660571)) (node (lf 12416524425) (lf 14967070935) (lf 16912711708) (lf 12416524425)) (node (lf 8929061901273685835922) (lf 1062978719843958954) (lf 16644784218) (lf 8929061901273685835922))) (node (node (lf 112710479126669) (lf 126458200129735) (lf 3449251) (lf 112710479126669)) (node (lf 1812127759) (lf 999917878962077846) (lf 3309929) (lf 1812127759)) (node (lf 129205167022219) (lf 860261) (lf 2064547) (lf 129205167022219)) (node (lf 101717107957911) (lf 16175194347) (lf 16108044394) (lf 101717107957911))) (node (node (lf 1543675923) (lf 129207314784459) (lf 3309861) (lf 1543675923)) (node (lf 10773348927599370633250) (lf 136903761928345) (lf 3416479) (lf 10773348927599370633250)) (node (lf 1433647) (lf 1071984270166999206) (lf 128655075131446) (lf 1433647)) (node (lf 136901614280857) (lf 1666395641519816754) (lf 136901614280857) (lf 136901614280857))) (node (node (lf 3691175955) (lf 184723054329872) (lf 3440955) (lf 3691175955)) (node (lf 127005875314855) (lf 51133398229021) (lf 128653061865496) (lf 127005875314855)) (node (lf 132503030833297) (lf 8855486620552901755048) (lf 2064451) (lf 132503030833297)) (node (lf 102816283967642) (lf 139104664576181) (lf 102816283967642) (lf 102816283967642))))) (node (node (node (node (lf 1335431) (lf 139100906021045) (lf 9298276040563618513076) (lf 1335431)) (node (lf 819738705199775878) (lf 63228026216531) (lf 3473729) (lf 819738705199775878)) (node (lf 8486285992611741450374) (lf 139103053766813) (lf 10940022812) (lf 8486285992611741450374)) (node (lf 32439284424723) (lf 1630362445917274154) (lf 128657222615126) (lf 32439284424723))) (node (node (lf 1812062219) (lf 1876169) (lf 139104597410012) (lf 1812062219)) (node (lf 120409073868939) (lf 16443449557) (lf 3391835) (lf 120409073868939)) (node (lf 58827026571307) (lf 14899970264) (lf 14362632278) (lf 58827026571307)) (node (lf 16443154611) (lf 132507057873101) (lf 1966309) (lf 16443154611))) (node (node (lf 139279) (lf 7047028807) (lf 3424537) (lf 139279)) (node (lf 157231907782670) (lf 136903762043093) (lf 3178861) (lf 157231907782670)) (node (lf 7315234859) (lf 2007269) (lf 15369355310) (lf 7315234859)) (node (lf 101167352037526) (lf 16040911023) (lf 2031856) (lf 101167352037526))) (node (node (lf 14161207443) (lf 1679437) (lf 3457327) (lf 14161207443)) (node (lf 1876141) (lf 1558296054712582170) (lf 117657408552976) (lf 1876141)) (node (lf 1071953480082866342) (lf 1908841) (lf 119859250413626) (lf 1071953480082866342)) (node (lf 32439015923739) (lf 134706483585203) (lf 32439015923739) (lf 32439015923739)))) (node (node (node (lf 89070240874630) (lf 139100905971869) (lf 136905641238745) (lf 89070240874630)) (node (lf 10330573028832560988168) (lf 133605361361107) (lf 3227973) (lf 10330573028832560988168)) (node (lf 7046832169) (lf 14832738461) (lf 119857237147676) (lf 7046832169)) (node (lf 133603213631667) (lf 130307900334283) (lf 16913186902) (lf 133603213631667))) (node (node (lf 10403045515) (lf 125358554317000) (lf 1139544861982818492) (lf 10403045515)) (node (lf 103914654638235) (lf 1540279456911474710) (lf 3539291) (lf 103914654638235)) (node (lf 58827026554891) (lf 14765719712) (lf 1966115) (lf 58827026554891)) (node (lf 16443220149) (lf 130307900154029) (lf 2064485) (lf 16443220149))) (node (node (lf 385039) (lf 15638143177) (lf 3359007) (lf 385039)) (node (lf 10805780625) (lf 136903762043081) (lf 3424627) (lf 10805780625)) (node (lf 12685025453) (lf 1612345848116297766) (lf 133052584837166) (lf 12685025453)) (node (lf 3825655849) (lf 132507124990184) (lf 2064632) (lf 3825655849))) (node (node (lf 29139004497941) (lf 14832738507) (lf 3408183) (lf 29139004497941)) (node (lf 30239724216359) (lf 121510733439131) (lf 16644177936) (lf 30239724216359)) (node (lf 1450033) (lf 132506789404841) (lf 16107651130) (lf 1450033)) (node (lf 103916399648939) (lf 134156727763122) (lf 103916399648939) (lf 103916399648939)))) (node (node (node (lf 11208417415) (lf 499769) (lf 136905574121656) (lf 11208417415)) (node (lf 7969822190145161576584) (lf 981902380739747986) (lf 3457359) (lf 7969822190145161576584)) (node (lf 12416589993) (lf 9298154428528259072156) (lf 16107405340) (lf 12416589993)) (node (lf 8929061901273753084066) (lf 1071986469458690250) (lf 128657491050586) (lf 8929061901273753084066))) (node (node (lf 13624369291) (lf 5839052807) (lf 3187075) (lf 13624369291)) (node (lf 8117414157133615939732) (lf 119311441748119) (lf 3424615) (lf 8117414157133615939732)) (node (lf 129204361732267) (lf 1053968771944571042) (lf 2031651) (lf 129204361732267)) (node (lf 1396146674501828630) (lf 139104127393965) (lf 133056342933606) (lf 1396146674501828630))) (node (node (lf 792713258540826760) (lf 6107537483) (lf 3490079) (lf 792713258540826760)) (node (lf 1400995) (lf 16711885001) (lf 3252619) (lf 1400995)) (node (lf 15906349229) (lf 128108608643271) (lf 119858981978166) (lf 15906349229)) (node (lf 101717107875993) (lf 132506990739632) (lf 101717107875993) (lf 101717107875993))) (node (node (lf 3691192343) (lf 1062970472097464460) (lf 3522871) (lf 3691192343)) (node (lf 56628540137479) (lf 999920078253801626) (lf 117657945423896) (lf 56628540137479)) (node (lf 132503030849709) (lf 136905372803241) (lf 14362001475) (lf 132503030849709)) (node (lf 103366643826842) (lf 136905641320661) (lf 103366643826842) (lf 103366643826842)))) (node (node (node (lf 13745036271623) (lf 680003) (lf 139104664527069) (lf 13745036271623)) (node (lf 6107144219) (lf 14564368595) (lf 3424599) (lf 6107144219)) (node (lf 15637881001) (lf 14967087321) (lf 11678277678) (lf 15637881001)) (node (lf 4094074931) (lf 1071985919098699946) (lf 16913219674) (lf 4094074931))) (node (node (lf 918828891648401546) (lf 117661167575174) (lf 3482023) (lf 918828891648401546)) (node (lf 157231907782670) (lf 999917328870719638) (lf 3391851) (lf 157231907782670)) (node (lf 6862972516324592599178) (lf 893029) (lf 100067235512366) (lf 6862972516324592599178)) (node (lf 101717107859607) (lf 16175194343) (lf 133056611369066) (lf 101717107859607))) (node (node (lf 3422724115) (lf 129207314768011) (lf 3326245) (lf 3422724115)) (node (lf 1417385) (lf 9150562459341049888920) (lf 3383707) (lf 1417385)) (node (lf 1360113478899417126) (lf 8781695141208057757862) (lf 16107618358) (lf 1360113478899417126)) (node (lf 136901614182553) (lf 1666395641519685682) (lf 136901614182553) (lf 136901614182553))) (node (node (lf 5838921751) (lf 1728595) (lf 3473723) (lf 5838921751)) (node (lf 127005875364007) (lf 14832853205) (lf 16107372568) (lf 127005875364007)) (node (lf 132503030800529) (lf 9150634525732254580904) (lf 119861129461846) (lf 132503030800529)) (node (lf 1548349) (lf 139104933028053) (lf 1548349) (lf 1548349))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x113a2e8c2930571 0x28c060444f89be 0x122622184888ba7 0x11e22eac33506b5) (w 0x10fc25c447989be 0x116622184588baf 0x11522ecc18f03e9 0x30a2edc4670996)) (q (w 0x4b40b045dd8146 0x17860d5840c8bbf 0xea40b480330735 0x652019c13702ee) (w 0x11e424245e38342 0x1196232816288f3 0xcaa2f2c3a5079d 0x135c24745e78632))) (q (q (w 0x17ae1ba84148bd3 0x132c24b45ed845e 0x12662598498892f 0x120221ec43d08e1) (w 0x137423d44718882 0x12b22f8c4510bdf 0x14a4007447188e2 0x148e291800e8a53)) (q (w 0x17ce1868309045d 0x58c2fac43f08cd 0x84c2144487890e 0x39c0748345068e) (w 0x121426f846c8bef 0x6e4220847488db 0xd1c21344df88ae 0x136424f45f9868a)))) (q (q (q (w 0xac42fdc453093f 0x17fe21e84528bfb 0x3a300c4430949 0x110c23545218a42) (w 0x1106220845688d7 0x3aa22bc11501d5 0x10a2293c5830a4e 0x3aa301c345068e)) (q (w 0x117a29ec5b10a7a 0x106221dc0dd0876 0x181616d845f87ea 0x106c1a383f908ad) (w 0xf3a22bc0d50832 0x17bc23746078762 0x182e0dd81eb0c13 0xe62306c3f507d9))) (q (q (w 0x1374253460f866a 0xc9a309c49d0c23 0x106c1ba86158be6 0x16ec1b585c88c2f) (w 0x186e24b84548c33 0x18762c4836b0b09 0x180623b86010561 0x31230fc5d70941)) (q (w 0x119e233843f08aa 0x150c310c5fd0189 0x125626c84948c47 0x15c2312c2010a39) (w 0x3a313c5190402 0x69403946298a3e 0xd041a383ea80e7 0x119e2338162834b))))) (q (q (q (q (w 0x41a315c3b5079d 0x4541ea410781aa 0xd0c1a384168c5b 0x18c612783d48c5f) (w 0x18ce0a581570735 0x11f431ac4d9099d 0x41608981048c6f 0x7da31cc3450775)) (q (w 0x7aa31dc1a10352 0x136c21a447988f2 0x374000845b09b7 0x49e093812f08b7) (w 0x12d2097c4dd0999 0x2266c4cd09ba 0x6ea21ac437086a 0x118a21bc1e90c12))) (q (q (w 0x11ee23d846389ba 0x154231ec1d10a05 0x120a31fc573025a 0xd0419c44438886) (w 0x10fc239433981b6 0x120e1f983dc887f 0x6d2320c3f3084d 0xe9421346098c12)) (q (w 0x11b623681b68c87 0x130a322c2ef03f1 0x192623f86478996 0x192e21681af084d) (w 0x19360a5814f02d1 0x7aa21fc43f0971 0x4b41c344b98312 0xe1c32481ec8c9f)))) (q (q (q (w 0x194626e84be8c93 0x1364260465388de 0x133e1ed8383099e 0x12fa32ac36d079d) (w 0xaa4216446388c6 0xa7c1508326897f 0x196614982f88caf 0x8ba32dc4d9096d)) (q (w 0xc04179465d8602 0x1986152822e8cbf 0xf3c1e9811b06fd 0xb14164822e8cc7) (w 0x199e16b822e8ccb 0x8ba0f1c0df03c5 0x6ac20546698542 0x1972335c4150836))) (q (q (w 0x196c23242ff85fe 0x6e2232c0f5069e 0x78221fc351087e 0x47c1be466d8342) (w 0x41a337c4150832 0x19c60e481c30226 0x88400084db0919 0xf1c1e28336891b)) (q (w 0x6140c3845a89b7 0x108c0d7840c830b 0x10360c781c8830f 0x109a22dc18f03f9) (w 0xd0419b4673854e 0x19d6124823e866f 0x10aa33bc2a907d5 0x47c20c46798606)))))) (q (q (q (q (q (w 0xf0c307467b882a 0xbe413782f48c1f 0x19f603c80c085f3 0x114233fc18f07e1) (w 0xcd41f5468189ba 0x19f42f881ec8d07 0xdc1314685813a 0x312343c2f505e6)) (q (w 0xeea344c1b70bfe 0x79c1f043bb84e6 0xdac1ea41e78712 0x129e34084a68d17) (w 0x1a0605182e70ba6 0x17a611085e90935 0xa2614482810919 0xb4e16c82d3045d))) (q (q (w 0xb9a246c2d10ccd 0xeea333c259013e 0x1a361ea83cf02a6 0xb8c26184cb0955) (w 0x302261c2590712 0x12cc26944cb813a 0xfb2347c4ad07b6 0xc6c14b4691831e)) (q (w 0x3042ff81b68d27 0xabc2fd80c48bff 0x17f62fe80c08d2b 0xd7234bc13d08b5) (w 0x41a34cc0fd06de 0xfdc2a8469b8222 0x128e25984a28d3b 0x1a7e15382a9064d)))) (q (q (q (w 0xaea23bc48b08ed 0x19ba00cc2b90032 0xae2350c547091a 0xc9a351c0190482) (w 0x5c08346a58596 0x302353c1c10386 0x9cc19346a980fe 0x1aae14682cb045e)) (q (w 0x1ab62a683a50aa5 0x106a357c3c30865 0x1ac61b9835d0226 0x8fa247c48f0441) (w 0x6e1ad835d0036 0x109a359c36b0829 0x9541cd46b587ea 0xc6c16586a28d6f))) (q (q (w 0x197e12e865e8d73 0x88235dc11506f9 0x4341b442218922 0x10ca086c34d06a6) (w 0x1af62a68491877a 0x18cc1e7837701d5 0xfbc214826f0346 0x154c1de83f50d6a)) (q (w 0x151c11786ad0a3e 0x151c35686630a9a 0xf4a319c54d077a 0xc6421946bf8292) (w 0x12b625984ac8d83 0x1ad2259c6bf0735 0x18cc35685530612 0x1afe1de86628c67))))) (q (q (q (q (w 0x982361c2c50d45 0x1b161cc83970072 0x109a24ac495096d 0x18cc2a844b78612) (w 0x1b1e2f984268c67 0x4fe0f7814b027d 0xe41308319064d 0xfac11482a70552)) (q (w 0x1b2e1b583ce8d93 0x8bc137842d0aa5 0xe409f85470d92 0x183c1cb851f07e2) (w 0x1ab431983350786 0x147e02380c2827f 0x1382319c3bd0a99 0x18c03946c9808e))) (q (q (w 0xcde06d833680e7 0x40a0cdc0d90335 0xd1c204410381aa 0x102e1a3840a8813) (w 0x66219dc0db0675 0x35c0a1419981b2 0x50606b81408287 0x672084c0d50211)) (q (w 0xd1c203419d81b2 0x65e06c8196880f 0x17820cac0d90329 0xd141dc45e1868e) (w 0xdf61a1837c8773 0x178a1bfc34306fd 0xc7432c45e381b2 0x41606a81048cb3)))) (q (q (q (w 0x61a26dc0db09b5 0xc6c35241878552 0xcf619e83688d4b 0x4ca1b4c33f0745) (w 0xf04019413381a6 0x49e06981268067 0x185a144c21f0511 0x10e400043a38c5e)) (q (w 0x37622e80dc8003 0x111a21cc4dd0895 0x122c224444789b2 0x112e245844c8893) (w 0x2226c4d7091d 0x12c411040018962 0x35606a800e8443 0x3a06dc0db001d))) (q (q (w 0x36400740d781ae 0x1176295800e81b3 0x3a245c535001d 0x141c007448f8a62) (w 0x135e29c800e8963 0x3aa007c52d001d 0x2c0754007800e 0x3600680ea8017)) (q (w 0x136a075c3410675 0xd1c0c3433b8682 0x136630f834c830f 0xa8c26dc6c70aa5) (w 0x151c356813f045e 0xacc05e827889bb 0xfe400640bd85d2 0xcc41cc83ed0292))))))) (q (q (q (q (q (q (w 0xacc25085d7069a 0x41c0e4853f00fe 0x198c1e783670236 0x1b411a854d07a6) (w 0x150c14b800500ce 0x1ab42a386bd0636 0x8a42a4813f04fe 0x18cc360863309ba)) (q (w 0x320e4c6af020f 0x17840d5842d0296 0x45408181c30822 0x1b411f83ed06ca) (w 0x9bc14b800500ce 0xc6400d82610452 0xe5c01c81c90636 0x41c19a860f0786))) (q (q (w 0xe62a386ad027e 0xfaa083c5ef03d5 0x8bc34f8039066e 0x151c11786570a8e) (w 0x2c00380d8827f 0x137613983d28393 0x1b414b86ab09b5 0xfb42a882290a8e)) (q (w 0x4fc01c833707d6 0xa5c03683ec89b7 0x1403386708a0f 0x7dc0a581408a57) (w 0x506004806b03fa 0x1544296c3f50aa5 0x14d625380c28a63 0xab226dc53109b5)))) (q (q (q (w 0x1e41574539846a 0x185e29683ea8bc3 0x6da30fc0470189 0x1b22319c07b03a2) (w 0x3142658509019a 0x14fc0c7854100f2 0xcac1f681830c66 0x116423b852d0602)) (q (w 0x185c13f85e1094a 0xb0416d854309e6 0xcdc2a883270d4a 0x4fc26d83010072) (w 0x41e0838450827f 0x198a265c09f0d51 0xa8433b44db8762 0xfb415183f08a13))) (q (q (w 0x12dc1d981c88547 0x19ec20c81a10aa6 0xa4414f85510d42 0x8bc151869d07d6) (w 0xa4601c83370a8e 0x14b613c861b0185 0xe419b853107d5 0x178630982e88a63)) (q (w 0x150403f80a30566 0x1b429581410a7e 0x8a4298827f052e 0x151412c82350522) (w 0x4fc18d83190a86 0x4fe01c854b0a92 0x1534148c3bf0865 0xf540a986388a57))))) (q (q (q (q (w 0x129c1744531879e 0x10ac0ab83b88a7f 0xfdc3594541896e 0x18ce066832e8c2f) (w 0xcaa31cc067052d 0x18a232bc30f019a 0x18a6005800d000e 0x188a331c09f0cf9)) (q (w 0x4440e0462380f2 0x19de18485528ce3 0x154434fc2d10c2d 0x1a7433b80390a82) (w 0x4fc2a3822f0aa6 0x14ae295813e8073 0xdac1e783b10aa5 0x14ac21885510a9a))) (q (q (w 0x12ea01cc039027e 0x8d41a682e3095a 0x125c13c452b84b2 0x17fe0c485fe8a83) (w 0x12f233bc01501a9 0x4bc1ed469d8442 0xe0c32384a08d43 0x96411a8333055a)) (q (w 0x8d41a646ab850e 0x1af60d7842c8d5b 0x12a2364c1af0811 0x1a3c17146cd8c6a) (w 0x109c364842c8d1f 0x18a62a386288d93 0xc4e1898315045d 0x19ca18ac43b0991)))) (q (q (q (w 0x1326364843b854a 0x19ce118827f0571 0xaf415c80670535 0x1b3e0d381f680cf) (w 0x1752368c24b079d 0x4413c45d58786 0xe5a369c2370562 0xa341f546d5866a)) (q (w 0x9741cb46d787f6 0xef42f246d9874e 0x1b6e11c82b88bcb 0x29e053825f05ed) (w 0x97e1b2824b06b9 0xcd436a826f0d89 0x1b760d181988dab 0x1792368c6d10571))) (q (q (w 0xe9436886df849e 0xf8c21446d1877a 0x1ac14c46e18d8a 0x97432f86e385ee) (w 0x197e18c82290602 0x50614c806d0281 0x1b96112823900cd 0xbda364c3b10d91)) (q (w 0xa64004806b04c6 0xdb419c406b8d0e 0xe941de85e50d8a 0x1b9e0c781c084c7) (w 0x179211dc23b0579 0xec421346e986ea 0x1bb61d383ce8dd7 0x8ba377c375045d)))))) (q (q (q (q (q (w 0x6a163c2cf058e 0x8ba167c35b0492 0x19aa16ac2dd05aa 0xdac35982dd8552) (w 0x8941ba866a8de3 0x1bce33486a28cd7 0xb1a371c6e305e5 0xefc1b582cf0c0e)) (q (w 0x1004103842a8c0f 0x7e403481988deb 0x45c1ea419983ea 0x1be60d7840a8def) (w 0x1bee1d682110859 0x106a37ec1d90835 0xef41bb83d1022e 0x100431443d1874a))) (q (q (w 0x9bc1e986430292 0xf441cb86c50732 0xc9a1e8c3a5077a 0xa1c29c46ff85f6) (w 0x63c09c81f48a73 0x1c0e03b80c08e03 0xbce139827105e5 0xd32382c18f03ed)) (q (w 0x1c1e25083310bae 0xfaa384c3b30851 0x63c35345078a0e 0xf261e484328e17) (w 0x312386c3330699 0x9bc330470f80fe 0xa5404182ba8e23 0x1b7c21d822e8107)))) (q (q (q (w 0x9bc334443b874a 0x134e25184d28cd3 0x18a2364c2290d91 0xa1c15747138766) (w 0x1e414386948e2b 0x11c623881ec8d2b 0x123416583010dc5 0x1c660c181c08e2f)) (q (w 0x17ca38dc4010839 0x1c76196832b05ae 0x127238fc41f0829 0x14e419983f30d42) (w 0xec42a4854b084e 0xa1c2a683bf077a 0xc9401c85430a9e 0x1c7416b848d0596))) (q (q (w 0x154416085530a8e 0x342350c5450866 0x5f42a182bb0122 0x1a3c314827f050e) (w 0x153c1eb8333022e 0xfcc1fa8401083e 0x15242a5841504b2 0xefc1de83a306ea)) (q (w 0x17cc17d832d0a9a 0x1a8419383110a8e 0x1a3e2a284330aa6 0x14d604f85350ccd) (w 0x1a3c2a846a1808e 0x1c8620784268d1f 0x188a391c3b1079e 0x5fc2708543008e))))) (q (q (q (q (w 0x15240a782350c52 0x103c2a6860707ae 0x9c421684270802 0x197c37184f301d6) (w 0xb6c16880390a86 0x151c16b848d0596 0x1a3c2a983030582 0xc0c2a944e18aa2)) (q (w 0x1386270868f064e 0x12342a687230aa5 0x1384218831f0a8e 0x12b405e44f38aa2) (w 0xd3425d84990946 0xa1c2a582590666 0xce411a854f07a2 0xdac1ba8549027e))) (q (q (w 0x151418d854306ce 0x13cc2a685530632 0x45c38940bd89c2 0x106c20083d5079e) (w 0x15342a980bd082a 0x154427984e10862 0xf46153840a817b 0x8ba205c03501ad)) (q (w 0x372185c30f0616 0x14820b8c17102e6 0x1c2ac800d0016 0xa9c14f83ea82e7) (w 0x1386152865c895b 0x1232279c0790c41 0xa7c31c45218dda 0xa1c2f085388a8b)))) (q (q (q (w 0x5ce2ac81728a8f 0x4220c9c19303ed 0x93c1174549822a 0x6341fc83ec8a97) (w 0x7e403481f4831b 0x154604f80c28a9b 0xf6a16ec2dd0829 0x69c0ca44cd899a)) (q (w 0xfc22a9c3f107d6 0x45408145e18526 0x7b2081c35b06ca 0x18240f5436588f6) (w 0x118e23183868c0f 0x16b2304c18907bd 0x92c15e46238c5e 0x6a40f04629849e))) (q (q (w 0x1be2317c4190cf6 0x9cc1ce44238846 0x1c6231cc25d05ee 0x110c0af81e901da) (w 0x12dc283444388d6 0xfd434844b787ea 0x1a3e1ba83ce8cbb 0x178c074854b082d)) (q (w 0x7bc0ca454b832a 0x10a413781a3073a 0xe72376c3ab084e 0x109c21482ed03de) (w 0x191621286448df3 0x1c4e1cf843105ed 0xe2e1c582f10865 0x191421581f10e25)))))))) (q (q (q (q (q (q (q (w 0x10cc175842a8c8b 0xe2c322838d03de 0x141c20b85e30df2 0x1bb411782c7049e) (w 0xfd41f683eb00da 0xb340f041ef895a 0x188c0ca86f90a0e 0x7bc07480e3068a)) (q (w 0xfb41f5806d095a 0x82c21441ef87ea 0x6841a181c9075a 0x106433d84150bc6) (w 0xfb41f5806d03de 0x9c41cf41ef87ea 0xad428342c78732 0xfac1ca825d0866))) (q (q (w 0xc6428342eb895a 0x12b4219838d856a 0xc0417b439587d6 0x8bc16585070603) (w 0x188e1a184ad049e 0xb2c044823d0039 0x10c4311401d85b6 0x8bc0f982eb072a)) (q (w 0x3840ca8343095a 0xfac036824f06fa 0xb2c283408987da 0xb1c2188639047b) (w 0xd0c256824f045e 0xe56256823c85d7 0x13fc2c4823509e5 0x7600e80430b6a)))) (q (q (q (w 0xbbc05380d905b6 0x65416083950526 0xfb41f5806d01c2 0x22417582c70862) (w 0x8bc1be86bb0242 0x2261278343095a 0x48618c825d0601 0x8d403d86010375)) (q (w 0x168427c858301ea 0x47400e41bb8ab2 0x3641ce83af000e 0x97409080a703e6) (w 0x4fc0dd848d09c2 0xb6c21983c5020a 0xb040c182d70632 0x22420b85e30342))) (q (q (w 0xfac14983ed00da 0x1aba00ec4ad047a 0x7425683eb071a 0x22608b8416803b) (w 0x724117837b0c62 0xe7c0c68139068a 0x1b64178854b072e 0x12441de82b50a0e)) (q (w 0xfac03684ad003a 0xea41cc401d87da 0xdc13040a7877a 0x55c1cf80d983f2) (w 0xb1c117828f0732 0x19ec0d081c90272 0xfb403684190bc6 0xfac00e84150686))))) (q (q (q (q (w 0x4fe03f86888243 0x6361f5838b0a0d 0x8940c6829301b1 0xe7c1cc81570242) (w 0x7242f18139058e 0xd0c33d84190342 0xfac036801d082a 0x2c418b412187da)) (q (w 0x7e40c6c327065a 0x1a920ddc5e302ae 0x6ec0ad8209062e 0xa4c112822303de) (w 0x4e405383c30cde 0x10640d081c90bc6 0xfb41f5806d0cf6 0x10c400e84150686))) (q (q (w 0x3641ce415b8242 0x36609c8153029e 0x5641ce802d04c1 0x88c14980d902b6) (w 0x29c09083c30cde 0x6840e485e30272 0xfac036867b0832 0x7420a834307da)) (q (w 0x16d411a8278805b 0x56e176832681b3 0x55c0fc82ef064d 0xb4283815b073a) (w 0x10c41e1866f044a 0x72409c80a70242 0x10542f181a10686 0x1b400e84190cf6)))) (q (q (q (w 0x118200ec3ed07d6 0x122a016c1330002 0x4862d4800b000e 0x15a400580070a45) (w 0x5941e381088267 0x3540b3415b82d2 0x6ee005800701ae 0x5a40b3802f0ced)) (q (w 0x4ce006813283e7 0x6ea0f9c54d03e5 0x7cc0fc41bb801a 0x8261e0816683e7) (w 0x8f608b811302cd 0x10220ccc20b0331 0x19340fc425d897e 0x974203428f826a))) (q (q (w 0xad619d83ec84bb 0xb8c11885410955 0xef41df833685d7 0xbbe1fa842885db) (w 0x96e12d82570511 0xc5a178c2730771 0x10aa180c223044a 0x1a4a178c42905e2)) (q (w 0x64043438b8632 0x4dc05340198576 0x5340a98166814f 0xc40a141378862) (w 0x44c06f823d02d6 0x1af4321423d822e 0xefc32a438d874a 0x10041038428872b)))))) (q (q (q (q (q (w 0x107c08b83d6873f 0xebe1bb867b0836 0x101e193843107a9 0xb9a230c401084d) (w 0x12541a6448b84b2 0x12fe266834c892b 0xa6c03380050481 0x133609683848537)) (q (w 0x13e612782490ba9 0x66a291c37306b9 0x15060d383e700da 0x170a16ec2dd064d) (w 0x92c351454b84b2 0xc40b3454d8572 0x704032819a8063 0xf142194065838e))) (q (q (w 0xc6018816a8337 0xf8201fc275007d 0x1566143871509a6 0xd0419b80fb0375) (w 0x178e1e384328bab 0x93c300c2510131 0xadc2a2462386fe 0x108e1548422856f)) (q (w 0x17421ddc3450775 0xefc3654545863a 0x72600681c88ba3 0x1482113c2270cd5) (w 0x34c0164521877a 0x34e1e08432805b 0x1b5231cc2d10e2d 0x88c13146458786)))) (q (q (q (w 0x18e618c863884c7 0xf52099c5690265 0x5340a1464d82f6 0x1b12018c1670062) (w 0xd041158167868a 0x19ae11a85ba8cab 0x29e053803107a5 0x10aa33bc3c107a5)) (q (w 0x3426b46938622 0x135e2d680070016 0x14c61e782750a61 0x10ca35dc3b307a5) (w 0xc6c06946bd8642 0x10613a80408d97 0xa4213ac3bd07a5 0x5340fa46d58636))) (q (q (w 0x1c2c08886e68db3 0x2c00680da8ddb 0xcda37cc341000e 0xf9c00c470b8bc6) (w 0xf040bd81688e27 0xafc12486608e2f 0x4bc1ee42498576 0x14ae143852a857f)) (q (w 0x1be2330c189036d 0x3a38cc1d503b2 0x168c006800b000e 0x3400380d6801f) (w 0x4b423185de8e4b 0xd0c1a283ce88c7 0x1ca61fa84168e4f 0x1b1a324c12d0c91))))) (q (q (q (q (w 0x194c0da472b86ea 0x1a02266c0f5099a 0xccc266465384b2 0xa7434e44cd8312) (w 0x91c087833d04d6 0xd4c1c483e107ba 0x4b4266815f069e 0x191c2eb85f50666)) (q (w 0x6d4237812f08e6 0x13da087c0f50312 0x10fa0dac07f00ee 0x50c0b4424781ea) (w 0x42400ac003002a 0x1552082c113020a 0x4260da84f500f2 0x50e0b085db0bb9))) (q (q (w 0x2c006800708b9 0x3409041b58b42 0x9ae0c485ca8243 0xa762b080f50b71) (w 0x151219ec3bf06b9 0x15321a7c24b049e 0x1c44284854506ae 0xbe432c834f045e)) (q (w 0xa4e149831d05ea 0x9e218ec311064d 0x1c0a1a7c235009e 0x13c2334357813a) (w 0x10fe02780c487c3 0x1822000c04b0001 0xc1c215404b850e 0xc1e2c7857f0a1a)))) (q (q (q (w 0x11761a383430829 0x177c2ae80f50b65 0x63c1f7446782c6 0x78e07281e288e7) (w 0x17fa238c47105cd 0x4da266c5550212 0x9642bf413781fe 0x147c136803a89eb)) (q (w 0x4402e8435088a 0x112c2ee80ab015a 0xb9c34084af08b2 0x28c292857709ea) (w 0x161c09881290afe 0x13d42c3401185f6 0x1761b584168077 0x148a055c2db0831))) (q (q (w 0x32c2f3412981f6 0x5e40bb852684db 0x112e16d832e888b 0xa5a27ac54907a9) (w 0x10da14bc3f10546 0x5a40b5812301da 0x7b42f880c682d3 0xa8e1b683d4818f)) (q (w 0x10de10782110a4d 0x148e21b81790b11 0x5e429383fd0d25 0x148c2c4858f02ee) (w 0x17541f645238b1e 0x19dc21083a50062 0xf4a2a2c3c10b1e 0x83c2a24549884a))))))) (q (q (q (q (q (q (w 0x148c2c4858f0422 0x264038808a8a8b 0x18c40118015012e 0x8bc2938031047a) (w 0xfec1fe83b1074a 0xf0435d842b085a 0xa8a011c5830b1e 0xc400a84f50782)) (q (w 0x8c18983d3074a 0x163c2c183c10d76 0x8e169832e802b 0x148c2a280150b11) (w 0xe9400840158196 0xff421584290cf2 0x143410081770a4e 0xf34394858c8023))) (q (q (w 0x1af4038c3fd084e 0x22c06781808117 0x3841fe81a9056a 0x11c2045c14f0426) (w 0xbec1d2857f0076 0xff421584290cf2 0x5dc0bc80110a4e 0x1624286809d0402)) (q (w 0x159400a858f0116 0xb6430083ce8023 0x160c03884250be6 0xad42c481ad0352) (w 0x440a7821307fa 0x199a008c58f002a 0x15fc28f803b894e 0xbec1d285870cf2)))) (q (q (q (w 0x149c1fe842b0852 0x5ec0bb817909ce 0x163c0088589013a 0x462b280150a1a) (w 0x1632038c42107a5 0x84c16981a908ae 0x190c0ab83b10062 0xf042c78583084e)) (q (w 0x15242c783c100e2 0x442c4858f0782 0x1acc0824015802a 0x106438483a50062) (w 0x16341fa82ef05b6 0x542c4858f0782 0xfd42c640118022 0x113c38140158856))) (q (q (w 0x80404e821b090a 0x7440b785230a1a 0x175401840718aaa 0x183435a83c10c86) (w 0x8442c6858907ea 0x159427b8071041e 0xc4400a858f0622 0x82200ac0110b1e)) (q (w 0x6e42c4812301da 0x114c2f7843d03da 0x27438181d108a2 0x1c400a850d0402) (w 0x159400884f70212 0xbdc2bf40118aaa 0x123200ac09b0146 0x112c2c640718762))))) (q (q (q (q (w 0xb5420d408b8196 0x2660ef83b106ee 0x149a082c3190afd 0x2662c180990766) (w 0x139c0c0c0cf065d 0x163416d82098a3e 0x2740f584810882 0x624045850d0402)) (q (w 0x15942aa80110b16 0xa8e065832e847b 0x7ac24084410411 0xb6c045850d013a) (w 0x8f40c185650b1a 0x10bc064803e8117 0x3940d380b70172 0x65c004806900c6))) (q (q (w 0x56401f4197833a 0x2dc05c80c9007f 0x154c004806900c6 0x10ac21683e50a82) (w 0x7fc100850d032e 0x163c2b2823d0116 0x624008858a8117 0x3262aa85650306)) (q (w 0x4240b7846d0435 0x65e2aa84f703a2 0x162402183c102d1 0x4240e881970d12) (w 0xfa0b4c4f70aaa 0x18c05b80b9019a 0x15042a9800900d2 0x44215842d07ca)))) (q (q (q (w 0x80428681ff0b1e 0x1594064808b02d2 0x26c18c82f48023 0xfcc1ef827f099a) (w 0x4bc2e9857f0856 0x198423a846f0882 0x5a40ff80110b16 0x22c27b810903a2)) (q (w 0x3242c785550aca 0xfe04e84788023 0x5e41ba871b0a4d 0x16242f982db02ee) (w 0x5bc10d81cb0b1a 0xdd41ea40638b06 0x16242f983c100d3 0x143401f80630b1a))) (q (q (w 0x143201fc5830622 0xfc10080638622 0x2740838356807f 0x13dc188850d0402) (w 0x15940648011007e 0x1632008c58f0aaa 0x10aa01fc1cb0c0a 0x28c082408b87ea)) (q (w 0x2e6139822e816f 0x4ac07980ef0309 0x123419640c9824a 0x9d2077c32b061e) (w 0x5bc2c480f3874a 0x60268000820b 0x120a026c06d0329 0x9c4246406d8662)))))) (q (q (q (q (q (w 0x10dc35a80150cf6 0x15fc18383110632 0x160c04e80a30a1a 0x18c045401587ea) (w 0x1caa031c1ff0402 0x2ac0ee84150132 0x2661fa858305b6 0x110406484750371)) (q (w 0x26408480c1018e 0x16042bb8589009e 0x18c00a85550a4a 0x74401f84f6818f) (w 0x264084403f8aaa 0x11f421e81b70b12 0x18c01f80c703d6 0x9b200ac555002a))) (q (q (w 0x28c286857f0622 0x1b4359403f813a 0x18d42c2861d067a 0x181c23e80ed01ea) (w 0x62416d803f0972 0xc442f340638b12 0x139c286857f019a 0x1334022809d0146)) (q (w 0x15540c481090d12 0x143418882a280db 0x1b416d80630402 0x49406e40638aaa) (w 0x6cc03e815f0002 0x17d422080c10186 0x86425c847f0902 0x74427b803f042e)))) (q (q (q (w 0x162c03181cf039a 0x14942c08577002a 0x442a185550aca 0x582000c58d0b1e) (w 0x76429340118bb6 0x54c1cd401583aa 0xed4377403f8292 0x7a2031c3d307aa)) (q (w 0x5f4293406d825a 0x6a4214407d82fe 0xc541b440998356 0x31e3288388813b) (w 0x702064c04f0bbd 0xa4206ec1a30352 0x13c2ee41078632 0x123400a83a2824b))) (q (q (w 0x4ae2c183b10766 0x12dc3638395066d 0x1c5a0afc58307ea 0x96432741698246) (w 0x1b1c374815e830b 0x17ca0afc58307ea 0xffc377419584c6 0x123400a84190836)) (q (w 0x562c183b10766 0x17aa0cbc0f900c9 0x67621385f3063e 0x674200844507a5) (w 0x42c18589002a 0x68e2c684330b1e 0x10440b180ed00c9 0x10041e983cf02de))))) (q (q (q (q (w 0x160c2c4815f033a 0x163c2c683190002 0x13c06184550bea 0x10cc05b81a30a86) (w 0x542c440b78aca 0x163c000858d016e 0x7b42f885dc802b 0x2de09680a3009e)) (q (w 0x3220cec3c10b11 0xccc1c484c508d6 0x57c12c812d0b16 0xef409585850b0e) (w 0x542188001077e 0x16242b2857f0b1e 0x542c6819d0a86 0x114419980c68193))) (q (q (w 0x57c12c81250b16 0xefc095812d0b0a 0x150c08285890b0e 0x15fc064858d033a) (w 0x5421880010aca 0x13141c440c78b1e 0x1b8c20982550886 0x162c1ff8333064e)) (q (w 0x1ad4213812d03fe 0x150c2c28587085a 0xf041df83bd0256 0xc0c21880010aca) (w 0x31c2c780150b12 0x103c19340c98b1a 0x10c409583d7084e 0x1634064816f0b12)))) (q (q (q (w 0x5400080c70606 0xd942ef40018b1e 0x52c10a4015825a 0x7e2063c1f703fa) (w 0xaca064c157029a 0x72082c21d043e 0xd8a092c3e707d2 0x13c05e412b86e6)) (q (w 0x57e31e85608297 0x1c920cec079087d 0x77420c41a38016 0xfd428341a78802) (w 0x183433d86f88367 0x2c05441cd87ea 0x17ec38a41cf801a 0x7ae02284ee83d3))) (q (q (w 0x8260be817f0391 0x85e2e383a50b81 0x48210ec20b0db1 0x68c1cc41218b52) (w 0xf3a10fc4310df2 0xdbc00d423d86ee 0x2c06a81c084db 0xaac0394275800e)) (q (w 0x145c04f859880e7 0xad621a84c68557 0x7f2102c2050d9d 0x71a0e7c1a3039e) (w 0x10c40eb817f0c5a 0xbd61d8872083af 0x68a0e6c1c90399 0x2a210ec1f5043a))))))))) (q (q (q (q (q (q (q (q (w 0xe62183c003000a 0x32621880c90272 0x106a09cc1c9039d 0x45403241cf86ee) (w 0x9d2189c41b08be 0x18fc2e042758392 0xcf61058700862b 0xd5e226849b04f9)) (q (w 0x12c20e7c1df039d 0x77e0058007001a 0xd96108820f0265 0x2c003800d091d) (w 0xe6e0a786ba8733 0x1361f5804d07d9 0x15421f4c3b10ba1 0x3414b442f809e))) (q (q (w 0x72414b44358392 0x9d60068274852f 0xa5e00686f9052d 0x3400580070a51) (w 0xe662d38398886f 0x147221bc593086d 0x374032442f885e 0x30c253848a81bb)) (q (w 0x15d409685c2887b 0x77e28881de8887 0x102222c04909d9 0xd0c149404182b2) (w 0x112e1df86988527 0x17521b2c20d06c9 0x764189433b8676 0x8761a2821c8627)))) (q (q (q (w 0x18a04ec33f0139 0x384189406381ce 0xcfe0be80628627 0x13ca0a6c14d0345) (w 0x1142a8444d809e 0x116278859f0a3a 0xac438a82350b29 0x416082857688af)) (q (w 0x13ca236c0d30179 0x13c4282866b008e 0x66c05e446f8b1e 0x65e07081968337) (w 0xc9a23cc6db045d 0x19c4353447d8612 0x120621f80bc88ff 0x15a09ac1350345))) (q (q (w 0x8d42db424d849a 0x8ba241c7150562 0x45c09a448f89b6 0xfc209ac16b02da) (w 0x106a0b5c191052a 0x18dc25c4191837e 0x24422f8300837f 0x464012449b8196)) (q (w 0x232012c3d504a6 0x19b41f6406f80de 0xb3a08cc4190cf6 0xa3435c44b186d6) (w 0x7f2146c2cb0c2e 0x169c11744b78dba 0x761f3801c8973 0xb92263c3a50d89))))) (q (q (q (q (w 0x129e2e984a70146 0xae4266c07504fe 0xc2c12586290b3e 0xae617d87270d1a) (w 0x136e12c80a308e1 0xcd41398509062d 0x4b426d44f58c8a 0x170c18d862508da)) (q (w 0xc6c248859f05f6 0x13c40ba814289b7 0x334027859f0886 0xae41e0832d017a) (w 0x59a0a1c31b03ca 0x12440a141678682 0x11c20a1c4db0636 0x5f421b417584b2))) (q (q (w 0x9cc35f42b982fe 0x9bc01f84dc8887 0x136e1bb86fc88e3 0x19ba23cc1a508f1) (w 0xf1c1ad451188ba 0x50e0a185c88a47 0x50e0a182cb0b9d 0x5d2294c3c10c99)) (q (w 0x170418a80a10402 0x15320bac1e50a36 0x5d2100c629099a 0xc442ce85c701a6) (w 0x30218ac14305f6 0xc6c18a44cd89be 0x17cc1b68200862b 0xbec2e385f70bca)))) (q (q (q (w 0xc4418a814303ca 0x1662100c31b0286 0xc54100831b0922 0xc561de848e8403) (w 0x46211dc0850475 0x1c7424d83ed037a 0x17cc1b88629066e 0xfd420a845d08be)) (q (w 0x137e0a182010233 0x18a403a84a70b31 0x117417d85f306ea 0x153413f83f5082a) (w 0xfd420a84df0d5e 0x80618d81430402 0x40a253c12d0985 0x8e412f82bd002e))) (q (q (w 0x8ba00bc3c3066a 0xef40b386e10da2 0xb242f94103874a 0x8040f285f702cf) (w 0x50e0a183110286 0x15b428586a109c9 0x170c01d842e8403 0x1994379403b8a3a)) (q (w 0xef432a831b0886 0xf0e15086c28593 0x199c2e1442f8636 0x27c38144438a3a) (w 0x130e281851b0ac2 0xe426fc03b0b3d 0xc0418d82fb01a6 0x178c01d803881a7)))))) (q (q (q (q (q (w 0x167c18d830105f6 0xdf40c8815a89cb 0x8540a780df02ca 0xbc01a82bd03ea) (w 0x31c18380a90482 0xf24165831b0aea 0x14441f383f90636 0x139435c82950596)) (q (w 0x34c2e783010286 0x34e18d8491005f 0x15d409e80a9018d 0xf9c1f1839d0286) (w 0x9cc069851107f2 0x10bc14a8669062e 0x117401784f50d72 0xbe18085cf0596))) (q (q (w 0xaec15e827f05d5 0x404042840c8153 0xd405280d6810b 0x15d2052c5d90e0a) (w 0x1c4c0fb40c78286 0x2d406587050326 0xdd4196818d082a 0xc3c165845d0616)) (q (w 0xbc2e780c70636 0x34e36a83370a12 0x3ee1e380fb0255 0x702080c3c70251) (w 0x3f60c7871901fa 0x11ca069c0d30b91 0x62094c2a10552 0x64c0fb8393003a)))) (q (q (q (w 0x2d405880cb03f2 0x3bc18d84330596 0x31c165845d0636 0x6601780d30b9e) (w 0x2cc22d869701ad 0x20c11d80c7014a 0xb2c22e830b0032 0x173c069802f0636)) (q (w 0x761de84708033 0xfd420a83750add 0x15a40b385f30ae6 0x5a017c1430032) (w 0x14d42e0401789f2 0x1674027851b0107 0x171c17d86cb017a 0x178c00b822e814b))) (q (q (w 0x1b5c18d830d068a 0x5e00c83350c8a 0x82c2f283790df1 0xb2408186c5040e) (w 0xc3418d83a5077a 0xbc2e380190612 0x6418880a5002e 0x2941658118814b)) (q (w 0x7ea058c31b0032 0xbbc0438391060e 0x49438e849b0c5e 0x10542a68629052a) (w 0xfd401782cb0be6 0x2c40f78341002e 0x8f200bc019014a 0xc6c00b4087877a))))) (q (q (q (q (w 0x15ca00bc0190622 0x8ec20540a58286 0x17cc0b387050bb2 0x5ac3488347030e) (w 0x1be408e82528163 0x2040f182f1040e 0xd5415e83e30dce 0x59c11c847906b2)) (q (w 0xd0419b82ed0be6 0x4a400c830d0162 0x20605280170866 0xd638280350bb1) (w 0x171a040c31b0101 0x20618d80810922 0x81c10580fd0df1 0x197404280db006a))) (q (q (w 0xd61fa8473052a 0x1c6422f82b70385 0x11cc01a8337067a 0xbc1fa865d031e) (w 0x5e00c80170102 0x5c35183c30535 0xd6391848c805f 0x106c20081170241)) (q (w 0x1a3c1ba8153082a 0x482040c2d700d2 0x19ec20c842b0352 0xec41d9822f07fe) (w 0x6bc09040858b52 0x10b42138377029e 0x17cc04283cf07a6 0x1e42fe40858b52)))) (q (q (q (w 0x17cc01a8084814b 0xba040c5a90102 0x1a9411386f105fe 0x20604085cc805f) (w 0x1c72042c1350179 0x28400a40b18862 0x5628c85710c4e 0x3c413d809d0705)) (q (w 0x58c13c82030696 0x11ac24b86470436 0x122c25784ab0912 0x111400a81f90136) (w 0x5140a4817d09da 0xf5c0b781170242 0x72c0d58423083e 0x14641d1841504b2))) (q (q (w 0xc4419283750b36 0x14cc17d85f30606 0x16dc1de85bf0862 0x2c41e0854f077e) (w 0x562d480810b9a 0x4840bf844509e5 0x162c0a78501046a 0x118421682c105b6)) (q (w 0x10c41e583270d4a 0xf042a783bf0b6e 0x28600a80810b9a 0x1c6203807107ad) (w 0xc9c03882f50919 0x10c42e680150142 0x8ba00ac5a90102 0x2062fc86b50762))))))) (q (q (q (q (q (q (w 0xf5438c81170cd9 0xe9c19b836b00ba 0x91a050c2ed076a 0x158c2dd807b03a2) (w 0x2c62c785050cd6 0xb2c160820908dd 0x2ce16b808105b6 0x2c405e817b08dd)) (q (w 0xb2c16080b30316 0xd9c16b808105b6 0x2841e985d1079e 0xfbc1f5848d05da) (w 0xab2050c2db034a 0x2c633585bb09b2 0xcdc29083670b1e 0xd0419882cb0582))) (q (q (w 0x964083859e8167 0xabc25086470706 0x170c282856300f6 0xe841da87190b1e) (w 0x2cc2e8805d066a 0xb041988341091a 0xb5c04082db0596 0x12c2059c0a104fe)) (q (w 0x141a05ac2cb077e 0x31e16580b30d82 0x1294069c4590339 0x141433582ad01af) (w 0x31c1e080390b1e 0x28413f80b3016a 0x20416d82cb0582 0x7142b140a185ae)))) (q (q (q (w 0x127c158807500f6 0xf9411883850982 0xd741b1812d0662 0x14f40bc81110072) (w 0x163c2e185050aea 0xfe416d82cb0582 0xb5c04083d50826 0x28420783cf0742)) (q (w 0x17c09340b3877e 0x6dc1c2819f003e 0x191c10d808f011a 0x1284244844908ee) (w 0x1ec0e882b1094a 0x13c419882310ac6 0xe41ae83630dce 0x42c0bc811102fe))) (q (q (w 0x16bc2e185050a7a 0xf540b7858f0afa 0xf3c1d080b3077e 0xfe416d82cb0582) (w 0x204050840f0826 0x123431583bf05ae 0x2842078347077e 0x14f40bf846e803f)) (q (w 0x12341ea83cf076a 0x17e16d82cb0582 0x1b62ef847b00d9 0x1414046c66b0899) (w 0x17c1e080390b1e 0xb6c16582c1003e 0xfe41a382d70102 0x103c29080a1081e))))) (q (q (q (q (w 0x10d200fc0a1068e 0x20201cc50707f2 0xa5a02fc3f50bd6 0x105420d83f9022e) (w 0x1a4347837502a6 0x1be401c408188ba 0x106c1e78117076a 0xc64040822f080e)) (q (w 0x117435283270862 0x13c2328562811f 0x5bc0bb80bd08fe 0xcc437c83e500c6) (w 0x2862dd83f90862 0x1d421f861b069d 0x1a6c1c58553038e 0xdc001800903f2))) (q (q (w 0x2f413b825504ca 0x53c0bb8151058e 0xe41da80630292 0xdac20885bb0142) (w 0xfe4047836706ee 0x204117805f0b1e 0x1a9419384310632 0x9e2001c01f08ba)) (q (w 0xaca004c235092a 0x7741f7810904fe 0x87c01bc7190342 0x954027800880c7) (w 0x18c0bb803f017a 0x8d41a684bb0946 0xcc419b83a707a6 0x106428385bb06ce)))) (q (q (q (w 0xc35984150cf6 0x10c422e8081045e 0x1a942c783270632 0x52a001c01f00be) (w 0x98400480630066 0x12ec2518255071e 0x7e11a8331069a 0x1be2019c3a90965)) (q (w 0x128c00f8033006e 0xcc419b834d0976 0x141200fc2350862 0x1fc03c856303b6) (w 0x5dc14780a68067 0x10c04d80bd01da 0x314060843f06a2 0x129425084590bae))) (q (q (w 0x9fc0e480330566 0x7c1f683eb0342 0x10c42c785bb046a 0xecc0d481cc806f) (w 0xc6401b86b50116 0x1a7c114822d064e 0x106420a83670cf6 0x894168828d07ee)) (q (w 0x1062001c0150006 0xc5c28483f7003e 0xcdc00e8062803f 0x9cc11484190a0e) (w 0x21c1cb86f907f2 0x10c4139826f003a 0x7c1fb867a803b 0x11405e401f862e)))))) (q (q (q (q (q (w 0x12bc19f817708b2 0x16c419b84430072 0x1c1c00e40378b3e 0xf3c1bb8037072e) (w 0x8a4139826f09ba 0x10c42d882fb003e 0x762c785bb046a 0x10541e783f70171)) (q (w 0xd9c1b5801c803f 0xc7c040830b003e 0x54218831b0632 0x10cc00ec5b10006) (w 0xf0401d80bc803f 0x167c17d801f077a 0x7e00185b10616 0x115424b854b04f1))) (q (q (w 0x2f411a819d009e 0xef41df83c10b76 0xc0406585050102 0xc00a832d003e) (w 0x7e2c7859f003a 0xef41e084df0179 0x7416b830b0866 0xc2d8801f05f6)) (q (w 0xde04680bc803f 0x540018019003d 0x9f42d785e88033 0x9e402882c304d2) (w 0x141406882b1020a 0x11540ed849f092e 0x4fc21f856308a6 0xaec2c78033046a)))) (q (q (q (w 0x13c0e5818307ce 0xe62fd82b2803f 0x163c0198235087e 0x7c1f885e104fe) (w 0xbb41e085bb017a 0x14f200fc4330522 0x1a4347811702a6 0x45c1dd83d68077)) (q (w 0x7c20a404581be 0x8d4159401f8836 0x178413f858f00bf 0x114c0de849f07e2) (w 0x1d404880c503c2 0xfe420d804f003e 0x16ec05e8045082a 0xef417683bf0782))) (q (q (w 0x105420d83f90076 0x91416b8375065a 0x7400c830505fe 0x6600180150b62) (w 0xbb42f9848d0101 0xc3418185070682 0x17ca00ec3f50612 0x117400fc41506ea)) (q (w 0x761fa801d0596 0xee2c2813f0ab5 0x54001801d0031 0x11611a8620803b) (w 0x156c2b581890075 0x20633582b280c7 0x21e0d586f703c1 0x1a2a008c0110189))))) (q (q (q (q (w 0x2362e88153077e 0x8a047c25b05cd 0x55402d4023819e 0x29e36682e88143) (w 0x21201cc039017d 0x2162188043009e 0x10c41bb808907a9 0x2ce16a81ce8113)) (q (w 0x1bf420a80870835 0xc7c01a408786ee 0x10aa01ac431010e 0x21e20084190352) (w 0x3dc308808f05c9 0x42433184cd08a2 0x100404c8418811f 0x2860a780a0816b))) (q (q (w 0x6bc0d885310175 0xc8c18f852107a2 0x2e6218841b082e 0x171414380a707bd) (w 0x16642c482590116 0x1bec1d985bd0b8e 0x87404d81830392 0xfcc18c831b03f2)) (q (w 0x10b42fc814d0856 0x4dc2da40a78622 0x12c19980bd0abe 0x191c31a8383030a) (w 0xa1c17484ab0952 0x22c2de85c504b2 0xe642e3856f0df6 0x10ac1f9842d0742)))) (q (q (q (w 0xc6c05380010622 0xc642cc856f0146 0x33401240a7814e 0xcbc1ba82430196) (w 0x123406a822f04be 0x34003800b07fe 0xec41d986f909ae 0x17e418d8431014e)) (q (w 0x1e188842b085a 0x17e4005c0b30069 0xccc13685b8801b 0x3ac20484cf044a) (w 0x16341f983d9050e 0x8d42dc402584b2 0x26c1f2852d04be 0x42053c1f903ea))) (q (q (w 0x158403f80a70246 0x13c23185730dce 0x4440bc8117017a 0x8bc1bc83d502de) (w 0x96401285cb07f6 0x342c682170b3a 0xc6c21883b1074a 0x10b41d085f90632)) (q (w 0xdcc00d40118856 0x96426783330b6a 0xee42de80eb0446 0x171414380df0742) (w 0x134c159401b8b12 0xd8c198823107b6 0x106c08984310d62 0x174c042856e804b)))))))) (q (q (q (q (q (q (q (w 0xacc25284590e1e 0x1fc01285b5046a 0x1bf420d855f0226 0xeac24684b906f6) (w 0xffc2e282870036 0x171c2cc85890116 0x10ac1f980070022 0xc6418d8431085a)) (q (w 0x12a003c3110bf2 0x13c34a404b837e 0xb0416d80bd09fe 0x157c0ec8313032e) (w 0xfcc1fa85c50096 0xc642cc856f0146 0x2f407d85b4810b 0x9643248231046a))) (q (q (w 0xeac03c85bd0bfa 0xb6c24683a109fe 0x21433d84270582 0x171c2cc856f0146) (w 0x42fc83190732 0xf340dd40858636 0x9643248415017a 0x10c4044800f091a)) (q (w 0x9ac305408b8742 0xcec2b0804d00fe 0x5e401880ed01f2 0x85c12c8649017a) (w 0x10c4051808b09ae 0x2c2b940318742 0x2c2ce404d8266 0x109c0268031086e)))) (q (q (q (w 0x17e418c86430dd6 0x2e042831b0002 0xc601a82db039d 0x8f201ac319086e) (w 0x104413a404d8862 0x28c02583cf02e6 0xc01a804d06ca 0x7fc18885f90862)) (q (w 0xe21083f30422 0x135c1e7811b07a5 0x2c21080030097 0x8341088001010a) (w 0xc6c218800703fe 0x17ec30f40038622 0x140c27780790566 0x8c419780cb019a))) (q (q (w 0x16e41b6835b059e 0xa1c07584cf0666 0x172c1c08259045e 0x85c2e3859d0d92) (w 0x10041fe84050b1a 0x83c1d0842b07e6 0xc442fc80030c96 0xe18c831b0862)) (q (w 0xcbc28180cf09dd 0xdb416786630a3e 0xccc25785b908b2 0x8bc14384cf05d2) (w 0xff420285cb01d6 0x27c2c685ad07e6 0xa22003c259071a 0x18440f682e90262))))) (q (q (q (q (w 0x8dc11982fd0bde 0x147c296843d08a2 0x2e12c809f008e 0xa1c19883eb0b95) (w 0x1944174838304fe 0x198c22880858c22 0x2c27780230a06 0x10ac0ff82070ae6)) (q (w 0xec410b8259000e 0x16342d6864b0742 0x1e04f85ab0a6e 0x1a0409186b70b81) (w 0x140c03c86850ca6 0xf3c1ca85730c46 0x6a421281ad040e 0x2e17d80e103fe))) (q (q (w 0xa1c25f83330b81 0x16e42e58263046a 0xe541f983fd06ce 0x8e2ce8429079e) (w 0x13bc05e8169070d 0x10c023804f0c8e 0x964333843d0956 0x2c01183a1042e)) (q (w 0x1c17d85f30642 0xc6c2c685ad0862 0x1e18c859d013e 0x13c1ea81790179) (w 0xbec2f9843d06f2 0xecc10b84d70022 0xc642ce85ad0862 0x95401f85c08017)))) (q (q (q (w 0x2f4027852d087a 0x16e414b823502ee 0xf4c1e7839506f2 0x10b412e82fb0be6) (w 0x16b4218800b0852 0xc642ce831b0b1a 0x10c41cd804a8017 0x1d40eb85608023)) (q (w 0x304265850309de 0x21422886630a3e 0x85c21084d704b2 0x2c00883a102ae) (w 0x16342ce809f000e 0x1e18c831b0a36 0x5b427180ff09d1 0xe1c19981230e2e))) (q (q (w 0xba425586470706 0x10c21882870996 0x13c05e851f04b2 0x1bd4293400b8186) (w 0x14fc00540118002 0x21a005c28704b2 0xc6421b8023891a 0x2c011800e807f)) (q (w 0x10840448011007e 0x55c1d883a5084a 0x7418d83450742 0x84a011c003000e) (w 0x17e4325804b8272 0x117405a804a810b 0xe6c18c8085063e 0x1c218804d0097)))))) (q (q (q (q (q (w 0x27c01f40858006 0x109421080230112 0x2141a281570762 0x132011c003000e) (w 0x144a026c0890842 0x6a4160805d0d56 0x10840ef8515010e 0xe840ab83a5084a)) (q (w 0x143c286804d0096 0xc6418d84310046 0x8e0018007003a 0x10c4216868f0be5) (w 0x107c00f404b8c06 0x27c005404d863e 0x100400681df001e 0xe941d883a10856))) (q (q (w 0x1c00e804b0766 0x1c0258603009a 0x44200801e8017 0x4018848d0272) (w 0xfa006c3190636 0xc42468401003e 0xec4006800b006a 0x8c301804b0766)) (q (w 0x157a003c003000e 0x69c0ea84ff011e 0x72c2c485a50a5e 0x10f402384ea8017) (w 0x54c0ac85bd00b6 0x16d40058399075a 0x1064122837104a2 0x107c2f9867b082a)))) (q (q (q (w 0xc6c17d831f0642 0x2e2d383190b32 0x36043867b0731 0x9fc19883eb0b89) (w 0x127c17483830e2a 0x114c12c86110ca2 0x1e433185bd08a2 0xb6c24684ff0756)) (q (w 0x10ac0ab800d0582 0x16242d383190b32 0xe62006c3a10636 0x6e1d583b70036) (w 0x114c2da849f00bd 0x157c03f86a9004a 0x13aa011c37b0dfa 0x147c1ad8043049a))) (q (q (w 0x16d422c83710186 0x133c1748333095e 0x5642de80eb04b2 0x8c1cc83ad02a6) (w 0xa1c00d84b9091a 0x10041ff83f50b8a 0xe84005800d07e6 0x169c18c85990862)) (q (w 0x25a005c31b0b12 0x13ac067802103b6 0x147c03a84ff0abe 0x3606086630996) (w 0x13fc27585f30301 0x169c331851f001a 0xcc41cb85bc801b 0xba41ed825504b2))))) (q (q (q (q (w 0x13fa00dc611025e 0x1144331800d05b6 0xfd42e282870036 0x14c10d401b87e6) (w 0x10e424284eb015a 0x72c228844f0142 0x1064006839904a2 0x7fc33d80b5082a)) (q (w 0xbec18f83210be6 0x2c00d84270852 0x171c2cc85a70b12 0xc00382ab0a2e) (w 0xe18c831b0862 0x1e1b585210d65 0xacc16080330831 0x1c2dd866b0a72))) (q (q (w 0x172400c82870b62 0x167c18d858f0b9e 0x202003c3190006 0x2cc26d86b10212) (w 0x89c11784030a7a 0xe5c1d483a7091a 0x1c1f983db0662 0xba412a82590b86)) (q (w 0x114c308812f093e 0xf642d8843108a2 0x173c2e48019050e 0xc2cf831b0b1e) (w 0x1cc04a40078632 0xb6c05580cf0386 0xcc282856309e2 0x198c265851f00ea)))) (q (q (q (w 0x163c28e80070182 0x173c18c859f0636 0xa8c28240078006 0xc2c18d858f00f2) (w 0x173c00c83d9044e 0x2e00185b10b92 0x19ac198861906b5 0xe41ed8231046a)) (q (w 0x13c42288047025e 0x2c19780cd0182 0x16c421882270616 0x172400c828707b2) (w 0x167c18d858f0b9e 0x6e00383190006 0x6c20784130171 0x641ec85b107e6))) (q (q (w 0x1c00185cf0b92 0x1e40f4867c8037 0x8616082db0a0a 0xe4023863309e1) (w 0x1acc005830b0cd6 0x1c00d8021044e 0x6414383d90b62 0xc6c2c785cf0b92)) (q (w 0x1e18c80030b3e 0x12842e185d70e19 0xce429e82b30192 0xd9c30c863b0cd6) (w 0x22420a84190d66 0x163c14383d90b92 0x6e18c859f0636 0x7f42e1813b0901))))))) (q (q (q (q (w 0xf7c1ed81830666 0x129424e8459025e 0x862dd866b0566 0xdac012808d0a79) (w 0x6c1f982050042 0x172400c82870016 0x26c18d858f0b9e 0x28c2ba809f0a3a)) (q (w 0xc18c859f000e 0xf40bd80588017 0x11c02784f1017a 0x123428286950086) (w 0x2c160832305b6 0x64003809f0a3a 0x163c2cf85cf0b62 0xc6c18c80030b92))) (q (q (w 0x148407582ce8007 0x11bc1b583bf000f 0x195c16d82cb0582 0x123400c83d90006) (w 0x2e2e485b10b9e 0x2c419983970b85 0xa1c2dd833906ce 0x9cc2cf85d1079e)) (q (w 0xb0400c83d909c2 0x1234165858f05ae 0x6e2e485b10b9e 0xf4c13b805501a1) (w 0x1234001832b05b6 0x862e485b10b9e 0x170c35586390b3d 0x16ec01083a1074e)))) (q (q (w 0x163c160801907b2 0x123400d800b0596 0x6e2e485b10b9e 0x16c400d836b000d) (w 0xb2c2e4801907b2 0xefc01b40078b9e 0xb042e480070782 0xb6c28282cb0b1e)) (q (w 0xf0401b40078b9e 0x174416d85050582 0x16c4246800704e2 0x173c165858f0b92) (w 0x37 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14362820694),(1,223),(3,16913211594),(4,3837386691975114735630),(5,16913211549),(6,5801395619568743824661612664692762),(7,1053941280395296874),(8,76473745560083579966652502),(10,136905439977586),(11,133605495619799),(12,138555177181298),(13,16913391833),(14,16712081522),(15,76473745668184818189050072),(22,163425616307353245215308726278),(23,623997044361412293760128843991),(29,69521130654015936266649614),(32,130302598029450),(34,463919145969434638),(49,569517102465632822895342714894),(50,8929061902373466046630),(51,73148203422957272563351750),(52,1121528814339956912),(53,599233709365916789913845137612),(54,32340979549720044596748302),(55,84628054252211733247762454),(56,76473745654669071504605360),(62,8892294512816187121750),(65,9150638953456384319502),(70,136905372786861),(76,139104060121269),(78,4021732510230617849890),(82,396364600662245401),(84,549710667369743574253500448782),(88,76170812606423787622817874),(91,481935191934722095),(94,1425454),(105,238050106269721),(107,188572083019801),(108,12323506031598225670158),(110,8929075414271926919334),(117,16242262243),(121,139104396075184),(128,1121523315976298665),(132,117659959230487),(134,108816532097999145540321350),(135,2332742054721878671294220227502127),(151,3416435),(160,73148646126798443791212718),(175,136351656902713),(179,1139536064883138775),(184,14905419600110645796898),(186,74962034676045608146133051),(202,76473487400253688838332634),(204,76473487157030168680571050),(205,15772401710),(206,157236001628185),(209,1026919682631098536),(217,76473745663672971553325268),(218,1035926881885814886),(228,1026919683100868776),(239,810742502202245148),(243,7505387856700126030729720984199195),(245,136349105905679),(249,8781496958631842013354),(256,70729023338891939555270714),(272,14942313105852063088706),(275,9298280542513911234761),(292,68916963067816319242567830),(301,247615514129579596624601300998),(305,9335142504913780293833),(328,16175128798),(329,1094502817254269082),(334,1117019163639275559),(341,131956026343451),(346,13466420430076284846086),(348,8892312527214696603738),(351,1878064824006230066),(359,8781695141208057913558),(361,125358889861273),(366,76171514204269013838315736),(374,16175194339),(377,1067475172176052429),(380,999919527894032538),(383,125359158419656),(394,626472622171607642007364337864),(398,139103120851101),(411,15705358563),(412,16242229475),(423,1504258906229653551),(427,3689727158896883679248),(434,1139514620849135674),(436,200118431744044),(447,1117020816129196200),(454,1139543212648267957),(461,1139543212849340589),(463,1139547610761617589),(465,9335174030110299455672),(471,9335174030110232346793),(496,26391433494550),(500,1139547611097522381),(539,981883686357368922),(541,9335137998015148269772),(542,481935743770640398),(544,3514655),(547,3449113),(549,1085494518957400233),(555,103371644061172647422779414),(556,3547423),(563,747786514375139103323181146126),(565,3547439),(566,16175054894),(574,139103120851157),(575,8486331036855090684078),(577,103372086837060417840930838),(579,1445681871819423758),(580,3547457),(582,136904500256972),(583,626472622171621152806246449352),(587,3481935),(588,3514703),(591,3449175),(593,3514711),(595,32342381650910976496066607),(598,133605831155925),(603,73146985798218124566413458),(604,131955624083656),(609,10552654602935479763035),(611,76473450493254742402875596),(612,9335169527061367455961),(619,136351522848936),(633,396364600662237198),(643,9003105606939157643476),(657,1044962122311188655),(660,132506721837201),(661,284758551638698846532672381015),(662,40686628061198),(668,12618090917005437370455),(671,1292583126337929242),(675,34760417753075723381850138),(678,8597218688323234226386),(680,157236269916174),(684,34760233285634986286137366),(744,136905372827879),(745,157236270161942),(747,3481959),(750,157236270161934),(752,1094498968963571890),(754,139104396075240),(758,75264635367611505405755596),(761,139103523545288),(762,3481903),(764,16980418780),(765,2810143),(775,1094504467595583658),(776,3416411),(777,2842967),(778,1139536064950239432),(784,396364600662212622),(792,1085498366644265136),(794,3449203),(800,139104060407925),(801,1139544862318485724),(802,8966180598543021744346),(803,3481963),(805,139104060407989),(808,3416427),(809,481935743770910742),(813,3449191),(815,1090000317138518221),(817,1288079527045734425),(818,125358889951436),(819,1558304301117038621),(821,138553900851271),(825,999917878961135687),(826,119311374540934),(831,1094498968359362743),(833,1099011915513651410),(835,8634076146574324023500),(839,1121528814340243657),(842,4243161012903637884942),(853,34760602292582301121052759),(854,1612345848116297815),(857,1121530463808970968),(858,1139547611231781084),(866,8781713157805590659276),(868,9335169527061703000269),(873,12619077197077225750535),(879,1139543212648243401),(882,73148535482366097423524041),(883,1094477526137757862),(885,1139544862318362829),(886,73450729886136926427553966),(895,14899937373),(901,128658095980719),(903,157236001693710),(910,1139547610225033376),(911,9335174027911947329752),(913,76473745654672369502593229)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s1091260,get4 s1091260 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s1091260 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x51c01482b506d1 0x194436983830712 0x12ec25a84990946 0x2c41a680090516) (w 0xccc00d83cf06ce 0x99c16080190b86 0x16ec12a857d0a76 0x1c13885d10cd6)) (q (w 0x163c2e485b1091a 0x151a004c5cf0596 0x2432f859f013e 0x95413885d10b76) (w 0xf64005851d000e 0xb2c2c782c10032 0x17242d885cf091a 0x260018432800f))) (q (q (w 0xf642d8800305b9 0x173c2e48019000e 0xbfc295859e8017 0x2c1b3832705f6) (w 0x89c2dd85c30666 0x163c00483bf077a 0x641ec85b10006 0xbc00385cf0b92)) (q (w 0x16c400c83d9000e 0x1e00185c90b9e 0x262c482870b31 0x342005c2d70b8d) (w 0x112c25b4019841e 0x10ac1d9820709ae 0x6e2e38007084e 0x172a010c48d0b81)))) (q (q (q (w 0x12342dc4015802a 0x12b417684328047 0x1ec2b040258006 0x1411f40298a06) (w 0xf54088801b06be 0x8c09183bf06de 0x81c355838709ae 0x132421583a10766)) (q (w 0xba404d80a30ae6 0x128424e86470c22 0x96415382250582 0x5414380eb0042) (w 0x1674162858d004a 0xa7c116843b0d0e 0xc00382a50452 0xa44011401b85a2))) (q (q (w 0x163400d8539005f 0x9400a82c1058a 0xa7c21d86870b3a 0xb440018007054a) (w 0xb3a00dc229045a 0x961178665049e 0xb8a018c30300d5 0xe8430884c905f6)) (q (w 0x14e43558287093a 0x1634018859d04b2 0x1c00186650046 0x135a011c5c10582) (w 0xce07480e301ce 0x9201ac30d0d91 0x10ec01180eb077e 0x6c0038033006a))))) (q (q (q (q (w 0x962468023802a 0x168417186130a71 0x174417d8259050e 0x17e42c185a30b26) (w 0xc0188025068a 0x5400d82c1000e 0x86a012c0230596 0x13ec2ad803183a2)) (q (w 0x13f4018855c806b 0x60c23f80350666 0x122409783db07be 0xc60b784a5093a) (w 0x44403d81c70ab5 0x1d429c81b509f6 0xf0414380310906 0x3d4243821a8063))) (q (q (w 0x51c04e403583a2 0x86c0b0838303a6 0x1344244846b0c8e 0x11fc0c183dd09aa) (w 0xccc02480350aaa 0x161c29282590216 0x13dc2c2807d09ce 0x2f400380310022)) (q (w 0x1272018c16f0782 0x165c22b8333057e 0x7c403a82f90afe 0x44406e81c70282) (w 0x8ac23f81830392 0x8340684037829e 0x4243104039800e 0xc401b80bd009e)))) (q (q (q (w 0xb6c13381ff029e 0x104c115840f00e2 0x1c8c1e086eb07e6 0xec4186864b085a) (w 0xb2c012800707d2 0xb0400d80150046 0xe2018c2350006 0x1c4018800100fa)) (q (w 0x192c21686eb081e 0xc115871d0762 0xb6c0038025061a 0xea018c0230596) (w 0x15ac2ad818903a2 0x13a401c804900ca 0x6d427d817f0222 0x2f4038814f0062))) (q (q (w 0x10b41e0840f0826 0x1c8c375871d0c96 0x8ac1f4830d0762 0x540038003004a) (w 0x5601182db0596 0xd0c20785f30c85 0xb5c00380150bca 0x2dc2b940158046)) (q (w 0x74261402383fe 0x1b9c220801507b2 0x8c1068115023e 0x6c24783c1017a) (w 0x93c1a4837f0066 0x10b41ec801d0b82 0x140a012c007002a 0x9423a81b900ee)))))) (q (q (q (q (q (w 0x1b9c0af856101ea 0x47c21685c10046 0xf0405e837f022a 0xcc00d8349091e) (w 0x541ec801d049e 0x2bc1094023800e 0x16742f0829303e2 0xcac00d82df0046)) (q (w 0x1c216864b0006 0xd241bf80df066e 0x93c00a83d9003a 0x158403f80448047) (w 0x24c2c6804f038e 0x45405e8023059a 0x123c1bf83c1023e 0x6c16080070692))) (q (q (w 0x541ec801d0066 0x8e12780030656 0xefc1b7839b09ad 0xf6400e80230b72) (w 0x1c00a842d0c96 0x60c03685728047 0x2f40b7847f0dda 0x1104387858c804b)) (q (w 0x58c2818469059a 0x942b0829d006a 0x135c0bf811703d6 0x5bc0a785b9017a) (w 0xf3c1eb83bf0782 0x192c21681ff0046 0xf6400e85c1000e 0x8d40174023802a)))) (q (q (q (w 0x1634160800309e6 0xcc16985030cca 0x13c00a83d9003a 0x2f400380230762) (w 0xff400c842a804b 0x14a4318817909ae 0x8bc12780250782 0x8c1d983b105a6)) (q (w 0x7401980070036 0xc195801507b2 0x10b40a781a28033 0x3cc307838d06de) (w 0x1b7c18a83a50bca 0xcc003801b0032 0x6600a83d9003a 0xd3a011c0030521))) (q (q (w 0x9612c84a1092e 0xa433f81750ae5 0x9415682b104fe 0x107c1e783c1017a) (w 0xcdc2dc82350a0e 0x1674010858d0046 0x59c16c86df049e 0x17cc181830d0622)) (q (w 0x74019801905f6 0x1c00d801507b2 0x1c2c0d940158582 0x171c16882cb0006) (w 0xb841c08007002a 0x145c1b2842a8033 0xb2c2c486630ba6 0x12e418682db09fe))))) (q (q (q (q (w 0x5400585c705a2 0x404167840f000e 0x542e382cb078e 0x4c030802c8037) (w 0x15641c481e7028e 0x8d43558353004e 0x15ec2da80d90666 0x128432385d7092e)) (q (w 0x127430882e9025e 0x6c12c8287055e 0xb0415784a508b2 0xa1c1c080eb02ba) (w 0xb2c2c480190b8a 0x162403c80150b8e 0x171c16d84ff0596 0x1e427f4013802a))) (q (q (w 0x171c165858905b6 0x35c1574019802a 0x162416082870032 0x171c16d84ff0596) (w 0x6600980bd002a 0xcc41c180d30989 0x171435a81b30742 0x13fc16585890032)) (q (w 0xb4425c830d05b6 0x1c00a800b0b8e 0x4c05e825905c2 0xabc2fd80c08027) (w 0xbcc17b827f0136 0x148c2da401984e2 0x6741ed80bd0666 0x127433a8459025e)))) (q (q (q (w 0xa641578005094a 0x1ad407585c504fe 0x109c20783f30702 0xb6c27f80790032) (w 0xc16082cb0b12 0x12e418680130b32 0x171c003800b05a2 0x1bc0b84005802a)) (q (w 0x2f41f082210432 0xabc1e380ed0506 0x111c24f835b06c2 0x8d411984530b6a) (w 0x29406085170462 0x1417c809b015e 0x1714075832b081e 0x6435a8427085a))) (q (q (w 0x14bc2bd85a500f2 0xb2c2c482c10006 0xc3413382db09fe 0x2c2e382d10972) (w 0x5400985990702 0x13c0cd4005800e 0x171432f85990d2a 0xc2de83ab0d6a)) (q (w 0x13fc16585890582 0xb4425c830d05b6 0x14003800b0b8e 0x3341944005802a) (w 0xc193400b8622 0xcc40864013800a 0x1a0c1f584bd0b6a 0x1714110823707ea))))))) (q (q (q (q (q (q (w 0x24140825b04ae 0xb9417385bd04fe 0x114c308865b0cce 0x1624155800d08a2) (w 0x15ec29785c7000a 0x17cc12282fb0b4a 0x145c18185990b4e 0x2600380130622)) (q (w 0x1844173825706ad 0x304068845100a2 0xa1412480750122 0xbec2d2857b04fe) (w 0x17142cc8245061a 0xc24033824b0836 0x17cc00b871d000a 0x171c00185a70012))) (q (q (w 0x4c18883030556 0xf14362400d800e 0x13c19980bd0b7a 0x116431a855107b6) (w 0x3417284af0952 0x166418682fb0556 0x16d42e283110a2e 0x107c1f986e50672)) (q (w 0x5c033824b082a 0x17cc00183090606 0x142e380090b4e 0x1052004c0070026) (w 0x68a006c6b30a9a 0x7dc20e81170342 0x10941ba806903f2 0x65200ac3b30be6)))) (q (q (q (w 0x98c04140198606 0xc0c2f9859d002e 0x146c023801305f6 0xcb406580cf09de) (w 0x1c00280090066 0x27c28d401b8006 0x14a405e804f087a 0x98c03385c10496)) (q (w 0x17cc2ce801701a2 0xbec18183090622 0x140048033065a 0xc9c00d8003000e) (w 0x146a00bc003000a 0x154403c85030196 0x1ab42dc401b818a 0x131c32283670662))) (q (q (w 0xe941de80190bca 0x6c229865b061a 0x163419383030b3a 0x24019832d002e) (w 0x860018007000a 0x842e086670a35 0x167400d84510c22 0xc9c17d83030622)) (q (w 0xc0038005065a 0x7ca00dc0170b1a 0x15c2b980410056 0x10942e0859d0ca6) (w 0xc0c2f9807904a2 0xf541e980f305f6 0x33c0bd83270a06 0x2f427783c10016))))) (q (q (q (q (w 0x6c021804f008e 0xcc19680170b1a 0x2400280070006 0xc027846c8017) (w 0x1c7c1eb40178012 0xc9c18180068037 0x4a010c0050006 0x14004800b075e)) (q (w 0xa1c2534013800e 0x18c00082010666 0x76c0e580a90332 0x34405e841b0122) (w 0xc440be814902ee 0xc9c00d808d05f6 0x140018375065a 0x2c00e83d9002e))) (q (q (w 0xe04004800701ca 0xc30a402384b2 0x8c00380e7000a 0x664233856c8047) (w 0x115406881db0bea 0x5f40a483a3017a 0x6c1e0855102de 0xdd4046868f0a2a)) (q (w 0x5c18885f30032 0x394005801d07b2 0x39c1d98023065a 0xc00380050012) (w 0x8e0028003064e 0x961a185e50b45 0x6400780990745 0x17b2007c327004a)))) (q (q (q (w 0xc340078345083e 0x3e1ec83270612 0x28c1e580150a15 0x10f400d809b013e) (w 0xbec188841f06ea 0xec41a28327045e 0x1c002847c802b 0x8c00780150006)) (q (w 0x2c00b8013003a 0xc00380050012 0xf6c17d8640802b 0x124c308812f05c6) (w 0x964199823504f2 0x14fc2ee4025850e 0xe7c2b540278146 0x340084029836a))) (q (q (w 0x10f413f828705f6 0xa420080a3004e 0x3c12c85d1036a 0x5c0098023003a) (w 0x2400580150006 0x14b2006c007000a 0x28c01380010ce6 0x34012825903ca)) (q (w 0x4c011800f002a 0x5c004801d0006 0x600380050016 0x142a006c6ff0879) (w 0x27c18e81df073e 0x3c00a8001001a 0x1400380030046 0x2c00e8013002e)))))) (q (q (w 0x7c19340018012 0x42c9800b0802 0x1c00280090042 0x43c2b3400d8006) (w 0x72c0ed85570332 0x5241d180bd01a2 0x6c2cb83c10572 0x17cc00c83750d1e)) (q (w 0x15e400e83d90622 0xc2c9832d0b22 0x10dc1d985d10b2a 0x240058013001a) (w 0x840008007000a 0x28003064e 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1.H3 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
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
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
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
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h15 h16 h31 h32 h39 h40 h55 h59 h61 h64 h79 h95 h96 h97 h103 h112 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u64 (R u63 Z3235 63) 64)
  have u62 := (R u64 (R u63 (R u32 Z3268 32) 63) 64)
  have u60 := (R u64 (R u63 (R u32 Z3271 32) 63) 64)
  have u56 := (R u64 (R u63 (R u32 Z3273 32) 63) 64)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s1091260 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u32 Z1503 32),Z3004,(R (R u1 Z18 1) u2 2)⟩,⟨Z548,Z2065,Z3595,Z548⟩,⟨Z963,(R u112 Z2357 112),Z3937,Z963⟩,⟨(R Z1234 u96 96),Z2700,Z4116,(R Z1234 u96 96)⟩⟩,⟨⟨Z185,(R u34 (R Z1729 u2 2) 34),Z3221,Z185⟩,⟨Z628,(R u98 Z2148 98),Z3721,Z628⟩,⟨(R u82 Z1012 82),(R u112 Z2465 112),Z3984,(R u82 Z1012 82)⟩,⟨(R u82 Z1316 82),Z2753,Z4142,(R u82 Z1316 82)⟩⟩,⟨⟨(R Z298 u66 66),(R (R Z1795 u97 97) u103 103),Z3337,(R Z298 u66 66)⟩,⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),Z2223,Z3805,(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47)⟩,⟨Z1072,(R u98 (R u82 Z2577 82) 98),Z4018,Z1072⟩,⟨(R (R Z1389 u95 95) u123 123),(R u127 Z2841 127),(R Z4160 u60 60),(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z1900 u97 97) u103 103),Z3524,(R u1 Z423 1)⟩,⟨(R u82 Z907 82),Z2276,Z3900,(R u82 Z907 82)⟩,⟨(R (R Z1153 u31 31) u55 55),(R Z2644 u123 123),(R Z4048 u60 60),(R (R Z1153 u31 31) u55 55)⟩,⟨(R Z1441 u96 96),(R (R Z2938 u59 59) u61 61),(R Z1441 u96 96),(R Z1441 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1534,Z3015,(R u65 Z28 65)⟩,⟨(R Z561 u79 79),Z2077,Z3619,(R Z561 u79 79)⟩,⟨Z967,(R u112 Z2367 112),Z3943,Z967⟩,⟨Z1248,(R (R Z2726 u55 55) u61 61),(R Z4120 u56 56),Z1248⟩⟩,⟨⟨(R u1 Z206 1),(R u98 Z1739 98),(R (R Z3225 u125 125) u128 128),(R u1 Z206 1)⟩,⟨(R Z666 u79 79),(R u98 Z2160 98),Z3737,(R Z666 u79 79)⟩,⟨Z1032,(R (R u112 Z2484 112) u128 128),Z3998,Z1032⟩,⟨(R u82 Z1325 82),Z2783,Z4148,(R u82 Z1325 82)⟩⟩,⟨⟨(R u39 Z310 39),(R u98 Z1827 98),Z3439,(R u39 Z310 39)⟩,⟨Z814,(R u112 Z2254 112),Z3817,Z814⟩,⟨(R u82 Z1103 82),Z2594,Z4028,(R u82 Z1103 82)⟩,⟨(R (R Z1393 u95 95) u123 123),(R Z2855 u103 103),(R (R Z4164 u56 56) u62 62),(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z449 65),(R u40 (R u34 Z1906 34) 40),Z3542,(R u65 Z449 65)⟩,⟨(R u82 Z914 82),(R (R Z2302 u47 47) u61 61),Z3912,(R u82 Z914 82)⟩,⟨(R Z1179 u95 95),(R (R Z2673 u56 56) u60 60),Z4058,(R Z1179 u95 95)⟩,⟨(R (R Z1469 u31 31) u61 61),Z2958,(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1546,Z3112,(R u1 Z99 1)⟩,⟨Z597,Z2100,Z3639,Z597⟩,⟨(R u82 Z997 82),(R u112 Z2371 112),Z3954,(R u82 Z997 82)⟩,⟨Z1277,Z2733,Z4125,Z1277⟩⟩,⟨⟨(R u65 Z232 65),Z1746,(R u127 Z3260 127),(R u65 Z232 65)⟩,⟨Z701,(R (R Z2195 u47 47) u59 59),Z3756,Z701⟩,⟨Z1043,Z2488,(R Z4010 u56 56),Z1043⟩,⟨(R u82 Z1334 82),Z2793,(R Z4152 u62 62),(R u82 Z1334 82)⟩⟩,⟨⟨Z353,(R u98 Z1841 98),Z3462,Z353⟩,⟨(R (R Z824 u79 79) u96 96),(R u112 Z2261 112),Z3839,(R (R Z824 u79 79) u96 96)⟩,⟨(R u82 Z1114 82),(R (R Z2619 u55 55) u59 59),(R Z4032 u60 60),(R u82 Z1114 82)⟩,⟨(R u32 Z1400 32),(R Z2907 u128 128),(R u32 Z1400 32),(R u32 Z1400 32)⟩⟩,⟨⟨Z486,(R u98 Z1937 98),Z3575,Z486⟩,⟨Z924,Z2313,(R Z3917 u62 62),Z924⟩,⟨(R u32 Z1184 32),Z2681,Z4062,(R u32 Z1184 32)⟩,⟨Z1479,(R (R Z2964 u123 123) u125 125),Z1479,Z1479⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u64 (R u32 Z1624 32) 64),(R (R Z3120 u123 123) u128 128),(R u65 Z129 65)⟩,⟨Z617,(R Z2114 u97 97),Z3686,Z617⟩,⟨(R u82 Z1008 82),(R u127 (R u112 Z2411 112) 127),Z3958,(R u82 Z1008 82)⟩,⟨Z1285,(R Z2748 u125 125),(R Z4129 u56 56),Z1285⟩⟩,⟨⟨(R u65 Z239 65),Z1780,Z3325,(R u65 Z239 65)⟩,⟨Z722,(R Z2217 u123 123),Z3789,Z722⟩,⟨Z1058,(R Z2538 u97 97),(R Z4014 u60 60),Z1058⟩,⟨(R (R Z1366 u31 31) u59 59),Z2802,(R Z4156 u60 60),(R (R Z1366 u31 31) u59 59)⟩⟩,⟨⟨(R Z403 u104 104),(R u39 Z1866 39),Z3467,(R Z403 u104 104)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u112 Z2267 112),Z3861,(R u82 (R u65 Z864 65) 82)⟩,⟨(R u82 Z1121 82),Z2633,Z4043,(R u82 Z1121 82)⟩,⟨Z1429,Z2912,Z1429,Z1429⟩⟩,⟨⟨(R u15 Z519 15),(R (R (R u39 Z1984 39) u47 47) u55 55),Z3589,(R u15 Z519 15)⟩,⟨Z948,(R Z2328 u125 125),Z3933,Z948⟩,⟨Z1215,Z2692,Z4083,Z1215⟩,⟨(R (R Z1497 u95 95) u125 125),Z2995,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u32 Z1512 32),Z3007,(R u65 Z24 65)⟩,⟨Z554,Z2067,Z3596,Z554⟩,⟨Z964,(R u112 Z2358 112),(R Z3938 u60 60),Z964⟩,⟨Z1235,(R (R Z2721 u55 55) u61 61),Z4117,Z1235⟩⟩,⟨⟨Z187,(R u98 Z1735 98),Z3222,Z187⟩,⟨(R u15 Z634 15),(R u98 Z2151 98),Z3722,(R u15 Z634 15)⟩,⟨Z1023,(R u112 Z2468 112),Z3986,Z1023⟩,⟨(R u82 Z1319 82),(R (R Z2779 u56 56) u62 62),Z4144,(R u82 Z1319 82)⟩⟩,⟨⟨Z300,(R (R Z1798 u97 97) u103 103),Z3339,Z300⟩,⟨(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),Z2227,Z3806,(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47)⟩,⟨Z1074,(R u98 (R u82 Z2583 82) 98),Z4023,Z1074⟩,⟨(R (R Z1390 u95 95) u123 123),(R u127 Z2843 127),(R Z4161 u62 62),(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z1901 u97 97) u103 103),Z3538,(R u65 Z440 65)⟩,⟨(R u82 Z909 82),(R (R Z2297 u47 47) u61 61),Z3901,(R u82 Z909 82)⟩,⟨(R (R Z1154 u31 31) u55 55),(R Z2645 u123 123),(R Z4049 u62 62),(R (R Z1154 u31 31) u55 55)⟩,⟨(R Z1446 u96 96),Z2946,(R Z1446 u96 96),(R Z1446 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1535,Z3016,(R u65 Z29 65)⟩,⟨(R Z564 u79 79),Z2080,Z3620,(R Z564 u79 79)⟩,⟨Z970,(R u112 Z2368 112),Z3945,Z970⟩,⟨Z1265,Z2729,Z4121,Z1265⟩⟩,⟨⟨(R u65 Z226 65),(R u98 Z1740 98),(R (R Z3226 u125 125) u128 128),(R u65 Z226 65)⟩,⟨(R Z694 u16 16),(R u98 Z2163 98),Z3738,(R Z694 u16 16)⟩,⟨Z1037,(R (R u112 (R Z2485 u104 104) 112) u128 128),Z4006,Z1037⟩,⟨(R u82 Z1329 82),Z2787,(R Z4149 u60 60),(R u82 Z1329 82)⟩⟩,⟨⟨(R u15 Z314 15),(R u98 Z1828 98),Z3452,(R u15 Z314 15)⟩,⟨(R u112 Z816 112),(R u112 Z2255 112),Z3830,(R u112 Z816 112)⟩,⟨(R u82 Z1107 82),Z2610,Z4029,(R u82 Z1107 82)⟩,⟨Z1394,Z2889,(R Z4165 u60 60),Z1394⟩⟩,⟨⟨(R u65 Z450 65),(R u34 Z1911 34),Z3543,(R u65 Z450 65)⟩,⟨(R u82 (R Z916 u66 66) 82),Z2303,(R Z3914 u56 56),(R u82 (R Z916 u66 66) 82)⟩,⟨(R Z1180 u95 95),Z2678,Z4059,(R Z1180 u95 95)⟩,⟨(R (R Z1470 u31 31) u61 61),(R (R Z2959 u123 123) u125 125),(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z1547 u96 96),Z3113,(R u1 Z100 1)⟩,⟨Z598,Z2102,Z3682,Z598⟩,⟨(R u82 Z998 82),Z2374,Z3955,(R u82 Z998 82)⟩,⟨Z1280,Z2739,Z4126,Z1280⟩⟩,⟨⟨(R u65 Z233 65),(R u39 Z1751 39),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),(R u65 Z233 65)⟩,⟨Z707,(R (R Z2196 u47 47) u59 59),Z3763,Z707⟩,⟨Z1044,Z2499,Z4011,Z1044⟩,⟨Z1349,Z2794,Z4153,Z1349⟩⟩,⟨⟨(R u40 Z369 40),(R Z1850 u104 104),Z3463,(R u40 Z369 40)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u112 Z2262 112),Z3840,(R u18 (R u1 Z836 1) 18)⟩,⟨(R u82 Z1115 82),(R (R Z2620 u55 55) u59 59),(R Z4033 u62 62),(R u82 Z1115 82)⟩,⟨(R u32 Z1406 32),(R (R Z2909 u104 104) u128 128),(R u32 Z1406 32),(R u32 Z1406 32)⟩⟩,⟨⟨(R Z510 u66 66),(R u98 Z1948 98),Z3577,(R Z510 u66 66)⟩,⟨Z934,(R Z2323 u125 125),Z3922,Z934⟩,⟨(R u32 Z1187 32),Z2682,(R Z4063 u60 60),(R u32 Z1187 32)⟩,⟨Z1490,Z2965,Z1490,Z1490⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u32 (R (R Z1627 u16 16) u31 31) 32),(R (R Z3122 u123 123) u128 128),(R u65 Z130 65)⟩,⟨Z618,(R Z2115 u97 97),Z3691,Z618⟩,⟨(R u82 Z1009 82),(R u127 (R u112 Z2414 112) 127),(R Z3959 u60 60),(R u82 Z1009 82)⟩,⟨Z1286,(R Z2750 u125 125),Z4130,Z1286⟩⟩,⟨⟨(R Z270 u2 2),Z1781,Z3328,(R Z270 u2 2)⟩,⟨Z723,(R Z2219 u123 123),Z3791,Z723⟩,⟨Z1064,(R Z2539 u97 97),(R Z4015 u62 62),Z1064⟩,⟨(R (R Z1367 u31 31) u59 59),Z2804,(R Z4157 u62 62),(R (R Z1367 u31 31) u59 59)⟩⟩,⟨⟨(R Z405 u104 104),(R u39 Z1867 39),Z3488,(R Z405 u104 104)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u112 Z2268 112),Z3866,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1126,(R Z2641 u123 123),Z4044,Z1126⟩,⟨Z1430,(R (R Z2933 u59 59) u61 61),Z1430,Z1430⟩⟩,⟨⟨Z522,(R u40 (R u39 Z2015 39) 40),Z3591,Z522⟩,⟨Z950,Z2329,Z3934,Z950⟩,⟨Z1218,Z2693,(R Z4095 u56 56),Z1218⟩,⟨(R Z1498 u125 125),Z2997,(R Z1498 u125 125),(R Z1498 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1532,Z3010,(R u65 Z25 65)⟩,⟨Z558,Z2070,Z3614,Z558⟩,⟨Z965,(R u112 Z2359 112),(R Z3939 u62 62),Z965⟩,⟨Z1236,(R (R Z2722 u55 55) u61 61),Z4118,Z1236⟩⟩,⟨⟨(R Z188 u66 66),(R u98 Z1736 98),Z3223,(R Z188 u66 66)⟩,⟨Z650,(R u98 Z2154 98),Z3724,Z650⟩,⟨Z1025,(R u112 Z2474 112),Z3995,Z1025⟩,⟨(R u82 Z1322 82),Z2781,(R Z4145 u56 56),(R u82 Z1322 82)⟩⟩,⟨⟨(R u15 Z308 15),Z1799,Z3372,(R u15 Z308 15)⟩,⟨(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47),(R u112 Z2250 112),Z3809,(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47)⟩,⟨Z1076,(R u98 (R u82 Z2586 82) 98),Z4024,Z1076⟩,⟨(R Z1391 u123 123),(R u127 Z2847 127),(R Z4162 u56 56),(R Z1391 u123 123)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z1904 u97 97) u103 103),Z3539,(R u65 Z446 65)⟩,⟨(R u82 Z910 82),(R (R Z2299 u47 47) u61 61),Z3902,(R u82 Z910 82)⟩,⟨(R Z1176 u95 95),(R Z2646 u123 123),Z4054,(R Z1176 u95 95)⟩,⟨Z1447,Z2947,Z1447,Z1447⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1536,Z3017,(R u65 Z31 65)⟩,⟨(R Z588 u16 16),Z2093,Z3632,(R Z588 u16 16)⟩,⟨(R u18 Z974 18),(R u112 Z2369 112),Z3950,(R u18 Z974 18)⟩,⟨Z1268,Z2730,(R Z4122 u60 60),Z1268⟩⟩,⟨⟨(R u65 Z227 65),(R u98 Z1742 98),(R (R Z3227 u125 125) u128 128),(R u65 Z227 65)⟩,⟨(R Z695 u16 16),(R (R Z2191 u47 47) u59 59),Z3739,(R Z695 u16 16)⟩,⟨Z1038,(R (R u112 (R Z2486 u104 104) 112) u128 128),Z4008,Z1038⟩,⟨(R u82 Z1331 82),Z2788,(R Z4150 u60 60),(R u82 Z1331 82)⟩⟩,⟨⟨(R u15 Z317 15),(R u98 Z1829 98),Z3458,(R u15 Z317 15)⟩,⟨(R u112 Z818 112),(R u112 Z2256 112),Z3835,(R u112 Z818 112)⟩,⟨(R u82 Z1109 82),(R (R Z2615 u55 55) u59 59),(R Z4030 u56 56),(R u82 Z1109 82)⟩,⟨(R u32 Z1395 32),Z2898,(R Z4166 u62 62),(R u32 Z1395 32)⟩⟩,⟨⟨(R u65 Z452 65),(R u40 (R u34 Z1918 34) 40),Z3572,(R u65 Z452 65)⟩,⟨Z917,Z2307,Z3915,Z917⟩,⟨(R Z1181 u95 95),Z2679,Z4060,(R Z1181 u95 95)⟩,⟨(R (R Z1471 u31 31) u61 61),(R (R Z2960 u123 123) u125 125),(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z1552 u96 96),(R (R Z3118 u123 123) u128 128),(R u65 Z126 65)⟩,⟨Z614,Z2106,Z3683,Z614⟩,⟨(R u82 Z1000 82),Z2375,Z3956,(R u82 Z1000 82)⟩,⟨Z1282,Z2742,Z4127,Z1282⟩⟩,⟨⟨(R u65 Z237 65),(R u39 Z1763 39),Z3317,(R u65 Z237 65)⟩,⟨Z713,Z2197,Z3786,Z713⟩,⟨Z1051,Z2525,Z4012,Z1051⟩,⟨(R (R Z1363 u31 31) u59 59),Z2795,(R Z4154 u56 56),(R (R Z1363 u31 31) u59 59)⟩⟩,⟨⟨Z393,Z1852,Z3464,Z393⟩,⟨(R u82 (R u65 Z859 65) 82),Z2265,Z3841,(R u82 (R u65 Z859 65) 82)⟩,⟨(R u82 Z1119 82),Z2621,Z4039,(R u82 Z1119 82)⟩,⟨Z1424,(R (R Z2910 u104 104) u128 128),Z1424,Z1424⟩⟩,⟨⟨Z512,(R u98 Z1950 98),Z3578,Z512⟩,⟨Z935,(R Z2325 u125 125),Z3923,Z935⟩,⟨(R u32 Z1190 32),Z2690,(R Z4064 u62 62),(R u32 Z1190 32)⟩,⟨(R (R Z1495 u95 95) u125 125),Z2992,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨Z139,(R u34 (R u1 Z1663 1) 34),(R Z3123 u128 128),Z139⟩,⟨(R u15 Z621 15),(R u34 Z2125 34),Z3718,(R u15 Z621 15)⟩,⟨(R u82 Z1010 82),(R u127 Z2420 127),(R Z3960 u62 62),(R u82 Z1010 82)⟩,⟨Z1287,(R Z2751 u125 125),(R Z4131 u60 60),Z1287⟩⟩,⟨⟨Z288,(R (R Z1793 u97 97) u103 103),Z3333,Z288⟩,⟨(R u15 Z735 15),(R Z2221 u123 123),Z3799,(R u15 Z735 15)⟩,⟨Z1069,(R u34 (R u18 Z2557 18) 34),(R Z4016 u62 62),Z1069⟩,⟨Z1370,(R u127 Z2834 127),(R Z4158 u56 56),Z1370⟩⟩,⟨⟨(R u1 Z408 1),Z1886,Z3495,(R u1 Z408 1)⟩,⟨(R u18 (R Z900 u2 2) 18),Z2269,Z3875,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1129,(R Z2642 u123 123),Z4045,Z1129⟩,⟨Z1436,(R (R Z2934 u59 59) u61 61),Z1436,Z1436⟩⟩,⟨⟨(R u15 Z524 15),(R (R (R u40 Z2037 40) u48 48) u56 56),Z3593,(R u15 Z524 15)⟩,⟨Z952,Z2338,Z3935,Z952⟩,⟨Z1224,Z2696,(R Z4101 u62 62),Z1224⟩,⟨(R (R Z1499 u95 95) u125 125),Z2998,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1533,Z3013,(R u65 Z26 65)⟩,⟨(R Z559 u79 79),Z2076,Z3617,(R Z559 u79 79)⟩,⟨Z966,Z2365,Z3942,Z966⟩,⟨Z1247,(R (R Z2724 u55 55) u61 61),Z4119,Z1247⟩⟩,⟨⟨(R u1 Z205 1),(R u98 Z1737 98),(R (R Z3224 u125 125) u128 128),(R u1 Z205 1)⟩,⟨Z664,(R u98 Z2157 98),Z3735,Z664⟩,⟨Z1027,(R (R u112 (R Z2482 u104 104) 112) u128 128),Z3996,Z1027⟩,⟨(R u82 Z1323 82),Z2782,(R Z4146 u56 56),(R u82 Z1323 82)⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),(R u34 Z1802 34),Z3434,(R u39 (R u15 Z309 15) 39)⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),Z2252,Z3810,(R (R (R u15 Z750 15) u31 31) u47 47)⟩,⟨(R u18 Z1083 18),(R u98 (R u82 Z2587 82) 98),Z4027,(R u18 Z1083 18)⟩,⟨(R (R Z1392 u95 95) u123 123),(R u127 Z2850 127),(R (R Z4163 u56 56) u60 60),(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z447 65),Z1905,Z3540,(R u65 Z447 65)⟩,⟨(R u82 Z912 82),(R (R Z2300 u47 47) u61 61),Z3907,(R u82 Z912 82)⟩,⟨(R Z1177 u95 95),Z2647,Z4055,(R Z1177 u95 95)⟩,⟨Z1464,Z2948,Z1464,Z1464⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1545,Z3111,(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨(R Z590 u16 16),Z2096,Z3635,(R Z590 u16 16)⟩,⟨(R u18 Z983 18),(R u112 Z2370 112),Z3951,(R u18 Z983 18)⟩,⟨Z1274,Z2732,(R Z4123 u62 62),Z1274⟩⟩,⟨⟨(R u65 Z231 65),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R Z3229 u128 128),(R u65 Z231 65)⟩,⟨Z700,(R (R Z2193 u47 47) u59 59),Z3741,Z700⟩,⟨Z1039,(R (R u112 (R Z2487 u104 104) 112) u128 128),(R Z4009 u56 56),Z1039⟩,⟨(R u82 Z1332 82),Z2789,(R Z4151 u62 62),(R u82 Z1332 82)⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),(R u98 Z1839 98),Z3460,(R u39 (R u15 Z320 15) 39)⟩,⟨(R u112 Z821 112),Z2257,Z3837,(R u112 Z821 112)⟩,⟨(R u82 Z1113 82),(R (R Z2616 u55 55) u59 59),Z4031,(R u82 Z1113 82)⟩,⟨(R u32 Z1399 32),(R (R Z2906 u104 104) u128 128),(R (R Z4167 u60 60) u62 62),(R u32 Z1399 32)⟩⟩,⟨⟨Z471,(R u98 Z1936 98),Z3574,Z471⟩,⟨Z922,Z2309,(R Z3916 u60 60),Z922⟩,⟨Z1182,Z2680,(R Z4061 u56 56),Z1182⟩,⟨Z1478,(R (R Z2961 u123 123) u125 125),Z1478,Z1478⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u64 (R u32 Z1619 32) 64),(R (R Z3119 u123 123) u128 128),(R u65 Z128 65)⟩,⟨Z616,(R Z2112 u97 97),Z3684,Z616⟩,⟨(R u82 Z1007 82),Z2380,(R Z3957 u56 56),(R u82 Z1007 82)⟩,⟨Z1283,(R Z2747 u125 125),Z4128,Z1283⟩⟩,⟨⟨(R u65 Z238 65),(R u39 Z1764 39),Z3318,(R u65 Z238 65)⟩,⟨Z720,Z2200,Z3787,Z720⟩,⟨Z1053,(R Z2537 u97 97),(R Z4013 u60 60),Z1053⟩,⟨(R (R Z1364 u31 31) u59 59),Z2799,Z4155,(R (R Z1364 u31 31) u59 59)⟩⟩,⟨⟨(R Z402 u104 104),(R u39 Z1854 39),Z3465,(R Z402 u104 104)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u112 Z2266 112),Z3854,(R u82 (R u65 Z862 65) 82)⟩,⟨(R u82 Z1120 82),Z2623,Z4040,(R u82 Z1120 82)⟩,⟨Z1428,(R (R Z2911 u104 104) u128 128),Z1428,Z1428⟩⟩,⟨⟨(R u15 Z518 15),(R Z1955 u104 104),Z3579,(R u15 Z518 15)⟩,⟨Z937,(R Z2326 u125 125),Z3929,Z937⟩,⟨Z1212,Z2691,Z4081,Z1212⟩,⟨(R (R Z1496 u95 95) u125 125),Z2994,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨Z146,(R u34 (R u1 Z1668 1) 34),Z3220,Z146⟩,⟨(R u15 Z622 15),(R u98 Z2145 98),Z3719,(R u15 Z622 15)⟩,⟨(R u82 Z1011 82),(R u112 Z2462 112),Z3982,(R u82 Z1011 82)⟩,⟨(R u18 Z1293 18),(R Z2752 u125 125),(R Z4132 u62 62),(R u18 Z1293 18)⟩⟩,⟨⟨(R Z296 u66 66),(R (R Z1794 u97 97) u103 103),Z3335,(R Z296 u66 66)⟩,⟨(R (R (R u15 Z746 15) u16 16) u47 47),(R Z2222 u123 123),Z3803,(R (R (R u15 Z746 15) u16 16) u47 47)⟩,⟨Z1070,(R u34 (R u18 Z2560 18) 34),Z4017,Z1070⟩,⟨Z1375,(R u127 Z2837 127),Z4159,Z1375⟩⟩,⟨⟨(R u1 Z414 1),Z1898,Z3496,(R u1 Z414 1)⟩,⟨(R u82 Z906 82),Z2273,Z3881,(R u82 Z906 82)⟩,⟨(R (R Z1151 u31 31) u55 55),Z2643,(R Z4046 u56 56),(R (R Z1151 u31 31) u55 55)⟩,⟨Z1440,(R (R Z2935 u59 59) u61 61),Z1440,Z1440⟩⟩,⟨⟨(R u15 Z531 15),Z2064,Z3594,(R u15 Z531 15)⟩,⟨Z961,(R u112 Z2356 112),(R Z3936 u56 56),Z961⟩,⟨Z1227,Z2697,Z4114,Z1227⟩,⟨Z1500,Z3003,Z1500,Z1500⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
