import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2520326 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 1400875) (lf 15906480269) (lf 1135041811574325428)) (node (lf 1171471) (lf 62125695688721) (lf 66526963769369) (lf 3211559)) (node (lf 100615582834835) (lf 101167352037526) (lf 128658163130530) (lf 131951596797976)) (node (lf 2214830097) (lf 393248) (lf 68727060930667) (lf 12482887738))) (node (node (lf 13355786375) (lf 129205167022219) (lf 53331750412305) (lf 16980599019)) (node (lf 44532435656719) (lf 1080961228892078224) (lf 753738) (lf 3178841)) (node (lf 119309428007049) (lf 33539064487963) (lf 57181517430822) (lf 136349911810076)) (node (lf 10773348927599370633250) (lf 6912860231) (lf 139104396091565) (lf 16912449603))) (node (node (lf 110512261243017) (lf 15906218155) (lf 1736915) (lf 1139548161054703836)) (node (lf 936845489248239752) (lf 837769598330101922) (lf 68725987057741) (lf 3252619)) (node (lf 102814874558611) (lf 1126003273486450858) (lf 108807456308923179341512744) (lf 15704342563)) (node (lf 56628540203047) (lf 14564335817) (lf 62129386946608) (lf 15435874405))) (node (node (lf 11476787339) (lf 25841342136334) (lf 5906153494) (lf 3244301)) (node (lf 99516339658901) (lf 16443220149) (lf 53332555735073) (lf 131951059927056)) (node (lf 990878240020267148) (lf 103916399665309) (lf 58830516477995) (lf 128654538260526)) (node (lf 8486322021408760414342) (lf 5436448843) (lf 8389599349) (lf 138554169589866)))) (node (node (node (lf 1204363) (lf 58827831894059) (lf 43435743043599) (lf 8121122920)) (node (lf 43433863536647) (lf 7583703081) (lf 136903762026649) (lf 3326251)) (node (lf 12282159251) (lf 101717107875993) (lf 893029) (lf 10940022812)) (node (lf 53328528744465) (lf 811075) (lf 68727060930605) (lf 126456320278586))) (node (node (lf 11208417415) (lf 8633913990596238000266) (lf 62127843385361) (lf 2072701)) (node (lf 2951695242168969052168) (lf 32439150206995) (lf 606234) (lf 3342691)) (node (lf 972878684850667656) (lf 32989308665882) (lf 127558852821158) (lf 12214255651)) (node (lf 1417385) (lf 98531217785703672605851654) (lf 9298240007368016167084) (lf 15435874382))) (node (node (lf 1812045835) (lf 12684992653) (lf 7852499029) (lf 1139544861982818492)) (node (lf 3422773267) (lf 4094074931) (lf 139103322218701) (lf 85771570872336)) (node (lf 837755303000948874) (lf 1548349) (lf 132506789404873) (lf 16643981347)) (node (lf 88859811084653856798556166) (lf 14564270217) (lf 132506789224625) (lf 16107044965))) (node (node (lf 13624500363) (lf 96218744414351) (lf 8120901717) (lf 3277079)) (node (lf 954862087250813074) (lf 30239992635415) (lf 53332488618016) (lf 10200834072)) (node (lf 14966546583) (lf 139100906021021) (lf 58830449360938) (lf 102266795671606)) (node (lf 7046766631) (lf 7315529805) (lf 8389566517) (lf 7046766631)))) (node (node (node (lf 1105927) (lf 102816082665643) (lf 43435675926542) (lf 136905641238713)) (node (lf 96216999387275) (lf 132503030849709) (lf 136903761928345) (lf 3350935)) (node (lf 48930482233367) (lf 136901614182553) (lf 1941733) (lf 10469531676)) (node (lf 319523) (lf 1876169) (lf 110016824881924623227781164) (lf 138550948364346))) (node (node (lf 9740205152083657170950) (lf 3020251149) (lf 132505178579089) (lf 68727262249020)) (node (lf 97316510998665) (lf 3959873587) (lf 8389402717) (lf 3342697)) (node (lf 1946378251) (lf 103916399648923) (lf 127008761233574) (lf 639011)) (node (lf 1876141) (lf 5973352521) (lf 1974385) (lf 16912449614))) (node (node (lf 2885902347) (lf 1433647) (lf 16443449557) (lf 3187075)) (node (lf 10403111059) (lf 12416622771) (lf 139103053652125) (lf 102264245534736)) (node (lf 3394471143134332141580) (lf 8389107771) (lf 136905372803273) (lf 100067235512366)) (node (lf 100616656707719) (lf 7181279307) (lf 132506722107568) (lf 16912449637))) (node (node (lf 95117487743115) (lf 96768768655502) (lf 6510288921) (lf 3293473)) (node (lf 1677910035) (lf 30239925518358) (lf 123709958095064) (lf 102264782405656)) (node (lf 122056126677134) (lf 1135011022429913260) (lf 138004481728683) (lf 12214640694)) (node (lf 11342766217) (lf 14832738507) (lf 112434676557187076642734132) (lf 11342766217)))) (node (node (node (lf 2617434119) (lf 129205167038635) (lf 53331750412361) (lf 136905574121656)) (node (lf 11745222795) (lf 132503030833297) (lf 1117012018828214424) (lf 3260741)) (node (lf 101715094462601) (lf 1116994424628641944) (lf 57731273252903) (lf 15369207836)) (node (lf 1368227) (lf 125358554317000) (lf 139104127639757) (lf 15435874371))) (node (node (lf 92919001325703) (lf 7315365933) (lf 132506252353681) (lf 139105067180253)) (node (lf 936828446616682632) (lf 102816619602099) (lf 8389369933) (lf 3342701)) (node (lf 10404224881745549475850) (lf 102816351084699) (lf 66527500755017) (lf 1876003)) (node (lf 30239724216359) (lf 14027399367) (lf 62129454063665) (lf 128657893703776))) (node (node (lf 10403029131) (lf 25841409253391) (lf 16443416725) (lf 3293443)) (node (lf 46732801122323) (lf 12685090997) (lf 1843423) (lf 9664503824)) (node (lf 103914386186381) (lf 4094009373) (lf 9150634525732254580904) (lf 123156980039726)) (node (lf 127005338427527) (lf 7181262859) (lf 7785431090) (lf 136354877866086))) (node (node (lf 112711552868493) (lf 3288719401) (lf 66526963769429) (lf 3260709)) (node (lf 3691175955) (lf 100617327796375) (lf 1859683) (lf 10201374744)) (node (lf 122056126677134) (lf 4094042145) (lf 1126029664986939562) (lf 131953610063926)) (node (lf 15637815465) (lf 15906513101) (lf 139104664330421) (lf 15637815465))))) (node (node (node (node (lf 1138823) (lf 32438747504683) (lf 44535523139655) (lf 2039929)) (node (lf 43431850270727) (lf 3288702993) (lf 103972048137830297449857048) (lf 3309863)) (node (lf 10268893319) (lf 100617260679318) (lf 1876069) (lf 136349643374616)) (node (lf 53328528777233) (lf 4026925088) (lf 62129722712141) (lf 123157785346106))) (node (node (lf 10134610055) (lf 6862972516324592599178) (lf 62127843434513) (lf 16980598971)) (node (lf 44533509398543) (lf 1466419) (lf 6174621722) (lf 3318163)) (node (lf 828746454143238280) (lf 33539064422427) (lf 56631426072614) (lf 138548935098396)) (node (lf 1384611) (lf 5302181895) (lf 132507057627309) (lf 15033172046))) (node (node (lf 900812294115631238) (lf 12685025453) (lf 1744981) (lf 1139548161054703804)) (node (lf 1204243) (lf 819754100241744018) (lf 68725987057693) (lf 3187075)) (node (lf 102814874558603) (lf 1126003273486450842) (lf 108807751456828358694338600) (lf 15704809578)) (node (lf 56628003266567) (lf 15638077641) (lf 132507057856721) (lf 15436914790))) (node (node (lf 13624270987) (lf 97318524510375) (lf 573462) (lf 3211535)) (node (lf 117108525703317) (lf 16443154581) (lf 53332287299617) (lf 136349106503696)) (node (lf 990895282651873428) (lf 139100906021045) (lf 59380809351242) (lf 131953073193006)) (node (lf 8486322024707295297670) (lf 6241755211) (lf 8121131093) (lf 136355548954736)))) (node (node (node (lf 1335435) (lf 58827026554891) (lf 43985767317574) (lf 8121122904)) (node (lf 9961448974183116652550) (lf 7583703057) (lf 136904298930377) (lf 3211569)) (node (lf 12282159239) (lf 136901614297257) (lf 958565) (lf 95667980976156)) (node (lf 6509830169) (lf 11953940565911115726914) (lf 110016824881924623630630956) (lf 128655343566906))) (node (node (lf 13355901063) (lf 1417261) (lf 62128917192721) (lf 68727329366109)) (node (lf 114908697059469) (lf 3959857203) (lf 1810525) (lf 3211625)) (node (lf 972878684850651272) (lf 32989308600346) (lf 1044962122311188646) (lf 12215148598)) (node (lf 1482921) (lf 13423403142) (lf 8855504637150434525356) (lf 15704342606))) (node (node (lf 1812062219) (lf 15906349229) (lf 14564368595) (lf 2056415)) (node (lf 10134659219) (lf 7852171315) (lf 123709890863261) (lf 10939924496)) (node (lf 1286173) (lf 4094124085) (lf 132506789404841) (lf 16644333688)) (node (lf 100617059377319) (lf 15638012041) (lf 132506990739664) (lf 16108003440))) (node (node (lf 7453250302387237781643) (lf 792729753094504590) (lf 5973385241) (lf 3326231)) (node (lf 954862087519248530) (lf 3691397158) (lf 53332220182560) (lf 10939990040)) (node (lf 14966546575) (lf 139100905971869) (lf 138004616012003) (lf 12214362166)) (node (lf 7046832169) (lf 7315628109) (lf 68727597867093) (lf 7046832169)))) (node (node (node (lf 2617319431) (lf 96218878664843) (lf 1712209) (lf 136905641107641)) (node (lf 9731956871) (lf 97318524493969) (lf 1117015867454554312) (lf 3178821)) (node (lf 84122774184073) (lf 833265998702641304) (lf 2007269) (lf 10469621788)) (node (lf 352291) (lf 1745101) (lf 139104396091627) (lf 639043))) (node (node (lf 84122371432583) (lf 7315234859) (lf 132506252353737) (lf 68727262117948)) (node (lf 114908697043081) (lf 3691405331) (lf 6510321693) (lf 3178861)) (node (lf 3959660571) (lf 138001394393267) (lf 1908841) (lf 1335374)) (node (lf 1876149) (lf 7047094345) (lf 62129722695761) (lf 15033213024))) (node (node (lf 5033385995) (lf 26941189349415) (lf 14564368533) (lf 3195139)) (node (lf 12013723795) (lf 12685058227) (lf 1135030266232471756) (lf 9664225296)) (node (lf 86322065875085) (lf 68723570860061) (lf 136905372803241) (lf 102266258800686)) (node (lf 127005875314855) (lf 7181295691) (lf 1085497268139327664) (lf 16913309820))) (node (node (lf 112710479093899) (lf 96218677297294) (lf 8120901705) (lf 3178789)) (node (lf 30238247673863) (lf 101717107957927) (lf 123709958095056) (lf 10201096216)) (node (lf 14899429526) (lf 1135011022429913244) (lf 1126029664987136202) (lf 15369420854)) (node (lf 15637749927) (lf 15906480331) (lf 139104933028053) (lf 15637749927)))) (node (node (node (lf 4764917767) (lf 102816082649227) (lf 62127843434569) (lf 136905573990584)) (node (lf 11745222791) (lf 132503030800529) (lf 1117015867454455960) (lf 3293509)) (node (lf 119309428007063) (lf 1116994424494424216) (lf 56631493189671) (lf 126454307012636)) (node (lf 1400995) (lf 1630279) (lf 139104127639725) (lf 15704342595))) (node (node (lf 110511187370119) (lf 11879686315) (lf 1080987069898653896) (lf 139104664527069)) (node (lf 7674638247921714299016) (lf 100617462112403) (lf 6241755165) (lf 3285391)) (node (lf 10537361555) (lf 138001260109995) (lf 66527500754985) (lf 1876131)) (node (lf 56628003282983) (lf 14564270279) (lf 62129655578704) (lf 131956428636256))) (node (node (lf 11476770955) (lf 26391433527334) (lf 5973270551) (lf 3326211)) (node (lf 86321931657363) (lf 12416622741) (lf 1843297) (lf 15369109520)) (node (lf 121506572230797) (lf 8389107757) (lf 9150666052578913616040) (lf 11677769774)) (node (lf 127005875298439) (lf 15705145547) (lf 950322) (lf 138553901154406))) (node (node (lf 112711552966797) (lf 62125695688745) (lf 53332287332377) (lf 3309861)) (node (lf 3691175943) (lf 101167352135846) (lf 7181492323) (lf 15369175064)) (node (lf 18143888220177) (lf 491568) (lf 9224435015574619766954) (lf 136351656640566)) (node (lf 12416524425) (lf 14027432077) (lf 1135043461982748884) (lf 12416524425))))) (node (node (node (node (lf 1204359) (lf 58827026571307) (lf 44535523139599) (lf 66528306077785)) (node (lf 43433863553039) (lf 7583703085) (lf 136904298930389) (lf 3162411)) (node (lf 12282175639) (lf 101717107974297) (lf 827491) (lf 138548666662936)) (node (lf 6509830173) (lf 581699) (lf 62129722712109) (lf 12483076154))) (node (node (lf 11208351879) (lf 8633913991695816810658) (lf 62128917192781) (lf 16846250171)) (node (lf 44533509398541) (lf 32439284441139) (lf 753690) (lf 3162467)) (node (lf 972861642219094152) (lf 32439015923739) (lf 128108608643239) (lf 11677319203)) (node (lf 1417379) (lf 56630151012359) (lf 139104127393965) (lf 827470))) (node (node (lf 900812294652502150) (lf 11879686285) (lf 6241853525) (lf 1139548161054572732)) (node (lf 1812127763) (lf 837768498751226002) (lf 139103322218709) (lf 3219847)) (node (lf 12550627475) (lf 1126003273486385306) (lf 108807751488355205353373736) (lf 16107044899)) (node (lf 56628540137479) (lf 14027399305) (lf 132507057856689) (lf 15704342629))) (node (node (lf 11476885643) (lf 97318524510351) (lf 1777753) (lf 3326223)) (node (lf 117110136316053) (lf 9002857885867424759956) (lf 53332488683600) (lf 138548129792016)) (node (lf 990895282651873420) (lf 103916399599773) (lf 59380809351210) (lf 136351119769646)) (node (lf 1384489) (lf 7315497035) (lf 8121131061) (lf 138554572243056)))) (node (node (node (lf 1335443) (lf 90067113590792198824411146) (lf 43985767317518) (lf 8121024600)) (node (lf 9961593089371192508422) (lf 91882494582086001678942224) (lf 123709622395033) (lf 3277107)) (node (lf 819738705199775878) (lf 136901614297241) (lf 1876195) (lf 100066027552796)) (node (lf 6509830161) (lf 1679561) (lf 110016382146554406048989228) (lf 131953878499386))) (node (node (lf 13356032135) (lf 3288703019) (lf 132506252353741) (lf 68727329366077)) (node (lf 114908697059465) (lf 3557187603) (lf 6510321749) (lf 3228009)) (node (lf 1269787) (lf 32438948806682) (lf 1044962122311188646) (lf 12482723875)) (node (lf 1876137) (lf 1646665) (lf 9298226494919463764140) (lf 16107044942))) (node (node (lf 2885804043) (lf 15906218125) (lf 14832804051) (lf 2048222)) (node (lf 10403094675) (lf 7852236853) (lf 139103322218653) (lf 95667175669776)) (node (lf 33537319477275) (lf 4094124077) (lf 136904835915977) (lf 16912449571)) (node (lf 96218610196615) (lf 1663051) (lf 132506990739632) (lf 16643981413))) (node (node (lf 9887652997286160605194) (lf 96768768688294) (lf 6510288969) (lf 3244315)) (node (lf 954862087519273109) (lf 3691397142) (lf 123710025212113) (lf 95667712540696)) (node (lf 14966513807) (lf 139100905906333) (lf 130307900334251) (lf 12214452278)) (node (lf 11879653543) (lf 3984911095072614334476) (lf 68727597867061) (lf 11879653543)))) (node (node (node (lf 1543626759) (lf 129204361732267) (lf 53331750412365) (lf 136904835801273)) (node (lf 96216999387271) (lf 132503030849705) (lf 1008925627771322520) (lf 3195205)) (node (lf 101715094462613) (lf 1116994424628740264) (lf 1892455) (lf 123155772080156)) (node (lf 417827) (lf 1876173) (lf 132507057873101) (lf 15033172035))) (node (node (lf 92918464454791) (lf 4094042157) (lf 123709085524113) (lf 68726725247036)) (node (lf 114910844559501) (lf 3959840787) (lf 8389369941) (lf 3244397)) (node (lf 3959644179) (lf 103916399583387) (lf 66528037642343) (lf 15033172003)) (node (lf 1026919682631073954) (lf 7047159881) (lf 62129722695729) (lf 15369764960))) (node (node (lf 5033517067) (lf 26941189349391) (lf 16443482325) (lf 3227907)) (node (lf 12013756563) (lf 12148170901) (lf 1008927826794610844) (lf 9664315408)) (node (lf 103914386186389) (lf 4094074909) (lf 136904835670185) (lf 11677491246)) (node (lf 100617059360903) (lf 5302214667) (lf 7852548147) (lf 128658296356966))) (node (node (lf 95118293082253) (lf 1450033) (lf 5973286937) (lf 3195173)) (node (lf 1677910023) (lf 101717107957911) (lf 123709958062288) (lf 10201186328)) (node (lf 14899429518) (lf 1135011022429847708) (lf 1126029664987136170) (lf 126456051843126)) (node (lf 12416589993) (lf 13758980237) (lf 139104933028021) (lf 12416589993)))) (node (node (node (lf 9597689991) (lf 129205167055019) (lf 44535523123217) (lf 136904768684216)) (node (lf 783705509597364358) (lf 797232803100295312) (lf 9150593986187708924056) (lf 3342661)) (node (lf 119307280490633) (lf 1531963) (lf 57181517660230) (lf 128653330300956)) (node (lf 1466531) (lf 5302198343) (lf 130307900154029) (lf 16107044931))) (node (node (lf 92919001391241) (lf 12684992683) (lf 1008921229187940496) (lf 139104664527037)) (node (lf 936845489248256140) (lf 102816485367955) (lf 8389369885) (lf 3277173)) (node (lf 10537361547) (lf 138001260044443) (lf 66528037642313) (lf 15435874339)) (node (lf 56628540153895) (lf 15638012103) (lf 62129655578672) (lf 136354475212896))) (node (node (lf 13624254603) (lf 26391433527310) (lf 720966) (lf 3350935)) (node (lf 99516071190675) (lf 16443187381) (lf 53332555800657) (lf 126453501706256)) (node (lf 121508719730837) (lf 8389107741) (lf 1925227) (lf 15369355310)) (node (lf 6715398561535624495238) (lf 13691871370) (lf 802866) (lf 131957099724906))) (node (node (lf 918828891648401546) (lf 3288719377) (lf 66526963769417) (lf 3326245)) (node (lf 10256632912558071889926) (lf 101167352135830) (lf 106993846205060452603936802) (lf 126454038577176)) (node (lf 2214830105) (lf 491552) (lf 1126029114627145898) (lf 138550679928886)) (node (lf 15637881001) (lf 15906611405) (lf 1135043461982748852) (lf 15637881001))))) (node (node (node (node (lf 1335431) (lf 32438747488267) (lf 44535523106831) (lf 66528238960728)) (node (lf 43433863536651) (lf 3288670225) (lf 123709622493337) (lf 3309867)) (node (lf 100615582834823) (lf 136901614297269) (lf 860261) (lf 10469269532)) (node (lf 2214797329) (lf 614467) (lf 68727060930637) (lf 15369453626))) (node (node (lf 13355835527) (lf 8633859947400709554314) (lf 62128917192777) (lf 138555311341754)) (node (lf 2951695242168969052172) (lf 3691421747) (lf 6174621722) (lf 3309923)) (node (lf 972878684850667668) (lf 32989308665898) (lf 127558852821190) (lf 11678277678)) (node (lf 1482915) (lf 6912794631) (lf 9298240007368016167116) (lf 1876046))) (node (node (lf 1138699) (lf 15906250925) (lf 7852466261) (lf 1139548160517701820)) (node (lf 3422740499) (lf 1482805) (lf 123709890928797) (lf 83572547584016)) (node (lf 12550627467) (lf 1126002723126591642) (lf 136905372803303) (lf 16107462768)) (node (lf 88858040197222780681601030) (lf 15638143177) (lf 132507057660081) (lf 15705350250))) (node (node (lf 13624369291) (lf 97318524477583) (lf 6510288981) (lf 3211543)) (node (lf 117110136348821) (lf 1499191) (lf 53332488683552) (lf 85772107743256)) (node (lf 990895282651824268) (lf 139100906021037) (lf 59380809154602) (lf 138550143057966)) (node (lf 3288670247) (lf 6241787981) (lf 8389566549) (lf 138555109113976)))) (node (node (node (lf 89070240874630) (lf 90068884532266470469812234) (lf 43985767284750) (lf 136905641238745)) (node (lf 9731956875) (lf 97318524526737) (lf 136904298930329) (lf 3277117)) (node (lf 1253401) (lf 136901614280857) (lf 1908965) (lf 102265050841116)) (node (lf 10625756950164750401552) (lf 1745097) (lf 110016824868412175078228012) (lf 136351925076026))) (node (node (lf 7305658333200028598407) (lf 4094009387) (lf 123709085556881) (lf 68727262249052)) (node (lf 114910844559503) (lf 32439284424723) (lf 6510321741) (lf 3309929)) (node (lf 1946378259) (lf 103916399648939) (lf 127558852591782) (lf 12483584058)) (node (lf 1482925) (lf 7047028807) (lf 9298240007367613317292) (lf 16643981390))) (node (node (lf 5033287691) (lf 8707709976289488486540) (lf 14832836821) (lf 3162371)) (node (lf 12013707411) (lf 522450545680990228) (lf 139103053717661) (lf 100065222246416)) (node (lf 51129505521691) (lf 4094124061) (lf 136904835915945) (lf 16912769148)) (node (lf 127005338443943) (lf 5302231115) (lf 132506990543024) (lf 16644874360))) (node (node (lf 86321394720907) (lf 96768768688270) (lf 8120967257) (lf 3326235)) (node (lf 1237015) (lf 3691298838) (lf 1013431976714764496) (lf 100065759117336)) (node (lf 10335993998) (lf 851282596235411612) (lf 138004616011947) (lf 123157516910646)) (node (lf 12416524455) (lf 14027432139) (lf 66528305913909) (lf 12416524455)))) (node (node (node (lf 4764852231) (lf 102815948431499) (lf 62127843434573) (lf 136905574121688)) (node (lf 11745239183) (lf 132503030849681) (lf 1117015867454554264) (lf 3227973)) (node (lf 119307280507029) (lf 1116994424628740248) (lf 57731273482279) (lf 10469810204)) (node (lf 811043) (lf 1876181) (lf 132507057873069) (lf 1876035))) (node (node (lf 110510650499207) (lf 7315267629) (lf 132505178546321) (lf 139105067245789)) (node (lf 792713258540826760) (lf 92484965266054652776169490) (lf 6241820701) (lf 3309933)) (node (lf 3959644171) (lf 138001394393259) (lf 62129454243881) (lf 15033720928)) (node (lf 1368103) (lf 5973286921) (lf 62129722499121) (lf 126458870415456))) (node (node (lf 9597722763) (lf 26941189316623) (lf 14832803989) (lf 3260675)) (node (lf 7748434236364146507923) (lf 16443154611) (lf 1135028616360984732) (lf 123154966773776)) (node (lf 121506572230805) (lf 8389107765) (lf 8855486620552901755048) (lf 11677581358)) (node (lf 127005875364007) (lf 58829174300683) (lf 950370) (lf 131956831289446))) (node (node (lf 112710479126669) (lf 3288719405) (lf 8120901657) (lf 3227941)) (node (lf 3691192343) (lf 101717107859607) (lf 123709823844560) (lf 123155503644696)) (node (lf 14899396750) (lf 1135011022027194524) (lf 1062978719843958954) (lf 128655075131446)) (node (lf 11879653513) (lf 14832771277) (lf 136905641074869) (lf 11879653513)))) (node (node (node (lf 11208302727) (lf 129204361715851) (lf 62128917192783) (lf 1121530463204868280)) (node (lf 26940249612303) (lf 1080961229026328744) (lf 6241738779) (lf 3162439)) (node (lf 119309428007061) (lf 33539064487979) (lf 57181517660198) (lf 131951865233436)) (node (lf 1859747) (lf 6912811079) (lf 139104396091597) (lf 16643981379))) (node (node (lf 110511187435657) (lf 11611234445) (lf 1080978823225868432) (lf 139104664395965)) (node (lf 936845489248256136) (lf 102816619585683) (lf 68725987057749) (lf 3309941)) (node (lf 12550643867) (lf 846779546229620890) (lf 66528037642281) (lf 15436374118)) (node (lf 30239724199943) (lf 13490512009) (lf 62129655382064) (lf 138553498501216))) (node (node (lf 10403045515) (lf 26391433494542) (lf 720918) (lf 3293449)) (node (lf 99516339626131) (lf 12685058197) (lf 53332555800609) (lf 128652524994576)) (node (lf 846763051944411276) (lf 95509714816837451367415836) (lf 59930565173323) (lf 126455514972206)) (node (lf 8486285992611741450374) (lf 1679437) (lf 2007157) (lf 136355146301546))) (node (node (lf 918828892453707914) (lf 7583703087) (lf 53332287234073) (lf 3162407)) (node (lf 10268893331) (lf 828762948696850582) (lf 126459139874978) (lf 128653061865496)) (node (lf 53328528777241) (lf 4026925088) (lf 1941613) (lf 12482797626)) (node (lf 15637749897) (lf 14832738445) (lf 1117027413064843444) (lf 15637749897))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1fa6145827f0d99 0x147a3f5c41f0815 0xe623f6c191032e 0x1fa42e047ef8782) (w 0x1edc29a87bc8fe3 0x1fd609683428fe7 0xbf23fbc5350c0d 0x156a3fcc30303de)) (q (w 0x1b0435a47fb83e6 0x163e1c5858f0d2e 0x96a34bc21d04e5 0x8041a247fd8382) (w 0x200613f83808fff 0x1c7a401c4b30e3d 0x14d43f84805869e 0x201e104825c8fe3))) (q (q (w 0x16f2404c35106f5 0x11213dc27b0a7e 0xd243fa480b803e 0x8f412086428feb) (w 0x203e26c8176901b 0x14a2408c5930b95 0x164c2b9481383ae 0x205e24684f4902b)) (q (w 0x3a40cc43309e9 0x1cdc007481b8e9e 0x1cbe397800e8e6f 0x1a7240ec13b027a) (w 0x207e33e838b0cba 0x208626484c50731 0x3a411c1d704d9 0x20961cc873b8e76)))) (q (q (q (w 0x209e28885130c81 0x9ba395c72b001d 0x75c18148298426 0x20b615882f09057) (w 0x20be3b7846f0ef5 0x190a418c6930715 0x6d2419c5110a26 0x19323a7c7d30e9e)) (q (w 0x197433e483589b2 0x17c139465d8342 0x20de311864c8cfb 0x5ca41cc09902e9) (w 0x20f60a2883b81fe 0x20fe1a180650681 0x210628386090f99 0x210e3ac821b0e6d))) (q (q (w 0x51c422c09902f1 0x21261588328908f 0x1f92425c4331041 0x1de2426c7db0a8e) (w 0x212e3b9877d1096 0x14ba427c59f0b9d 0x14ba428c1cf0a96 0x75c139485383ae)) (q (w 0xd441a7872290ab 0x21661ae837e90af 0x216e3c4834f0e35 0x2176385835d0ecd) (w 0x217e38e835d0fc1 0xd12430c5350a41 0x19f6325821b0cfa 0x3aa393c727001d))))) (q (q (q (q (w 0x218e066845702ae 0x1ee2399c733001d 0xb54075486589f6 0x21a610d826e90cf) (w 0x17420efc19903bd 0xf0c2ac486b83e6 0x18622acc5cf0b9a 0xbf2436c50f0a26)) (q (w 0x21c6080886f857e 0x21ce1e083c70ba1 0x1efa43ac46f0ec9 0x15e243bc715097a) (w 0x16ba43cc23d0496 0xc5a43dc51107f2 0xe0218bc3190356 0x18405b431984fa))) (q (q (w 0x4fc38a487d80b6 0xc5243fc37b06ba 0x18ca440c1a9035e 0x140a448838bc2) (w 0x221e0fa829c910b 0xd0a444c5110b59 0x193a445c2d105b2 0x4339888d8d86)) (q (w 0x814105888f8342 0x22462f1860a8417 0x3aa449c20904c1 0xf24021489588a6) (w 0x19443278000912f 0x19462f085da8c9f 0x8ec11448998562 0xbb244dc27304e2)))) (q (q (q (w 0x66c139489d8562 0x148a44dc89b0332 0x143427f489f8382 0x19c2be44ff833e) (w 0xf0c21e406780ca 0x15f2450c5cd0b9e 0x15d2451c06100c6 0xd3c1be48a58b26)) (q (w 0x22a610e826e914f 0x22ae2ef83490c89 0x972456c5930c81 0xac42ee48af8102) (w 0x22ce22885fe9163 0x12ac45ac5df0c89 0x191c1708640916f 0x8f4121826e9173))) (q (q (w 0x22f60f6826e9177 0x22fe44d806504e5 0x16aa460c2090acd 0x15fc32345c78b8e) (w 0x23162a485ca9187 0x172a463c1c105d5 0x115432348c98afe 0x23362ef860a9197)) (q (w 0x1832467c5e10f61 0x9f437048d18a66 0x94413f88d38ec6 0x234e3f488d291ab) (w 0x16fa46bc5810c69 0x1940ba48d98b02 0x2376227839891b7 0xdba46fc1af0541)))))) (q (q (q (q (q (w 0x122c1cc48e18486 0x2396151830291c7 0x1802473c1a90635 0x23a630b861d05ba) (w 0xc0c475c0d502e5 0x23be23b860a91db 0xa8c1a348f18bc2 0x23d6299861c91e7)) (q (w 0x185c30d81fd0aad 0x23e610f827291ef 0x77a47dc6250ae5 0x23f618182fd03de) (w 0x23fe084817301aa 0x1a4a375c6eb001d 0x22361c58001111a 0x240615282af111d))) (q (q (w 0xe620d1c1a3001d 0x144c47449038866 0x23c0ba49058c2e 0x13d41fb84f0920f) (w 0xe341c984991213 0x243629986189217 0x13c240fc81f0341 0x1902487c4f30782)) (q (w 0xeec1d5491188a2 0x245621584ea9227 0x186a48bc4d91079 0xbf248cc61703fa) (w 0x10bc27942bb8576 0x24762f0860a9237 0x223248fc4b10941 0x14ba490c3cf07aa)))) (q (q (q (w 0x16b2491c3c30772 0xc942ee45ad87fa 0x16042b149258ad2 0x841df8044924f) (w 0x24ae2a385d09253 0x24b624684870731 0x9d4497c5330ba1 0x238a498c3810c1a)) (q (w 0x10b448148e3890a 0x172c12385ac9207 0x84c0da45ad8ba2 0x24ce0ec81cf001e) (w 0x21cc2e685a30731 0xb5c1708340926b 0x24e625884a6926f 0x10a45ec8bd04e5))) (q (q (w 0xde431a493b83f6 0x24fe047816e927b 0x16ea4a0c3430ea5 0x152c2944943883e) (w 0x1064275494583a6 0x252626184e6928f 0x12cc3b383690e15 0xc24180494b8962)) (q (w 0x12c4273494d83a2 0x1a7634e838a929f 0xbb24a8c5c30c2d 0x62c273495381ee) (w 0x255e1a9832892ab 0x16fa4acc3410ea5 0xa40ef495b883e 0x25624aec2fb05fa))))) (q (q (q (q (w 0x13ba4acc34906a2 0x1a4a4afc3fd07f2 0x1a4e1c586a50d86 0xc024b0c5350a39) (w 0x7bc30e496383ea 0x14a24b2c54f0a52 0x25a62a7896783a6 0x149c294802d0755)) (q (w 0x14c24b6c53312d7 0x185a3fdc5270ff6 0x7cc2ab496f8a8e 0x25ce27c851c92e3) (w 0xe2a4bac41309ed 0x8dc2c7469b8d36 0x25e621885ce92ef 0x147429181e90a89))) (q (q (w 0x15cc03483dc83d3 0x19043b3497b8aea 0x13e41e6857292fb 0x260609684a492ff) (w 0x260e279844f09e9 0x1faa4c2c3a10815 0x151c2e549878742 0xbf401482fa9313)) (q (w 0x202e0f8880a9317 0xb12433c0cf10cd 0x6640ee42c5833a 0x78e0cc81e283bb) (w 0x17fa2fdc5130bf5 0x144c30045ff8a26 0x14060cf85008c03 0x88a161c19d0585)))) (q (q (q (w 0x66c11242238336 0x8a60cd8228844b 0x782113c19b044d 0x144c2fe41e18332) (w 0xb060ce82c08bfb 0x155a2d5c5110b55 0x143c2ad45578a1e 0x16be28885ae8ab7)) (q (w 0x16a22d3c5110b4d 0x144c45945a98a22 0x263626c89089167 0x83a2a0c5070a81) (w 0x141c2a1420f8326 0x151628385448a87 0xada2f8c50b0be1 0x6440e342b7832a))) (q (q (w 0x162e284858a838f 0x16322c8c5090b21 0x64c106458d8a12 0x7260c881c8841b) (w 0x13f21d4c3850751 0x14442e344fd832e 0x263e26c89068b8f 0x253247cc09911f1)) (q (w 0x66c499494d820e 0x82e0c9820a9267 0x2490c3871241 0x196c00046598cb2) (w 0x194e32980008cb7 0x232ac6550001 0x19cc0d040018cae 0x19ce33a81a08caf))))))) (q (q (q (q (q (q (w 0x68233ac6770341 0x19ec0d046778cf2 0x19e634a838a8343 0x1a921c5c6990715) (w 0x1b0c34f467b8d86 0x19fe361867e8d2b 0x194a342c6c30d09 0x1b1433946538d8a)) (q (w 0x19e636286788ce7 0x195234cc6c10d59 0x1b0433a46558d82 0x635d80008ceb) (w 0xe2a33bc6bb0ced 0x1a8c32f438b8d76 0x19c635186708cbf 0x1a6a32cc6a30cb1))) (q (q (w 0x1a44332469b8d46 0x19ae348866a8ccb 0x1a22337c6910cdd 0x1a4432d46898d22) (w 0x6660cc800e8cb7 0x3a0d3c1a7001d 0x66c007419f833e 0x6760ce800e8337)) (q (w 0x3a0d2c1a5001d 0x1d1c00746918e7e 0x1a8e384800e8d3f 0x3a352c74b001d) (w 0x1b2c00746ad8e86 0x1e00381b4801f 0x6d2005c00b0369 0xe2427e400d801a)))) (q (q (q (w 0x143428041b58a0a 0x14061fc85c689fb 0x171e23984690d35 0x1fc217fc2ff0ea1) (w 0x261235dc413085e 0x4cc4ab46c187a6 0x2c003819c8d87 0x1294099870a8d8b)) (q (w 0x173a365c4ab0996 0x14ec40f470987fa 0x8c086473f8a72 0x1d1e03282268e87) (w 0xd1c1a1823d044d 0x18cc3fa84a48e97 0x174412388888fe3 0x249c3b147f58b96))) (q (q (w 0x92c2d549578ec2 0x4fc1a149858c8a 0x264e3f485be9323 0x22324cac35b0cb9) (w 0x5824cbc3a3073a 0x266609e817500ae 0x266e0858109033d 0x158a4cec53d103d)) (q (w 0x13e44b6499f89f2 0x32c16f80e892db 0x26860b9816102ca 0x246a4d1c65b0d51) (w 0x184113491b8996 0x269e0f5865c934b 0x2c00680070e4d 0x174413a837e8e4f))))) (q (q (q (q (w 0xe9420749a98a8e 0xe6c20543a58106 0x217642e86329357 0x21724d6c4d909e9) (w 0x1d942f084c70956 0x1d741cc84c50ece 0xd040a282c290bb 0x13b432649af868a)) (q (w 0x1d741cc844f135a 0x26c61d0851c89db 0x18ca4d9c57f0b9d 0x157c31749b586a6) (w 0x12922afc4a10bae 0x26e63a989b78266 0x13d42c084130b75 0x1d8c4dc86250ec2))) (q (q (w 0x192c38587670956 0x13ec4d887569377 0x1d7c4dc86250ec2 0x131425589bb12de) (w 0x185c29984c70e16 0x113c276845510ba 0x176a276c75d0732 0x1fc63f8885d8546)) (q (w 0x18ca4dcc4d909e1 0x26ee2f084bd06ba 0x16bc12089590c61 0xa8c27c897b0afe) (w 0x25663b385db0bae 0x26e24dec7fb0ebd 0x3dc22f44ed89da 0x27060128198937f)))) (q (q (q (w 0x270e206804b0951 0xe8c4e2c39d1241 0x27262ef85d6938f 0x1a6c35749cb89f2) (w 0x273e2c9897a939b 0x1ade2c6869b0d6d 0x1aac2a049d18472 0x6d24eac67313a7)) (q (w 0x24c0bb49a39346 0xe6c1d089bc93af 0x192c27849bd8eba 0x26d625e89b493b3) (w 0x12a24edc0ef02ed 0x24840b989dd825a 0xe8c1ce80ef01e2 0x1c943ad845d08be))) (q (q (w 0x119422187570c96 0x13b441a84870dda 0x207a276c75d0732 0x5ca4efc5890b0e) (w 0x117c4f0c12d01de 0x279615185d893c7 0x26162f989850c81 0x17324f3c54712d5)) (q (w 0x177c30d49e98b2e 0x27b61a8837e93d7 0x25f24f7c4bd136d 0x13b24bec5df0bc2) (w 0xb8432349f1931a 0x27d617085fe93e7 0xd0a4fbc4d909dd 0x27ee09689f98546)))))) (q (q (q (q (q (w 0x181a4fec5330b95 0x17842ca85cb0a66 0x28061e984a093ff 0x280e232891d0ec9) (w 0x167c27e89bd08b9 0x191a4dec4ed0b32 0x1d7a4fac64113ea 0x102c1cd87fb0d76)) (q (w 0x104c21683d30ec6 0x1884279876109fa 0x1d744de89f50c96 0x13b426487650726) (w 0x11943ab8a030ece 0xfc42b946bb93e2 0x267e2bf899e937b 0x139a393c75d0e4d))) (q (q (w 0x252c3234a03830a 0x25f4305494b8956 0x2816062865a92fb 0xf4c2b384a900a2) (w 0x24844e1865a940f 0x281c0da85dd018e 0x1a74353897d0afe 0x12ac25784ad0d36)) (q (w 0x13941d0839d0746 0x1d8c20f845d08be 0x1d5c39287550eb6 0x12bc503869c9387) (w 0x117c250839d0746 0x1d8422183d308ba 0x15fc2cf85930732 0x1c943aa875b0eba)))) (q (q (q (w 0x2824255897c9413 0x25f63ac87570eca 0x100e250840309c9 0x270c4be8a0988ba) (w 0x25f63b287570eb2 0x1d9a4e1c41f09c9 0xd241be497d92fa 0x133c26883989417)) (q (w 0xe02507c647141b 0x21d44be4a1184ea 0x197435c497d8eb2 0x285650087609427) (w 0x177c385836b0c85 0x14cc3938607030a 0x173c2e5829b0532 0x139420984210d9a))) (q (q (w 0x2442366c76709ce 0x4cc4a04911889e 0x24444fa4941825a 0x249649284a8942f) (w 0x28661be818b0dd9 0x278e43a89e30951 0x278a50dc18b06f9 0x192c310876107a6)) (q (w 0x1d5c3ac876712fa 0x278e29f860892fb 0x176430485350369 0x1a9c4f181a10592) (w 0x18cc2c485870d36 0x270c23e84790c5e 0x160431749e38bc2 0x12c42f089e3143b))))) (q (q (q (q (w 0x6d42f285d693c7 0xa1434d86a70342 0x16fc29a853f0a7a 0x12b4257841f0b76) (w 0x278c26d897c943f 0x1d6c3aa87250eca 0x288e43a89c29443 0xe3c4fa857f143d)) (q (w 0x188451184ab1442 0x1d944f187670ec2 0x278e3ad87550e4a 0x117c254804b1409) (w 0xf4c3f5840d002e 0x12b434e887513c6 0x28841d68a23095e 0x1c943aa875b083e))) (q (q (w 0x163635a858c93c7 0x1b32502c5490a4d 0x1b363b386210b26 0x181c31785331191) (w 0x139420986cd0bc2 0x1d8c3b28875142a 0xb5c1a146cd93c6 0x287e312864c9193)) (q (w 0x1d82510c4131261 0x1d542bf8593140e 0x13f42934a078e4a 0x15244fa86211447) (w 0x1a74503897d071e 0xe8c1cd839d0ebe 0x1d6c22f845d0742 0x12bc25584db0eaa)))) (q (q (q (w 0x1b342588767095a 0x1b3643a89e30ec6 0x21d61de83b90b95 0x25f62e783c30b99) (w 0xe8c23080150821 0xf9c1f1840a93c7 0x13c00a865a87c7 0x1c9a503c40f0816)) (q (w 0x1a9c0da4a2586d6 0x17041f58976944f 0x1a6435a49778b76 0x28a632e86b08d33) (w 0x14a2515c5e11439 0x89a1dec531077a 0x1472516c34706ce 0x104c2e549fd93fa))) (q (q (w 0xd1416982c2945f 0x2042519c3471463 0xd1251ac3c1078e 0xbf251bc2210286) (w 0x11944ff4a3981aa 0x13b43b2842d13e2 0x1d624ffc6cd0eb2 0x13ca51dc6cd0d76)) (q (w 0x243c51d4a3d9206 0x1d6426c86cd0eb2 0xc843194a3f8d9a 0x28fc25585db094a) (w 0x1d4c3b287670bc2 0x29061448808947f 0xe4c521c75d1479 0x12ac5004a4589da)))))))) (q (q (q (q (q (q (q (w 0x27fc3b08a45148f 0x290a4ffc6cd0eb2 0x290e3668759071e 0x189452184ab0fe1) (w 0x28fc4ff87650bc2 0x12ac51e4a438ece 0xe3c52187611402 0x1b343ac875d13fe)) (q (w 0x1b343ac84d90ece 0x290e1d0845c93ff 0xd2409686250685 0x28ac31984a50ec2) (w 0x176c151890f0956 0x28fc36687591476 0x1d9c2f089ff0ec6 0x119448e4a3b8eca))) (q (q (w 0x160421a8992948b 0x256427b87610826 0x1d8c3b385e1148a 0x192c4ff8765071a) (w 0x1b343ac8a3b0d76 0x12ac2f087f092b3 0x28fc3b3876512b2 0xd123f8ca3b0c96)) (q (w 0x161c2dd49598432 0x13e42eb4993882e 0x10cc21684ec93ff 0x15243fa443389de) (w 0x243c35d47f5871a 0x28ee1d189208d77 0x3bc22f846308d2 0x1284096812f02e6)))) (q (q (q (w 0x1d94392875b094a 0x2084266870b075a 0x1fc43ae86bb0956 0x1d6426c86cd0eb2) (w 0x32c075412f8d9a 0xdf235dc1290256 0x150a366c60b1156 0x104c27447f183d6)) (q (w 0x150a4d4c9a9147f 0x2040ba49cd939a 0xb601681dc9493 0x149a525c59f0c81) (w 0xb12016c529005a 0x2936181830105a2 0x29460858a4f83b6 0x1392529c5510731))) (q (q (w 0x25aa52ac4bf08ce 0xe6252bc5270776 0x23a252cc4910912 0x151c4b78a5b88aa) (w 0x113c1fb87ee94bb 0xe3c2a888e88fdf 0x29862ca85ca94bf 0x1c9a531c54d11d1)) (q (w 0x17d430e824303ea 0x22b42a386470b9a 0x21e43234a658b26 0xc443934a678b36) (w 0x14cc30b861d0bea 0x11c423686ed12ee 0x1d6c27484eb088a 0xdf2534c6290eaa))))) (q (q (q (q (w 0x7ac4e64a6b86a2 0x29b61838618939b 0x19643414a6f8bea 0xd9c3234683838e) (w 0xd8c3224a718b36 0x3541614a738bea 0xf0c4744a75868a 0x1a141064a77871e)) (q (w 0x14cc293420d8cae 0x29e615f83028d0b 0xe8c20f8a0708c5 0x3244b789210ec6) (w 0x6d42eb85dd0bbe 0x1a9c34e87250a2a 0x1d543ad83cf0d36 0x185c299852094f7))) (q (q (w 0x18bc49085df0032 0x15cc231857f018a 0x29ec3af84ff0742 0x119c48f83cd094a) (w 0x1c943ad8a0908da 0x1d9c258855d025e 0xae41a14a7d8eb2 0xb843004a7f86c2)) (q (w 0x247c53d84a49503 0x4bc504846d08ce 0x1d643b384b10aba 0x2a164b287269507) (w 0xe8425289e108c5 0x2a0c3b384b10ebe 0x27863ac8a7d0c96 0x18842cd836d0c8d)))) (q (q (q (w 0x15e41e684a094fb 0x17d40fa87270476 0x25bc2e684ab0c3a 0x18842c98a650a8e) (w 0x185c0da89c894cb 0x25dc34d85330d4e 0x29a426f845d073a 0x12b4259870b14fa)) (q (w 0x1d543ad84ab095e 0x107c28a86290aba 0x29ea4bbca650ec6 0x1294250846d08ce) (w 0x157409789771412 0x25924bbc9e10eb2 0x17d42eb872709f2 0x24645124a658bbe))) (q (q (w 0x18843264a258c8a 0x29ee185861c94d3 0x177c5124a838a9e 0x1a7450380c70bb6) (w 0x117423184dd08da 0x1c943aa875b0742 0x1c2c25684af0956 0x7d430e4a258966)) (q (w 0x2a1e2c985530b9a 0x2892544c03d0251 0x12ac259870b14fa 0x2784310812f0eb2) (w 0x2042512c9770ebe 0x107c29087630a66 0x248450380190826 0x119c06283cf0d3a)))))) (q (q (q (q (q (w 0x1294250846308da 0x1d543ad83a11412 0x25dc3af8a250e4a 0x13da4bbc75913c2) (w 0x1b2c21944f78956 0x15cc47d864b0ea6 0x13fc27b84a1079a 0x165421688e90a8e)) (q (w 0x1d7452f84ed0726 0x13b2219c12f12ee 0x281a27bc38f0726 0x1a6c1ce8463018e) (w 0x1a0a354c6a70d52 0x79c00c82e907aa 0x118c290840b018e 0x176c35481b50742))) (q (q (w 0x17042dd862b0bae 0x1d6c25584b512ea 0x1a0e4c987250eaa 0x13dc3ae8a6313e1) (w 0x2482354c977025e 0x18bc2dd85e70836 0x23ee32581728d97 0x64365857f0ae6)) (q (w 0x118c29080ef018a 0x1aa43af84ff0742 0x1294250812d079a 0x23a43b185330d06) (w 0x1c943ad875d0866 0x25dc27b812f0aba 0x6ac30044338ece 0x13e42ba46838aae)))) (q (q (q (w 0x177c53285d7047a 0x20842cc86470c82 0x1aa6310875d09da 0x175c2cd84f912f5) (w 0x153430b85df14ca 0x4bc4bb86a9071a 0x1d42354c4330c42 0xc1c365c6ed01ee)) (q (w 0x27862fa861b061e 0x166c27685550e4d 0xba417f44ed8b32 0x177c30885db0546) (w 0x15ea17fc1b701de 0x1c9c250880d079a 0xbfc32089190956 0x148431089e109da))) (q (q (w 0xc4436542ff8a66 0xf3425444ed8616 0x1d4c2bd81330d97 0x29f4538823d0e16) (w 0x15ee2cd86210c8e 0x18fc25289410e15 0x1c9c2bd84ab099a 0x177c2ed82a309da)) (q (w 0x18844f086170c3a 0x13fc1d0846305fe 0x4bc4bb86a90ebe 0x240c40842ff8866) (w 0x1d9c2588a148867 0x252a276c2ff0eb2 0x4d432d457b8c46 0xe74254869d0096))))) (q (q (q (q (w 0xdb439346a9802e 0x1aa43a9494186d6 0x1d543ad84ad0af6 0x160c50086a98e4a) (w 0x1fac2dd840d0afe 0x4bc2a38763083e 0x14cc276875907a6 0x26c24a5c2ff0ec2)) (q (w 0x1d844a5875f09f6 0x2a124a5c53305fe 0xebc4e649778b42 0x107c3f585bf0b76) (w 0x1d6c2bf89770ec6 0x25de28a86030eaa 0x172c29384131355 0x1fac354840c9357))) (q (q (w 0x25dc4d58763083e 0x12b425786170bea 0x1d441868a188d53 0x177c2ec831f0562) (w 0x15ec3a986170c3a 0x13ec2b185690afe 0xf4c27e86a90ebe 0x13b43ac82ff0ec2)) (q (w 0x2852276c94b025e 0x25d2276c4ed05fe 0x13b42dd8a010956 0xbfc3b087630b02) (w 0x1d7447485330a8e 0x1d9c27684f7025e 0x15fc1d089fc8af7 0x13ec4ab89030ac6)))) (q (q (q (w 0x1d743b3857b0ebe 0x13dc17f876107a6 0x20844dc44f789da 0x1534276875d09ee) (w 0xe6c293457b825e 0x280425589750816 0x1d841e984ed0af6 0x1642276c2ff09fa)) (q (w 0x16cc11981e90d32 0x158c2b483b307d2 0x13ec1d0840b0a3a 0x13dc31484ed0ebe) (w 0x1d6c17f876107a6 0x24820f4c12f0c06 0x175c2ee85e70192 0x7a42328a088467))) (q (q (w 0x149418042ff8962 0x12cc53e870a89db 0xd3432b44f78956 0x1c2c4a086488af7) (w 0x16ec25584b30afe 0x153c3b1841f1386 0x1194299860f0a8e 0x4bc17f876703d2)) (q (w 0x107c40887628d33 0x4b40b946a98826 0x1d4e01589128e17 0xc2c0e9852f0602) (w 0x119450484f70e4e 0x1d9c34c8a6f03d2 0x295a27bc12f05fe 0x7a427b872789fa))))))) (q (q (q (q (q (q (w 0x4b40b744f78d32 0x12a4040876381de 0x24824a0c40d08be 0x117c1d1839d01f2) (w 0x2824256894108ba 0x1194392875b0d52 0x1a6417f876703d2 0x1a6439384f70ea2)) (q (w 0x1d7a17fc75903d2 0x7a423282ff1486 0x6d42f3869285ff 0xbf415185dd0bb6) (w 0x3bc07b839d0ea2 0x1854521845f08ba 0xf7c23287550eb6 0x123c376875d11c6))) (q (q (w 0x13de0f4812f05fe 0x129407a839d0465 0x8ce22f845d0942 0x1c2a349c90314c1) (w 0x2484254869989b2 0x3bc07880f5073a 0x8cc25a845f08ba 0x1c943ad8a5709f2)) (q (w 0xbfc24786ed08ca 0x157427b81e9025e 0x183c4ff8a568467 0x166441086410bbe) (w 0x122c11987670c42 0x290c3af875d11c6 0x4bc0f4846505fe 0x12a40778698825f)))) (q (q (q (w 0x4bc3b083d308be 0x4be0f4846505fe 0x174a0f4c9650059 0x92c32242338532) (w 0x13de186861a85ff 0x190a34cc075016d 0x3e417646a98b42 0x1c9e2ca83988e4b)) (q (w 0x1a2a3adc2410445 0x77a146c28d0ce6 0x17c2345c5530a8e 0x1d762eb85dd0596) (w 0x190a3afc5f30731 0xa642e747618b36 0x26fa4a0c5970ecf 0xc340f4494b88e2))) (q (q (w 0x26141cc49578c3a 0x25de069834292eb 0xea24c2c1f70085 0xea622f845d0036) (w 0x18841cc859913e9 0x26c631088ac9357 0x164c51a89110925 0x27861c784d4939b)) (q (w 0xa1614282890cb9 0x23724f8c02503b9 0x32432748dd87e2 0x28d4488839893fb) (w 0x7d42e84a098b26 0xe341c98492942b 0xade34682b69433 0x1772346c54712ad))))) (q (q (q (q (w 0x4bc3ab49578546 0x289623784ea825f 0x1fea4fec04b13f9 0x27d2530c527078e) (w 0x18724fac3930b3e 0x772531c54f0622 0x16e41c04a6583da 0x5ca2dcc4eb0c1a)) (q (w 0x20842794a858212 0x20844d54a8b8916 0x2a362fa861a9357 0xe62547c5f50c89) (w 0x1fbc30b4a9188aa 0x2a2c27a4a938c82 0x2a5641084f09517 0x2a5e1cc83fd0b95))) (q (q (w 0x190454cc60f0b95 0x91c3214a9b8b3e 0x2a7e2288600953b 0xbec18081090589) (w 0x2a8e10c89ae9543 0x4140bb4aa58c4a 0x2aa627c851e954f 0x12cc3be83690e19)) (q (w 0x4ec3954aab8962 0x2abe100825c955b 0x66a558c21d068d 0x14fc4ef4ab380ca) (w 0x4f45564ab58a7a 0x2ade1108346955b 0xdf255cc5e10ef5 0x9e432b4abb86ae)))) (q (q (q (w 0x131c1cc4abd84ee 0x12cc5014abf8996 0x2b0e1a5837c9583 0x682427c431109d) (w 0xd1a562c27704f2 0x2b261a28ac785a6 0x1dcc006800b0e55 0x2b3621086ce9597)) (q (w 0x2996012826714c9 0x2b2a567c4b30949 0x2541384acb800e 0x2b4e14b826e95a3) (w 0x2b56312821d0689 0x9c256bc5e10c0d 0x9ba56cc5250b92 0x7841394adb8522))) (q (q (w 0xb4c3224add917a 0x2b86311864695bf 0x1a4e242869311c5 0x14a2571c29704e1) (w 0x15bc3264ae5839e 0x4fc0ba4ae78b9e 0x5143954ae989b2 0xfcc1ee4aeb828e)) (q (w 0x126a576c57d0aea 0x2b2a24bc497071e 0x5040b1449b8ee6 0x2f40fb89289597) (w 0x37c56549298172 0x59406681669597 0x2bc60f981e095df 0xd02579c1cf04d9)))))) (q (q (q (q (q (w 0x2b3257ac34501aa 0x2b363a8876d012e 0x1f257bc41f0ed9 0x2be60b081630492) (w 0x23da52dca5b0c2d 0x1592341c8e90d06 0xb5c1614afb8afe 0x2bfe47985dc95fb)) (q (w 0x2c062bc857f0b7d 0x2c0e06980230339 0x2c160d482910ab1 0xdda583c3ef0879) (w 0x2c2e1218b0985a6 0x28ca586c0d30339 0x75c1804b0f8436 0x66c0cc82729623))) (q (q (w 0x14c40f981dc9627 0xac41754b158a4e 0xd3c0c0837e962f 0x15f43ad85729633) (w 0xac41a387808eb7 0xf1c2974b1b8546 0x2c7e16282fc963b 0x29340ef81ab03de)) (q (w 0x70c0dd888e9643 0x190c1fe84d48387 0xa043684b238c8a 0x2c9e15885da964b) (w 0x1f3a479c20111e5 0x13fc2bb4b2990da 0xe24282888e9657 0xbac1298326965b)))) (q (q (q (w 0x18fe31f8a80965f 0x2c84598c0251499 0x9401385309667 0x2cde2f08608966b) (w 0x432516ca2d0685 0x159a59cc0030012 0x8044574b3b9186 0xbec0858b0c967b)) (q (w 0x7043db4b3f8602 0x2d0e2a385289683 0x5ca497c413125d 0x23ac17e4b45819a) (w 0x169432348eb8212 0x2d2627e802c968f 0x5d2393c8730e4d 0x15442e54b4b827a))) (q (q (w 0x15d41f9857c969b 0x2d3e1d0840e87e7 0x1dba5a8c4230b81 0xd7438a4b419682) (w 0x231e463812e96a7 0x15d25aac13f02e5 0x107c2064b578b2e 0x2d6e13f85bc96b3)) (q (w 0x9b25aec351064d 0x66400580070336 0x1cba5afc00b000e 0x2d863c3800b000e) (w 0x40c5b1c09b02ed 0x2d9e2e7877896cb 0x2da610d809904dd 0x9bc136805f1381))))) (q (q (q (q (w 0x2d860068b609383 0xcfa5b5c2c30685 0x192c57a4b6d8586 0x86c0cd4b6f907a) (w 0x2dce0a3834496e3 0x2d7a5bacaf51381 0x2dd41a24b5f801a 0x17fa5bbc21116eb)) (q (w 0x191c5bcc64308aa 0x17441fc888896f7 0x5140bc4b7d8b9a 0x192c1a14b7f81fe) (w 0x26c0d34b8182f2 0x26c0cd4b838132 0xa4413682710426 0xd1c11e8342970b))) (q (q (w 0x2e260828172970f 0xd025c5c3bd0755 0xd025c6c5750496 0x7bc1364b8f85b2) (w 0x2de45384b9183ea 0x2de61b3859b0c42 0x17fa5c9c367135d 0x85444d48cb9196)) (q (w 0x23ec5c34b9584e6 0x2e5e134816e91f7 0x15d25ccc5a11609 0x2e6e31082150b36) (w 0xd125cec09902dd 0x2e3a5cfc2111176 0x232c2fe4b8f85a2 0x108421587ac8bfb)))) (q (q (q (w 0x12c425987229197 0x51c0a287369743 0x240c2e84ba38f06 0x2e9e1688302974b) (w 0x14a25d4c1d51499 0x12cc3874bab89fa 0x12cc3864bad8f06 0x2ec62c985cc975f)) (q (w 0x9b404d81ef03c1 0xf4c2054bb384de 0x13cc1fd8166976b 0x2640074bb78996) (w 0x325dcc09b012e 0x26c0bc4bbb86ca 0x2efe3128aec977b 0x1b8a5b5c88b16d5))) (q (q (w 0x1b925e0c7af0842 0x1841a24bc38bc2 0x135a5e2c14702ea 0x89a5e3c4f11212) (w 0x2c0c1a14bc98c4a 0x34c5b64b0382ea 0x13ec3ba4bcb867e 0x2fc1fd807e979b)) (q (w 0x2f145814bcf816e 0x4a444a81229607 0x9ca44ac1030072 0x16aa5e8c64d067a) (w 0x28640934bd387fa 0x2f5e1b1834097ab 0x5ba5ecc1f70245 0x1f25edc14501fe))))))))) (q (q (q (q (q (q (q (q (w 0x57c0b18bdd87fe 0x2efe10e8bbe97bf 0x25aa5f0c21d0af9 0x14345f1c3910a1e) (w 0xe341c784d697cb 0x21de5d0887697cf 0x19125f4cbe7121d 0x2fae3218bd397a6)) (q (w 0x2fb659a81d904e1 0x2eaa0e6c1cd15a1 0x10d41cc4bab8c4a 0x170c21d4bef885e) (w 0x9c22e1c3f90786 0x2c345f8c0230052 0xfdc41084d497e7 0x2d5a5fac455141a))) (q (q (w 0xf1c4b84b57842a 0x18725fbc6190c36 0x1804228838f12e2 0x4c018497197ee) (w 0x197c0d04013876e 0x29c05482310026 0xc61c9843c8027 0xb8449b80650685)) (q (w 0x9b2053c64b05ae 0x13a2054c241048e 0x1841144231883e 0x6a45c883b784e2) (w 0x16f232fc1f503de 0x2fe613f8b918a6a 0x1fd25fdc03f0249 0x22b25fec38f1206)))) (q (q (q (w 0x191a456c59313e6 0x17324f9c64317ea 0xf4c2064bf58a8e 0x3006040826e97ff) (w 0x188c2fa83630c85 0x13be48184ee9807 0x129a602c5930c85 0x10dc1cc4c0787a6)) (q (w 0x302e1e3855a9813 0x159230ac61503fa 0x153c2944c0d8412 0x30462558646981f) (w 0xdd2609c54d0731 0x19221b9c373035e 0xe021baca0d06da 0x13ec2914c158316))) (q (q (w 0x1e3c23b86f0982f 0x1dec23b86ee9833 0x307604b843e9837 0x1a9260fc3c30ab5) (w 0x2cfa610c6eb08ee 0x11dc37b4c238332 0x11c43de4c2588de 0x23b2613cc250e06)) (q (w 0xf0c54848ed8212 0x136427a890909e2 0x155c2e4826e9213 0x72c5504a918786) (w 0xe4c21f4c298356 0xf4c3f04c2b871e 0x30be23886f4985b 0x1bfa618c2d705f5))))) (q (q (q (q (w 0x9b2619c7b908e2 0xf140214c3580c2 0x30d661a8270986f 0x191c02c840100f9) (w 0x206261cc16302ce 0x1c9a61dc38d125a 0x18745be861908a2 0x7e40f982708e4f)) (q (w 0x30fe2a98b7c987b 0x2e02437c10910dd 0x309a5c0c145057a 0x5ba620c4650c3a) (w 0x5140cc4c43828e 0x185a621cc4302de 0x144c1cb850f092a 0x86c5864c458722))) (q (q (w 0x16fa623c343068a 0x107c4e184ab1186 0x312e2cc86469893 0x1fa57bcaf70ef1) (w 0x17dc1cc405d80ba 0x313e070812a989b 0xdfa628c5f90731 0x31561a78c53830a)) (q (w 0x315e52c830f189d 0x316607f81030e55 0x100403b836f0c8d 0x1406123850098b7) (w 0x29ca31fc4550c7d 0x41462c4a738c46 0x28de3128a3698b3 0x2b2a538c62114e1)))) (q (q (q (w 0x343624acb86c2 0x317608189d68d8b 0x2b6a5ccc1b11731 0x18844564c5f842a) (w 0x297e1c88a5e915b 0x2cb2533c62114cd 0x6bc5bc4b2d832e 0x273631089cc96f3)) (q (w 0x2942504c6211411 0x143c4844a51800a 0x2fde4368bf69213 0x22521bac1b106e9) (w 0x6a461f48958356 0x315e0d98c56987f 0x277a49ac1b11269 0x141c55a49df8a12))) (q (q (w 0x70e0c881c2956b 0x316a39fc5070e7d 0x6c4582407980f2 0x2c3e0048b0e960b) (w 0x1e244ac0051129 0x9042d5407987fe 0x1084042840e98b7 0x1e1c5b04c618742)) (q (w 0x318e2f0877c96c3 0x147a632c5930ef1 0xc4424c6789f6 0x1ec421086e4910b) (w 0x1b24210871298d3 0x30d4120822898d7 0x16c05e4c6d84da 0x238c27a4c6f8452)))))) (q (q (q (q (q (w 0x31ce1d0852098e3 0x27a263ac1090575 0xfbc1ee4c778a66 0x31ee16982fc98f3) (w 0x31f61ca851112f5 0x140ef4c7f8a1a 0x14442e64c81858a 0x85427e4c838a1e)) (q (w 0x1ec41d087da990b 0x75c0e58558990f 0x322e09d8a849913 0x13f2646c0651381) (w 0xef42ad4c8f8ae2 0x4240cd4c918a52 0x325663a800c9927 0x325e3ed85350fcd))) (q (q (w 0x5ba64cc0991695 0x326e04c826f00ca 0x2a8264ec097101d 0x1a41114c9f83a6) (w 0x150a111c5750ae6 0x7540cc4ca19452 0x25c0bb4ca3967e 0x4240858b12994b)) (q (w 0x32a61708618994f 0x32ae36b84230f45 0xbf2656c0e102cd 0x220a657c61905ae) (w 0xfcc2d7435386a6 0x14d43ef4cb18aea 0x345894cb38faa 0x2c00686a4996b)))) (q (q (q (w 0x32e63e78cb7800e 0x14c265dc10b1499 0x42451c4b8b9716 0x32f61e985689473) (w 0x5ba65fc64b02e9 0x8541364cc181de 0x33161e580449987 0xd0a663c40100fd)) (q (w 0x24068833f1792 0x33262b685cc9793 0x2dea665c4ff12f5 0x16843234ccd8c46) (w 0x16842fe86a8999f 0x334e120834099a3 0x33563e785e10fa5 0x3435285e11035))) (q (q (w 0x335666a80070016 0x1c005800d033d 0xae43624cd78a1a 0x336e006819899b3) (w 0x1a3a66ec4bd0e41 0x13ec4b046778cee 0x337e29a86088d1f 0x3386312821d16e9)) (q (w 0xd1c1a2836519b1 0x339604a827299c7 0xa40e88cd905f9 0x33a60eb84fe99cf) (w 0x190a675c2850d39 0x33be2ef8ced8c46 0x33b2678c6250ae9 0xd241a04cf38bfa))))) (q (q (q (q (w 0x33de23b845e99eb 0x26ba5e9cbd319d9 0x188c5e94cf9971e 0x17cc227861a97a7) (w 0x94011830099f7 0xf0c1e0861c99fb 0x340615c860099ff 0x1a5a681c2431869)) (q (w 0x91c2ba4d059146 0x74c66c4d079962 0x1872684c2fd0602 0x11cc3034d0b953e) (w 0xbba4efc9df156a 0x75c5c54d0d81ee 0x335a687c4fd14a2 0xd0a688c3070616))) (q (q (w 0x1baa689c62306c6 0x1baa68ac1090216 0x1c37d800b001a 0x1c3564d178df6) (w 0x34663e3800d0016 0x346e18481cb0601 0x66a68ec21115e9 0x7bc68fc00d000e)) (q (w 0x348618182fd05b2 0x3400580070e65 0x7043b64d238f4e 0x18f42e64d258f52) (w 0x18844524d278c32 0x34a62a3802c914b 0x1e8a695ca430f11 0x70458b4d2d87a6)))) (q (q (q (w 0x6940f08c349a5f 0x6dc100826c9a63 0x1da410487769a67 0x34de30885cc9a6b) (w 0x34e635184b30e6d 0x2c00680070e6d 0x1a8c0c1800e9a77 0x34fe114826e9a7b)) (q (w 0x3a6a0c003004a 0x1ed469d4d438016 0x3400386909a77 0x1f626a2c7c30016) (w 0xbc26a3c77b0382 0x10042d742af855e 0x29c5e481989a93 0xbf401482e1035e))) (q (q (w 0x29e16b82dd05f6 0x4145e4cc2708bd 0xb5c17e8d4b81de 0xffc0b14d4d85ba) (w 0x153438a839902be 0x5a422f8c41136a 0x17d42fb87bf020a 0x3bc05387831a9a)) (q (w 0x6ac3da82fd12ba 0xb8c17082d70bbe 0x22743b740a785ba 0x353e0778d4d814e) (w 0x353c3c181690685 0x353e17082d70c96 0x58c0af807709a5 0x18241da85409aa3))))))) (q (q (q (q (q (q (w 0x1c9a6a9c7bd0c16 0x354c2fa8bf50a8e 0x19743dd87b70d62 0x79c13b827f0382) (w 0x1ed412e826104ea 0xb1c0d787350f66 0x1dbc3ac82dd0bbe 0xac45ae4d53814e)) (q (w 0x11940938c269aab 0xb8c2ef87bd0c16 0x21fa6abcd4f05ba 0x1efc6a982ef04ae) (w 0xd0c1008d570bea 0x192c6a68783126e 0x1dbc3ac82e105ae 0x21436b487f814e))) (q (q (w 0x2e8c6a981230066 0x1e0c49b83430402 0x3dc37b85db0562 0x1dbc6a7887f0f46) (w 0x177c3258759014e 0xb7417182e105ae 0x186c484861c814f 0x2b4021487f891e)) (q (w 0x33409280ad878a 0x192c07f817702e6 0x144c28786169213 0xe841e987d49a9b) (w 0x1f526a7c40f081a 0x97c40387770382 0x355e40487e09aa7 0xa7a6acc1f5053d)))) (q (q (q (w 0x7de05e80b903ee 0x356e18783111a45 0x35765b4886f1945 0x2b4a6afcc35167d) (w 0x6bc4734ad3812e 0x35860eb80a891cf 0x358e12682470179 0x5d26b2c4ab02c9)) (q (w 0x40c0b74d6789b2 0x35ae25f869a9ad3 0x5ca4cac3571329 0x35b609f8b039606) (w 0x1a726b7c04d041d 0x97a25fc4c1097e 0x251a6b7c25b1ade 0x13046b54d7188fa))) (q (q (w 0x76c08383009ad7 0x35d615e83429ae7 0x7226bbc1b7162d 0x30f464841c98032) (w 0x35dc2944d798a52 0x35f61ad8ca09af7 0x35fe304862d0b79 0x24e26c0c13b1075)) (q (w 0x25c0ba4d83825a 0x163e1f5858e9b0b 0x228c6c3c21f04dd 0x21a604888689b13) (w 0x241a6c5cb351715 0x151c30c4d8d827a 0x3646247861a9b1f 0x16326c9c1cf181d))))) (q (q (q (q (w 0x9045be458d8cea 0x131c5f74d9597ea 0x366627a8d9789e2 0x2d426cdc91b125a) (w 0x4ec0b74b518516 0x152c5d84d9d81fe 0x191c4be8a0c9b3f 0xf142e84da18b42)) (q (w 0x10946754da38796 0x48c00f8896884b 0x33ae16c82df024e 0x26da6d2c02515e1) (w 0x19fc32b4da78966 0x36a652c861c8cff 0x36ae188859f0aa6 0x36b651e848509e1))) (q (q (w 0x2fba6d7c45302cd 0x36c627884f3090e 0x34ce58b8d33064d 0x36ce410848b1031) (w 0x21cc4be863b0c2d 0x18842804db58aa2 0x140627986450c92 0x36de0fe8bb10cbd)) (q (w 0x15126dcc4b309d1 0x36ee28f8523075e 0x36f62ca84311311 0x173c43983fd0731) (w 0x37060dc82ea9b7f 0x5ba6e1c47d09c9 0x12c43194dc58102 0x372610483269b8f)))) (q (q (q (w 0x97c17880811981 0x13d426588e29983 0x167c1cc44cb89e6 0x19ec0da85dc9b97) (w 0x4d432c4dcd8cae 0x248c4624dcf826e 0x6d42f285d89ba3 0x173a6e9c6a70342)) (q (w 0x10e42794dd58b26 0x376609b86589baf 0x13c26dfc44f1b7d 0x91c2bc4ddb8c26) (w 0x168c5294ddd8476 0x3022529c5cf0ba2 0x294e5298c098862 0x377e14780750179))) (q (q (w 0x2c4417d8c3517e5 0xb5c4b84bf383ae 0xb643214de197ee 0x36de14a8db69bc7) (w 0x17726f1c2dd1bc5 0x25f44f94de589f6 0x13526f4c5cf1bcf 0x12ac2744deb941a)) (q (w 0x37be27e8d8a9bdb 0x17d42ab83c70c35 0xac1d54df194de 0x259e0fe89669be7) (w 0x1642462c4371189 0xf942c84a139426 0x152421b85d09beb 0xf9435c85909bef)))))) (q (q (q (q (q (w 0x37e660685690cba 0x17026fdc27f06fd 0x23941964dfd8a6a 0x2040db816f025a) (w 0x2396104880704b6 0x1872462c8c5141d 0x37fe186854d0922 0x36ea700c4fb0ad1)) (q (w 0x1702358c65d0d62 0x312447ac46511ea 0xb6417d4dbb883e 0xf4c4604e0385a6) (w 0x38160db8aa09183 0x246c26588e31b2d 0x10bc47184f09237 0x10d4410442f89e6))) (q (q (w 0x131c48184ca9b2f 0x3826186887e9c0f 0x1732705c435102d 0x178439147278e4e) (w 0x383e175877c9c1b 0xdda708c08504b9 0x12c43f34e138486 0x2c0cc83029c2b)) (q (w 0x385e66c800d000e 0x13a423784210f5d 0x11bc4a74e1989ce 0x26ce4d987e29c37) (w 0xd1270ec6591589 0x38861258e1f8482 0x388e24d85530ef1 0x4ba712c38508c5)))) (q (q (q (w 0x6dc12b8e2784e2 0x1862714c2750102 0x12c42524d0b9a16 0x38b614383809c57) (w 0xd7a717c275187d 0xd941a1435f8cee 0x16762ce85788cef 0x227a718c35d0e25)) (q (w 0x154c3934e338742 0x8746724e358536 0x38de52c861a99cb 0x38e6125824317e9) (w 0x167271dc05104c1 0x11bc273459d8432 0x139c23786e29c7b 0x31ac5124e199c32))) (q (q (w 0x31a45124e3f8e42 0x386471f84c30fce 0x1dd42a387789c33 0x39061e580429c7f) (w 0x232c36a841f0dc1 0x391621086dc9c87 0x14ba41fc64b107d 0x33c1614e478a9e)) (q (w 0x113c1e384949c93 0x9ba725c61b0c32 0x393e1088e4d851e 0x363c30e84511a01) (w 0x72c1384d018a8e 0x2c68f4e518526 0x394e53982c29a3f 0x3956289851119d9))))) (q (q (q (q (w 0x395e2fa830f0c35 0x34ea72cc59914b1 0x97a72dc36706c6 0x7b40164e5d8382) (w 0x2abe55783449cbf 0x33ca608c5931821 0x1f7a730cced05ae 0x176a731c7e30b26)) (q (w 0x385a732c4ab116a 0x334a733c309060a 0xbf2669c64b06ce 0x90453a4e679cce) (w 0x2bd253ac64b035e 0x17d41618009044e 0x39a63258a7517d6 0x704735c3a1182d))) (q (q (w 0xd0441f82269cdb 0xa6c2e6483f8c96 0x347c2ba4e6f8aa6 0x2562738c64b19ae) (w 0x13aa4acc64b06ce 0xd9c70f4e73883e 0x395c1614e1f8c96 0x89c2cf800914b2)) (q (w 0x144432583451cd2 0x291c3dc4e699c3e 0xd9c4ac8e1f0c8e 0xd9c66749598c96) (w 0x39ba73bc64b1ceb 0x387c6794e6f9b56 0x192c0d7836719e7 0x182c45b84e69c3f)))) (q (q (q (w 0x9fc4ad4e798c96 0x2c0cc82fa92b7 0x33cc3624e7b800e 0x33ce3258e550686) (w 0xe541cb84d5104d 0xd9c6794e7d8c96 0x1a4473586ac99e7 0x33ce0d48cf29cd7)) (q (w 0x3aa73fc64b135d 0x1b92740c0cd08b2 0x11644334e838962 0x38863258e209d0b) (w 0x1f92743c3f70879 0x2322744c71f06ba 0xd1a464c64b06c2 0x2b12745c6c51a3e))) (q (q (w 0x168469d4e8d8d36 0x39fa747c7b51b56 0x10c426a4e918432 0x168473b84550b9e) (w 0x39de14c864b0d52 0x399a749c4150d35 0x10142504e9599a6 0xa6c43583009d2f)) (q (w 0x3364733486b8612 0x974009825e9d33 0xdfc275834b1c5a 0x215c1be401384fa) (w 0x1e240db8c729d37 0x395c29985471542 0x2ec274ec30d0c3a 0xdb46674e9f8d16)))))))) (q (q (q (q (q (q (q (w 0x3a860998712999f 0x2962751ca591cad 0x12b440f4ea58862 0x142c28386069d4f) (w 0x3a3c3b38d3a9d53 0x3ab62a3861c9d57 0x3abe3ea8a370d21 0x139a758c20104c1)) (q (w 0x20bc3bc87771822 0x18cc1f489d09823 0x334c68f49d18c5e 0x1b12759c64b0682) (w 0x3ace72a8eb314ea 0x39c275ac30f19ad 0x3ade2c98dd50532 0x192c7598aa31ce1))) (q (q (w 0x3ace75986469547 0x39545318e571545 0x3aee03b80b89d73 0x29fa75ec2170689) (w 0x1d40b24a7f8c96 0x388410c85749d7f 0x114c4334ec18c96 0x344a433c1290246)) (q (w 0x3af2761c00b19b2 0x69275ec64b06ca 0x11bc48e4ec581b6 0x29cc3258eb29d8f) (w 0x1c0068d429d67 0xd8c1b38e8a9a87 0xb5c3624e8b8c96 0xc0400f88669d93)))) (q (q (q (w 0x1a424c5c1071316 0x3466b800b1a52 0x3aec62b4ecb800e 0x186a75dc1a70066) (w 0x315c52c803f189a 0x27a614c89e8989b 0x313262bc0e30731 0x384187815f00ee)) (q (w 0x283452c8bfa9d9b 0x6c406d8aef09a2 0x1912767c07506da 0x17d41b58c4d09a2) (w 0x3afa768c64b061e 0x154430e4ebf86da 0x1872769ca590732 0x29640954ed58aa6))) (q (q (w 0x340b0803d00ee 0x1b144ae4ed781b6 0xc344368dff0aaa 0x3b6607081228aab) (w 0xf2c4ae82f90251 0x186c2f983991bfe 0xc344368a590c3a 0x192c2688b468797)) (q (w 0xf2c5504dff86da 0xc340d781a91bfe 0x186c2aa875e8797 0x21b452c8e570c3a) (w 0x7cc5504555861a 0x1c0cc475f8c3a 0x21b43af8aa10016 0x39ee3628e7a9db7))))) (q (q (q (q (w 0x1cc0b08117163d 0x3b6c73d894d0346 0x1ce268830d10da 0xc0458fc1f10245) (w 0x1cc06d8101001a 0x3841b5816280e7 0x1c00f8ed89dbb 0x3b7e083894d0602)) (q (w 0x1ca770c1f10601 0x2a82039c30d10da 0x294c244861d0d16 0x3b8e186886d035e) (w 0x3b963c88e1b0f1d 0x3872773c06f016d 0x387613f87c90f3a 0x3422774c3111a3d))) (q (q (w 0x28ba775ce990612 0x368473b4a2f8a66 0xc245444e778c96 0x37dc6e588c49513) (w 0x3840934dcb8c96 0x1f3c5448cb7060a 0x1d401e8d229ddb 0x2aba777c0bd017e)) (q (w 0x2abe325834906f2 0x17f2778c0a71a75 0x1292779c643014e 0x22de32585db116e) (w 0x35cc2a38ee30e4d 0x27a47784ee3861a 0x3bc62a38a6312de 0x34ea77ac597049d)))) (q (q (q (w 0x39bc72b8e5b1cee 0x37fc1cc4ef78f6a 0x3bee1ee85789df3 0x3bf60fe81ef0a51) (w 0x39bc7478de71d55 0x379e3da864b1cae 0x1a362a38a570d19 0xbb2747c18510b1)) (q (w 0x5bc1a180ef0546 0xbaa77fc13f1d57 0x8041a08f018546 0x35f2781c64b04b6) (w 0x235c21385bd06ae 0x1cca6bec8d90b02 0x28dc0b78f058206 0x1c4a783cbdb027e))) (q (q (w 0x40c0c2816f027e 0x21d420983ab09d2 0x13e42b2857f1312 0x1eb42a385290a5e) (w 0x7040dc87a91afa 0x20478181b704b2 0x35f63d287310c06 0x35f43898f070f55)) (q (w 0x4e26bece8f0102 0xb0a32ac6550cda 0x1f1c09f83431d9a 0x2f6c32586df0e3a) (w 0x19b674784b11402 0xfcc783c14707b9 0x80427c83450afa 0x7041d0825b0a46)))))) (q (q (q (q (q (w 0x35a47574f098c96 0x3abe5ed871b027e 0x33040cf81b71715 0xd0c0b782a30206) (w 0x2f6c325813f146e 0x88408186a29e17 0x38ac096834502de 0x15747848eaf1e16)) (q (w 0x3a3c6be80850cda 0x12c40408bdb0c96 0x35f62588a008cdb 0x14a41cd87eb1099) (w 0x15a43ed84f90a62 0x3c0c0db82590382 0x6141c04f0d87a6 0x1f6c78587231e1f))) (q (q (w 0x1ec478687e11e12 0x1db2336c0810cda 0x5ba786c77d1afa 0x3c4609f8a3718b2) (w 0x1ddc7888e8f0e19 0x204336877d1e1a 0x134c1fb80b88cdb 0x57c0b280e30226)) (q (w 0x5bc081872f00de 0x1c3c7158d9d025a 0x1e440428e8f0da2 0x204097866d0f02) (w 0x192c77f87128cdb 0x3c4e07782ec9e1b 0x1c72755c64b1d55 0x4fc49c8f1587a6)))) (q (q (q (w 0x3a3c7868eab025a 0x11bc706860a9273 0x3c247578f0b0e42 0x3a3c78689390aba) (w 0x35f43bb49398102 0x2043b6870d1e22 0x1c8a49cc9391d1e 0x1df41c081851dfe)) (q (w 0x24e6040864b1272 0x24e43c88ec70f1d 0x128a336c12f0cda 0xd12251c4e9080a) (w 0x3c5438949399302 0x97410089389c1b 0x1c3249cc4b10c96 0x24e40974eab9e22))) (q (q (w 0x4fc55749398cda 0xe040c2837b0e46 0x24e6336812f1272 0x195407c80c905d9) (w 0x97c0df8e2b00a2 0x1da43c88e8f04ba 0x19b449c872d0efe 0x192c576466d825e)) (q (w 0x118420384e49273 0x396472b44078956 0xc4444a4aed9806 0x1b22747cd1f1cb3) (w 0x22da757c185031a 0x5bc1748ec7825a 0x2e2c1cd802b08c6 0x6dc0e087a90a62))))) (q (q (q (q (w 0x128a77fc4fd1e06 0x128e38e81850966 0x128c784c3d30951 0xb0a786c12d027e) (w 0x3c341a18e691806 0x192c0408bdb1dfe 0xff424484d49cd3 0x4fc6018e5714e6)) (q (w 0x3bfe32583451cfe 0x66a734ce6904b9 0x88409f8aed1d1e 0x2bb41614e8f8432) (w 0x39543258e8f0686 0x4fc72c4e8f97b6 0x40c576816f1a3e 0x28346254e598432))) (q (q (w 0x312e248864b14b2 0x80473488af1d1d 0x1c4a734c12f1dfe 0x11bc3054e8f9e1e) (w 0x191439085df1e23 0xf4c25384ab0966 0x128e747864b0946 0xe02787cf0f0e39)) (q (w 0xf4c20684a709c2 0x4fc7878e8f0946 0x3c4c0b744a3825a 0x1f62787c0811d1f) (w 0x3c3c12e4f1598c2 0xd0c1a282a30402 0xe62251c64b0946 0x67c1fe844f0076)))) (q (q (q (w 0x33b432281270246 0xb5449b8b8f1272 0x2bd473f8169028e 0x39543258341068a) (w 0x3c3e56787208077 0x11bc45b82e908bd 0x4b409f8f0f04b6 0x3c5e08181a69e1f)) (q (w 0x3c3c1a1816f0586 0x884100864b17b6 0x3982787c4a30076 0x22bc7874e618c96) (w 0x39a4251803b0402 0x12ac72944a3825e 0x1ddc7868a010686 0x1caa457c76d0c96))) (q (q (w 0x2f6c45782211cb2 0x3bfc100825d0102 0x22be09784a31caa 0x4b409f8baf094d) (w 0x191c0778406975f 0x159c040857f02de 0x2ebc1a2820104ba 0x101e3b6864b07a6)) (q (w 0x9740c280811d55 0xec1008c491822 0x22bc41784070eee 0x4bc32584a30eda) (w 0x2d846d585aa880f 0x5942fa824d0802 0x2eb409686450c8e 0xf4c50084a90956))))))) (q (q (q (q (q (q (w 0x10063c3864b0f16 0x15fc2c9895b0f19 0x175c4bf84a08947 0x190c32385df0956) (w 0x22be32584010946 0x182c2ef8a470c89 0x25fe3c0864b0f16 0x182c2ef84a30c85)) (q (w 0x11bc4bf8a478c96 0x101c3c088af0f1e 0x24e2203c12f0cda 0x399a336c98b033e) (w 0x2ebe39d819d034a 0x192c1a28b3d02dd 0x4fc5d084a4967b 0x41459e4c11825a))) (q (q (w 0x3a543234c119822 0x22dc25282a30956 0x4b46d5ce550c96 0x4146088b3d1ca7) (w 0xce43364b3d825e 0xbf4438813f028e 0x35f43c0466d820a 0x101c59e87910f16)) (q (w 0x1e3c237897e9823 0x2cf43c08c110802 0x4b4715497f880e 0x304612f808102de) (w 0x4141868301036e 0x25045b04e2b8f22 0x1e342098309060a 0x270c27286d10602)))) (q (q (q (w 0x3044237818d036e 0x12c4715878f1dca 0x25063c081050f22 0x191c2bc849111b9) (w 0x1e3410084a31d3a 0x1e1c3258dbb04b6 0xc3418081b7061a 0x1e3c52387808947)) (q (w 0x414251878f08de 0x2cf44bf89410f02 0x1912203c12f080e 0x192c25584df119a) (w 0x237620c8dc28947 0x2506306892f09c9 0x11bc4bfce790946 0x2cf61888ed4948f))) (q (q (w 0x1eb26ddc59512f1 0x1f943ee8dc39afa 0x27e42ee4e2b84fe 0x1ea425284fb025a) (w 0x1eac25884fd1a52 0x27e661f864b0f62 0x104c2bf893d09d1 0x24f613a85d10b9a)) (q (w 0x1b0272cc1c118e5 0xd02734ce59125e 0x17345be824114ea 0x12c43ed4a758c96) (w 0x14cc72c87d51402 0x30fc27e8d2914ea 0x1df274ac27513f2 0x3a543bb8e9d9afa))))) (q (q (q (q (w 0x27e6715827513f2 0xf4c50084ab1675 0x192c3ee87ad1677 0x356c67d8ed29d2b) (w 0x39bc73b884f1d66 0x346267dce550daa 0x39bc73b884f1d46 0x2cea751ce550dbe)) (q (w 0x3a5467d8ea30c96 0x9d44fc8eff0402 0x27e6097827d04fe 0x39a459dc5470f11) (w 0x22bc3c884b1127a 0x1da43c687810f16 0x101c13f827513f2 0x234449e48af825e))) (q (q (w 0x33ee258846f13f3 0x1f7a74ac7b10f5e 0x25aa755c7e119f6 0x267e29985cd133e) (w 0x1f9a759c46f0c19 0x29d42998eb31afa 0x38ac74a82751d56 0x1dec25889f894eb)) (q (w 0x38824fcc77d105e 0x1c7c6768bd3027e 0x39e430581850bbe 0x4925e9c7e308de) (w 0x159a6bec44f08ae 0x22dc2bf812d0ffe 0x39dc41f82a31cc2 0x1ebc3ef86e307a6)))) (q (q (q (w 0x1ffe72a864b148e 0x9d4417897f0ef5 0x9d43ff8bd2907f 0x4bc53a827d04fe) (w 0x291c67d87908fff 0x22bc3ff878d0f1e 0x4bc203827f04ea 0x148e1d085228fff)) (q (w 0x38720f4ca5703d1 0xbb42f480fb01f2 0x4b41a182a30bb6 0x12c448f84a507aa) (w 0x1de43f287ad0e8a 0x27aa2f4c27f0c96 0x15fc2cb862f1ab6 0x70428f84f912f6))) (q (q (w 0x296429985470f52 0x1b542588dbb127a 0x320c13e864b0f62 0x3c1c59548af84ea) (w 0x192c10c8597068a 0x1b747658dbb12ff 0x27ae64185470aa6 0x66c59e830f000d)) (q (w 0xfe46418a590e4e 0x24f253ac5cd0ba2 0x88453a4bd38962 0x2041e68bdb0afa) (w 0x104c2cb8b4f0816 0x13fc29985d10b9a 0x192c28a83a11cb2 0x255a457c8af04ea)))))) (q (q (q (q (q (w 0x4b433d8343036a 0x12c416384a5157a 0x21344f587c10e7a 0x9fc13a864b0a8e) (w 0x3ad24f5c55d04fa 0x2964393896b167a 0x17342e883f91906 0x2f4c37287db086e)) (q (w 0x27ac2e885cd0b2e 0x17a413e8275115e 0x1064233869a915f 0x2d3c5628a43082a) (w 0x148424d8257058e 0x151c2a983a112fe 0x36ec5e985331c7e 0x1dac367876d0efa))) (q (q (w 0x9d445787710e52 0x17a62f4827d04fe 0x23742728e931589 0x11bc30585ed0bd6) (w 0x1d143e4879d0962 0x9fc3f287e30f5a 0x396475987d8915f 0x321c237845c92ff)) (q (w 0x25fc2998bd30fce 0x6d433d8abc93d7 0x86468f85dd058e 0x4b41a183450546) (w 0x1f343a484b1094a 0x14cc2a58eb30fce 0x9d4641855d0c96 0xe747464a758a2a)))) (q (q (q (w 0x139422e85e5095e 0x1f9c23788910c16 0x104c3a687d10f42 0x27ac53a85d117a6) (w 0x22bc74a89f904ea 0x1ffc09784070bd2 0x395c774861c8bd3 0x290c72c84650a66)) (q (w 0x153c5768aa294eb 0x33bc2eb4e1d9caa 0x387429384f90ada 0x3ae4232845d0736) (w 0x1de43d68a750fae 0x347a53ac2191caa 0x2ec42c985531806 0x395477f821914ea))) (q (q (w 0x70429487d694eb 0xa8c2b682eb036e 0x14cc09f8343068a 0x6147598ced0e3e) (w 0x192c3058e790bbe 0x24c0b74cef88de 0x1f8a715c1031c3b 0x9fc53a877919de)) (q (w 0xf0c4f94a7584ea 0x33be5d88dd50b26 0x192c2f48e5514ea 0x1ffc2038275025e) (w 0x396459d878e8bd3 0x1e345e985331d66 0x33bc3c84a7584fe 0x1da43c6878114ea))))) (q (q (q (q (w 0x192c3ff85e90f0e 0x4bc203827f04ea 0xafc049819a8bd3 0xd0c1a2893f02de) (w 0x12c43ffc4a5025a 0x192c3c688d30fca 0x5ba59dc10504fe 0x77c4c58cfd027e)) (q (w 0x30fc17e83011a02 0x2b5a73bc105061a 0x1f7a56bc7af08de 0x2b5c5008e939d66) (w 0x2b5e5e984b10a66 0x29fc4a280751c2d 0x21dc09687db02ca 0x28042548a430956))) (q (q (w 0x1f843f383d308de 0x320c56b86e50f62 0x9d473b84fd04ea 0x1a6476f4a7f820a) (w 0x77c4c58cfd003e 0xc3461f8ee30602 0x33ec3c7498b9906 0x1b443c8898b15af)) (q (w 0x41413e827514fe 0x4bc20385e91676 0x29fe04082609317 0xd140b781b70402) (w 0x192c186866d0602 0x1ffc3714eb5820a 0x14cc75981050c96 0x3a623ffc4b117a6)))) (q (q (q (w 0x23444f4852f03a6 0x11bc22e839b190e 0x4143ff86e50fce 0x3ad413e82751906) (w 0x186c22c81268fff 0x3ad61868a591da6 0x1b443c88dbb15ae 0x2cec641898b0ffe)) (q (w 0x101c13e8275020a 0x1a7a3ffc5e9025e 0x5bc49f82bf0126 0x234c6d5812d0686) (w 0x41413f864b0f1a 0x1b547328a009317 0x213c75a4ad78c96 0xbf41518ad71677))) (q (q (w 0x3996641830d1d46 0x1b7c56b89fb1b55 0x334411349fb8c96 0xd0c1a2893f0572) (w 0x39944fd8dab025a 0x41413e82750c96 0x1004523878e93f7 0x262c13a89fb0f02)) (q (w 0x4bc20385e90ffe 0x1ffc4c58c8319de 0x9d4097864b0bd2 0x16043d64401880e) (w 0x23cc66044078f56 0xdea2f4c64b04b6 0x335c49c47ff8692 0x262e0c6837e91e7)))))))))) (q (q (q (q (q (w 0x24c3f78ed70345 0xc4405b80c1011e 0x27ee52c8077007a 0x246256bc7ef02c1) (w 0x370c3ee8e7113f6 0x15fc09f836506c2 0x177c0c286350e3e 0x1f942588dc706fa)) (q (w 0x9d413f88d30f96 0x33061a4812f0ffe 0x36ae38983611a45 0x370e24d8e591d95) (w 0x23ca732ce590e35 0x1c4a479cd1f0016 0x14cc0c2870d1cca 0x92c2e68bf506fa))) (q (q (w 0x36aa738c34906ca 0x2f4c29985531b86 0x39c4641814b06c2 0x39943864ea384ea) (w 0x61429985471b56 0xddc1be893d0356 0xd247388ea31742 0x61451f4dab84ea)) (q (w 0x2e843918e718b9e 0x2cf2751c3650496 0x4fc1b0874f13f6 0x6141be49fb9906) (w 0x27ec76ac7231d73 0xd246d586e51d46 0x4bc3ff827d04ea 0x22bc3ff49fb9982)))) (q (q (q (w 0x36ae23787209983 0x104c274818509ca 0x3b5e1b2824b0b9e 0x3acc4f5854b196d) (w 0xd8429982751906 0x13a427281851b56 0x2f4c2bf85cf0826 0x27e474a86351dae)) (q (w 0x36ae13a83490962 0x4fc27c856d15fd 0x1c8c5be85cd12d6 0xdf475981850a66) (w 0x192c75189eb1bee 0x1ec43be82750692 0x36ac13e86e50fce 0x4bc4fd8cc10ffe))) (q (q (w 0x29d41bd49fb8802 0x27ec3b487810f22 0x27ee2008349025e 0x3428a81c11cd5) (w 0x3b2c479800b000e 0x9fc75c871e94eb 0x348c73786d495ff 0x29d653a849a9983)) (q (w 0x349e2a983111a4d 0x320c13e8cc114ea 0x3ae43894cc184ea 0x1c00686a29b57) (w 0x11bc4a04e6b8016 0x159c12a840c9d47 0x1c742bf8ee387a6 0x182c2ef89b10c82))))) (q (q (q (w 0x3a8c25584e10c96 0x9d4390846f06fa 0x15c6634dab9b56 0x28fc2e780c1017e) (w 0x11bc65b86e3007a 0x36ac0c284b309ce 0x9d413e8c8306ce 0x33041a4836306d2)) (q (w 0xda41b387ff15fe 0x28fe1a4812f06c6 0x23d620f88f51385 0xd241b68c530e1d) (w 0x1c3c5d68a0295ff 0x1c3c5d68e709407 0x395c5b0836d0496 0x314e3c38d2714b2))) (q (w 0x26c42bf8ee30f15 0x192c30585df0c82 0x3a8c255837d09c2 0x213c629878f08de) (w 0x9fc13e878d0da2 0x28fc3c087ff04ea 0x27ec2008349025e 0x13f7)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(9,16617317539131242298975953810891087886),(22,8560329705972183711912),(24,1008923428546740368),(29,626468692498399414983928922265),(46,918845935957803149),(51,1126029114626760843),(57,42041886194300911656455527591360807065),(60,76473782386002340349091981),(83,9039913525041905909856),(84,130303873360038),(86,941344690694856838),(151,1425454),(204,91819019944070),(205,94018043199622),(206,98416089710726),(207,124804368777350),(208,14905419600110310195234),(209,92918531571846),(210,95117554827398),(211,99515601338502),(218,194620672491619),(225,2089335797133173826439968242941962),(227,10846928735012546469894),(228,10847144907794660253719),(230,792729753027223687),(238,819750800968704134),(239,1035923583082487942),(240,1035927981128999046),(241,1035927981531652230),(244,9187523510829667762350),(251,72543223806133316550246540),(261,2170465435547780508135207559380998),(262,2028384577127457100133599765872650),(263,10994736881380184383498),(273,75566571647587284057178284),(274,1053944579064430763),(275,1053937981860438154),(276,1053944578930204810),(280,508960090381475872),(281,8892393620597372199057),(317,544997684566941737),(322,15089945614031377539106),(326,2271877479334687806636249575604240),(343,265742617134940179),(347,14757656497436332810258),(349,828762948898046099),(352,102266796671155),(353,100067639189650),(354,102266662445202),(383,9335178535360200933549),(395,136351858475160),(396,3154378769),(425,563016480049291293),(431,2515266397298923014271456770277404),(441,138551150198940),(442,9335151509361906786461),(453,14794739153262386675778),(466,463914747386011655),(468,1468229559522017352),(475,70729023428980979902275750),(478,127008761258150),(485,5132066191267914193200951713833113),(497,51132592922694),(505,1126029114627170474),(512,67708073993048505969287226),(513,436899747296043079),(515,1080992561818869838),(530,18777373921608059924081185396179214370),(535,9187505493132355272849),(537,76473450479742294387597524),(587,136354476007576),(589,819754099772031030),(593,76472786185225426669641761),(607,123315045737123898500644930),(613,9187505493132355174557),(630,8597223194669492920470),(631,72846193360510996046348500),(635,1121530462130856089),(638,1917155),(639,1884387),(640,76473561115165242275889329),(657,56631426146342),(672,13282160193960348811304),(673,13282196222757367775272),(674,13282196226605859799080),(682,76473745488008943632744601),(683,1080992019110232232),(684,74962293209726508034556072),(685,1117024664621220008),(687,68727262240860),(701,117269494126185788209430562),(709,13429788193594314407980),(710,2271899778577775211286597128749090),(711,2515288693821595332952751874785324),(712,13429788193594314162220),(718,9224430495480707244205),(723,1135039063399416012),(724,1135039063399415980),(725,1080994218401956012),(726,76171219020335037466517712),(727,1135039063399170220),(732,544997683829080096),(737,130307766091985),(739,14942407690241203339330),(756,67404514219383726268604454),(760,13724936103172250435636),(765,138555110105300),(766,9224489064268377325748),(767,136355885252788),(768,138554908508340),(778,131957033476281),(799,16443482301),(807,14351864145614343323654),(808,8389599282),(809,14499438098204019736582),(810,163425615864559321056148537350),(811,14315123789751604543522),(812,14942159955973048975366),(813,15089733908562725388294),(814,15089887040847405711394),(815,1053944579802652841),(818,3350799),(821,3350807),(822,71032619992490636144238745),(823,3350811),(824,3318049),(825,14499591230488700059682),(826,14647165183078376472610),(827,9224214307853240082586),(828,14499591248083033849922),(829,3187043),(830,8228094636420488282251),(831,10884029392041627942946),(833,623997044287575777868986876104),(834,127008761233513),(836,3350827),(837,9187564044322335940742),(838,9187564043226314031257),(839,544997684500291654),(840,1035908187906162790),(841,75264524660127665212891353),(842,3187015),(843,1058448728514674830),(844,6494033123002691993736),(845,14942313105852063088706),(846,15052993570294320398402),(847,1080944184179867760),(849,702641815480746012),(850,1116972981198831736),(852,9335178535360469106861),(854,1053922586415644778),(856,19940691821695221934719340174572306466),(859,2271899778577775247328590166507564),(861,65289816507438526236926088),(864,58830784954447),(865,68723436568605),(866,1026919683100868776),(869,1663002),(870,9335178522158275690528),(885,684627416971264024),(900,1085489020191482032),(901,14899396635),(914,3691397139),(915,623997044324478273213512941740),(917,819735405792378934),(919,837749804301860922),(921,80273610948686),(923,1008886590141939808),(925,125903880405126),(927,2454431560583041301546289728946210),(929,819738705199775887),(931,1053937981860438171),(933,75566497644411818020651146),(935,1135006073687965820),(937,14564253847),(941,75566534713553545852207242),(942,1675407239156613204),(943,75263602102221206694822057),(944,9335178535360066453677),(945,9529679895),(947,1085497266528428177),(1012,95667176218673),(1013,508960089509019718),(1014,6980165667),(1015,125359158403281),(1016,13282196222757367775281),(1017,9150621011627119288416),(1018,9298244509318174605513),(1019,544999334170386520),(1020,100617260703894),(1021,74962256293719262832951494),(1022,463901001410535466),(1023,1548336),(1024,7583686688),(1025,1080949679992873053),(1026,1080949679992578107),(1027,481917598943272974),(1028,8389091376),(1029,109962371203209),(1030,1139548161054187691),(1031,15100723342),(1032,1139543212648366288),(1033,1044962122311065775),(1034,9335178533710799323338),(1035,1013431975909335193),(1036,1085491220154351817),(1037,1134987379708313724),(1038,837755852756664378),(1039,2028448957264014187371642338213922),(1040,1139536065151606984),(1041,1040432131049119914),(1042,7822338331537795268742),(1043,139105000005852),(1044,792729753295634571),(1045,1040432131183337622),(1046,32439284318230),(1047,1117015865104736310),(1048,14315123807345938333762),(1049,139105000005820),(1050,2048225),(1051,16980361403),(1052,122057535996043),(1053,122056126701715),(1054,122058341294227),(1055,42041866001034477104394382601320054833),(1056,16643948645),(1057,67706745750898610778406958),(1058,999895334879674507),(1059,999901933358727307),(1060,32989308706842),(1061,68010231755555856700014646),(1062,9298280537558256320614),(1063,1139543210634641553),(1064,1085494517078286505),(1065,1044962120432017583),(1066,1040432130981970062),(1067,138548934582331),(1068,68722698223645),(1069,1035930179346415677),(1070,1466484),(1071,1135035759427665981),(1072,544997684231585830),(1073,121508115734677),(1074,1053965465020031072),(1075,6789208049230590165128),(1076,842269899086766219),(1077,72845455301567721759752337),(1078,16711983288),(1079,102816686727315),(1080,842274297670213779),(1081,132505715417264),(1082,132506990485703),(1083,138553498763357),(1084,1126029113016426669),(1085,1135039063399211180),(1086,792727552393306248),(1087,136904298659993),(1088,136351858475181),(1089,68727597662268),(1090,102265051635847),(1091,833263249520951440),(1092,1135037413930401964),(1093,1126002723596443802),(1094,2028448957264014187361744988487686),(1095,2028404384168011861222355525255174),(1096,8120893525),(1097,481917598876090382),(1098,828755250638954631),(1099,977373487780929670),(1100,68727597391927),(1101,8633913992245169733770),(1102,3959873558),(1103,463924642386993199),(1104,8892393616199057277072),(1105,1126029114626662539),(1106,1139543212648317098),(1107,3959685149),(1108,1058448728581857422),(1109,1139548159443116093),(1110,1139543212648267957),(1111,9298276037805107191855),(1112,6577152055),(1113,136355885293748),(1114,1139548159443697781),(1115,1139533313888108570),(1116,1139548160517701813),(1117,103915594293390),(1118,96218677321870),(1119,8633913992245169840270),(1120,486447588930183215),(1121,1139548159443697773),(1122,5132068672590003842837173687787665),(1123,95664424280114),(1124,9039909001651069100186),(1125,131947905556497),(1126,16442663000),(1127,138546586230862),(1128,15637356632),(1129,131953073455153),(1130,131951059410991),(1131,563012083009683516),(1132,563012083009585200),(1133,122057267462283),(1134,544988887400439881),(1135,1080963428250878096),(1136,851282596235452572),(1137,1121521666642092236),(1138,6752183929749633368111),(1139,136351858401432),(1140,9298280537015480680660),(1141,122058140213395),(1142,122058072965267),(1143,8121122841),(1144,8389599257),(1145,8670996657966157234344),(1146,75262421181789881621930032),(1147,75264635363109006095352008),(1148,129204361674891),(1149,842270998464250006),(1150,8486326530506415587462),(1151,8486502173640662081670),(1152,16616688732438838669006218255830958086),(1153,1085492869623087313),(1154,1135044010866049236),(1155,122056126636171),(1156,75868065115602514605138054),(1157,1117016417545855128),(1158,136905573728361),(1159,123709958095049),(1160,1139548160517677269),(1161,14564253830),(1162,508960090112655377),(1163,123707608735891),(1164,136905573990569),(1165,9187505493132354756753),(1166,8389599320),(1167,8389402698),(1168,247613398214211335395356065798),(1169,127007620407462),(1170,58830449360955),(1171,563012083009732682),(1172,7674741834561635860620),(1173,1121528813870252208),(1174,1026944424662892697),(1175,132502963167313),(1176,1085481867526471712),(1177,69823878608786598065922194),(1178,8892375597952793968813),(1179,1126034609567867050),(1180,1058470172212674698),(1181,900821639964467334),(1182,8892375547367540883505),(1183,84672462856331),(1184,8892123343589384880216),(1185,508966138500882511),(1186,1085494518957400233),(1187,436897547668758560),(1188,563003285641101341),(1189,6510010393),(1190,100616656593031),(1191,68725987016736),(1192,9187577559523492823249),(1193,3691397145),(1194,53332488683545),(1195,1466466),(1196,626465367952390963455610060879),(1197,508966138030972975),(1198,8486331036855090659496),(1199,1067476821644869837),(1200,544997684231815238),(1201,824256049930616982),(1202,1121523315976634537),(1203,1040455771153162409),(1204,1121523315976364201),(1205,127558852821192),(1206,127007015641187),(1207,1121530463808970968),(1208,623997044287575777866839130279),(1209,124801549918278),(1210,5132068675008003069529822743593160),(1211,9224218816399394660499),(1212,1085497266327126161),(1213,1126029664987136204),(1214,132506990485680),(1215,74961886786808608088055855),(1216,1269852),(1217,123709958037712),(1218,900817241917956230),(1219,508963389251903562),(1220,1121528814205984976),(1221,53330340872209),(1222,15101264077),(1223,123705394077835),(1224,1126003273486450845),(1225,563012082808250445),(1226,15089999657227509891106),(1227,2028448958170856148560897942634506),(1228,999920074092609675),(1229,124806851911818),(1230,164715443065075300034506961113725666656290),(1231,72846303928360151267745866),(1232,67103500510853794400239756),(1233,262474119589653374185372729350),(1234,1053937981860438159),(1235,123616539322239865447612450),(1236,75264524642039040540377120),(1237,76473708734157127096631496),(1238,15101264080),(1239,9224218816401273946282),(1240,1139544862318485724),(1241,9150521906047507890285),(1242,68727261847581),(1243,6174498845),(1244,15101296856),(1245,8389599261),(1246,9224435015574619922637),(1247,5906030617),(1248,792729753094414482),(1249,508960090381549647),(1250,247613398214211334845600251910),(1251,30226244899195719585644562),(1252,2007138),(1253,2007267),(1254,9335169526511544565977),(1255,9335178533710799323340),(1256,20771540470983943131799324541116284994),(1257,14462751814677760114728),(1258,2271889873848535090615370251567138),(1259,122055858200711),(1260,138003810582744),(1261,14899331095),(1262,1269834),(1263,20771641892937597656624166709823340578),(1264,1008927826257715356),(1265,48383813828615),(1266,12013437026),(1267,1121528813870399688),(1268,1085496718383227025),(1269,5111781311225973066398969715105839),(1270,68723436552224),(1271,8389091357),(1272,819750800968704143),(1273,76473782525637020488368316),(1274,9335178537559492624589),(1275,123709823844560),(1276,623996742092987315464593391665),(1277,67708073966026908205064250),(1278,117570471157442691406618630),(1279,1859700),(1280,7181402191),(1281,8264979100320987283514),(1282,1085494518957547718),(1283,1012659133566734209357168435218),(1284,9335137998015148269772),(1285,1548320),(1286,1139536064882999453),(1287,76473782525637019884290205),(1288,1450016),(1289,2515296122368525333366585419956258),(1290,1085495067505270953),(1291,9335178537559157080281),(1292,136354476007629),(1293,6510051353),(1294,563013732679901276),(1295,15772401851),(1296,1085434036556013600),(1297,128658431598790),(1298,66526963695648),(1299,222108463186019),(1300,13318999609771288756258),(1301,563016481458970716),(1302,626473226376046830916977508490),(1303,132506989699153),(1304,75564763627951440673325202),(1305,9224214310052061986962),(1306,1139543212648243401),(1307,1058449279075721355),(1308,101167351947411),(1309,247613398214211335397839224850),(1310,8892357587953002447060),(1312,68727060521001),(1313,6912933967),(1314,14563647609),(1315,76473450425674906112827489),(1316,14899429391),(1317,9335178535360469369037),(1318,837770147146154130),(1319,8523233532199885226119),(1320,127006076756103),(1321,75264524628591469214933137),(1322,68725986992208),(1323,127558852821209),(1324,1121521666105114777),(1325,9298280537015480721624),(1326,76171514199764864455123160),(1327,1135044011470029001),(1328,74962256293719262833090758),(1329,1121523315305160857),(1330,100067437764751),(1331,1139539913106604205),(1332,16980467934),(1333,8389091360),(1334,1121530463204597941),(1335,1139547610493149365),(1336,1139539913106481325),(1337,1139547609687875765),(1338,338961285071569296103060876505377711710255),(1339,9298280534815652061385),(1340,842273746773524627),(1341,1121523865061089449),(1342,1139539913106366621),(1343,78618235846694),(1344,138554908508349),(1345,1121523315305275561),(1346,122058072866963),(1347,9335174030111171870889),(1348,7969817691493336531089),(1349,9335174022963675250896),(1350,1139547609419415733),(1351,9335178538107838890165),(1352,70428415436174596618125454),(1353,626473226929705890196754301137),(1354,9335079445722031653064),(1355,72846340947973834312122568),(1356,9187582063123053093072),(1357,626473226929692370600772370637),(1358,9335178535356912246957),(1359,138554908549300),(1360,837770698043064486),(1361,5132031530459336558658141080158376),(1362,8670816494189987397805),(1363,122058072858766),(1364,124801549918246),(1365,6973711533054597242934),(1366,819741454247182390),(1367,67404514219387024736264206),(1368,9224430485583491883162),(1369,94018647244934),(1370,2535600816102142132265419658395682),(1371,9224430485583491711115),(1372,1116992771535577142),(1373,8389042208),(1374,14315123789751940145186),(1375,1026944424931295389),(1376,6510280733),(1377,3959857184),(1378,14905419600110645796898),(1379,9224223320000834125978),(1380,1126002723327918234),(1381,990894734506696851),(1382,6715258910908740976686),(1383,6509797402),(1384,792729752825897095),(1385,132502896590993),(1386,1058449279075868826),(1387,68916778546300497022845068),(1388,72846377854976078946623630),(1389,1085463729074946190),(1390,8486322025257252274310),(1391,9335178535359059763379),(1392,1139540462862303419),(1393,1085463728604979342),(1394,1044962122311000233),(1395,8892389111500186714283),(1396,123707608768654),(1397,842273196279382070),(1398,76473745627645271965343897),(1399,990895282651816076),(1400,1049465169229701254),(1401,1040428282691272873),(1402,1126003273486385299),(1403,1080963972637270070),(1404,66498447057536491931697290),(1405,130299309342762),(1406,134702389682322),(1407,76471531797649802467426352),(1408,75566534605449557709553712),(1409,1126021965251305626),(1410,9150670557827942441133),(1411,1008921229120831632),(1412,1135011021960085660),(1413,1135011021960126620),(1414,98416425255046),(1415,9224214310052397531275),(1416,1040432681274695830),(1417,788210208669253766),(1418,8523413684433464967302),(1419,3959873574),(1420,32438814482449),(1421,9224137733459059073075),(1422,1040450824424702118),(1423,6789163019281630412948),(1424,69520097640890996886749318),(1425,76473782561663618685304988),(1426,6862837375892594237487),(1427,7785111607),(1428,15369437304),(1429,1062978720112394410),(1430,29922832695026112912244742),(1431,2213875031463086661679),(1432,6863013036624933150855),(1433,69520097640890996886749327),(1434,127008760782983),(1435,8389599336),(1436,100065759912075),(1437,5132066196709629907970072771739793),(1438,1121528812863299737),(1439,101167352037514),(1440,8486511180284925698087),(1441,1121528813870399654),(1442,122055858233491),(1443,9335178522163913654445),(1444,8634121188615428358312),(1445,122056327938187),(1446,1121528814205796553),(1447,56630218186766),(1448,62129386938385),(1449,1008892086827352125),(1450,122058341326998),(1451,9224457533572756398253),(1452,508960089509019662),(1453,62129655578671),(1454,68723436568618),(1455,8412526042313250930856),(1456,837768498281513018),(1457,122057535963271),(1458,122057535987847),(1459,8707800051580771631158),(1460,102816149790859),(1461,75564800543960885569470610),(1462,56826413423925238221193362),(1463,846779545692610707),(1464,842269349062525062),(1465,1126003273486385291),(1466,9224218816400871252138),(1467,9224218816400871252141),(1468,1139547060938694829),(1469,9335178537559156818100),(1470,9298244509318241452204),(1471,999901931882307726),(1472,6936818044360979538062),(1473,99517547561103),(1474,1085463729074913426),(1475,1126002723126616218),(1476,122058072866969),(1477,127008760971398),(1478,75566534713545298978119850),(1479,1126002723596443818),(1480,544997684567400496),(1481,76473782304935348033396906),(1482,6862977020473640075402),(1483,788223954242453654),(1484,9335169526511208620205),(1485,1139539913509036205),(1486,96217603424395),(1487,9224214306203972616334),(1488,138548934877277),(1489,1008891537675518010),(1490,8892375604000980631728),(1491,833266548525547670),(1492,6863013050369096958087),(1493,1130531065322496166),(1494,1008908581582118970),(1495,56524034264448107772199046),(1496,1139543212648366256),(1497,8486335539904828006570),(1498,58829241442374),(1499,8302034744999134077076),(1500,96217066496016),(1501,68915745429565822809120915),(1502,999895334879674503),(1503,1058470169796796554),(1504,1116971880478941265),(1505,1134986279055695888),(1506,1126021965251305611),(1507,9298172445126060310684),(1508,136354475474966),(1509,56826413423925238221193367),(1510,1035927977034801206),(1511,53199082445646305766228104),(1512,8191196638075767971982),(1513,1085495061934514225),(1514,74961665880791119660499092),(1515,9335178504020361101482),(1516,6789199049178161004692),(1517,102814606057614),(1518,995390085313699978),(1519,56825859908998741122744458),(1520,9224430507025579335855),(1521,15504023778),(1522,1892581),(1523,138553297805468),(1524,1135030816055304348),(1525,76473782561672416254722220),(1526,1040455770549117063),(1527,1026944424327389329),(1528,96768768532615),(1529,1040432681274704047),(1530,1121528814205984944),(1531,9187577558973266985127),(1532,544997684567400495),(1533,7969898747490334834833),(1534,76171219020334487710736585),(1535,58829241442318),(1536,96768768688143),(1537,1139547610761617589),(1538,9335178535360469491900),(1539,58830046748698),(1540,1085492868750647441),(1541,1117024664621359272),(1542,486447590205251631),(1543,1121523315976249510),(1544,5534586225395822354470),(1545,9187528014429429596364),(1546,6509953049),(1547,58830784872486),(1548,1116994972370542650),(1549,1116992773347287094),(1550,8855378519866314449039),(1551,1117024664621293736),(1552,9150269687976908865625),(1553,828762946549137542),(1554,123155503849561),(1555,136354475475033),(1556,837770698043023529),(1557,131955691233424),(1558,1135035757279961163),(1559,83569393999950),(1560,1103483076057931942),(1561,1053965468308422745),(1562,96768768655499),(1563,941344690761965702),(1564,626473225859542497153061650576),(1565,8892357587953002291353),(1566,128104850071694),(1567,9298280541963685331113),(1568,1044958271201542233),(1569,842264949606695046),(1570,136904567423128),(1571,75564800543955386132258950),(1572,626473224678613065227280441392),(1573,5132066194896241358714656441737369),(1574,616563055862937754683995005073),(1575,7969822201690302128264),(1576,9335156008563756302517),(1578,53330273763357),(1579,8412634141897239240853),(1580,84122774093878),(1581,1080994218401956011),(1582,122056059527303),(1583,1085496714558021774),(1584,463924093235093521),(1585,1135007169776623670),(1586,9335119983613550919734),(1587,58830852251686),(1588,1134986279256858705),(1589,702640713217220636),(1590,8744810635517526139046),(1591,579418809391159452893722058894),(1592,9187505493132355174604),(1593,57181517504550),(1594,101167352160403),(1595,1085496714625130601),(1596,14027415690),(1597,851281496925184150),(1598,137454725931234),(1599,16779141349),(1600,69520097627382948394500263),(1601,16175112368),(1602,124806315221163),(1603,138553901154375),(1604,614091105974070521880817033383),(1605,122058072891539),(1606,792729752087707787),(1607,16846184619),(1608,9150666051479267508390),(1609,824252750187544710),(1610,8412544060559849750675),(1611,9298276032309361516649),(1612,122057536020619),(1613,96768768524427),(1614,123706803404945),(1615,8523233532751855911081),(1616,2434149150677748454006948261855266),(1617,828762948495360138),(1618,122057535963281),(1619,824254949210833034),(1620,1121523863249158325),(1621,1008885488952279121),(1622,8117414168678488023180),(1623,9187523484988258820246),(1624,76171551088751611135492266),(1625,9150639029324163661929),(1626,564555066033151200969620537478),(1628,1116991675178483832),(1629,837770147146121351),(1630,58830449401898),(1631,16845586574),(1633,1058442681200779430),(1634,1049431082355728518),(1636,8892389116999019921579),(1637,1126029664987168972),(1638,9335169523759611076788),(1639,9335178533709792256157),(1640,76473782579687361432944813),(1641,9335119977016817238189),(1642,9298276004824792498293),(1643,124806650757288),(1644,8412557571359201657000),(1645,68915413320611904489603206),(1646,1116978477884440669),(1647,66528239034471),(1648,1058449279075877039),(1649,619038935314314707081465405594),(1650,8670811983992216232071),(1651,68915671629080378624761991),(1652,124806852108455),(1653,57128423454842468250599568),(1654,1139544861982556347),(1655,76473782548158868190888112),(1656,1062978719843836074),(1657,76473708680091388559597722),(1658,1126002723126591549),(1659,8120377366),(1660,9224218816401475289258),(1661,1085436237793992753),(1662,101167351849095),(1663,136903225057464),(1664,623997044324473747073897259187),(1665,851276548451647627),(1666,75566534713545298776735883),(1667,76171551088751611135533226),(1668,69823878640316744065187990),(1669,1135044010865787060),(1670,3691298841),(1671,1053969318881452207),(1672,1121521114201645228),(1673,1139513522210095258),(1674,824242304827080728),(1675,810742502202212376),(1676,1053941280395296874),(1677,824254950418882710),(1678,9224218816400804126867),(1679,1026919682631098536),(1680,564557786411420262863350186122),(1681,98967590600782),(1682,1035927975088218151),(1684,75264524642109965081100456),(1685,1035930174782824506),(1686,123152483745867),(1687,56628808704047),(1688,569507430690109531080629567622),(1689,6494042076869860712498),(1690,8633913996085943459883),(1691,9187582063123052830896),(1692,8264843986837359870045),(1693,1008905284121591904),(1694,47153494062834282639663137),(1695,70729023428980979902038154),(1696,70729023428980979902242951),(1697,8412526040113757683728),(1698,1035926881885814886),(1699,9150620988537844391975),(1700,1135039063398908045),(1701,136354475729047),(1702,16711983320),(1703,1053968762011246606),(1704,623989487467996328087736451217),(1705,70730646769417284110114830),(1706,68723436609578),(1707,1135035756071837744),(1708,1080965627274182828),(1709,1121498023584800846),(1710,842274297670402223),(1711,828762948562706598),(1712,1067480117562171565),(1713,1067467472507117710),(1714,846763051944345693),(1715,15100756110),(1716,84672664158343),(1717,122408351372412926619615298),(1718,1126021965251305629),(1719,90068884532268669761585190),(1720,544988886527975456),(1721,1040432681274515591),(1722,9224218816401206624403),(1723,11207663671),(1724,74962256293718159898493070),(1725,1044962122310049847),(1726,995412625906122888),(1727,4612231016111686524976),(1728,122056328028307),(1729,85220540555338),(1730,122057535996049),(1731,1058442681200525451),(1732,9224430507023834407051),(1733,127008760971407),(1734,122056327962763),(1735,1121530463808970936),(1736,1121530462734844057),(1737,1121523315976298665),(1738,623997044324487282614945054891),(1739,9335079445721964486801),(1740,8412728729588001382545),(1741,8412728729584041926801),(1742,86321931640974),(1743,9335137998015349260457),(1744,626473226634485901031325933725),(1745,132504641470601),(1746,1049465169229701263),(1747,6510043165),(1748,9187523509178923942041),(1750,9187564041576979874012),(1751,8117544790661948219532),(1752,8412728729588269785233),(1753,76473745654666872280039645),(1754,9335174030110232223920),(1755,9335137971074227364009),(1756,53331682918429),(1757,1085496716571312273),(1758,9187564045425673085073),(1759,8892357585753643548848),(1760,30239925592105),(1761,338961285071467784415155195577234308587567),(1762,10335993871),(1763,68727262158908),(1764,481918149437308975),(1765,42041723999409659682921513796647493777),(1766,262474119626483820735846744098),(1767,14942159969718018203654),(1768,1085497268072161446),(1769,8194393093405079719267378466717730),(1770,1139543212648169648),(1771,1085491220154384529),(1772,122406174471930005124431878),(1773,9187582054326020571321),(1774,1126029113016328365),(1775,7674633759716256391310),(1776,623997044287575777866839122087),(1777,1139548160517415093),(1778,7181492274),(1779,344407132433973909554715939979059277209696),(1780,76473782548159417946702000),(1781,76472970814850733650313416),(1782,121502545084448),(1783,128658363957391),(1784,626472924366146514227314466984),(1785,13423403159),(1786,13429788193594314154028),(1787,1085494517279621265),(1788,1382798666589732142444542366306068702817484834),(1789,62126433886240),(1790,544997684231667760),(1791,1139533315029967005),(1792,58830784905258),(1793,103916131229862),(1794,837770698043064359),(1795,75264524628598619127914653),(1796,136904298651801),(1797,1013431975439179921),(1798,128653330047004),(1799,1135007169977401382),(1800,355810761995796497),(1801,1135011022027235484),(1802,1135043453593067613),(1803,68915671624575129729958038),(1804,9298275991628773335072),(1805,68727597703200),(1806,84672462856327),(1807,9335169516612718272666),(1808,1067475719784079514),(1809,75264229273503114548084790),(1810,548886),(1811,96768164479022),(1812,3288653839),(1813,84672664182919),(1814,2751725585),(1815,9298280541963685273649),(1816,85770296213565),(1817,463924642990972975),(1818,623997044324460234624942284945),(1819,9187577552374452387993),(1820,1121528813870096557),(1821,211690075019395083),(1822,66526963793952),(1823,9187527987483609186358),(1824,1049431081818857606),(1825,131951059804241),(1826,8486150848334338334799),(1827,1121523314097201318),(1828,100067639189653),(1829,9187577550176569983128),(1830,788225053955334286),(1831,842269349196734606),(1832,824254950418817166),(1833,626465064429663980136273485974),(1834,139103590383803),(1835,1139547609419391129),(1836,468430991397412911),(1837,9335061411529963667552),(1838,463901001410535438),(1839,70126220951324129169359015),(1840,76473708738657975461699763),(1841,9335169524304802873450),(1842,69518990480409970572910620),(1843,68915671624574030218207382),(1844,72844274367637143817740335),(1845,8412526040113757782044),(1846,481941790279524399),(1847,76473745654666868521377937),(1849,508960090113040416),(1850,9335178533709792370861),(1851,5111783787106199616493258378952857),(1852,76472786185225426669600800),(1853,68915560944110687472648338),(1854,1139536614840328348),(1855,8228094636420958159018),(1856,1103480875222524053),(1857,1134986277444886544),(1858,134702188167317),(1859,1008927826593251472),(1860,1135039057962598461),(1861,76472970810329540158881946),(1862,2028448957264014187371642673815586),(1863,84671925248050),(1864,71032619996995884972146861),(1865,1117021357562724449),(1866,9298276038354863243313),(1867,50582971342863),(1868,68915671624570731414888598),(1869,138548934565920),(1870,9297978727112177737782),(1871,626472924403062515974219817094),(1872,85767141941275),(1873,1085464275340501084),(1874,75264524628594220208431249),(1875,16617317571322822177610533002272899106),(1876,8121000024),(1877,76171477306278358115164209),(1878,1121528813870317752),(1879,85771571437601),(1880,94011398602766),(1881,8121024609),(1882,75264524628587071638020246),(1883,5132046387855612792625309716643985),(1884,6510051357),(1885,5050835029075294958089355629019274),(1886,8228090125123071459467),(1887,9335043388333347782801),(1888,8670987650767372263578),(1889,626466575550026989830371754123),(1890,6383280598767641903238),(1891,1139533313888968754),(1892,1103507265045233832),(1893,5050916747323688632475662165540966),(1894,616563055272628420332066381969),(1895,626472921893954028532791402641),(1896,626472923923393129609881133201),(1897,75264524628591471094071449),(1898,1134992876326625340),(1899,614091104239891927518904328284),(1900,6789217056979600720008),(1901,616559428421396125243982315666),(1902,9335043392731394293913),(1903,68915560944106288419381383),(1904,828762948092739721),(1907,6493961058811382947976),(1909,69823878640316193571020950),(1910,5030572427117288183897579773370488),(1911,515037464498561915880528265294),(1912,338961285213565983064558850653635067650144),(1913,5132068674705623995634828572999776),(1914,72846451448269549845430412),(1915,344407132433973909554715935475459649839200),(1916,76472970810342185415057565),(1917,9224435015573143109770),(1918,127008761127081),(1920,12012937254),(1921,67404551261490661390934054),(1922,689133765914607694),(1924,7181295642),(1925,319903810887503308693571069690197542567983),(1928,8121122913),(1929,10133889074),(1930,74961886858866202125918225),(1931,815235655328219274)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2520326,get4 s2520326 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2520326 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x28fe469893f0d3d 0x77c27f88a30345 0x9fc51f8e771a02 0x20467e825f04ea) (w 0xc0419881b702de 0xc34438810505fa 0x27ec200812f0c96 0x1d3c66a8dc698a7)) (q (w 0x32de1a4836506c2 0x6dc0b7808104bd 0xcc617e83010662 0x1f8c0c2846f1291) (w 0x330613f871f0fca 0x33046418ed71d31 0x9d40828cb71742 0x2df44518938996f))) (q (q (w 0x7cc27f816f147e 0xc04684813f065e 0x25341bb8e6710e2 0x6ac0d481ad0612) (w 0x1ffc13a827f196e 0x4bc3258c53020a 0x219a629c9fb0802 0x399c184830103e2)) (q (w 0xd9c0828e7d1c2e 0x1004629836306d2 0x9d452941f193f6 0x270c60886c50f1a) (w 0x6dc0f982d30da2 0xbf40c684650912 0xdf430c861b0602 0x12c40828787061a)))) (q (q (q (w 0x1e041a48dc70bbe 0x304613a837a90cf 0x13943c684130b9e 0x219c3c7846f1386) (w 0xd2425886350afe 0x5ac05b48678f02 0x7b401e807900e6 0x2bfc1b786c50aaa)) (q (w 0xd24325898b0da2 0x4bc43387910f0e 0xc3417e82d30602 0x10044fd81f1020a) (w 0x1e3459d86d080e7 0x1cc13a827f04fa 0x219c3c881050f0e 0x7c4097840113f6))) (q (q (w 0xdb41b58b6080e7 0x55449f81a280f3 0xf417e8123019e 0x280c03c8309129a) (w 0x4141a4898b0da2 0x155603c8a0282ab 0xdbc091887318ad 0x6a4184803d1512)) (q (w 0x1b4442785550356 0x9d413f827d0f1a 0x1cc3c7846f02aa 0x1e1c08288670f22) (w 0x27ec200812f03e2 0x55609e893e80e7 0x7c624480e3024d 0x2e46b1803f141d))))) (q (q (q (q (w 0xea2200c0750c96 0x14d429f86570d2a 0x109c1a6834b0753 0x128c272837b1d66) (w 0x32f22aac46f0702 0x6bc68546958412 0x219e20f85c10a66 0x185c4fdc5df164d)) (q (w 0x1ec44e184651407 0x47c4744a0f8a66 0x283c255816701c6 0x1d42e0853310ce) (w 0x20243d886e5083e 0x219e0d88381031a 0x170429989fb0c31 0x1d3a474c7b1083e))) (q (q (w 0x23a4507c30f0622 0x219e03988671012 0x219c474c8090ef9 0xa6477a486780e6) (w 0x2140094aff80ea 0x1f443a686e518d2 0x7c40b4815e8027 0x1d414c8a5301c6)) (q (w 0x6340094c5390da 0x4ec75d40138dca 0x3b34218816b027a 0x21b471a4c57989a) (w 0x32dc62b874e996f 0x69262bc7d318a6 0x4f409d81250066 0x1224071815f02d2)))) (q (q (q (w 0x1d414c8cc194a6 0x315c18783110e9e 0x1f4c3d887e50026 0x4bc039810f1012) (w 0x11b44a3486790ce 0x151c69787a8928f 0x9fc3d887ad17a6 0x4740b58d50998f)) (q (w 0x1dc20980c1017a 0x11942448a5909ca 0x12c46e385df0c36 0x1b7208ec86d0dc2) (w 0x2f4c29985471cb2 0x5ac05e448984fa 0x3134766843100ee 0x32dc39385331b86))) (q (q (w 0x21b408e848918a6 0x314e13e827f04ea 0x1d412782011aa9 0x1c006869e996f) (w 0x15fc65b8d018016 0x1b843e584b10c6a 0x1d46604cb786a2 0x39a468c4cc19906)) (q (w 0x12246608ecb11e6 0xc3c1888cb71906 0x9fc13a835118a6 0x1cc4338cc704fa) (w 0x33045074c53825e 0x314c3f2801318ae 0x9d4039810f198e 0x283e097886704fe)))))) (q (q (q (q (q (w 0x15fc18789791899 0xd4466086351c46 0x1de436784b117a6 0x9f450787730efa) (w 0x4bc433827504fe 0x614389486780e6 0x283e42b837a92f3 0x313638981851d35)) (q (w 0x24f45fa85331cc9 0x15fc0c2870d0e3e 0x9fc13a863506fa 0x2e845078c4d1daa) (w 0x1cc097886710ae 0x202474a88ae90cf 0x12bc753493d8f62 0x283e4e1853f0a7a))) (q (q (w 0x383c33981c113a5 0x1f443a6877d1b82 0x129c202825c93a7 0x13944e98321063e) (w 0x1f443d08a0f11ba 0x13e445844058e9a 0x31366fb896b13a7 0x313414d89d30059)) (q (w 0x12bc256873f0fb6 0xd2c50787e5080a 0x3acc1bd8533069a 0x1e8400987e708de) (w 0x20243be874d0fa2 0x1cc433893d021e 0xf3c48f4405825e 0x11b4500873f8d6e)))) (q (q (q (w 0x173c2098a5509ca 0x3a8c285857f0f3e 0xd442588dc70c6a 0x14cc6264c5384ea) (w 0x314c00987e71d66 0x9dc45789f913d6 0x1014009c27504fe 0x1cc433893d021e)) (q (w 0x14cc5014405825e 0x219e23284e30b82 0x6e410380c3111d 0x97c12e8733037e) (w 0x1e4c040808f0126 0x36a2447c7a50e62 0x348c0fb81f900ee 0x223c2008eef1ab2))) (q (q (w 0x3b4443384e50826 0x1e9c400818d0daa 0x7de3d6834b069a 0x192c200c9fb0c89) (w 0x356c14c86d490cf 0xe046da8ed3031a 0x134426784ab03ee 0x7de3d38867141a)) (q (w 0xdea447c9fb0c35 0x31543b6871303ee 0x22be14c8cc083ef 0x27ae12d831f05d5) (w 0x1704284846d1941 0x192c20f895b1892 0x129c024806c93f3 0x1a742c583cf07da))))) (q (q (q (q (w 0x138c23684671402 0x97419184a48093 0x124036c4e51d2e 0x19d432e86610d6a) (w 0x6e44fc87c90f3a 0x6344f581910382 0x315430186290702 0x102a1f6c34b069a)) (q (w 0x138c0248385070e 0x162e1c2845c8093 0x198435a804900d9 0x29d2024c6750cba) (w 0x3b4446287c50b36 0x1b643e08c0d1cde 0x12428185050a12 0x6340c881c10372))) (q (q (w 0xfb42d8838113d6 0xd3462a86290c96 0x12ac200406d8696 0xdec325806d0803) (w 0x6340dc804880db 0xfb42d8838113d6 0xd2c1a68c550c52 0x1c1c43384ab06f6)) (q (w 0x1b662a806d0e2e 0x37fc2ef89ff12f5 0x280424d86430eee 0x23d44ad83110afe) (w 0x22bc24d43ed8c96 0x3b441f687791cde 0x1dcc1c0818d0d9e 0x256c632877687db)))) (q (q (q (w 0xfb2281c57f1182 0x1c3428186470956 0x192c62a81f700da 0x1c4a036c12f00e6) (w 0x219c6da8a0d1b4e 0x7de3d3876d0f5a 0x1d143e4879d103d 0x173c2d08a7487db)) (q (w 0x353472b83ed167a 0x11942338413082a 0xde427384e9128e 0x9dc13f82750696) (w 0xac4597466184f2 0xc3c1888a748ceb 0x7dc33086748d6b 0x192c200827504fe))) (q (q (w 0x1dcc6f487788803 0x9fc0fb84010a06 0x4bc325806d04ea 0x2752036c40500e6) (w 0xd341a581c10372 0xecc1bd89eb0aaa 0x11bc73c84a309ca 0x291c3d641f79d66)) (q (w 0x7dc13a827f0803 0x1cc43d2876d0f5e 0x15fc4fd864283ef 0x2102251c64b12b6) (w 0x6440dc80490a16 0x31541c089eb031a 0x398a024c34b069a 0x177c2bf88c11e22))))))) (q (q (q (q (q (q (w 0x155632586450c8e 0x1554255804906f5 0x1260fb86290946 0x12ac3038a2f09c9) (w 0x190c32387790bbe 0x20bc3bd85031892 0x1260fb864b0092 0x1e7c3e687491d19)) (q (w 0x251c2378467082a 0xd2c1bc84e709d2 0xeb42a2897e8947 0x133c50686ab1b96) (w 0x1f8c37187210ce6 0x19863e787cd0e92 0x19cc3558a430a81 0x291c46e8ea90e8a))) (q (q (w 0x9d4330846f1d66 0x9e413e827704fe 0xa9459745418956 0x128c1be81850a82) (w 0x150613f85550956 0x9fc2a0883f0ef1 0x101403681f70092 0x173a024c073025e)) (q (w 0x177c2bf861b1d4a 0x1b643686330c6a 0x24e40ce8d7309fd 0xd4442b87e1027a) (w 0x5bc0968a390652 0x96c12f82010102 0xa8c18081b711ca 0x7de186810505fa)))) (q (q (q (w 0x215c3f28c570dc9 0x47438f440586a2 0x1c9a08ec7e50d86 0x1a2c1c9861d126a) (w 0x94436811d1d6a 0xa8c194812d02de 0xc34082830105fa 0x9d413f827d080a)) (q (w 0x1cc097830d03ee 0x10542c6411d8092 0x17020fbc4e50c6a 0x3b7a202c41f141e) (w 0x1b9409e819d15fe 0x204042816f1b3a 0x6dc12d825f0402 0x1f4c082830105fa))) (q (q (w 0x27a437245418f62 0x18343a7818d0a66 0x150418483050702 0x1f9c23784050fca) (w 0x1f443d087b10fc2 0xd2c1a888570e9a 0xdec08288e5069a 0x12bc256869c880b)) (q (w 0x1ec432e84a3128e 0xd443a687d10f42 0x9e413b834b06f2 0x1ec467d87ac8a83) (w 0x360c0af45558f5e 0x1adc0718075079e 0x11b450087211dda 0x13941cc818508ca))))) (q (q (q (q (w 0x104c2188a5509d2 0x1b8c3f185cf12fa 0x15fc258879f0f9e 0x10542e783ec8cc3) (w 0x17b42f584e50826 0x15fc330846f11ba 0x12c46e386350a16 0x9d44a043ed84ea)) (q (w 0x2534182874e8cc3 0x4f4059881b0246 0x58c0b389e90276 0xe6446080e30fc2) (w 0x173421884370afe 0x21dc30685330ba2 0x1f9423786610956 0xfb43e987e70dca))) (q (q (w 0x9f413c85410aaa 0x101413a827f04ee 0x1cc097811d020a 0xea430640b38092) (w 0x38e23784e5084e 0x15fc303827b1339 0x12b432286470bbe 0x192c07184ab095e)) (q (w 0x395c76d40e388de 0x2041e58c4b1b3a 0x239412f87130f56 0x180c594831d18aa) (w 0x4141868301036e 0x1eb459d86d4823b 0x47413a827f04fa 0xc343018b29020a)))) (q (q (q (w 0x204763816e823b 0xa8c18081b704be 0xea6082830d05fa 0x4b41918a7f02dd) (w 0x74c00643ed916e 0x1a7c27f8c751d9e 0x24fc38f80251272 0x4b4099820102de)) (q (w 0x372419483270fba 0x180c59488d307da 0xbf41518301036e 0xfb613f8105061a) (w 0x180c5948b3b0dbd 0x104c6f64405861a 0x192c2c98dd50c8e 0x4d40448b2c8a83))) (q (q (w 0xcb41308569026e 0x1504202820907a6 0xc040db834b06f2 0x9d418682fd0546) (w 0x198613c827d04ee 0x2ec40b780250d15 0x37241948405025a 0x9d413e83ed0cc2)) (q (w 0xa8c180811d0752 0x476082830d05fa 0x38e1a6834b01c5 0x164c1d4c8cd0c85) (w 0x1eac23780e30f5a 0x1e4c39887a50f5e 0x6bc2fe40e38c96 0x8c40c686e31dda)))))) (q (q (q (q (q (w 0x1e7c390858f0c86 0x11b4233857f0a12 0x31244ad846508de 0xfb608286290c96) (w 0xa8c12d8323116d 0x41418082fd036e 0x23cc2ef87608cc3 0x198418483050c16)) (q (w 0x1f8c3e587dd08de 0x198608288e50c96 0x5bc6ce813d0d59 0x3b7c0db825f0102) (w 0x1aae3e381050602 0x1aac18483051a31 0x1aac46686a88d57 0x192c3ef871d08de))) (q (q (w 0x13e42ef89e48d57 0x63414c86e28d6f 0xc24182838111e6 0x25ec4be86b705fa) (w 0x192c39084d1141a 0x3c442898593020a 0x164c32186470bbe 0x38c1f686610d56)) (q (w 0x3154472837b069a 0x1eba071c1050c96 0xfb613f82750802 0xea2200c3791cf1) (w 0x198632588c10afe 0x31d406d8b1f0019 0x1c7c0128939033e 0x4cc100816f127e)))) (q (q (q (w 0xa8c1948327025a 0x1f2c082830105fa 0xc2418288f28d57 0xea2355c7cb0d56) (w 0x19843ee86ab0b36 0x234c3f1846f0802 0x1f7a1d4c27f0c96 0x191c2bf8a471182)) (q (w 0xde425185410956 0x1f7a200c2750c96 0x29fa251c275148e 0x4b4181816f036e) (w 0x8246e4832b0546 0x150467784a28a83 0xfb41d48c830802 0x41432580e304ea))) (q (q (w 0x4bc02480b3023a 0x12c43f0404980e6 0x38e1588dc88167 0xac458b825316b9) (w 0x47613f87790fca 0x1f521d4ccc70ed9 0x14cc2a383ed9cb2 0x10063bb87e117a6)) (q (w 0x10046e482b11d39 0x13e471944018752 0x19861e6891e8947 0x154c1878dc310f2) (w 0x12c45e9806d0a66 0x320c1a4864b0912 0x2964447406d84ea 0x25ec25187da8913))))) (q (q (q (q (w 0xc3c1b8824b1c72 0x1b43728dbb0912 0x9d4641827d0c96 0x25cc4bd406d863a) (w 0x14cc71f857f0742 0x12c45e98dbb0c6a 0x1004036877d0d9e 0x9fc13e811d0752)) (q (w 0xd2432587ff04ea 0xfc40b0406d825e 0x24fc43c80db07ba 0x2fd446987dd147e) (w 0x9240b7802503be 0xdc409681a90496 0x9fc15182d30652 0x150418082fd04ea))) (q (q (w 0x1b4082830d06f6 0xc741b983490c96 0x4c1bd406d825e 0x7da009c349127a) (w 0x11bc30584b10bda 0x1f8c3f287450f92 0x11b43cf873e823b 0x104c2728a5508de)) (q (w 0x18d4285857f0b9e 0x31ea0fbc4b11b8e 0x14cc4f48371060a 0x1f9c372846f0c1a) (w 0x155408e8eab03ee 0x9fc13b827d04f2 0x4141bd854104ea 0x4bc087806d0026)))) (q (q (q (w 0x1241a48073063a 0x3a841b68d228027 0x82452c832b1cae 0x1eb43d5884f1cde) (w 0x1b61a487a70daa 0x38da08ec8c10fb9 0x18f408e859f0d6a 0x476288857f0496)) (q (w 0x38e3ee80e30ef1 0x1dd20fbc3ed0eed 0x230436085091202 0x5bc0778e2503ee) (w 0xcac193812d032a 0x20412a80870112 0x2fd429984131a9e 0x47407185cd0b9e))) (q (q (w 0x1b613a834900da 0x192c36e8dbb1995 0x164c13a8bf504fa 0x2d3c714852081c7) (w 0x14cc20980e30742 0x47613a8bb11baa 0x192c2ba823d0445 0xea633a877883ef)) (q (w 0x47613f8349023a 0x7044bd85331551 0x38c6dd85931762 0x4743b686d50f5a) (w 0x9fc13a864b00da 0x1b613c827d04ee 0x1c7a071c4050fb9 0x234c35581330796)))))))) (q (q (q (q (q (q (q (w 0x5bc01280e31d3e 0xc742a08329025a 0xc0413e827f04ea 0xc3408282fd0546) (w 0x4bc1a487ff00da 0x4dc1558b2c81c7 0xcac06485690746 0x8246e483d3176a)) (q (w 0x173c29984131d26 0x9e413b82750b9a 0x47433a8502823b 0x284c2b3411d8692) (w 0xcac15284af093e 0x1ebc1048dc91d46 0x1cc43d2876d0f56 0x9d43148349023a))) (q (q (w 0xea413c827704fe 0x1dea08ec27f0692 0x14cc4e9882f0c1a 0xc742c98bb103ee) (w 0xd2408e83a904ea 0x114c249411d84fe 0x21ac5448123086e 0xdac68c8309007a)) (q (w 0x1b7c75c871d06da 0x255c18142a58692 0x2a242ac83a98a4a 0x3acc27c8c830dc6) (w 0x2ec44e681f70a66 0xa9613a82a50b26 0x1aac75c836d0e3d 0x150415288d30fba)))) (q (q (q (w 0xd2418e811d020a 0x38c097827d04fe 0x4e03980490026 0x1ffa039c6c10ee9) (w 0x37aa009c0490026 0x190c323897d08aa 0x36c0af40498c96 0x29640368de681c7)) (q (w 0x9fc3dd884f0f6a 0x9d43ac827d0dae 0x6fc07c8dd880db 0x22741a488b7158a) (w 0x19d42ea85e5162e 0x1b43de8b271162 0x1e5439a87b30ede 0x1ee2036c0130eb2))) (q (q (w 0x4762bf85931182 0x15640fb84f90751 0x24442a08a890f72 0x25f402483990692) (w 0x41475a811d0b9a 0x1eec36b884f00da 0x192c13a827f04fa 0xc743ac87a30f6a)) (q (w 0x1c9432c406d8026 0x21412e8207063e 0x6e40d08671031e 0xd341a589eb037e) (w 0x1dbc1c0837b069e 0x1e5439a87b3021e 0x1b400987590f46 0x395c3af8d3a83ef))))) (q (q (q (q (w 0x1ed418683cb1896 0xea63258ef2854b 0x1a6c0da85e30bad 0x195c20d84170cf6) (w 0x9ec5fc85bf0342 0xea42bf811d0f76 0x1d643ca87350f66 0x1ee438a82a50f7a)) (q (w 0xd241a7834d0696 0x1d643d1837b11ca 0x1eda08ec105063a 0x325473d42a58d1a) (w 0x1b408e81f68797 0x19d4404406d8026 0x1efc1a8876f023b 0x7de009875900da))) (q (q (w 0x12e42ed82ab0b19 0x1ef42f088830c62 0x1eec36b8dbb1d6a 0x9dc13e82790f72) (w 0xdec2a0827504fe 0x1cd43d981f7020a 0x1efc1a887590f6a 0x3bda036c01300da)) (q (w 0x1eec36b884f14b2 0x1ed413a827f04fa 0xfb60a3893883ef 0x17a43dc84018402) (w 0x13fc0e08e6d04b6 0x303a202c7a30f6e 0x25642f48d3b036e 0x12a4255812d14e6)))) (q (q (q (w 0x1ee427e8d2d1402 0x17a220dc4050f46 0x2a8a200c25b0802 0x1862244c7b51cb6) (w 0x298c2a78a571396 0x106c57684890622 0x7dc3b787b5080a 0x13f473682a483ef)) (q (w 0xa963d187590f72 0x165c30e830f1a75 0x13fc72c897b0a66 0x29647788b3d0f6e) (w 0x1eec36b82a51b76 0x192c13a827f04fa 0x1dbc3ac87a30f6a 0x16f429981e88837))) (q (q (w 0x13f415287bb0b02 0x1c520f4c76f0f72 0xdec1a4835d1e16 0xa9620081b71b16) (w 0x16744f48b071311 0x124452c8d3b0b46 0x363c4b7830f0622 0x10063da864b0a8e)) (q (w 0x12262de862d06f5 0xdec69d83491d21 0x14cc30c830f0622 0x177c20087bb0912) (w 0x7a415284f90bae 0x7dc3df841b080a 0x1b43c1876f0eb2 0x396c45a41e98026)))))) (q (q (q (q (q (w 0x14cc2a584ab0c12 0x192c27e896b1402 0x37dc0fbc7b90f46 0x267c59b42a584ea) (w 0x1edc6fb82a50f7e 0x1e8c3dc8d2d1cd2 0x1b5c13f87bb04ea 0x39643db42a584fa)) (q (w 0x1242998e5b1b3e 0x36ec3da85931762 0xe6422189208093 0x174420984370816) (w 0x14cc29c80c701f6 0x70472c82eb05de 0x25b42eb44018742 0x1edc6fb85e10c12))) (q (q (w 0x36ec02487bf0802 0x9f43dd86d7054a 0x1cd43d9827504fe 0x1263de87a30f6a) (w 0x7de3de83bd03ed 0x156c09f81fd1129 0x14a40fb810302de 0x13f41de8b8b1b16)) (q (w 0x2abc042818e83ef 0x1c540d0813f0ce2 0x1efc1ae835706b6 0x7040dc87b703ee) (w 0xdec1a48f03036e 0x1cd43d9810f0702 0x63e3b780490f46 0xea0fbc0490809)))) (q (q (q (w 0x16f429985290ada 0xea42bf85930f76 0xdec1a48f03036e 0x1d643b781f70092) (w 0x204557403b8f06 0xd7438a813f1e16 0x1efc1c0837b0692 0x1240c781f70076)) (q (w 0x1e0c3ac876f03d2 0xd1201dc01300da 0x2ebc13f82170662 0x1a346b987bb1746) (w 0x13f46f287b71dd6 0x1d643da864b0f72 0xc3417e82a310e2 0x3baa024c783020a))) (q (q (w 0x18c2bc84ff1c42 0x33f45d782211146 0x21c4024866d02de 0x1e0c3da864b061a) (w 0x27740b74049820a 0x1edc1d084110102 0xd9c7298cf2831f 0x19da0f4c1af020a)) (q (w 0x176c43b812d0546 0x192c2f08a010952 0x63c77581e90f7e 0x1e8c3da87b91a5a) (w 0x1243de81050f06 0x63e009806d0076 0x11941848ee10251 0x1ed45bc8a431d32))))) (q (q (q (q (w 0x3b0410c83ec83d3 0x17842ed82a31cce 0x1ef408287b509fe 0x1e8c3db81e90f7e) (w 0x13e45c641e9820a 0x17842ed85d70546 0x3bac10c8b790f7e 0x1243de818f03d2)) (q (w 0x1b43c1803b020a 0x4e32580130f6a 0xee1cd86851285 0x347a024c59f1311) (w 0x63e0fc806d8476 0x32f20f4c1c118cd 0x8243ef41f789f6 0x2c943c642a58f1e))) (q (q (w 0x23cc66b8c7c8663 0x24e463e8d1e8753 0x19121f6ccd70c96 0x62c38044019c96) (w 0x106e3e58d00880b 0x1eba244c3a10fad 0x1e3a251c6f50902 0x120436345038902)) (q (w 0x13a425184210dc6 0xc1c546453989ce 0x155636d8d428a83 0x163638284810fcd) (w 0x31a2281c5030de1 0x167627584e70962 0x14e629c84b10b19 0x16722c6c4710e09)))) (q (q (q (w 0x34246f045398a72 0x168e23886fc8b3b 0x1c4a2eac4070f61 0x1c7a2f4c6f502fe) (w 0x17a44e1870102fe 0x18b609f83448bd3 0x18d231ecf150dc5 0x3a2203c7b1080e)) (q (w 0x19b60af816508ae 0x164c1114671857e 0x12761c9849c8447 0x327a33bc91d0fc9) (w 0x143c29346858356 0x1aae33b87e28d1b 0x1ad6005800719b5 0x183235bca9d17d5))) (q (q (w 0x152c5be46d98a6a 0x1c9e20f86f48e4b 0x2a82080c1010575 0x2a8215dc86d12e2) (w 0x39aa39fc95d1902 0x11c4380475f8e32 0x1ffe23886f08ec3 0x2cfa40fc4710dcd)) (q (w 0x275a41fcc2303b6 0x17a427348418216 0x2f41e280448bd3 0x2143d74867816e) (w 0x7fc662486b8dc6 0x2b600e80ac90e3 0x3a0244ac24d1a91 0x41468a48af85c6))))))) (q (q (q (q (q (q (w 0x50e0a18ebc916f 0x2ff203cc36900f1 0x136440b48c18722 0x23363128d04902f) (w 0x32ba46ec4d91bad 0x6ac67548f3860e 0x88e310822291eb 0x29da2accc830ab1)) (q (w 0x188c516493d8722 0x253616c8c7a9283 0x33424acc5071941 0x64c106496d835e) (w 0x25c611e8d20841b 0x163a484c0051211 0x1424509458f8a12 0x24060ca890092e7))) (q (q (w 0x34c24bfc1b114a5 0x6c46d0499d8352 0x272e1c88c3a933f 0x36fa49ec3c11279) (w 0xa644bf49cd9906 0x267e1b6899e92ff 0x103231ec63d0f5d 0x10845a749d78842)) (q (w 0xc61c7803093bb 0x347a4f4c10b1925 0x34e425249eb8482 0x27fe2d085ce93f3) (w 0x280e0968a49100d 0x283e3eb8c610f59 0x1ee2509c1330e39 0x23ac41f4a2d8b02)))) (q (q (q (w 0x13d44c18498945f 0x28fe485843f1473 0x325a523c4bd0e1d 0x13c2529c60d123a) (w 0x220a53ac4c71b5e 0x29de3de87bf10ee 0x13c453fc4871479 0x2a76040880e9513)) (q (w 0x1ebc551c423169d 0x2aa637187d910d6 0x2e2a557c24b1961 0x2c0068aed8332) (w 0x4cc38d4aff800e 0x2c7e15f819c960f 0x324233bca530ced 0x11bc3c14a5383ae))) (q (q (w 0x600082b6964b 0x10a15bc4770df9 0x30dc0954b299b46 0x11bc3df4b2f89ea) (w 0x83602a820c966f 0x9b21a9c4bd06a5 0x11bc69d43b7876e 0x11bc3dd4b3b9972)) (q (w 0x2c943c74b798fc6 0x1cec1088d1e971b 0xafc1798c3504da 0x2460488d868e77) (w 0x2ebe137823f10cd 0x5d25e9c41f169d 0x2ee25fcc099028e 0x62c3784bfd831a))))) (q (q (q (q (w 0x4145fe8176981f 0x30ee400812e986f 0x1a42625cc8b186d 0x1c6c36e88ff1b1a) (w 0x314e6c6869e989b 0x6140c68dfd1899 0x3b0a626c27f09c6 0x315e311834506ce)) (q (w 0x3b0a632c08f02f1 0x66a62bcc57042e 0x31ee1a28343057e 0x51c0a2813f0d45) (w 0x51c0a2869e98fb 0x3bc26d8bc89903 0x1fa41c04c93820a 0x324e6498179011e))) (q (q (w 0x62c5c489070d8d 0x1baa649cc93031a 0x62c5428c9f9712 0x1b9a649cc931876) (w 0x5dc650c13d020a 0x30ec657c18b030a 0x4ba65bcc9300be 0x4ec38d4c4d989a)) (q (w 0x32dc0c286d90d22 0x30ee6498c3b189a 0x200c6c683190dc1 0x30ec097846f09ce) (w 0x324e542869e989b 0x11bc273813b1005 0x313434f8c93196f 0x322c6294c4d9876)))) (q (q (q (w 0x6140c6871f0dc2 0x5e261dcc3b189a 0x1b62626c0991a96 0x39cc3d44c5388de) (w 0x327a649cc5308de 0x32f641c8c9f8316 0x31ee311836918f5 0x324c61d8a851979)) (q (w 0x6140c586e6997b 0x30de0048c37027a 0x225e09388970245 0x1a440c28c8b0e35) (w 0x324c65e8c3718a6 0xe843d64c379876 0x5e40778b7908c2 0x324e3eb84db0132))) (q (q (w 0x25c7218b7909d5 0x324c34f810902f2 0x324e61b8c3b09b6 0x31546dc80a502a1) (w 0x41465286e1069e 0x200c1a78a1b0e02 0x51c09e878d0e3e 0x32dc34f40a5825a)) (q (w 0x30dc61d8c93014a 0x614625871e814b 0x30ec61b80a5080a 0x1f8c4008764814b) (w 0x118a0a8c839014a 0x261c2338921002a 0x39cc4a383a1169e 0x1f343a487af083e)))))) (q (q (q (q (q (w 0x1f640a886a50186 0x51c0a8c0a50fc6 0x229c09e8720928f 0x2940a889470f1e) (w 0x251c0a286a4928f 0x1c8261bc151014a 0x1a943c788a70276 0x29461b8151128e)) (q (w 0x5140a386a482a3 0x322c6c686a4928f 0x6140c687210dc6 0x1c4a052c0a502a2) (w 0x65c2ee41519486 0x80457d4c37832a 0x5460a8871a95f7 0x13aa61dc0ef1089))) (q (q (w 0x8f44b64a219442 0x312e3108223114a 0x294649c46f1441 0xa540e5826c996f) (w 0x330618282fc997b 0x3316452823d0445 0x174a663c19d1281 0xb5c56f4ccb8826)) (q (w 0x1a44521873295bf 0x6340c586c699a3 0x327c082890719b7 0x327e65b8a8502e6) (w 0x3342657c05f195d 0x542657ccaf08de 0x32bc237813b030a 0x1a8a0a8cc9f196e)))) (q (q (q (w 0x18f43b24c9f830a 0x544352890702a2 0x54426d86a5189a 0xafc4a0463d950a) (w 0xc0c082831a8ecb 0x68c0cc819d1846 0x14442e54c4d834e 0x1a345304caf8a1e)) (q (w 0x259e4b386848d1b 0x1b1a530c2b10f21 0x11dc37a4cb78302 0x5f40c386c899a3) (w 0x32de65b86e699d7 0x33be37081870e01 0x33ce0cc81a31921 0x1fa67dc35d1105))) (q (q (w 0x340605c80bf048a 0x21b2682c35d11ad 0x34560d981ad0626 0x1de2690cb510dbd) (w 0x349e3b686cf16a2 0x30fa698c54714ad 0x151c2948c3f83da 0x2afc2784d399a52)) (q (w 0x352645181749a87 0x32da4d1c3891345 0x5f43874cb799d6 0x301c3d84d738de2) (w 0x63436a4d838fc2 0x63436f4da18f46 0x36a60c586fe9b47 0x134a6d5c819157d))))) (q (q (q (q (w 0x1ee26d7c38d071e 0x61c36b4da39b46 0x1cda66dccdb0dee 0x7041304db58316) (w 0x1c261fb87089b77 0x29ea6dfc3f11bba 0x23c4124dc18aa6 0x23de6a688f69b87)) (q (w 0x249a516ca2d0f75 0x14d45a84dcb87a6 0x10d621a84f49baf 0x129a6d4cda90f71) (w 0x1ee438a8d2d0266 0x376614b8df6894f 0x27826f0c59312f9 0x9fc1bd49e1871a))) (q (q (w 0x270c0c2871e9bcf 0x1ec26f4c4e712f2 0x7043674deb9c62 0x6a43924ded8dba) (w 0x2b460ec8ad08e4b 0x335a707c41f0fb9 0x73c7234e1786ca 0x103c1e98e0e9c47)) (q (w 0x28b43df4e0f8822 0x9d41a48b74945b 0x115447b4b7586fa 0x23de5ba838088ab) (w 0x1eea4bcc9790f45 0x172a5bac71f030a 0x233c3d74e318aa6 0x19f6681867c919f)))) (q (q (q (w 0x5ac6ae873b068d 0x7540e5826f0c96 0x9bc097473b84da 0x35761d08d449a07) (w 0x78271ac5c909e9 0x9ba71bc26f004a 0x17326d2c26d1b4a 0x2562723cc8313d6)) (q (w 0x25662e085bf0472 0x2e4a729c211049d 0x11fc34e4b938c46 0xb74189447b88f6) (w 0x14bc1cd840e88ff 0x189461f8baa9cb7 0x10b40244c3f8a8e 0x9b46428b8a9cc7))) (q (q (w 0x2c42732c28f15a2 0xc2c711848b1be6 0x273427a4df39506 0x105425784e89ccf) (w 0xd9403a8e529cd3 0xc1c6188d8e9ca7 0xc1c1718e4a9863 0x39ae336816502be)) (q (w 0x24aa737c5f312dd 0x2fd2738c989048e 0xd2c1bd4e778b2e 0x80c10386590342) (w 0x97c12e81b9037e 0x39ee23784e49cf3 0x3a0609287ef0181 0x59a0adc15b0171))))))))) (q (q (q (q (q (q (q (q (w 0x26456d4e8d816a 0x13c443181249d23 0x51c3128ab690c7 0x32360048c8c956f) (w 0x3a4e037813d02c1 0x66274ac2090659 0xc0417e81d5057e 0x2ac63128ab09d2f)) (q (w 0x86c5cf88bd0015 0x3a7618582fc9d37 0x14c274fc4d909e5 0x7646214ea383ae) (w 0x2f465e881789d4b 0x3b622080ed01ad 0xe6c1d0852f0f6d 0x2cf652c8b3c9d4f))) (q (q (w 0x186c754c2d90c89 0x186a755c64b0bea 0x3ad632585f51bc6 0x30612182490181) (w 0xf72742ce85024d 0x97c09743f187e2 0x2c0038cb49d73 0x192262fcc5f196b)) (q (w 0x347a75dc5a1047a 0x4ba75ec311061e 0x38dc1364ec384da 0x3b1e2e2861c9c6f) (w 0x1e32765c3670689 0xc3c30f4ecd8562 0x284e6e48a129d9f 0x2042064ed18652)))) (q (q (q (w 0x13244fa4ed39176 0x3b5e5f784f29dab 0x13c276dc307107d 0x10d454a4edf899a) (w 0x3ae07581249dc3 0x193a40cc8191529 0x144c4814a958096 0xd9c39f4ee39312)) (q (w 0x259454384fc9dcb 0x3ba62f9897e950f 0x3b8a775c5a106ea 0x1922771c96f1cde) (w 0xc643ab495192a2 0x2fd436a8da10522 0x348c2d0897f1dc6 0x25bc2fa8a871cde))) (q (q (w 0x3bb60a38c569cdf 0x354c3c48e5d0ed1 0x1e0c45387149aa7 0x3bc62c989f29ddf) (w 0xc6265dc0051975 0xfbc4bd4ef3830e 0x229c3c04ef58ae6 0x1aa277fc6231def)) (q (w 0x1c4c0be8eff1416 0x154418683750dea 0x348c2d086170c36 0x1b52354cdc10a82) (w 0x2d5c4bf87571de6 0x9e40dd825a9dff 0x30342b483e512e6 0x33ac45341bb8412))))) (q (q (q (q (w 0xa444bf899f0e26 0x176415581bb0eae 0x18a477f87ab09f6 0x6ee11587310b62) (w 0x25725bbc29116ed 0x17642e882a30c22 0x3bcc36a82991812 0x1e9c77f87ab09f6)) (q (w 0x1e041b38b770eae 0x177c2f984ff0376 0x150469187a90d52 0x8f432341bb9b82) (w 0x33ae2d088a51b7e 0x147a0ddce6f0375 0x25726dfc4fb1c0a 0x36fc1b38b7713ca))) (q (q (w 0xe6467587ab09f6 0xc3430e85330aa2 0x1ea43d381bb0dea 0x177c6e085411a46) (w 0x39bc35484ff0be6 0x1eac27d85d68377 0x1aa42ef81bb0c42 0x37920ddce6f0f52)) (q (w 0x18843c087ab0562 0x1db2354c7a90c46 0x1bd24f2c1bb1162 0x187c6ad837d02fa) (w 0xda469187130aa6 0x1914539834906ce 0x23dc57d86428c3f 0x25e43ab837d0692)))) (q (q (q (w 0x147c50688211a4a 0x187c30b85330aa2 0x1e9c4f287811392 0x6ec3b686a90f52) (w 0x39bc3d484fb1cde 0x1a41f889b08c3f 0x1db435485930ae6 0x1eac4528e6f0376)) (q (w 0x36841bf47578c3e 0x2ec42198c0904ea 0x8f469185531c62 0x17cc1f886470692) (w 0x15cc03487570bea 0x1db435487a7114a 0x1eac2c98e6f0376 0x10ce73784ff0c3e))) (q (q (w 0x357a30fc4d91dc1 0xee429346a98396 0xa2c2df475792d6 0x362c61e852893cb) (w 0x8547264afb9922 0x2d1e1b38b4699d7 0x1d5a5c3c64b170d 0xcc05f4d5f89fa)) (q (w 0x2afc5444dbf812a 0xb7418a4a899396 0x11942754e058c26 0x2b5e0558ad69c63) (w 0x582726c54b0ba1 0xf040754e6f81b6 0xb6465440eb871e 0x35b626c8d6c9953)))))) (q (q (q (q (q (w 0x1872770c0270755 0x2dda23fc61708fe 0x16043184b779c72 0x92c1238ce09de7) (w 0x3c0e26c80129dff 0x2082783c4b10461 0xb2705cdb11c16 0x18945d584fd03de)) (q (w 0x3c2e10e88f69757 0x382a786c53316a1 0x17d45f54f0f89b2 0x5ba78ac1af1e23) (w 0x3bc09f8f19812e 0x3c7604b82709e37 0x2e9278fc34906fd 0x2e9641084c50a92))) (q (q (w 0x3b824eac1eb13a9 0x3934138852b0772 0x2702770c54b039e 0x1fbc54349c1828a) (w 0x164c3128647199a 0x13fc2a588110356 0x104c2754f2189fa 0x3c961e985669e47)) (q (w 0xd061a187470681 0x1d1e1b2836116bd 0x3c9e3b68f090eed 0x1a72794c2011655) (w 0x13aa795c46708da 0x130c2744f2d88e2 0x4cc1a7832a8987 0x3cc6145837e9e5f)))) (q (q (q (w 0x5ca799c3a108c1 0x31640b94f35955a 0x3ce625984e69e6f 0x18ba79dc3510c69) (w 0x192c6cd4f3d8bc2 0x1f8425e871c9e7f 0x2adc1108a309e83 0x3d0e148812e9463)) (q (w 0x3d162f083511de5 0x15660d485a10ab1 0x96a7a3c2b10659 0xa545794f4984fe) (w 0x3d3650484329e97 0x3d3e3c18f2d0de1 0x20424bbc0d112ed 0x17027a8cdd503f2))) (q (q (w 0x7b434b4f5384fe 0x18b27aac21d04de 0x18c63c462d86d2 0x3d6613a8d9e9eaf) (w 0x26ae243848d1355 0x2dca4c8c3691321 0x2d643d84b738442 0x1fbc4e64f5b8f7e)) (q (w 0x3d7614886c4939b 0x3bd27afc41f11b1 0x1ea243dc64b10f6 0x1eda7b0c7ab1bca) (w 0x11c4363486590ca 0x3d9613f88d89ec7 0x118a7b3c65b1e55 0xfd402e4f698742))))) (q (q (q (q (w 0x13243118b4680bb 0x2d1e077845e87eb 0x3ccc36e4f6b88ca 0x3dbe232845e9edb) (w 0x186c7b8c5df0bb5 0xbd617a82a31ed6 0x2d6e3dd8a2d16b5 0xdfa7b9c7610f75)) (q (w 0x62c3934f7591a6 0x3dde6f3812e8e4f 0x1eea7bccf7308bd 0x1b22721ce431956) (w 0x154c6854f7b86ba 0x23c4334f7d8616 0x3c0c505800319b6 0xd141248b0b0e76))) (q (q (w 0xae40d482170286 0x50e26c81470c96 0xc2c7be859d0601 0x167617a82b90d8a) (w 0x1cee436830d1889 0x136439d81430b39 0xc346518f028287 0x77c67e816e8b3b)) (q (w 0xc040a181a91d2e 0xafc0a1883f05ea 0xdec13f8b748e77 0x2dd61a48e3906fa) (w 0x3d84622ca011b51 0x2dd427f857506fa 0x1cec179826d025e 0xd2458588770b3a)))) (q (q (q (w 0xa8c710834519c6 0x6a40a1864b057e 0x21dc252459d8362 0x1674096813f0e77) (w 0x30cc5008c2e8b3b 0x28043dc4b7589ce 0x21dc5ba87a31efb 0x31144bc4b759e06)) (q (w 0x19b4781887716ea 0x84411f82191e06 0xafc2ce832f0672 0x87467842b98572) (w 0x3dcc20f8c2e865f 0x19b6211840e8b3b 0x2e2c0018b351729 0x240c24a4b7583ae))) (q (q (w 0x3ab4495845110e6 0x1182622cc831b1e 0xeda678c47101ee 0xc027bfcb5f0396) (w 0x37943eb4f8185ea 0x2b7c1614f838fba 0x2e4e0d78b929f0b 0xef22d5cc5b0b56)) (q (w 0xa5c2e84c5b83b2 0xbee7c082fa9f0f 0xbea7c0c5530ba1 0x5e20e8c1d10616) (w 0x14444f54f8992ee 0x18b6311862c93d7 0x2642602c6211809 0x18945b949918c46))))))) (q (q (q (q (q (q (w 0x2f863128be096e7 0x22da080c3050201 0x136421a4ca19942 0x3e2e26684f2886b) (w 0x243a748c2131d21 0x6b459e4f8d89b2 0x30fe3118c3e967b 0xcba3b2c0090ec9)) (q (w 0x320c4e64eff9dfe 0x16b665785ac939b 0x27ca52dcd4d14b5 0x3d4475b49f39066) (w 0x23fe00288fe995f 0x3b5a4e7c621139d 0x141c4ea4eb789b2 0x3ae1e280ea93ab))) (q (q (w 0x169a4d5c48f1355 0x51c74d45a78b56 0x3a6e14a8ee08b57 0x3c82518c0091461) (w 0x35343414ed78a1a 0x2ebe0d48bae8d07 0x15da770c6251e15 0x18c59585cd0a4a)) (q (w 0x854136859715b6 0x136476f45778522 0x3c8626c8f8a9e17 0x37c20a8c60302a1) (w 0x18847784df1860e 0x366626c8d989de3 0x28c22d5c0990b55 0xa3c5d74a318c4a)))) (q (q (q (w 0x19de3018676975f 0x1c525dec1031779 0x12dc34d4f8b8266 0x248420644b78976) (w 0xea632583a88977 0x12a4250812d1ac9 0x3e3e04286e09acb 0x3e4638a8e730e3d)) (q (w 0xf6a7c9c2191271 0x9f436b43db87de 0x6a40d7873e87df 0x219428f4f959c72) (w 0x20d415c451f8f6e 0x25747ca83330c9a 0x6bc7728e390352 0x1cca15cce390352))) (q (q (w 0x308a772c691169e 0x3a4413681d50212 0x3e5615c8243047a 0xccc32681431d2d) (w 0xae41b38f9505fa 0x1e2458383288287 0x5841b981bb169e 0x10f40918709092a)) (q (w 0x2b4c47584d90062 0x25f41248e390692 0x8f456d80ad0102 0xae42e784130352) (w 0x354151824b0486 0x50c0d782c5019e 0x3d5c595414385fa 0x2640848ee48377))))) (q (q (q (q (w 0x50c20981d50102 0x38e41258adb0b9e 0x90c11e82b904da 0xae6238894e8287) (w 0x13ac27484b10b19 0x2cae607878286e7 0x1b12772c8a31ea9 0x3b945df4f9595be)) (q (w 0x173c63c85789dcb 0x165c10a85770522 0x16be2d7897a8aef 0x3e5e4518d0704dd) (w 0x3bd42e7818f0b95 0x1c920c7c3f30b2a 0x2bca2cac1dd03da 0x2b82392cae503f2))) (q (q (w 0xc6a669c36719a6 0x3bd641582fd0026 0x24e217fc2ff0c81 0x258a320c64b1f2e) (w 0x28b4792496383da 0x3d6a516c7a30f72 0x3d6e3d887e5185a 0x18227cbc31b0795)) (q (w 0x3e663dd87bd0fe6 0x1f8a0c7c18f139d 0x2d646554f9b9ce6 0xa4c0e64f9d881a) (w 0x1ec4251894e839b 0x3e7e25887b08947 0x3e8600f801d04e1 0x215c387835d0f21)))) (q (q (q (w 0x3e8e49887e490af 0x17527aec2951eb9 0x3e962e085bd083e 0x15f62b989eb0af9) (w 0x13fc2ee82a31055 0x12243d64fa789f2 0x113c3f78a968913 0x1dd407b86fc952f)) (q (w 0x1b5a7d4ca4308be 0x3eae75787150302 0x1e3222ac44f08a9 0xa547c04fad883e) (w 0x40c04d802e9f03 0x3ec601981249f5f 0x139c2758419097d 0x1aa614a86a8897f))) (q (q (w 0x3bca7d9c4570255 0xcc34c4ef38bc2 0x18e42d64095812a 0x2a5c52e45ad8b96) (w 0xc346c846398a8e 0x3ed6121896c9b23 0x155a6edcddb0c91 0x191a2e4c3c30b92)) (q (w 0x2766121824713b2 0x132426281b11825 0x17244d64c1393b2 0x20d22e4c1a91826) (w 0x17244ec86170c6e 0x1a3e1d0868e8b93 0x20d609482db0249 0x20824ecc06307e1)))))) (q (q (q (q (q (w 0x1c4a609c4cd0e32 0xc246144fb7869e 0x3eee10487aa9f73 0x24c27dec27d1631) (w 0x824195493188ee 0x21244558b269f7f 0x3f0e0da85d69f83 0xb1406a80cf02c1)) (q (w 0x3f1e34786909f8b 0x27927e4ca430df9 0x9fc2df4fcb8846 0x3f3e26c88369f9b) (w 0x302e6058c1f09e9 0x3aa27e8cc8f0a61 0x1ef2754c64b05ba 0x1ef27cdc7af1f36))) (q (q (w 0x61438186e31c16 0x382e3e7817d0302 0x1b8a7e9cf031711 0x25c7eac7bd031a) (w 0x3f5e0b9816f09b2 0x139c27584b318d5 0x3a6668d8e989fb3 0x3f6e10380871b75)) (q (w 0x158a157c0f9055d 0x24aa1f0c3e107d2 0x1c0a1f4cbf507f2 0x20245954a1b9436) (w 0x61437b4fdd8702 0x5f438a4fdf8dce 0x1e227f0cfdf0316 0x1dda7f1c78b09f6)))) (q (q (q (w 0x38dc0094bcd979a 0x3f9e10487fc9fcb 0x2aca7f4cabf09e5 0x36145698b6501fe) (w 0x15847194ab3994a 0x3fae1d084111b76 0x18842c989bd139d 0x2fd40f68d28937b)) (q (w 0x7fc72049cf9686 0x390606d812483ff 0x9c27f6c4ab1cf5 0x40c0b84fef9912) (w 0x6242754ff18126 0xd7438d41898842 0x209c7ca4ff38fb6 0x142c28285d69feb))) (q (q (w 0x1b746f286de9fef 0x234e46983809ff3 0x57a7fdca1f09f9 0x3041b840b5816a) (w 0xdc60028ba88183 0x1b5a5d4c28b1631 0xbfc1b74ffd8632 0xa441364fff8c8a)) (q (w 0x24b2800c1d50422 0xffe27a8db107fe 0x3cea4efca4113bd 0x16de4f684e90b6e) (w 0x29065588b0915a9 0x15e246fc1ab11bd 0xd1442b4b098b2e 0x7646bc50038692))))) (q (q (q (q (w 0x11143174d79966a 0x265434e85eb0c16 0x40162de853d06f6 0x401e084810b0d45) (w 0x3cf2083c10706e1 0x2e822d9c4e50b66 0x374a804c7150c52 0x337c29f8ab50592)) (q (w 0x1a6c2c485e10c12 0x1c5c4418f3d0b0e 0x178450e87110e0e 0x1c8423c847d143b) (w 0x181a55ad0090e2a 0x1c548048ab50b66 0x1c822d9c7210bc2 0x14f43044ab5923a))) (q (q (w 0x337c2348a1c99bf 0x287639085e1156a 0x12ac26c8a4509e1 0x16ce39085b3143a) (w 0x1b9a50ec4fd1025 0x2abc2ba4a4591e2 0x2ad609e8c64955f 0x319609e813b0d49)) (q (w 0x311c2d5821b158d 0x337e0428bfe958f 0x374e35a8cd71685 0x28562a98a150c39) (w 0xac526833b0605 0x323c7e88b8b000a 0x1a9c2f38fc2991f 0xf541e986591242)))) (q (q (q (w 0x168e2d187b69e7b 0x9c0158bd114a1 0x2f460eb8ea31716 0x67a751c2d100d9) (w 0xac5c54fc38136 0x1d4c23f4fd18a62 0x258c75147538a4e 0x322a4b1cca30606)) (q (w 0x24342904ea389b2 0x258e1318962921b 0x26c081888502dd 0x402e27c8d8aa013) (w 0x396e04082671cb5 0x40363dc8c070f45 0x403e077812d1fad 0x1c82808c1b705d5))) (q (q (w 0x341c67050138266 0x2abe312821d155e 0x1a7280ac2db02bd 0x139c27584ad0832) (w 0xe0223dce6908f6 0x399c279501784f2 0x40661318b7c9ccf 0x406e01480230d2d)) (q (w 0x8745c789370c31 0x18944d749378c96 0x130e20f84c2935f 0xeda5c7cde11de1) (w 0xbf26f0c1a903e6 0x3e5417e4ef1861a 0x407e3258a8ea03b 0x3322810c4ab0d99)))))))) (q (q (q (q (q (q (q (w 0x408e74d8f4b0a96 0x409673885470ead 0x20aa811c2952045 0x414588502785a2) (w 0x40ae0c28db8a053 0x36525acc49f16b1 0x26541be4d958a8e 0x7540eb8150932b)) (q (w 0x2e3e5c78dd4a05b 0x37561b0813f15a9 0x36aa672c1d919c9 0x17146d24dab939a) (w 0x40c623b86cca05f 0x108c2e085331cb5 0xab42ee4e5b84ea 0x16444b986b30c9e))) (q (q (w 0x5c11b81eb0b6a 0x319c130825b009e 0x5e27d856907ca 0x5360a7814d1105) (w 0x108c3fd839b1769 0x2122156c4fd0b62 0x13ec6e54591869e 0x1ace1b488c28b6b)) (q (w 0x164c51a89110931 0xac469947fb8c42 0x133c4568d169187 0x2ec460482990536) (w 0x25ea267c6fb1022 0x25aa2e1c5c315b2 0x2fc2e1c5c31992 0xd8462349119016)))) (q (q (q (w 0x4ec0b785c30452 0x2b440e786eb1a2e 0x21f434c84310c96 0x25c57184371016) (w 0x1bfa51acad3052e 0x12c479d4ad98d82 0x133c2e687050afe 0x87459585210a66)) (q (w 0x28d437e83a115b2 0x2b4c37a8fdf0826 0x25c57181b7052e 0x21c2267ccdb0dee) (w 0x133c2e880bf003e 0x336c04b829715c6 0x42417786ee899f 0x1bac09d816f01de))) (q (q (w 0x2f40db801f00de 0x25c7ef8271017e 0xdac6d7487199b6 0x37c0af8161146b) (w 0x261c37e4ad98276 0x5bc1e68b3910aa 0x2b64375813d00d6 0x1bdc058801f1016)) (q (w 0xa4c68b80970dea 0x1bba00fc263051e 0x3bc0848b2b105a 0x1bac09d816f1592) (w 0x345c04b864b1fbe 0x6dc66d828f0526 0x2c0437f4ad984c6 0x2b640ec86fd0d82))))) (q (q (q (q (w 0x2e403b806f07ba 0x192c7ef8263003e 0x1c9c66d80970dea 0x9d437b84cf0e02) (w 0x3d1c377401f90e2 0x4fc4b18b2b1603 0x3f7c37d812d02d2 0x7c139820110e2)) (q (w 0x140018cdb012e 0x33267b486fc988f 0x34ce2e085330a5e 0x311c0b780ef0056) (w 0x1c9c66d80970dea 0x9d437b84cf0e02 0x25da623c01f10e2 0x309a4bbc64b06c2))) (q (q (w 0x117c6e5c46508fe 0x3bc2e085332067 0x40d637b82750e4e 0x40de09e813b0335) (w 0x39ac0b28fed0e05 0x22dc0848e0300b6 0x311c81b816f206a 0xa4c68b801f04e6)) (q (w 0x25c7ef8871051e 0x133c380872719b6 0x2fac269401f8dee 0x59407382e307ee) (w 0x192c47c8e03016a 0x310479940b580de 0xbdc54880e78dfa 0x345c05a826303ae)))) (q (q (q (w 0x4340378e5110ce 0x133c37a8fdf0dd6 0x336c04b8baf003e 0x40ca05ac16901de) (w 0x219c03b843b0786 0x3bc00f84cf1fbe 0x2d40048ad90212 0x39a00fccdb012e)) (q (w 0x7c61e81cf03de 0x3bc66d80970dea 0x9c41499034803f 0x1c0405a8109003e) (w 0x7e66d8097099e 0x4f405ac13b0dd5 0x25c7ef801f02de 0x258c580401f99b6))) (q (q (w 0x1bec13982710402 0x39e0018005012e 0xf3c32d8f2b08b9 0xabc5a78987009e) (w 0x76437786fd0742 0x2cac07381b703aa 0x1ba40b7812d027e 0x1bd47ef86f90de6)) (q (w 0x1c043938cdb012e 0x7c00886f7099e 0xac13a8d3281cf 0x39c0778bf10052) (w 0x133c3808727003e 0x128200fc6f70dea 0x137c15980e79242 0x117c2ee846d08ce)))))) (q (q (q (q (q (w 0x3da437e853109f2 0x4437a86f90dd2 0x1bbc015802901de 0x1c9c7a940118216) (w 0x3acc38185470e02 0x1bda014c52f0a66 0x372c7e440118022 0xe840e085210a66)) (q (w 0x1bd417380290dfa 0xbc01a801f0dda 0x336c00886f70126 0xbc52686ee805f) (w 0x440b7813f000a 0xbe7ef8cdb0126 0x1174157c4df0949 0x3f2217bc16f025a))) (q (q (w 0xe6c17b43f7855e 0x336c0498011005e 0x14541fb402f8dee 0x76c58b86ee85ef) (w 0xbc0db82f70dfa 0x5bc096813f1656 0x336c7ef80930022 0x1aa008c6f70dea)) (q (w 0x9d412d82010d96 0x5bc08681d310ce 0x1bac09e808f00de 0xde412d402f836e) (w 0x3f422f42f78656 0x129427c84df1162 0x1bfc32989390cce 0xbdc1008209040e)))) (q (q (q (w 0x1ba401780090186 0x18b2017c1b70de6 0x117438284091d62 0x12a425284df0962) (w 0x1bd40db802f181e 0x2644382402f8dda 0x12942ee84b10546 0xad44e2845c87ef)) (q (w 0x12942ee84df095a 0x13e41fb8b2b0952 0x1be4374802f1716 0x3f7c00f80110dea) (w 0x1292017c6f719b6 0x2241d1840f09c2 0x1bb437b86f5005e 0x20471d402f803e))) (q (q (w 0x3bc062816f0caa 0x4b422e845f0746 0x6d406485dc87ef 0x20c4337867b0272) (w 0x12841e783d51e56 0x11b423384df1402 0x6dc0144139830a 0x4e422e83f70736)) (q (w 0x1be437986e9063a 0x7c37686f5030a 0xa637e802f0dee 0x119c1d182570975) (w 0x118c1bd846d09c6 0x1bbc18180ef08be 0x177445882a30642 0x1ba40db8b8b09f2))))) (q (q (q (q (w 0x95e09a86f50df2 0x248404483a3081d 0x138c23384df0942 0x2c5c07e43f788da) (w 0x117c1d186530cce 0x1ba412b83f708ba 0x4d437a86f90de6 0x12bc4184257826e)) (q (w 0x95c59544bb895a 0x1bb437e802f0052 0x4637b8011003e 0xfdc23180c5055d) (w 0x1bb400883a11486 0x1be437486f5003e 0xde419540118dee 0x21c10381371cf2))) (q (q (w 0xda43118b02803f 0xfdc22f4029827e 0x3bc04986eb0186 0x1be4374817302ea) (w 0x100a017cd850dda 0x6c1ce864f0976 0x7c1fb845f08ba 0xbe6c6802e803f)) (q (w 0x129426f8b4702ed 0x4f409d86eb0126 0x3f7c008802f025a 0x1292008ccdb0dee) (w 0x1bd2017c01f026a 0xde433a40118022 0xabe1088b9284af 0x1de21fbc10301d5)))) (q (q (q (w 0x1bda201c70101ee 0x208453f44cf937e 0x3b22269c9cb1032 0x27cc2e7462d8a26) (w 0x3a7a32dc38d0b3e 0x25f44f946678826 0x39543c3466f8b9e 0x1b2e72f85288cf7)) (q (w 0x13645458d97085d 0x1c9e5ff87de885f 0x2802438cde50fbd 0x158c15185d90c56) (w 0x1f6245bc4fb07a6 0x2efc3ef82a31bca 0x1894438496389fe 0x3b9462f8aae94ff))) (q (q (w 0x1f9c45b87df1146 0xa8c53f87af0f9e 0x72c4668870916f 0x13fc3e788b718ae) (w 0xa8c53f8b0f1592 0x175a438c9630fb2 0xf4c2b18a010c56 0x188c27d87e70c57)) (q (w 0x21c455883470fbe 0x32e2438c7af0fb2 0x188c564834506ce 0x23368088272916f) (w 0x1dec0db8f01068d 0xd14121826d03ae 0x3d545cf8cb892c7 0x29fe10e86251592))))))) (q (q (q (q (q (w 0x2b2443889631971 0xdfa4b1c625043a 0xd1c04d8b0d1fae 0x29fc31283450692) (w 0x258c4388af304ea 0x258e53f8099043a 0x258c4a3c09b128d 0x104c21189b292c7)) (q (w 0x1ebc3ef87271e4a 0x258c04082650402 0x33724d9c0970dc6 0x22dc3f387f51fd2) (w 0x1f8c3de8f4b09b2 0x280420984230842 0x2044d988710e4e 0x1ebc4a387df0f9e))) (q (q (w 0x1c9e04b86e312c6 0x37c0af8bdd1595 0x37e0d7814106c2 0x358c0d48c1f0ead) (w 0x18323fac97b0b5e 0xa141bd48718a7a 0x85432048b78d3a 0x258e07b8010928f)) (q (w 0x1e2c3c08f5f0f19 0xa3c65a49b38f22 0x165c27e4a7f8526 0x2a922cbc9e717ea) (w 0x2a2e32581af10f2 0x175a548ccb30fb9 0x161c3174aa58bc2 0x271c20645878972)))) (q (q (q (w 0x1cf43e08920938f 0x2b2e1488cc2955f 0x3d1c158812d1d1d 0x37b40428d2495b3) (w 0x2c0e7c787ac9603 0x2d22467c8cf0c15 0x1fa475c4b498c42 0x335c28785288fd3)) (q (w 0x3f0c2ba46c58d8a 0x2a4325857900c6 0x18e0eb821504e6 0x57c42b8fab0705) (w 0x347406a80cf09b2 0xa3c121824500c6 0x192c10a826d04ea 0x215c1be406383ae))) (q (q (w 0xe346d78af90707 0x2be626c83ab19b6 0x49a402c8050f19 0xb1417980d3019e) (w 0x3b4c32442c58a82 0x104c21e86110e12 0x16842e7897d0b9a 0x18843dc8d2d0522)) (q (w 0x3403e901485e7 0x4ec4b68db70cb6 0xa2c1a48eef0f76 0x1ed41c0837d04ea) (w 0x26c04c87370dae 0xd0c4b883468cb7 0x4243da82bf028a 0x25c604d80990e6e))))) (q (w 0x914126897d0f75 0x58c0af8f9d141a 0x4ec6968d3b06da 0x3eac182830901b6) (w 0x1ed43dc865b19b6 0x26439b87a30102 0x32dc9710136 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1338782651207984607975840436797446),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(8,123155503128600),(9,123160269013145),(11,20605244982263294928746597097901703202),(15,16617317536657478283405960470361022482),(20,139103120613533),(22,8560329705972183711912),(23,16617317568847848572012030991918186529),(24,123159598211216),(29,69823804520032289587585095),(36,9335174030110903369933),(46,111611974221965),(49,623992812715134183401216925869),(51,1126029114626760843),(54,1026919682966642856),(57,8486321987867816615990),(60,1139514620849135674),(72,1058442681200550027),(74,53199193202678539496857735),(82,74962256289212361784475745),(83,9039913525041905909856),(84,130303873360038),(86,114910240563337),(89,1135035756072149085),(90,5792975780659187466264),(96,76170001332538897415151752),(111,6899897521421455327370),(113,6936682921528952774796),(115,247615816250336019789310476294),(117,63173790476715710720688274),(118,524940984886627431325157736595),(128,100617461899411),(131,837770147750158471),(142,562982942730018863),(151,1425454),(156,2069053396900062461218135581401115),(161,9187564020133751349421),(166,563016476089622555),(168,8486502173637977514081),(170,86321730297995),(173,66800826086393288456257672),(196,436897547668365329),(199,76473782548158868191199412),(204,91819019944070),(205,94018043199622),(206,98416089710726),(207,124804368777350),(208,14905419600110310195234),(209,92918531571846),(210,95117554827398),(211,99515601338502),(218,194620672491619),(221,8707921675161204768911),(225,2089335797133173826439968242941962),(227,10846928735012546469894),(228,10847144907794660253719),(230,96218610016391),(232,136901479964807),(238,819750800968704134),(239,1035923583082487942),(240,1035927981128999046),(241,1035927981531652230),(244,481942341645951023),(248,9187437916593593720982),(251,58830784946218),(255,128102769434758),(261,2170465435547780508135207559380998),(262,247610677356250354299502420008),(263,10994736881380184383498),(273,76473450479738993033724076),(274,1053944579064430763),(275,1053937981860438154),(276,1053944578930204810),(280,508960090381475872),(281,8892393620597372199057),(299,265742617873342497),(317,544997684566941737),(322,15089945614031377539106),(326,2271877479334687806636249575604240),(338,9150639005135377129515),(342,5030617007467878521932072566251537),(343,1139513522277179565),(347,1035911485299933273),(348,68725986557977),(349,623997044287575754777094971572),(352,102266796671155),(353,100067639189650),(354,626472923480504639755627323545),(377,344407464903274222875320930474391201644623),(378,136901480046743),(379,2176927492972508094490),(381,136901547188390),(383,1139548161054572717),(395,136351858475160),(396,3154378769),(407,1062978719843836079),(408,8855274904080005603375),(416,75566497648920365718945964),(425,68727597391901),(431,2515266397298923014271456770277404),(440,837770147750133895),(441,1134990675491291168),(442,9335151509361906786461),(449,138550948626464),(453,14794739153262386675778),(466,463914747386011655),(468,1058468520059568296),(475,8633913992795529773222),(478,127008761258150),(485,8412544060560386654376),(493,15705186507),(496,58830449418317),(497,51132592922694),(500,1121528813870227632),(502,8670974116327983480970),(503,1008885487811043375),(504,14832722058),(505,1126029114627170474),(506,1139534414541709485),(507,63173790476715710720655495),(511,68917073752780509010862221),(512,626473226929705883596731383960),(513,1080963976328511511),(514,1080947480969617441),(515,9298240005709218037820),(525,1080962878159519856),(530,18777373921608059924081185396179214370),(535,1139547610225057937),(537,1139547611097399374),(538,123709555286161),(554,9187559539076595622088),(573,123314123386399516724035609),(575,9187523502580377649304),(580,131956831289415),(587,136354476007576),(589,819754099772031030),(590,9150593986187239162008),(593,9298275989426595807264),(595,8634085118580951318587),(603,14942313110799596929053),(605,14315123814493904764994),(607,1010196854678518973768973959200),(609,4612194978516896579613),(613,9187505493132355174557),(615,1008889885857873975),(617,9335137994166656286873),(630,8597223194669492920470),(631,72846193360510996046348500),(635,1121530462130856089),(638,1917155),(639,1884387),(640,76473561115165242275889329),(641,9150422813660022513722),(655,8634112177562647789606),(657,56631426146342),(668,9298275989429750079520),(672,1139547609419407541),(673,13282196222757367775272),(674,13282196226605859799080),(682,810742502202146832),(683,1080992019110232232),(684,9335169526511208628397),(685,1117024664621220008),(687,68727262240860),(699,1126032413765787821),(701,117269494126185788209430562),(702,9224430507025579278504),(707,68727262289997),(709,720963),(710,1134990677303369817),(711,307042076882487431396084695084),(712,32439284244506),(714,623994626214580098034163835014),(715,9187564043224569217197),(718,8855446045266509766737),(721,1035951069798907993),(723,8855504637148823773366),(724,1135039063399415980),(725,9224398960386234507403),(726,9261351021170822717648),(727,76171551088751611135754412),(729,1116978477884383260),(730,563012083009773647),(731,4612194978517769216032),(732,544997683829080096),(737,2787921221068797844831402280717499920511492238),(739,14942407690241203339330),(740,9335174021313803460781),(746,1135039063197065294),(756,8855139800491848597592),(760,13724936103172250435636),(765,138555110105300),(766,9224489064268377325748),(767,136355885252788),(768,138554908508340),(778,131957033476281),(783,1139536065151565969),(789,68726658187343),(790,134702188298408),(796,76171514199764864455123144),(798,74961887318280648151580769),(799,16443482301),(800,76171182131347190803980458),(807,14351864145614343323654),(808,8389599282),(809,14499438098204019736582),(810,163425615864559321056148537350),(811,14315123789751604543522),(812,14942159955973048975366),(813,344407298729475008996635187780609358553184),(814,15089887040847405711394),(815,1053944579802652841),(816,13624123489),(818,3350799),(819,15101296721),(821,3350807),(822,508950193299922958),(823,9335178533710866120880),(824,3813556050376204653391370993729676),(825,14499591230488700059682),(826,270248416926638127),(827,1135039062928728152),(828,14499591248083033849922),(829,139103590383674),(830,8228090126223656927371),(831,10884029392041627942946),(833,76171514195260714266558664),(834,1040433780853498025),(836,3350827),(837,9187564044322335940742),(838,9150666051479267909830),(839,544997684500291663),(840,1035908187906162790),(841,75264524660127665212891353),(842,481939041500487727),(843,1058448728514674830),(844,6494033123002691993736),(845,14942313105852063088706),(846,15052993570294320398402),(847,1080944184179867760),(849,702641815480746012),(850,1116972981198831736),(852,1085468677548400809),(853,1135043461646254168),(854,1053922586415644778),(856,19940691821695221934719340174572306466),(857,9335178522162705440877),(858,1026919682631073959),(859,76473782561672416254722225),(861,65289816507438526236926088),(864,58830784954447),(865,68723436568605),(866,8523206508404574322854),(869,8560329705972183736494),(870,9335178522158275690528),(876,66528037625944),(885,684627416971264024),(900,132505983885488),(901,14899396635),(914,1040455770481967273),(915,1116995523670302840),(917,819735405792378934),(919,837749804301860922),(921,80273610948686),(923,1008886590141939808),(925,138553498763290),(927,69520097645399546329940136),(929,819738705199775887),(931,68915745429563624255717533),(933,75566497644411818020651146),(935,1135006073687965820),(937,616564265785070701028329062551),(939,127558852821201),(941,75566534713553545852207242),(942,1675407239156613204),(943,810742502202245148),(944,1080947480969617497),(945,9529679895),(946,76473192009125538680750227),(947,1085497266528428177),(1012,783705507583279118),(1013,508960089509019718),(1014,6980165667),(1015,125359158403281),(1016,13282196222757367775281),(1017,9150621011627119288416),(1018,41875753083716566619811573728017522830),(1019,544999334170386520),(1020,100617260703894),(1021,9335169526511544508568),(1022,463901001410535466),(1023,837753100084912186),(1024,7583686688),(1025,1080949679992873053),(1026,1080966175620202557),(1027,481917598943272974),(1028,8389091376),(1029,109962371203209),(1030,1139548161054187691),(1031,15100723342),(1032,1139543212648366288),(1033,1044962122311065775),(1034,9335178533710799323338),(1035,123709018415257),(1036,9335137994166656286936),(1037,1134987379708313724),(1038,837755852756664378),(1039,702645111263797276),(1040,1139536065151606984),(1041,1040432131049119914),(1042,7822338331537795268742),(1043,139105000005852),(1044,792729753295634571),(1045,1040432131183337622),(1046,32439284318230),(1047,1117015865104736310),(1048,14315123807345938333762),(1049,139105000005820),(1050,972877035583225992),(1051,16980361403),(1052,122057535996043),(1053,122056126701715),(1054,122058341294227),(1055,1040432681274458250),(1056,122058072793223),(1057,67706745750898610778406958),(1058,999895334879674507),(1059,999901933358727307),(1060,32989308706842),(1061,68010231755555856700014646),(1062,9298280537558256320614),(1063,1139543210634641553),(1064,1085494517078286505),(1065,1044962120432017583),(1066,1040432130981970062),(1067,138550948626493),(1068,68722698223645),(1069,1035930179346415677),(1070,1466484),(1071,1135035759427665981),(1072,544997684231585830),(1073,557140121031213908621675118728),(1074,1053968771675086944),(1075,53198934853679317580349574),(1076,842269899086766219),(1077,1116971880478531599),(1078,16711983288),(1079,102816686727315),(1080,66528037503049),(1081,132505715417264),(1082,132506990485703),(1083,138553498763357),(1084,1126029113016426669),(1085,76171182131347190804258988),(1086,792727552393306248),(1087,136904298659993),(1088,136351858475181),(1089,68727597662268),(1090,102265051635847),(1091,833263249520951440),(1092,1135037413930401964),(1093,1126002723596443802),(1094,2028448957264014187361744988487686),(1095,1121515066819567671),(1096,8120893525),(1097,481917598876090382),(1098,138554573168781),(1099,55616786497414924738887814),(1100,68727597391927),(1101,8633913992245169733770),(1102,3959873558),(1103,463924642386993199),(1104,8892393616199057277072),(1105,1126029114626662539),(1106,1139543212648317098),(1107,3959685149),(1108,1058448728581857422),(1109,1139548159443116093),(1110,1139543212648267957),(1111,134700644655253),(1112,6577152055),(1113,136355885293748),(1114,1139548159443697781),(1115,2292159898610742275262896822190114),(1116,1139548160517701813),(1117,103915594293390),(1118,96218677321870),(1119,8633913992245169840270),(1120,9298244509318174744777),(1121,792729745711652919),(1122,5132068672590003842837173687787665),(1123,95664424280114),(1124,9039909001651069100186),(1125,131947905556497),(1126,788223402808107058),(1127,1135043453660102734),(1128,15637356632),(1129,131953073455136),(1130,131951059410991),(1131,563012083009683516),(1132,563012083009585200),(1133,122057267462283),(1134,132506252443793),(1135,131953543487632),(1136,851282596235452572),(1137,1121521666642092236),(1138,6752183929749633368111),(1139,136351858401432),(1140,1135007165615358000),(1141,122058140213395),(1142,122058072965267),(1143,8121122841),(1144,8389599257),(1145,1121523862846480534),(1146,6973684503214254375056),(1147,1126002722925264928),(1148,129204361674891),(1149,842270998464250006),(1150,8486326530506415587462),(1151,1035949972368244883),(1152,2028404386284037923462673126735878),(1153,1085492869623087313),(1154,1135044010866049236),(1155,122056126636171),(1156,9261238417431947583635),(1157,1117016417545855128),(1158,9187577528178417647654),(1159,123709958095049),(1160,187094226067419889212182256627168360121262088259772558),(1161,14564253830),(1162,508960090112655377),(1163,123707608735891),(1164,136905573990569),(1165,9187505493132354756753),(1166,8389599320),(1167,8389402698),(1168,247613398214211335395356065798),(1169,127007620407462),(1170,58830449360955),(1171,563012083009732682),(1172,7674741834561635860620),(1173,1121528813870252208),(1174,1026944424662892697),(1175,132502963167313),(1176,1085481867526012953),(1177,69823878608786598065922194),(1178,8892375597952793968813),(1179,75264303285683031262011567),(1180,1058470172212674698),(1181,900821639964467334),(1182,138555176919241),(1183,84672462856331),(1184,76473192009122789901680778),(1185,508966138500882511),(1186,1085494518957400233),(1187,76171182131347190803980461),(1188,563003285641101341),(1189,6510010393),(1190,103916131229846),(1191,68725987016736),(1192,626472924513770026206316077244),(1193,3691397145),(1194,53332488683545),(1195,1466466),(1196,19940712101622899919530775388484861986),(1197,508966138030972975),(1198,8486331036855090659496),(1199,1067476821644869837),(1200,544997684231815238),(1201,1008889883105959959),(1202,1121523315976634537),(1203,1040455771220271273),(1204,1121523315976364201),(1205,127558852821192),(1206,9335178537559492362413),(1207,1121530463808970968),(1208,75566128709533092675706976),(1209,307042983687456028022492430370),(1210,5132068675008003069529822743593160),(1211,8228090129521117946003),(1212,123155771932705),(1213,1126029664987136204),(1214,132506990485680),(1215,1121528812594897041),(1216,1269852),(1217,123709958037712),(1218,900817241917956230),(1219,508963389251903562),(1220,1121528814205984976),(1221,53330340872209),(1222,15101264077),(1223,123705394077835),(1224,139100771729565),(1225,563012082808250445),(1226,15089999657226100555808),(1227,2028448958170856148560897942634506),(1228,999920074092609675),(1229,124806851911818),(1230,69519950035413761118060678),(1231,9335178533706839466141),(1232,67103500510853794400239756),(1233,32040297801453765893636102),(1234,1053937981860438159),(1235,123616539322239865447612450),(1236,75264524642039040540377120),(1237,9335110972568892022937),(1238,15101264080),(1239,8670816494189987397802),(1240,1139544862318485724),(1241,76171182126821592487378992),(1242,68727261847581),(1243,6174498845),(1244,15101296856),(1245,8389599261),(1246,1139543212648317149),(1247,5906030617),(1248,842269899086971035),(1249,508960090381549647),(1250,247613398214211334845600251910),(1251,247613398251122837391528837134),(1252,2007138),(1253,1085491220154228889),(1254,132505983983792),(1255,75264524664630714949877934),(1256,20771540470983943131799324541116284994),(1257,15234195511),(1258,277330306866150144393750085666),(1259,436892599530430478),(1260,14832722063),(1261,14899331095),(1262,463924093234847758),(1263,20771641892937597656624166710293200930),(1264,123160135016604),(1265,48383813828615),(1266,62129655382033),(1267,1121528813870399688),(1268,100616790794378),(1269,130304208887976),(1270,68723436552224),(1271,8389091357),(1272,819750800968704143),(1273,9335178530960275210428),(1274,9335178537559492624589),(1275,123709823844560),(1276,8264843986837359869978),(1277,16442155063),(1278,117570471157442691406618630),(1279,1139543210835968173),(1280,7181402191),(1281,8190836286325984190491),(1282,1085494518957547718),(1283,1012659133566734209357168435218),(1284,9335137998015148269772),(1285,1548320),(1286,1139536064882999453),(1287,8855473044874041090065),(1288,1450016),(1289,70727916101855220691492891),(1290,1121528812863619241),(1291,9335178537559157080281),(1292,136354476007629),(1293,1116976278525452348),(1294,1053969871657164975),(1295,15772401851),(1296,1085434037160050720),(1297,128658431598790),(1298,66526963695648),(1299,222108463186019),(1300,13318999609771288756258),(1301,563016481458970716),(1302,9298240005718076555306),(1303,1040453572062797962),(1304,1058448728984338571),(1305,9224214310052061986962),(1306,8265136751053131653277),(1307,1058449279075721355),(1308,9150598492535846928536),(1309,247613398214211335397839224850),(1310,8892357587953002447060),(1311,74962256266694364788621456),(1312,76170997447705630625464474),(1313,6912933967),(1314,702645113143107612),(1315,837755300987248698),(1316,14899429391),(1317,9335178535360469369037),(1318,837770147146154130),(1319,8523233532199885226119),(1320,127006076756103),(1321,74962256293718160435437736),(1322,68725986992208),(1323,127558852821209),(1324,1121521666105114777),(1325,1135044010866090200),(1326,76171514199764864455123160),(1327,1135044011470029001),(1328,1135009369000697907),(1329,1121523315305160857),(1330,100067437764751),(1331,1139539913106604205),(1332,16980467934),(1333,8389091360),(1334,1121530463204597941),(1335,1139547610493149365),(1336,1139539913106481325),(1337,1139547609687875765),(1338,8302034749397180588172),(1339,9298276029012973977660),(1340,842273746773524627),(1341,1121523865061089449),(1342,1139539913106366621),(1343,8412526042863006523534),(1344,138554908508349),(1345,1121523315305275561),(1346,122058072866963),(1347,9335174030110903435433),(1348,8892357587953001930905),(1349,8670974128423618134189),(1350,1139547609419415733),(1351,9335178538107838890165),(1352,9150666053128802877545),(1353,626473226929705890196754301137),(1354,117570471080877648846643206),(1355,8892375604000712237256),(1356,9187582063123053093072),(1357,626473226929692370600772370637),(1358,15100723215),(1359,138554908549300),(1360,837770698043064486),(1361,508963388043436046),(1362,8389599330),(1363,122058072858766),(1364,9150620967647124004911),(1365,6973711533054597242934),(1366,819741454247182390),(1367,569483248779083929487837118470),(1368,1058448728716075162),(1369,1085489567732277393),(1370,999885439006548107),(1371,129205167079563),(1372,1116992771535577142),(1373,8389042208),(1374,14315123789751940145186),(1375,1026944424931295389),(1376,6510280733),(1377,3959857184),(1378,14905419600110645796898),(1379,619038935314278669487212421254),(1380,1126002723327918234),(1381,1085496714558021798),(1382,6715258910908740976686),(1383,6509797402),(1384,1040428282691068039),(1385,132502896590993),(1386,1058449279075868826),(1387,564566249851293671611146838159),(1388,78069285445674),(1389,1085463729074946190),(1390,8486322025257252274310),(1391,1139548159443640499),(1392,1139540462862303419),(1393,1085463728604979342),(1394,1044962122311000233),(1395,8892389111500186714283),(1396,123707608768654),(1397,842273196279382070),(1398,1040455768535548038),(1399,990895282651816076),(1400,1049465169229701254),(1401,1040428282691272873),(1402,1126003273486385299),(1403,1080963972637270070),(1404,41875205337322820687449695521770389638),(1405,9150666051479267565734),(1406,134702389682322),(1407,8523422707025748263080),(1408,8486322008206566809615),(1409,1080943082922696719),(1410,9150670557827942441133),(1411,1035913683047768091),(1412,9224457533571145769130),(1413,1135011021960126620),(1414,98416425255046),(1415,9224214310052397531275),(1416,1040432681274695830),(1417,788210208669253766),(1418,8523413684433464967302),(1419,3959873574),(1420,32438814482449),(1421,9224137733459059073075),(1422,1040450824424702118),(1423,842273747645841542),(1424,69520097640890996886749318),(1425,76473782561663618685304988),(1426,1008908579233275962),(1427,7785111607),(1428,8892123369431062618246),(1429,1008908581313396769),(1430,29922832695026112912244742),(1431,4564091871487851971928147270697094),(1432,6863013036624933150855),(1433,69520097640890996886749327),(1434,127008760782983),(1435,1135030259722166361),(1436,100065759912075),(1437,9150593965844059193433),(1438,1121528812057993369),(1439,101167352037514),(1440,8486511180284925698087),(1441,1121528813870399654),(1442,122055858233491),(1443,1237080),(1444,76473819401112416853278888),(1445,122056327938187),(1446,1121528814205796553),(1447,56630218186766),(1448,62129386938385),(1449,1008892086827352125),(1450,122058341326998),(1451,9224457533572756398253),(1452,4169401060954806116366),(1453,76171182126842483678380079),(1454,68723436568618),(1455,8412526042313250930856),(1456,837768498281513018),(1457,122057535963271),(1458,122057535987847),(1459,8707800051580771631158),(1460,102816149790859),(1461,75564800543960885569470610),(1462,56826413423925238221193362),(1463,846779545692610707),(1464,842269349062525062),(1465,129205234262155),(1466,8523413677836462317741),(1467,75567051289957547115929773),(1468,1117024664016519257),(1469,9335178537559156818100),(1470,9298244509318241452204),(1471,999901931882307726),(1472,6936818044360979538062),(1473,99517547561103),(1474,1085463729074913426),(1475,1004405533187612826),(1476,122058072866969),(1477,127008760971398),(1478,1117015865373171770),(1479,9335137998015148032176),(1480,544997684567400496),(1481,1139513522277163178),(1482,6862977020473640075402),(1483,788223954242453654),(1484,9335169526511208620205),(1485,1139539913509036205),(1486,96217603424395),(1487,9224214306203972616334),(1488,138548934877277),(1489,1008891537675518010),(1490,76473450461725696653500592),(1491,833266548525547670),(1492,62126366629905),(1493,75868655510502512621174958),(1494,1008908581582118970),(1495,6457139632106493821062),(1496,1139543212648366256),(1497,8486335539904828006570),(1498,58829241442374),(1499,8302034744999134077076),(1500,96217066496016),(1501,68915745429565822809120915),(1502,999895334879699079),(1503,1058470169796796554),(1504,1116971880478941265),(1505,1134986279055695888),(1506,1126021965251305611),(1507,9298172445126060310684),(1508,136354475474966),(1509,56826413423925238221193367),(1510,1053968768856514614),(1511,53199082445646305766228104),(1512,1040455773636190383),(1513,508963389251903502),(1514,74961665880791119660499092),(1515,9335178504020361101482),(1516,6789199049178161004692),(1517,102814606057614),(1519,56825859908998741122744458),(1520,1058470170803527855),(1521,15504023778),(1522,1892581),(1523,138553297805468),(1524,1135030816055304348),(1525,76473782561672416254722220),(1526,1040455770549117063),(1527,1026944424327389329),(1528,96768768532615),(1529,1040432681274704047),(1530,1121528814205984944),(1531,9187577558973266985127),(1532,122058341474443),(1533,7969898747490334834833),(1534,788210208736026657),(1535,58829241442318),(1536,96768768688143),(1537,1139547610761617589),(1538,1139544862318485692),(1539,58830046748698),(1540,1085492868750647441),(1541,9150666052578712469672),(1542,486447590205251631),(1544,1450044),(1545,1139534415615557660),(1546,6509953049),(1547,58830784872486),(1548,1116994972370542650),(1549,1116992773347287094),(1550,8855378519866314449039),(1552,9150269687976908865625),(1553,828762946549137542),(1554,123155503849561),(1555,136354475475033),(1556,837770698043023529),(1557,131955691233424),(1558,1135035757279961163),(1559,83569393999950),(1560,9187564043223428407462),(1561,1053965468308422745),(1562,96768768655499),(1563,35),(1564,626473225859542497153061650576),(1565,999895334879584279),(1566,128104850071694),(1567,9261387053816064991401),(1568,1044958271201542233),(1569,842264949606695046),(1570,9187564043223495475352),(1572,626473224678613065227280441392),(1573,76473708761182573218447534),(1574,1116993322700849286),(1575,7969822201690302128264),(1576,9335156008563756302517),(1577,66528037625953),(1578,53330273763357),(1580,84122774093878),(1581,1040455772226838663),(1582,122056059527303),(1583,72846451628415734097707150),(1584,463924093235093521),(1585,1135007169776623670),(1586,1116979029653635192),(1587,58830852251686),(1588,1134986279256858705),(1589,702640713217220636),(1590,8744810635517526139046),(1591,579418809391159452893722058894),(1592,9187505493132355174604),(1593,57181517504550),(1594,101167352160403),(1595,1085496714625130601),(1596,14027415690),(1597,76471457997153916479946886),(1598,102814740168732),(1599,16779141349),(1600,1080966725309087856),(1601,16175112368),(1602,124806315221163),(1603,138553901154375),(1604,614091105974070521880817033383),(1605,122058072891539),(1606,96768768565387),(1607,1130530512345325734),(1608,9150666051479267508390),(1609,132499272114208),(1610,8412544060559849750675),(1611,9298276032309361516649),(1612,122057536020619),(1613,96768768524427),(1614,123706803404945),(1615,5756041752418271895585),(1616,824243954093621272),(1617,828762948495360138),(1618,122057535963281),(1619,824254949210833034),(1620,136904768463029),(1621,1008885488952279121),(1622,8117414168678488023180),(1623,626470506330030858474769252497),(1624,76171551088751611135492266),(1626,8412526041763293757582),(1627,85772108693537),(1628,1116991675178483832),(1629,102266863665287),(1630,1085468127255675049),(1631,16845586574),(1632,824258249557745814),(1634,76473450479738993235148974),(1635,626468388938715869480406302854),(1636,1035911482480721942),(1637,1085497268139065425),(1638,9335169523759611076788),(1639,9335178533709792256157),(1640,83571004612686),(1641,9335056924972766609581),(1642,9298276004824792498293),(1643,124806650757288),(1644,8412557571359201657000),(1645,123155504037921),(1647,481929145895739409),(1648,1058449279075877039),(1649,619038935314314707081465405594),(1650,8671010148973494280327),(1651,68915671629080378624761991),(1652,124806852108455),(1653,1058442131310518414),(1654,1139544861982556347),(1655,1080947483117223969),(1656,53331012018201),(1657,74962256293718157952106630),(1658,1126002723126591549),(1659,8120377366),(1660,9224218816401475289258),(1661,68727597662237),(1662,101167351849095),(1663,136903225057464),(1664,62871669594184056575180936),(1665,96768432914478),(1666,563012083009683485),(1667,76171551088751611135533226),(1668,69823878640316744065187990),(1669,1135044010865787060),(1670,3691298841),(1671,1053969318881452207),(1672,1121521114201645228),(1673,1139513522210095258),(1674,136904567079064),(1675,810742502202212376),(1676,1053941280395296874),(1677,824254950418882710),(1679,1026919682631098536),(1680,8633724806971932868687),(1681,98967590600782),(1682,1035927975088218151),(1683,1080963975791575094),(1684,75264524642109965081100456),(1685,1035930174782824506),(1686,123152483745867),(1687,56628808704047),(1688,1121528813870399705),(1690,8633913996085943459883),(1691,9187582063123052830896),(1692,623997044324487282064853745838),(1693,1008905284121591904),(1694,47153494062834282639663137),(1695,70729023428980979902038154),(1696,70729023428980979902242951),(1697,8412728729588001734813),(1698,1035926881885814886),(1699,9150620988537844391975),(1700,9224430507026921242763),(1701,136354475729047),(1702,16711983320),(1703,1053968762011246606),(1704,623989487467996328087736451217),(1705,70730646787499302584705038),(1706,68723436609578),(1707,1135035756071837744),(1708,1080965627274182828),(1709,1121498023584800846),(1710,8486313016408595357767),(1711,128658431598801),(1712,1067480117562171565),(1714,103364630249546),(1715,15100756110),(1716,84672664158343),(1717,122408351372412926619615298),(1718,1126023614518747293),(1719,90068884532268669761585190),(1720,544988886527975456),(1721,837755302798901281),(1722,9224218816401206624403),(1723,11207663671),(1724,9150666051479267565703),(1725,1044962122310049847),(1726,995412625906122888),(1727,4612231016111686524976),(1728,122056328028307),(1729,1135035757280067610),(1730,122057535996049),(1731,1058442681200525451),(1732,9224430507023834407051),(1733,127008760971407),(1734,122056327962763),(1735,1121530463808970936),(1736,1121530462734835865),(1737,1121523315976298665),(1738,76171514199766513923522731),(1740,1026944424595398801),(1741,8412728729584041926801),(1742,86321931640974),(1743,9335137998015349260457),(1744,123154966626337),(1745,1053965467771551777),(1746,8597218666330316988586),(1747,6510043165),(1748,1053965468308422689),(1749,72846193360510996113129629),(1750,9187564041576979874012),(1752,8412728729588269785233),(1753,76473745654666872280039645),(1754,8264798946442770391065),(1755,9335137971074227364009),(1756,53331682918429),(1757,463901001343385614),(1758,9187564045425673085073),(1759,7674638264415126954119),(1760,1121528812863414441),(1761,64080595611957619311370374),(1762,10335993871),(1763,68727262158908),(1764,481918149437308975),(1765,8560298156584596602969),(1766,262474119626483820735846744098),(1767,14942159969718018203654),(1768,1085497268072161446),(1769,75264524642111064458494120),(1770,1058448728917401757),(1771,544997684231659537),(1772,1085494517279613073),(1773,626472924218550064532705214649),(1774,1126029113016328365),(1775,7674633759716256391310),(1776,8634125667475641458857),(1777,1139548160517415093),(1778,7181492274),(1779,7583793199),(1780,1080949678986199128),(1781,138548934721597),(1782,8486322008206566809616),(1783,128658363957391),(1784,76473745650164369345388712),(1785,9187519003928619770025),(1786,13429788193594314154028),(1787,1085494517279621265),(1788,1382798666589732142444542366306068702817484834),(1789,62126433886240),(1790,544997684231667760),(1791,1139533315029967005),(1792,58830784905258),(1794,1103501218134016168),(1795,75264524628598619127914653),(1796,136904298651801),(1797,9335169516058465017885),(1798,128653330047004),(1799,8855491051025005592590),(1800,355810761995796497),(1801,1135011022027235484),(1802,1135043453593067613),(1803,8375673092610127626397),(1804,9298275991628773335072),(1805,68727597703200),(1806,84672462856327),(1807,9335169516612718272666),(1808,1067475719784079514),(1809,1121523314097250473),(1810,548886),(1811,96768164479022),(1812,3288653839),(1813,84672664182919),(1814,2751725585),(1815,9298280541963685273649),(1816,119303521828896),(1817,463924642990972975),(1818,8892380105951139266737),(1819,8486322025807343861928),(1820,1121528813870096557),(1822,66526963793952),(1823,9187527987483609186358),(1824,7969700589106730524808),(1825,131956428898385),(1826,8486150848334338334799),(1827,8892375577609412894888),(1828,100067639189653),(1829,9187577550176569983128),(1830,1085494517749383337),(1831,842269349196734606),(1833,71333523232276441975726225),(1835,1139547609419391129),(1836,468430991397412911),(1837,69821997018355485475725329),(1838,463901001410535438),(1840,76473708738657975461699763),(1841,9335174030110903509197),(1842,1040427732801208465),(1843,1085491220154286256),(1844,53331616178208),(1846,481941790279524399),(1847,8117274542246364078220),(1848,1121528813870252205),(1849,508960090113040416),(1850,9335178533709792370861),(1851,9187564045425672847533),(1852,2028404386284037909953523109478414),(1853,66526963794000),(1854,1139536614840328348),(1855,8228094636420958159018),(1856,4624936612328326437093035213947016),(1857,1134986277444886544),(1858,74054676273596627674144918),(1859,1008927826593251472),(1860,1135039057962598461),(1861,76472970810329540158881946),(1862,66498631664601462463430801),(1864,132502896615563),(1865,990878239617589387),(1866,481917599077490714),(1867,6899911046515867697290),(1868,68915671624572380950765718),(1869,1085494518957334697),(1870,1121496924475957398),(1871,15101296848),(1872,85767141941275),(1873,123707340333203),(1874,8523238031402606968974),(1875,8560298147783671144519),(1876,1139533316036698293),(1877,9335174020214560587957),(1878,1121528813870317752),(1879,85771571437601),(1881,8121024609),(1882,9335174027361587495093),(1883,1026944424864284817),(1885,9335151512112028033195),(1886,9187505471138766872729),(1887,9335043388333347782801),(1888,8670987650767372263578),(1889,96768433111086),(1890,6383280598767641903238),(1891,9187564046524177907889),(1893,9335178504019824165018),(1894,1080966172666945587),(1895,9187577554574280925337),(1896,8633778821027248619567),(1898,9335178537559492665549),(1899,9335137993614417158313),(1900,6789217056979600720008),(1901,9187518980838741131402),(1902,9335043392731394293913),(1903,1139534415682797725),(1904,129205167054880),(1905,76473745654671270729228504),(1907,6493961058811382947976),(1908,9335174032310597427345),(1909,76473745654651475627057297),(1910,9335079424828693086347),(1911,1008908581582143520),(1912,1121496924475826326),(1913,563016481458970684),(1914,5030609577711838081359729759944854),(1915,102259816136733),(1916,76472970810342185415057565),(1917,9224435015573143109770),(1918,127008761127081),(1919,1058470169796796589),(1921,14966702233),(1922,689133765914607694),(1923,563012082338488352),(1924,7181295642),(1925,139103322177693),(1926,128100688584721),(1927,1139536065151049873),(1928,626473226929687874695780016300),(1929,10133889074),(1930,76473782584190414391574709),(1931,815235655328219274),(1932,96217603424401),(1933,842269348122992663),(1934,96768768655505),(1935,12683968544),(1936,139103322112157),(1937,114905475383328),(1938,59380809195562),(1939,128655074705434),(1940,1062978720112394283),(1941,15052993577442018426946),(1942,53331682918425),(1943,3959767069),(1944,62126433763345),(1945,56630755057686),(1946,8191174110180952555574),(1947,999883789940375606),(1948,53332219789341),(1949,68726725247035),(1950,20771256487530769893854578358305832966),(1951,9261292469422830854289),(1952,1135035759427666013),(1953,132503030833198),(1954,563016481458970683),(1955,32439284351002),(1956,62125561430054),(1957,1085494515534741673),(1958,76473745654670720771915854),(1959,8264979098120822931488),(1960,1139543212648169641),(1961,62129386946607),(1962,1058448728514699406),(1963,14027415695),(1964,9335137998015349202993),(1965,9298240005718076784654),(1966,8892357563211104788655),(1968,128658296127538),(1969,684626314707804176),(1970,563012083009585199),(1971,2028481147634192094949026859925510),(1972,6912860182),(1973,1777815),(1974,8486150840636548497424),(1975,1777686),(1976,2007090),(1977,1080987066072694873),(1978,1080959577744703520),(1979,11677868092),(1980,1080987066072694806),(1981,702640715096104976),(1982,1053965464550211663),(1983,579424854020289055635369484460),(1984,1121528812326477993),(1985,1080992568865325106),(1986,9335178522162370076818),(1987,1085495067505189009),(1988,75566054927062595078873230),(1989,1008892084880891931),(1990,15101296841),(1992,72543814020832698044776476),(1993,8670987650767372263562),(1994,76473782489603823409397928),(1995,74961813355662319786721432),(1996,9150666050929377050720),(1997,9150666047623862616096),(1999,138544975421518),(2000,96768768417927),(2001,76170001039769182944296992),(2002,76171182126781460783046704),(2003,124806852108438),(2004,1035927980054609999),(2005,123155772473377),(2006,8855274878243026100282),(2007,7305698874393506152583),(2008,7969682573058819367047),(2009,8154433775209471484040),(2010,9335178537559492272301),(2011,85767141957691),(2012,837770147750289561),(2013,1053885197717987371),(2014,32438747373585),(2015,481918149437284378),(2016,9335178522154114670618),(2018,8117405160930953896076),(2019,569496548955595773640415469647),(2021,62129655373841),(2022,62129655382063),(2023,16980385979),(2024,127008760971415),(2025,100616992145561),(2026,1117015862554853409),(2028,702640713217277984),(2029,3800385095994014294027),(2030,1008908581313945648),(2032,123155772538913),(2033,1053968769124950074),(2034,569520126145240954462455267481),(2035,3948067134974747607087),(2036,8412728729587464863901),(2037,3948067145969863876622),(2039,614091105974070521880817033358),(2040,999883789940433031),(2041,1135033560404377661),(2042,9335178522162168692904),(2043,101),(2044,1053968766305976336),(2045,15235530939),(2046,1008885487811026976),(2047,76473782561661417917153436),(2048,8892172917275381571719),(2049,9298285006525415243837),(2050,20771641885508445931559944649900884002),(2051,824244503850336284),(2052,837765748428578951),(2053,127004734251107),(2054,1053965464550211610),(2055,9150373256467639918615),(2057,1116978477548396571),(2059,3154452512),(2060,623994626214584597785366323367),(2061,1058448728514551943),(2062,5132068668660404421585347592650902),(2063,9335174020214560358581),(2064,9335178467730571067424),(2065,1085496718316134569),(2066,1121528813870399661),(2067,8523229028602338467990),(2068,1040432681274695833),(2069,6510215197),(2070,8191178623677325320289),(2071,72846525437937515333279914),(2072,9335178522158275231769),(2075,94018781536390)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2520326 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x37fc2cd82151df5 0xc1418483ed17bb 0xfb666d8fab1916 0x30143db86d90f75) (w 0xb7416c882b184e 0x303e3de82d1060a 0x2f743dd8ba90e29 0x4246078d3b0aee)) (q (w 0x1e0c04d80990e6e 0x1b5c32d8a6912e2 0x2f7614583809753 0x2ea46db8c0f8f76) (w 0x1b5c4b8865b07da 0x196e04d80990e6e 0x1ed45cd8c291929 0x21bc0848b1109fe))) (q (q (w 0x25c604d80990e6e 0x32525d4c7f316a1 0x2e641148cbd0f6a 0x21bc4b88ba90f76) (w 0x1e8c36b865b1622 0x26c04c87370212 0x148463b87b88cb7 0x2a8c1d087bb182e)) (q (w 0x1edc0db8267192a 0x2c4443783011852 0x1e8c04086d70f6a 0x26c04c87370212) (w 0xc1c5ca800c90df 0x241808a790616 0x31cc3d149718212 0x6dc0eb8b958f6e)))) (q (q (q (w 0x2f7260fc7b512e2 0x33ac3dd86d719b6 0x311e3da800d18be 0x1e8c3608baf1955) (w 0x391a62bc7b7000a 0x315c3dd8adb0522 0xc1c0068c470f72 0x25c40eb81cb061a)) (q (w 0x311e60f85330f6a 0x1e8c30e84651485 0x1edc60f8533188e 0x307e3da897103ae) (w 0x1e0c5d182bf11f5 0x267a47dc109000a 0x3bbc3dd87bf05e6 0xdf413a828b06a2))) (q (q (w 0x23ec18e86d70702 0xc2c1838cdb001a 0x25c3d1886f061a 0x3eaa179c7b5183e) (w 0x27bc3c1486f8276 0x12cc3de48fb8f7e 0x311e25884e8983f 0x1efa62bc4bd180d)) (q (w 0x1ec461686e513ae 0x1574432862a93af 0x31ce4a7870498bf 0x31de149828f0015) (w 0xc04c821f15b9 0x211609e88449957 0x23e2659c41f0b81 0x9ba661c4fd0a4a))))) (q (q (q (q (w 0x167c6284cdd9266 0x31460d986470c8a 0x323a68ecf250ed9 0x13ec2b24c8f83ae) (w 0x358e3d487ab1a67 0x358c100857f1e49 0x365e2bf82010ade 0x1f7c2ef8ebd0c35)) (q (w 0x1ee4059846f0c5e 0x290c232895f1866 0x192c31188890fc2 0x8046b182410a22) (w 0x15bc6cb87d50afe 0x192c61d8f688167 0x9041148065044a 0x365c3ea80b30ade))) (q (q (w 0x15bc100857f1ac6 0x2d0c1318d948167 0x30ee80c852892bf 0x32fa6cac5c50a51) (w 0x2e2a65fc06100ca 0x32c0bc8d9784d2 0xcec325831705ca 0xcde19e833717da)) (q (w 0x192c19b8d9716fd 0x323c4af83930bf6 0x27ac2e28bed0336 0x13f41138c3b0a96) (w 0x188c44485a90166 0x9042b78cbf0452 0x26dc70684a08167 0xcee68e8776866f)))) (q (q (q (w 0x15be3de8db90e41 0x16a63c18f2f0e29 0x257e38e8c170e35 0x30ee3c58c170f11) (w 0x3724647c2cd0bb5 0x369c3904cbf8556 0x188c1db4d1d8f7a 0x14d46334d978c42)) (q (w 0x36e63858e949b5f 0x37c20fcc1f91bc1 0xe6c22e4de18356 0x188427e85311be3) (w 0x7e42ab4e0388ca 0x7e63108623078e 0x2f32706cfe30bad 0x2a842eb85db0562))) (q (q (w 0x188c2ef85f51c1a 0x7c7394e0d8c42 0x162c7d4848f10ca 0x117c07c81971fee) (w 0x3e0c7b08bcd08ca 0x7e3108bcd0562 0x161471dc3d90385 0xaac6338c0d1c02)) (q (w 0x1de43ba8d35056a 0x7c45885dd0eee 0x18847fb84650b16 0x7a43b4401f8c46) (w 0x7c0f4c78b0f12 0x155c09781ab1542 0x186429983c703f2 0x188c3108e031c1a)))))) (q (q (q (q (q (w 0x231c6dc87d4803f 0x3bc310864b0562 0x7e6097846508be 0x38042c282b51c75) (w 0x32fc6338c0d1bca 0x1de43ba8bcd1a6a 0x162c0f481f90eee 0x4bc3108ff708ca)) (q (w 0x146400b45578c46 0x1dd45e68d35181a 0x18a40fc87770e52 0x7e6311812f0c42) (w 0xa9c10580171a65 0x37940e0853701f2 0x1cb43c687890ed2 0x4bc2ab81f90f16))) (q (q (w 0x6c7fb858b0c52 0x1194310845f08ba 0x290c3c041f98c46 0x3f62463c7890aaf) (w 0x169443283751d5e 0x29642478491194a 0x146c3e186fd1a8a 0x192c45880f7162e)) (q (w 0x117c077845d0c26 0x188c310865f08ca 0x1dd4521876c8923 0x146c18786fc8b4b) (w 0x22c407b8b170922 0x11740fc88c70b4a 0x7e6311846508be 0x3bc526864b11d9)))) (q (q (q (w 0x11940fc845f0c46 0x13f400f86150a52 0x109c212401f8c42 0x109625584e683f3) (w 0x34ec213c18b0021 0x1e0c5d684e68923 0x1e0c73987808c27 0x22743bc46158f1a)) (q (w 0x32fe1588e94918f 0x31746dccc591e69 0x1df2700c64b1b1a 0x2862701c77b123a) (w 0x119479c4e0d8992 0x252271dc70d030a 0xe3424e4949830a 0x391e7398778893b))) (q (q (w 0x1bbc728cf0f0d9d 0x39563b9817d0302 0x1de42bf8fcb0ed9 0x1da43118ed5142e) (w 0x3c3c41086cf114e 0x1dcc247848d125a 0x1c3471d876f1caa 0xa2c4e687789cbf)) (q (w 0x1dec1c0903104ea 0x2f344e449cd8dde 0x398c2168f511496 0x2f743bc49c98992) (w 0xfd4539849b1392 0x188c4e688e30992 0x38ec3b78e550ee6 0x1da21face5f0e1a))))) (q (q (q (q (w 0x1dbc72a83f5114e 0x1de21fac70d1c76 0xd3c2558dfb11ba 0x24c57549c9936e) (w 0x27243b4817702e6 0xfd43678c9d025e 0x117c72a80ef09b2 0x1c3471d876f08ca)) (q (w 0x11944a4876e87eb 0x12924a4c77d0e1a 0x136425e870b8e16 0x1c347b780ef1292) (w 0x1ca4a4c3f50efa 0x123c4d58777055a 0x366c3678a890ef2 0x12343b68fe90826))) (q (q (w 0xab64a484d90ee6 0x19a425084b50715 0x6c06380fd1e7a 0x1dc422f845d0ca2) (w 0xf7c087876b0e52 0x14f43fb876d125a 0xab43be8ab90c0e 0x2524544877908ca)) (q (w 0x123c3bd877309b2 0xe641fd89a0855b 0x15c055807c87bf 0x5840b181710492) (w 0x12a44e2876c80fb 0x3bc078807d025a 0x114c22e845f0036 0x1ca43b883930886)))) (q (q (q (w 0x13cc15686ef08ca 0x14ba00dc4d91292 0x290c2e087750a66 0x94013812f0502) (w 0x1b3c209880f0136 0x1db451e87791d6e 0x2d1c26c84f30036 0x11944a48773155a)) (q (w 0x3e34279801b07be 0xab44a484d90ee6 0x13342658e028037 0x11943b9801b0fde) (w 0xe0200dc94909b2 0xdf434e834d134e 0x1922013c5e30bca 0x39cc5b3407d9532))) (q (q (w 0x6c3b784eb0826 0xa4c78e424988ca 0x5fc3b74281839e 0x1dcc50688210e1a) (w 0x1b3c1fa8434855b 0x1dbc266870d02f6 0x5ee37782ad0316 0x6140c08e510edd)) (q (w 0xf7e0bd82ad8ee6 0x1c34266818d0edd 0x36c395443587be 0x316229ecab517f6) (w 0x283429e86079b1a 0x55c5fd453d8ee6 0x283429e8ff10206 0x24c0ad453d8ee6))))))) (q (q (q (q (q (q (w 0x1bc62c46699fe2 0x269e0b880b90fef 0x2ab44d3808f1e6d 0xfc29e87ef0cd2) (w 0x5ba29ec773141a 0x19a60ad80b90fee 0x29fc73d8e570ef5 0x5bc62c806f016e)) (q (w 0x2fea3fbc0970ee6 0x1fbc3fb815702d2 0x4c04b86690826 0x13343b784ab0a7a) (w 0x1b3c3b98a0d007e 0x5ec1ef870d086a 0x2ab4737872a82f7 0x5d4055808f0126))) (q (q (w 0xf7e62e8aac8157 0x7d470240ab8156 0x31647d881230c8a 0x1bc556815302b2) (w 0x380405f80b9134e 0x24c6dc40ab8156 0x126a055c0ab011e 0xf45568ebf1dba)) (q (w 0x3b9c62c40bf8066 0x25c76e816f14fe 0x29fc34c849a82a7 0x3aa476c41598ee6) (w 0x2ab40b481cd02b2 0x2ac009809702a6 0x1dcc787817b017e 0x54c156870c82a7)))) (q (q (q (w 0x1dbc1fa861e82a7 0x1bbc3b9870d02fe 0x6c76f415982a6 0x62c0bfc76f09b2) (w 0x54e0ac81530dde 0x54c367818d02fd 0x1dbc1fa89b882b3 0x1b3c0ac870d0306)) (q (w 0x3a020a9c17b02a6 0x47c09083ff1822 0x1dcc6d887ef0236 0x1df41ae8c108243) (w 0x263a0acc70d02a6 0x316404780b700b2 0x4845e38db11afa 0xd740be86ef0ee6))) (q (q (w 0x1b3c26c81530efa 0x1c340c2876f0302 0x26040b8415982b2 0x56401e80ad0232) (w 0x12ac1ae812109ea 0x1bbc26c877d1b62 0x604367815302fa 0x1dcc38681850ede)) (q (w 0x2b44c081748243 0x13646d884ab1306 0xf43b981850ede 0x5f437781810d9e) (w 0x6c5e340ad8e1a 0x6143b784d9015a 0x48a056c1530e1a 0x24c62c872b168a))))) (q (q (q (q (w 0x1b3c0be86ef011e 0x6143b784d90302 0x56605681210e1a 0x5ee3f78fb317dd) (w 0x5640bd83ff0171 0x13646d88121015a 0x6043b786ef0d9e 0x1dcc386818502fa)) (q (w 0x48662c8122815b 0x56605683df02e9 0x5ee04780930e55 0xab60ac817f81b6) (w 0x5fc0ac808f0241 0x3562090c0ad02b2 0x5fe05b80b91812 0x57c56b82d90181))) (q (q (w 0x46c5aa813b02e2 0x2b40a98773023e 0x90c74640c18242 0x2dc05c817f0fde) (w 0xe4c0608ca502f6 0x47c08d80ad0ee6 0x24743bd40b78242 0x1df43b980b714b2)) (q (w 0x318a05bc46502a6 0x29643bd860b02a6 0x2b43b980b700ee 0x181c05640b788ca) (w 0x30415681248183 0x20ea05bc0ad016e 0xcc056817b155a 0xb6418a40b7816e)))) (q (q (q (w 0x2de05b81588183 0x6343b7801b1371 0x48605b86cf0237 0xdec3b48349146d) (w 0x316446c87771012 0xf1414581250826 0x2afc3bc848d102e 0x1dcc0c6876f1512)) (q (w 0x1b3c05681530efa 0x46a090c121016e 0x1b3c62c817302ae 0x46e0568121016e) (w 0xd44441887f0ef5 0x12ac0ae8b6d0ed2 0x1df40c6876f1372 0x1b3c06d80e102a6))) (q (q (w 0x5cc08a8117016e 0x4f40ba80610242 0x1dea05bc11b015a 0x13e46548115954a) (w 0x32ac14b8d070a4a 0x1ddc04888f9043e 0x1cac037815f1402 0x12c43b6864b155a)) (q (w 0x25c6ce81530efa 0x4c3b7818d0d9e 0x45e05680e1016e 0x45c081898102dd) (w 0x25c0a9877d0962 0x4c3b7818d0d9e 0x24cc4ce4117816e 0x254138811b84de)))))) (q (q (q (q (q (w 0x45c04accb514fe 0x1b3c04b8d9d0ee6 0x2dc009876f031a 0x21f43954117815a) (w 0xf40e688bd0526 0x1b3c04b8d9d022e 0x2b43b78013031a 0x2de05b84d9016e)) (q (w 0x45e26c893d1a85 0x1dcc6cc81870d9d 0x6c05b86ef015a 0x48660d845e815b) (w 0x1bbc056818b0edd 0x6c6cc40ad816e 0x29ac3be40b78ee6 0x482092c769015a))) (q (q (w 0x1364040817701de 0x117c0788f3c8243 0x1dc460d83a31546 0x1034377876b0e52) (w 0x104c05b86cf081e 0x1de4785877d075a 0x2afc3b684c71206 0x136427a877309e2)) (q (w 0x367439541218242 0x2143a88b651932 0x32479e41598102 0x2a8c1d184a50ca2) (w 0x4840ac840d081e 0x240c1d687790eda 0x12ac55f84c70826 0x3c2c27884f50efa)))) (q (q (q (w 0x1dcc3b587290ee2 0x1dec05b86cf09b2 0x3c2c08b40b78036 0x136405b84cb0036) (w 0x151c69340b78ee6 0x16042de40c98a66 0x13a208bc77d0eee 0x2d32090c783175a)) (q (w 0x10dc11941598b42 0x4bc33a837a82bb 0x1e3c592860a82e3 0x5ee07782ed0562) (w 0xb9c0d78315024e 0x258c44e417f8352 0x5fe0bf8b2b039b 0x2602119c6231ce9))) (q (q (w 0x19240af82938956 0xa6412182451f56 0x5fa156c5a112fa 0x5ca0bfc1b11032) (w 0x3eac324815702f6 0x17fc4be82990486 0x5ee2d081af071e 0xdd47d584310ecd)) (q (w 0x6c40d785ff0732 0x382c39043df8b42 0x182c5938b2487eb 0xf7c22c837507ea) (w 0x20642d0817f02f6 0x5c4592417b8362 0x2b4c2e685330c1a 0xa643248ebb0692))))) (q (q (q (q (w 0x129c3c141718b42 0x104c0b884ab1cf6 0x3eac1fa82990b9e 0x6c440c85a106ea) (w 0x1ea20b8c17b0bbe 0x39746e887d51402 0x55c0ba808113e2 0x3eac09786490956)) (q (w 0x9d414c82910486 0x177c0b8897d055a 0x6c40d4881902f6 0x19220abc2e70b42) (w 0xf1c1e0896d0b5a 0x22cc2d0837506da 0x3ed42e94171835e 0x38341cc83c70b5a))) (q (q (w 0x16840d887ef089e 0x90c46885cc82f7 0x5c41fa817b0c92 0x6bc0ab84651166) (w 0xd9c66641578b42 0x29a40ab4171835e 0x3f820abc5a102e2 0x8f47d58ad31e06)) (q (w 0x192c26c896d06da 0x13241cc415782ae 0x5fe609864882f7 0x23c03888db049d) (w 0x3f82038c5a10532 0x38e40d484d91fca 0x93e11e824306da 0xab638781850f05)))) (q (q (q (w 0x1c1c38b8711005d 0x3314509402f830a 0xab427f82b11092 0xd247d58ad3025e) (w 0xd9c11e836d1c72 0x36cc6d6423d82ae 0xb9c127823d06eb 0x69211ec1570362)) (q (w 0x129a127c83d18ba 0xbe4bc84ab005e 0xab40178ee90c91 0x2acc038812f049e) (w 0x3eac14c8b8f1fc2 0x16840ab823d0362 0x3bac2a8815c805f 0x2d9409740718b42))) (q (q (w 0x4b409e8e95034a 0x22820aecaef02ca 0x368c0ae824500f6 0x1ee03885a114fa) (w 0x29642a88f710c2d 0xac403d84d1141a 0x62c00886d100f7 0x1c401481b1031a)) (q (w 0x5760ab802f047a 0x5743c1807b19b5 0x6c401780710052 0x33fa017c157047a) (w 0xa445a680130626 0x6bc6ff899f0732 0x190c2f981b10352 0x213a038c5a10c96)))))))) (q (q (q (q (q (q (q (w 0x1c47d584d50532 0x192c32386430be6 0x55c2d082e7005e 0x13641ba402f847a) (w 0xbe0d88157005e 0x17cc481807d09dd 0x6c426c84cd0c92 0x1eda038c36d0b42)) (q (w 0x13ac3c187b91fce 0x9d4148812f1692 0x183c03e89350826 0xbc0d482e708ca) (w 0x168411986490be6 0x1e2c360878880f7 0x55e20985db0562 0x6a45fa82911a51))) (q (q (w 0x4bc59381e882bb 0x173c2e582910a66 0x1ec219815d02ae 0x333c53e85df09fa) (w 0x168417382330c92 0x28320b2c07106da 0x5660b281b102b2 0x13a43dc86c10f6d)) (q (w 0x10cc25584ff137a 0x7740018c78847b 0x18dc27e8dd11bba 0x25bc0ae8a0d0522) (w 0x564209823d17ea 0xbc0d881a905ce 0x5660b280710b42 0x119452c84e7099d)))) (q (q (q (w 0x59425584d102b2 0x1c601781b100e2 0x28320acc8751409 0x188427e81590362) (w 0x1684038836d12da 0x596077889c82b3 0x1bc45448b8d0c15 0x5c40d888ef164e)) (q (w 0x1c42ef896d0c96 0x16841b681590c92 0x8f4593878e847b 0x5c40ac86490bbe) (w 0x566038836d0b42 0xbc0ac8a110ab1 0x2c94309407180e2 0x307c39041598f1e))) (q (q (w 0x8f62748a2502e3 0xe02127cef70e25 0x14c41cd840f1c52 0x229c3c54375836e) (w 0x3c4c0b943c18e3a 0x35dc13643c78c96 0xcb409782010522 0xf041e3812d197e)) (q (w 0xbc03886230c42 0xdd4686432d8562 0x28442ac85cf0826 0x188427e85a10f02) (w 0x188c19686f1005e 0x173c209812086eb 0x16840d884d31422 0x188c3258071005e))))) (q (q (q (q (w 0x38a45ff412186ea 0xbc1c0824f162e 0xdd6090862300e2 0xa440978a03197d) (w 0x104c1ba43c784ea 0x168409083c70b9e 0x1c401783c10c96 0x55a090c6210c46)) (q (w 0x1ec32484330bbe 0x574311842d0e12 0xb9c31084fd0242 0x254203dc5a10b9e) (w 0x1e0c2f984c511c6 0x104c03d902b0732 0xdf44be85cf0692 0x484196870f1422))) (q (q (w 0xbc2d081b10c46 0xd24337407180e2 0xbc2d08a1106fa 0x9e4358402f80e2) (w 0x6a41088e3680e3 0x48613a8bf480f7 0x115c093893b1af9 0xbb40e482ea82af)) (q (w 0x7261dd8b1c82bb 0x128409a8a3b0f45 0x1ecc39a8463094a 0x44238847508d6) (w 0xcb622f84cd0956 0xaac1908ac506f5 0x129427c8dcf0bba 0x5bc04b812f0eb6)))) (q (q (q (w 0x12ac39b83f10276 0x5543ca87b30e6a 0x1edc6d48a510c42 0x336c3d18a431402) (w 0x3bc07a81110316 0x2cac0e680ad065a 0x73626684ab0022 0x31ec0a9896305d9)) (q (w 0xa8c09f8093011e 0x3df2196ccdb1322 0x2f221bacb0d16e6 0x42c5b58afd1c96) (w 0x5bc07780d306ea 0x264421387a3065a 0x7343118369027e 0x1bd20e6c4ab099a))) (q (q (w 0x178c25086e91242 0x3e407d80f70a0e 0xeb422f860d0c16 0x13d423286031472) (w 0x5f438c432d89b2 0xcb41fa43758df6 0xdd47f084d918e2 0x23c803870a865b)) (q (w 0x2e402c81748777 0x260454243c79a02 0x23c1dd817d0dd6 0xcb40568841078e) (w 0x187c1e48bef09b2 0x208465b8fe106ea 0x3f8426284c906ea 0x1b420e6c1cd0956)))))) (q (q (q (q (q (w 0x5d20c1c70f0306 0x2c3c55b8a33134a 0xfdc0d1432d828e 0x13140d6817b102e) (w 0x15540c0875e8777 0x2e24161832c878f 0x188c48b83bb028e 0xf1c7d584d9039a)) (q (w 0xac42df878c865b 0x15fc09788d505da 0xf7e5f5864311f2 0x4b446a8a491aa5) (w 0x365c29784a5025e 0x3bc07543f58c42 0xdbc209800907be 0x3fc431817287ff))) (q (q (w 0xfd41ff83bb084f 0xc440fa81530bfe 0x1aec196830903de 0x272c02083c30772) (w 0x6b40bd848d102e 0x13640e684ab078e 0x361a020cfab098a 0xf7c196c1dd1706)) (q (w 0x6ac15080c117d6 0x6ac19640c1834e 0x2fac1ef832d834e 0x13640608b2f05be) (w 0x3060d381ab0542 0x6ac16e82e3165d 0x104c4e580c08777 0x4140a980ff01de)))) (q (q (q (w 0xf1441a81030776 0x6cc0bd848d102e 0x3eac26c8041098a 0x39743c440c1839a) (w 0xcdc09780810662 0x1d5c096883902ea 0x30431084fd094a 0x3fc0d389cb0956)) (q (w 0xeec767810502a6 0x13641e288350206 0x5ec24688170786 0x3eac02084c50366) (w 0xd8c5e240c1839a 0x3fc0d380c10c46 0x205c1e288350206 0x1040d9817b091a))) (q (q (w 0x3eac26284d9039a 0x6bc21381a48083 0xcc600283f68183 0x1e340dc89591bcd) (w 0xbbc7128ff70386 0x65415382b10566 0x20a20e1c8d505da 0x17240e1812f0132)) (q (w 0x4140a988810c06 0x2402380eb01de 0x1aec7e783310182 0x205c4e58413078a) (w 0x8ac0bd83ad091a 0x73402081af0362 0x1067d584c509b2 0x30626c80130021))))) (q (q (q (q (w 0x3ae37181810e41 0x253a0a9c8af024d 0x1dbc232817b815a 0x290c3ba41c38036) (w 0x1de450484fd1a62 0x6c3b78465083e 0x175a115c77d0ee6 0x8ac3b643318892)) (q (w 0x119405684eb0386 0x22ca115c01b0ede 0x188c4c8864515be 0x6c3b789491556) (w 0xecc01343378956 0x1ca43b8860d0c16 0x1dec25784eb0ed6 0x253c3be83370ed2))) (q (q (w 0x6c3b784e70456 0x17c2013c0ad08ca 0x4d42ed8329059a 0x2fc055422b856a) (w 0x6c24e894909a2 0x10843b640ab804e 0x13ac00980ab0d9e 0x1dbc0568465093a)) (q (w 0x13aa055c0270036 0x2b43b680bf8842 0x126c14d8248866f 0x3bac2cf807d06d6) (w 0x1dbc056841f0ef2 0x2524268838d0036 0x1b3c3b68413004e 0x1df40558465066e)))) (q (q (q (w 0x1194275801b0ede 0x70c00d876f015a 0x1df40bd876e80fb 0x5ee14b83e88157) (w 0x2b3462c8aad02f1 0x12542758c9916ca 0x1dbc4a480ad08ca 0x9c1c9838d0036)) (q (w 0x1df203ec07d04a2 0x1de425584131536 0x39cc27384eb129e 0x286403e864b0eda) (w 0x2b400d876f004e 0x1bc0cc401b88ca 0xa5c5718dbf017a 0xac44c88780804f))) (q (q (w 0x634368407d8546 0x80446641c3964e 0x3922124c2b11e8e 0xcde1a1816305aa) (w 0x1cda1d6c44b0881 0xeee04c809b17fa 0x137c09cc1390949 0x35421e1c7830efe)) (q (w 0x17dc170812702d2 0x186c26c80e1151a 0x25c61e8d9d012a 0x25626c80130c3a) (w 0x10ec1c989f30c01 0x186c26c864b1d5a 0x4147428ef0878b 0x54e0a9816e87bf))))))) (q (q (q (q (q (q (w 0x116408982e30d75 0x2bc41e280bc8227 0x9bc138823f13d6 0x21b465a8a7f1176) (w 0x40c1ef861d187a 0x54c089812b007e 0x186c26c8013012e 0x2b459382ac847f)) (q (w 0x104c43d8a2d09d2 0x8a21e2c4d910ee 0x17402d88950ae6 0x80413183c5017a) (w 0x1c7a02ec0970c96 0x2f64d98fa518aa 0x2f41e2c8fb0e29 0x1741378cb104ea))) (q (q (w 0x192c5788ead0a4a 0x1874299809709b2 0x67a02ec61b0bbe 0x2b8c3418b8b1986) (w 0x17dc170834300ba 0x8fc0d782d7151a 0x40c089812b007e 0xf7c0a980ff02d2)) (q (w 0x25c325861d0c36 0x66202ec4d90026 0x37a451640bd97b6 0x133c3b7411390ee) (w 0x1c320a9cfd90257 0x139a11fc76f1b4e 0x34621efc4e90b3a 0x60c26143f59402)))) (q (q (q (w 0x1e4438787810f1a 0x1db4723876e8307 0x247438143f7815a 0x26fc05543ff8e0a) (w 0xffe61380ab87fe 0x2b43b782b90ef9 0x1bdc6d386f08573 0x26fc1fb44278dce)) (q (w 0x10d607b889c8863 0x312221bc76f0f06 0x1e0c3c283810786 0x39946ce811a8787) (w 0xa2c368809715a2 0x1c3c03c83c304ea 0xbc3c6841f2056 0x1e1c325851516c2))) (q (q (w 0x136400987830f02 0x63451240798ed2 0xc4472186d10f1e 0x46e3c18db70502) (w 0x270c3c58c050f19 0xb745c684ab1402 0x1e0c18782d91d52 0xfb4739878c8787)) (q (w 0x399427e80091596 0x75c5ba8b8d149a 0x1e45b0830d020a 0x1e04325811b0786) (w 0x1e626c80130f06 0x107c4e18139188d 0x2e3448e411b8962 0x2d821e1c78f0273))))) (q (q (q (q (w 0xf0c81183ed861e 0x1e2c08d878d0aee 0x1e43c884b11402 0x1e043c186f10026) (w 0x192c28a87850efe 0x2474807407989b2 0xf0e22f84e7094a 0x2b440488d9d1625)) (q (w 0x20247ea8275012e 0x3ec490409194d6 0x2443ef443b81f2 0x20bc15886c30e42) (w 0x136400983c308de 0x22643de40919402 0xc3c048c0910ede 0x13f21e1c4d9060a))) (q (q (w 0x20ac5c586c500c6 0x2944184810503ae 0x242031c4d90026 0x19842bc409189b2) (w 0x112632582150152 0x11240db8b170249 0x11b449041258752 0x270c09a85e701f6)) (q (w 0x129448f8dc705da 0x409415883510fba 0x1ddc68c87410f8a 0x496500812509fa) (w 0x8542bb89d30c81 0x4943dc876f1a76 0xf0c03180910622 0x280426c80130c96)))) (q (q (q (w 0x4d407d80e68123 0x1294176846d08ce 0x1282073c2b11386 0x3ec2f1845d138a) (w 0x129417685db026a 0x1f9c23781258562 0x15dc811874f061e 0x1d3432580e70fca)) (q (w 0x39e50087e10fa2 0x242031c30500c5 0x13643b7877d0962 0x6dc805409180c6) (w 0x3bc17588b102de 0xac419482ed025a 0x2b621e1c09106a2 0x69c0ec82730402))) (q (q (w 0x58c02c813b02d6 0x12ac16c82db02ce 0x1efc00980e71742 0x1b413940e789b2) (w 0x13e46c582711dfa 0x39c17588b1036e 0x24415883c30fa6 0x3372048c4d90026)) (q (w 0x25c6ce8e65051e 0x29aa073c4d90026 0x356c18780e71b42 0x1b0c38988990f5e) (w 0x1e9c3b687b10562 0x18e26c80630122 0x18c0088a6b0e09 0x24aa031c07909b2)))))) (q (q (q (q (q (w 0x2462a38b8f1abe 0x1c0473982851e55 0xd2c13a8e690122 0x1be41be83810692) (w 0x1bdc37d86f30dd2 0xc7c19d43c38022 0x15fc2cd85db164e 0xd2432286470bbe)) (q (w 0x107c1bc84e88677 0x1ee427c857c8893 0xc841e685dd0892 0x12ac50084a50942) (w 0x13e41de43218676 0x2c5c4588a0d036e 0xc843bc88050676 0x1b82190c3491066))) (q (q (w 0x20141c080e7031a 0x2b219dc4d90f76 0x1dba0e1c2310386 0x177c25581c3164e) (w 0x14cc2bf86170c8e 0x296472185c10b7e 0x192c41984d901ce 0x32146c541c39bfe)) (q (w 0x8fa224c27104da 0x70c22481b7162e 0x4c5af83210676 0x192c1a4883309b2) (w 0x1dbc05682308387 0x20cc26c833b162e 0x13f2190c64b0692 0x9cc29489d91bba)))) (q (q (q (w 0x18442558321036e 0x4c12386430c8e 0x70c036827509b2 0x20cc188830f061a) (w 0xa82190c64b0692 0x70c1908cb5012e 0x4c32583491066 0xc44187830d09b2)) (q (w 0x230c056837c8387 0x136400981c31822 0x38e46e941c3861a 0x2f8a048cc830122) (w 0xa44190cdd319ae 0xc3c18881c30122 0x1e426c83c30026 0x6341c041c380c6))) (q (q (w 0x20ba19dcd3b0aaa 0x20d40778461162e 0x295c0db839b077e 0x13f4294852712d6) (w 0xb746f18c050b8a 0xa5c19d830505b2 0x1364009864b0522 0xfda19dc1f504ea)) (q (w 0xc8c56c83c3905e 0x12ac04b837b094a 0x4c1828ea911be 0x2dea225c27509b2) (w 0x20ac3628d610486 0x112c18a810503ae 0x4c32581f50676 0x11245af433b89b2))))) (q (q (q (q (w 0x113e184844b83ae 0x2bcc32f856d16f5 0x20cc22783151dfa 0x244c720444f8c96) (w 0x14bc04d816d0336 0x7ec5798271186a 0xc541b781ef03fa 0x7ee26c80131102)) (q (w 0x75c41584490d89 0x113c0fd8309020a 0x2bea0fdc4d90026 0x1102184c26d0ada) (w 0x156c4b5444d889a 0x4ec13789e10ada 0x3fc26c80d702d6 0x2fac18481d9065a))) (q (q (w 0x6ac26c80130c96 0x5ac1374309835e 0x2407f80d70452 0x34fa196c4d90026) (w 0x4a227c16b191a 0x9ba22cc4d9172e 0x6bc22784591706 0xf0222cc4d90026)) (q (w 0x16c0af8fab1402 0x464137822910fa 0xcb4227845902da 0x11341848b8f18da) (w 0xb446f182db0956 0xc1416c8ea905ba 0xcec0fd81af0366 0x46626c864b0026)))) (q (q (q (w 0x1c0c184c4250d99 0x46400886f7184e 0x1e426c864b0386 0x1bc782407980c6) (w 0x25c6ce815f02de 0x20d2037c4d90026 0x1bc0b4815b0fde 0x25c3d382d905b6)) (q (w 0x32d2037c4d90026 0x283401f806f01ce 0x36844bc80970502 0x1e8c3d384ab1c7a) (w 0x20aa01fc4d90026 0x1c4c12281051f8a 0x7d45608d23062a 0x11bc01f8ea903f6))) (q (q (w 0x136400987a30f5e 0x36845ee86d4807f 0x1eb43d384d901ce 0x25e4127406f805e) (w 0xc34187876d00de 0x1e437a803f1ab6 0x23da01fc4d900c6 0x87427e40638422)) (q (w 0x1be0fa8efd15e6 0x18e1b2897900c5 0x39fc1a2816b10a9 0x192c691821100c6) (w 0x2b3c389406389b2 0x18c445812d027e 0x1e8c37a801300de 0x18e01f84d90c96))))))))) (q (q (q (q (q (q (q (q (w 0x12942558ea910ed 0x192c445812d027e 0xce442a407989b2 0x8741fa40e79056) (w 0x384c67c41198422 0x46643b811904de 0x46473e82af1969 0x4fc0b4816b01ce)) (q (w 0x1364009806f0c96 0x39f474540e780f2 0x280427487b88387 0xbac4a441fb9c86) (w 0x14941ee8393120a 0x6dc0fd8bbf1516 0x25c2248b771f56 0x21dc08c8b0b06ee))) (q (q (w 0xd1c15183450386 0x2c3c03c806f062a 0x39c32584d90026 0x335c5f1800c8233) (w 0x1bc161811906ca 0xd1c03c84d90026 0x46632580e7068a 0x75c41182430d89)) (q (w 0x192c1a383450232 0x1e426c801300de 0x2f8c68f40e781ce 0x1e4073821119ae) (w 0x39e26c801300de 0x367c726841306e5 0x13f437688010e02 0x4660fa8efd00de)))) (q (q (q (w 0x2dcc10c8c791611 0x39c48128e3909fa 0x12ac57041c38c96 0x1c142748d610692) (w 0x200408d812f06fa 0x1be4379831d0a2a 0xc6c0e18701083e 0x1e408c83131a2e)) (q (w 0x18c07380110dee 0x25d201fc4d9007e 0x1b9c2a68a711bfe 0x1c146138c410956) (w 0x46c73984e92056 0x1bec18e864b0a2a 0x1c0420f86f90de6 0x2e8427340638dee))) (q (q (w 0x39e1b3836500f3 0x309c073896d18e5 0xfc32580630386 0x1bd426c86f70022) (w 0x11947568c2680c7 0x1c1408d8701129e 0x1be437986f70a2a 0x2a342a78d1681cf)) (q (w 0x46e2328c410233 0x1c0208cc1190c39 0x345c52b8ed71ce6 0x46420085f50c1e) (w 0x1bdc008864b0236 0x2bd441f41198dea 0x13f42b68b73135e 0x33342ff838f12d6))))) (q (q (q (q (w 0x2b3c37341fb8c96 0xb6e1a18991025a 0x1c020fdc2d703f5 0x7ec299854b1286) (w 0x139c25586451f2a 0x309c16d8e610afe 0x1bec37b864b0232 0x4437a80e700c6)) (q (w 0x46626c803f063a 0x139a0fdc8911389 0x1bdc2598011184e 0xb6c08d84e685b7) (w 0x4641b486e70966 0x1bdc37a806301ce 0xc7401f84d90022 0x21347c387e480c7))) (q (q (w 0x390a073c41318d2 0x295c0248cd70502 0x1364009861d14b2 0x106a024c41310da) (w 0x29cc02485470a9e 0x12c473984eb01ce 0x4c28a84e70956 0x253c3f2404989b2)) (q (w 0x70c5c980e79ce6 0x4c81480490422 0x408c1d4404989b2 0x151c69884fd126e) (w 0x1eea08cc1c31d5a 0x136400981190092 0x7640198fae85b7 0x4c04b816f1746)))) (q (q (q (w 0x2f7436b431589b2 0x11741cd8315065b 0xc74024845f01de 0x172024c2db09b2) (w 0x170202ec86d012a 0xabc20d40958516 0x311c42642db8bea 0x334c5af42db85b6)) (q (w 0x9d425582a30bea 0x170427485db1d06 0x390c2ef82db012a 0x1eea16dc53309b2) (w 0x390c16d86d7012a 0x1874531853300ba 0x145402484650c36 0x4c08c886d2052))) (q (q (w 0xabc691404989b2 0x26c7aa40958bea 0x388c6c9891309fa 0xabe26c801314c6) (w 0x232c62380950f61 0x254718861a812b 0x253c3d840959196 0x300c2cc8f1085b7)) (q (w 0x296469182db06c6 0x25c02e8e4f08ca 0x1e8c15780950daa 0x192c43681190092) (w 0x12626c80132052 0x25681184fd1d35 0x48c09383c90925 0xb8c2fc8d1302d2)))))) (q (q (q (q (q (w 0x4660d784d90c5a 0x264417284571645 0xd8c325864509b2 0x1cdc70d881a862b) (w 0x51c58743398d4a 0x4a407284928677 0x316c29880210246 0x4c27e810303b2)) (q (w 0x2e5c564436789b2 0x2e2c19c814501fe 0x124325833b06ce 0x13f426c80132052) (w 0x7646ca8bec8673 0x33b418a82bd034e 0xcec19c83630232 0x254024864b2052))) (q (q (w 0x46627e84d90026 0x1400381d91709 0x28cc0678122862b 0x2ca40b5816d170e) (w 0x8441488ad315b6 0x46418a8b8b0d6a 0x40a432584fd17c6 0x46626c8013012a)) (q (w 0x51458981d90d2d 0x8741d48ac902d6 0xcec04a81190aee 0x192c26c80132052) (w 0xce634b84fc8233 0xd9e04d8d7903b2 0x25c1218bd90541 0x4c10e869704da)))) (q (q (q (w 0x2f541ee43c189b2 0xf040e786b510f2 0x2bd45648347019e 0x2efc0cf814501fe) (w 0x4c3258c7f043a 0x3a2c53b43c189b2 0x2dbc3a38a250692 0x9a43938a651c86)) (q (w 0x13640a28013012e 0x73c0cc80ff1886 0xf0427e8be315f6 0xcec024811906ce) (w 0x192c26c80132052 0x4c19d80bc8093 0x2bd205ec64b09b2 0x29941dd8fab0e8e))) (q (q (w 0x76405e809704d2 0x1364009864b039e 0x44a05ec4fd17c6 0x22bc07284651646) (w 0x48c094813f066a 0x840b7820100da 0x2e2c1388273055e 0x362c57d85311fa2)) (q (w 0x192c27e8be3017a 0x12426c80132052 0x2b541578e168043 0x5ac1e08fab11be) (w 0x1a5c136809b012e 0x845df821d0092 0x136400990290676 0x3a2c54f40bd8c96))))) (q (q (q (q (w 0x2dbc30c861d126e 0x7640cc83c1028a 0x2efc05e81cf0a4a 0xcec0108c7f043a) (w 0x192c26c80132052 0x2b4c6ea8faa8043 0x192c2bb821d0752 0x2eec1a240bd89b2)) (q (w 0x3eac09f8a331592 0x3c5c0b740e595a6 0xd8417282bd0776 0x4c09f88c901c2) (w 0x327c421411389b2 0x25c14b8bdb17da 0x84468f81131f56 0x2f427e8be301ca))) (q (q (w 0xcec0248021012a 0x18c00982512052 0x8601f84d90c96 0x126007818d0e6d) (w 0x80417887631e8d 0xac45718ad3036e 0x2f042b740bd812e 0x44e58c871481cb)) (q (w 0x3c941508c050f71 0x3dc4321857f048e 0x4663d1864b0e4a 0x843c189d30edd) (w 0xfc26c80132052 0x12ac61c42af821e 0x229469d900d01c2 0x396c12443678522)))) (q (q (q (w 0x46419183670f76 0x1e8c32582af0e4a 0x9d436b81130562 0x30441a887bf0692) (w 0x1e0c01f90290ede 0x1364009810f0042 0x46607782f08227 0x66409e82af82de)) (q (w 0x9cc6ce81b703b2 0x237a191c4d90026 0xb0616082d71b1e 0x36c06b81f10881) (w 0x67c5c541f181fe 0xd9e04d809904ce 0x9cc0b781b70231 0x40a416081f106ce))) (q (q (w 0xfc01084d90026 0x5ac1914119821e 0x3eac50841198232 0x7244c241f189b2) (w 0xd9c06d81270246 0x4c04d816d04ce 0x63405f41c989b2 0x3194007873308de)) (q (w 0x6dc0ec82af027a 0x4640e482731b3a 0x136400982b103e2 0x466089810f007e) (w 0x726056882f09d5 0x6c0e480c90c39 0x40a4367876d0842 0x43c01f84d90026))))))) (q (q (q (q (q (q (w 0x2842064c1190226 0x32408cc6d1031a 0x32608780210226 0x2c4c5c5821f09f9) (w 0x8408c87828227 0x1b208cc4d9021e 0x49c09480e10072 0x7c67a3801a8073)) (q (w 0x3340a480390225 0x8a463f81f1024e 0x192c0b7812d00ca 0x43c010803f2052) (w 0x4c13282630402 0x44a01cc23b09b2 0x46401c80ff0206 0x4c064826304ca))) (q (q (w 0x28d4021403989b2 0x384627815f02c2 0x66402d82130016 0x5a407f810f007e) (w 0x5b413881cf0206 0x16e26c80130072 0x16a46d3882d0e19 0x104c01340c98402)) (q (w 0x1dbc41781c907ee 0x32402d805d105a 0x840778be51ede 0x6dc087803f2052) (w 0x3fc0b681030226 0x1e42013c4d90026 0x11945c6891f1cae 0x87c3c5845f07a6)))) (q (q (q (w 0x1e043c1872f1266 0x5b40818113004e 0x4c5f280ef01fe 0x9e087802109b2) (w 0xe40948fa103fd 0x4c814805d0c3a 0x16e087803f09b2 0x3eac2d4846f01c9)) (q (w 0x49c64d819b01b6 0xfc26c80130072 0x16c100810f0042 0xcc09440c9804e) (w 0x26c0ec82710072 0x43c01f84d90026 0x3eac7ec85a881cb 0x326c0cd80db0233))) (q (q (w 0x4c01c80c9024e 0x43c010803f09b2 0x32601380e50402 0x49c03280cd0335) (w 0x394064809702de 0x43c01f84d90026 0x3d1c39740c9804e 0x3d1c5d684a481cb)) (q (w 0x4b403280e50276 0x7fc29741278402 0x36c04b82690246 0x36e26c80131b3a) (w 0x4620e4c2ad0c25 0x6c0938f190402 0xfc81480c908ca 0x4c013810f0042))))) (q (q (q (q (w 0x36c0cf411989b2 0x9a46c581191936 0x49c78c803902de 0x6c01380211226) (w 0x136400990290192 0x4022064c10f007e 0xe453f80331db2 0x32404d81d904e2)) (q (w 0x13640098be5004e 0x9e0878021007e 0xce04d81d904e5 0x3266ce813d0331) (w 0x12cc5d08fc10e19 0x36e25284ab175a 0x1e0c3b785910e29 0x4b406480db0233))) (q (q (w 0x2c6c17840c982de 0x227438641278eda 0x2eb411841f18266 0x36c0f8878d055a) (w 0x46206dc4d90c96 0x36c3c181f19f16 0x36e26c864b024e 0x5841e684ab0941)) (q (w 0x313c0588b1300d6 0x1364009826f1ede 0x3fc0b480db01c2 0x29fc14b80c901de) (w 0x9cc13781b70072 0xfc8148be50c96 0x9c019810f0042 0x2f7a058c4d90026)))) (q (q (q (w 0x3260d788f501c2 0x2640648ec516bd 0x5b444b826d02d6 0x32626c8013012e) (w 0x36e0998da70231 0x36e06d8f910e25 0x46624983e90731 0x114c0e480db10e6)) (q (w 0x36a093cbe508ca 0x299c1e2818308de 0x149c06e800d09fa 0xefc0cc856f07ba) (w 0x10c721838d13c2 0x16c09481ff1652 0x225c0648fab024e 0x5b401c8af304da))) (q (q (w 0xcc0588099012e 0xfc0109029004e 0x2f9426c810f0026 0x207c25983de804f) (w 0x185201cc0db03e2 0xe402dc7830ffe 0x1b9c6358f2c8073 0x2c666d812b1b4e)) (q (w 0x372c0188a871209 0x32661385471256 0x1e0c36884211e9d 0xe406480b10f02) (w 0x336c0a940b199b6 0x11c41968f7281b7 0x2c403180db0192 0x2c626c802719b6)))))) (q (q (q (q (q (w 0xc1c01880911209 0x2a0c75685471256 0x36e61787a28123 0x2f7406ecf630dad) (w 0x336c61380911ee6 0x4a65f2844a824f 0x30d416889e90605 0x4ce0eb8bf31046)) (q (w 0x214c1b78b7b15f1 0x15b40fe806f019e 0x2d7c3fc8c4d09fa 0x26c0b58d8b0266) (w 0x30d4138844913d2 0x192c0eb8bf31046 0x1aaa037c02717ca 0x248c2ff8e4d1ffe))) (q (q (w 0x14bc1d5838f13c2 0x1a1452881fd1002 0x13640138cdb0c96 0x74c0d5806f025e) (w 0x7f46f8852e819f 0x2c426c812703a6 0x2d1c6844153804e 0x2f940d480cf02a6)) (q (w 0x2c426c8027024e 0x54e0778bc8819f 0x58626c80270602 0x9c5f281531a11) (w 0x5a45c3415389b2 0x5b60d784d91dea 0x1364096814713f1 0x3f648018a768307)))) (q (q (q (w 0x387c0b7809d00c2 0x5b415f82f90306 0x192c0b081db02a6 0x1bc26c802719b6) (w 0xc0c0ed818282a7 0x33644458169028a 0x192c0a988e70636 0x1e0a0a9c02717ca)) (q (w 0x3f6436b87151f7a 0x1bc09780cf02a6 0x9c058812719b6 0x303c36b406f89b2) (w 0x49c03780911fb2 0x1364058802719b6 0x39346678f9680df 0x104c72184ab0a72))) (q (q (w 0x336c32584eb09ce 0x234a058ccdb1ffa 0x152462840cf84a2 0x12ac29c85d106d6) (w 0x3ff427584e70826 0x192c06780910162 0x2460938cdb17ca 0x254058c1330251)) (q (w 0x390c2754095825e 0x13640138cdb012a 0x13e455287be812b 0x9c40588efd0cb6) (w 0x1ef43ac81d717e6 0x25626c864b012a 0x25454180b1025d 0x136401381270122))))) (q (q (q (q (w 0x2f743b0406f80de 0x24666d80c901ba 0x1b3a04ac0bf0d8d 0x25604a8189137e) (w 0x25437a89bf0ed9 0x13640138cdb0122 0x2f747b9409180de 0x24436b812b0192)) (q (w 0x1bc26c802719b6 0x104c4958e4280df 0x336c275812a8123 0x1bc24b809108ca) (w 0x462048c4d9004e 0x256439892b0062 0x234c5f9830b0161 0x336c0488be5012a))) (q (q (w 0x1364013806f092e 0x9c66d838080df 0x1be037827509b2 0x3ab44b782dd1ba5) (w 0x2efa048c2950522 0x69a04acce5033e 0x25427e8f151af2 0x192c19d83631702)) (q (w 0xa5c04b8be514fe 0x2c5c378409580de 0x13f457d8431036e 0xe2058cc2707ee) (w 0xdc0ad40399fc2 0x15b445c8a0d1246 0x69c0ec80331af2 0x2f9453f864b0162)))) (q (q (q (w 0xe409d813d012e 0x1364013806f052e 0x67c2b68032806f 0x98c1de8a0c8163) (w 0x407c32180b11272 0x4ec01b8f150bea 0x5bc01c836b027a 0x9c26c864b012a)) (q (w 0xa5c04b8be514fe 0x24a4298403780de 0x21ec2d7826300ee 0xa3c14b864b1a0e) (w 0x16e595805a812b 0xcc1008f4711d1 0x2c5c39540b1833e 0x25444d81b703b2))) (q (q (w 0x4f409d805b0162 0x13640b7812d027e 0xa5c13a8097004e 0x1c52058c03700de) (w 0x21dc1ef87bf10b2 0xa5c01b80b11fc2 0x1bc01384d904ea 0x21dc1ef8a2c806f)) (q (w 0xd8c5c081a68163 0x393c4548d1f0162 0x13647f0803910d2 0x2c604b826f0402) (w 0x4fc09d80e51559 0x8040b78c9b025a 0x72205fc09704de 0x11fa064cc27162e)))))))) (q (q (q (q (w 0x22244f58ea9152e 0x31142a385970b86 0x192c0bd892b17ea 0x3966ec826f17ca) (w 0x309c064823f0391 0x136404b8271036e 0x1bc01b8ad1017e 0x393c5e740c9804e)) (q (w 0x11407280c910d2 0x2b4405f80b11bb2 0x9c5f284d9006e 0xde0378281012e) (w 0x2f3c03f838d1015 0x2b441388baf10ce 0x2c627e8fd0808b 0xe45648263043a))) (q (q (w 0x192c0228a7f052e 0xa0404b8be509b2 0xdc59c816900de 0x37540584039804e) (w 0x1bbc23883f6808b 0x1efa05fc8b10163 0x3ad405f876f1aaa 0x13e42b68f6f1792)) (q (w 0x2fe26c805b0402 0xef41b58a0d151d 0x8a405f8afb012a 0x3bc3258273008a) (w 0xe401380371672 0xa5c04b8be514fe 0x11fa022c06f051e 0x28342a680c99ede)))) (q (q (q (w 0x192c1b585f50c8a 0x149406440e597ca 0x231c41681168193 0x32404a87530a66) (w 0x29fc13a80ef01ca 0x2f240db829717ca 0x1141318ac900b6 0x13643258a7f052e)) (q (w 0x1bc140809717ca 0x9c01b816901de 0x18ec17240458072 0x1fd42b9836b02c6) (w 0x5a4077864b017e 0x1dc1ee80d30196 0x347c4bb822910ce 0x43401c8be50502))) (q (q (w 0x1141378ad1175e 0xdc59c806f012e 0x244204ac027062e 0x326138826f1bb2) (w 0xdac2a68a0d203d 0x2fc04a85af0ea6 0x1dc4bb82290192 0x4345d788671a3e)) (q (w 0xe40228ad104de 0xa0401b80ef1672 0x2f9426c864b012e 0x1dba01bc06f004e) (w 0x200420140398162 0x16c15882ed12c6 0x9c01b8039025e 0x4589b2)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1338782651207984607975840436797446),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(8,123155503128600),(9,123160269013145),(11,20605244982263294928746597097901703202),(13,14564114486),(15,9335183041708808675494),(16,127008559816728),(19,15503974553),(20,139103120613533),(22,8560329705972183711912),(23,139104395567159),(24,123159598211216),(25,127005338452103),(27,127008559775919),(28,1080987068086288438),(29,69823804520032289587585095),(31,127008559800344),(32,1139532212229767201),(34,1080990919128727734),(36,8264798949741574537249),(46,75263860491746227382329489),(49,1040454122019684376),(51,1126029114626760843),(54,1026919682966642856),(55,15503974544),(56,163354147403327258089220857231943164805154),(57,8486321987867816615990),(60,1134992874514612256),(61,8486344547104082747565),(62,1139497022622457907),(72,75264524642111066874454191),(82,74962256289212361784475745),(83,9039913525041905909856),(84,130303873360038),(85,9298276029014719266904),(86,12214255649),(89,16846266539),(90,5792975780659187466264),(91,123707273224246),(94,1085463727194988599),(96,122607223709720),(103,131951059394592),(109,123155503587406),(110,1008889889079107600),(111,6899897521421455327370),(113,6936682921528952774796),(115,9298239930392403107872),(117,1116978479159509025),(118,524940984886627431325157736595),(128,100617461899411),(131,837770147750158471),(137,69821923213377438726865030),(138,1116992771535421494),(141,5132066193687167789482310695067672),(142,562982942730018863),(144,1121528814205984817),(146,299611716047149662019390988322),(151,1425454),(156,9150593969139439575098),(161,9187564020133751349421),(166,563016476089622555),(168,8486502173637977514081),(170,86321730297995),(171,547234787217611050929297162374),(172,9150593969141519433760),(174,10847144912743133724712),(178,10133921847),(184,1117015863360159837),(191,76473561164706486102229020),(196,436897547668365329),(199,76473782548158868191199412),(204,91819019944070),(205,94018043199622),(206,98416089710726),(207,124804368777350),(208,14905419600110310195234),(209,92918531571846),(210,95117554827398),(211,99515601338502),(218,194620672491619),(221,8707921675161204768911),(225,9187564043226112811181),(227,10846928735012546469894),(230,139103053217825),(232,136901479964807),(238,819750800968704134),(239,1035923583082487942),(240,1035927981128999046),(241,1035927981531652230),(244,70730646787499306342891567),(251,58830784946218),(252,2292159902540046377448017102250018),(253,2454419176648992152247092180566022),(261,2170465435547780508135207559380998),(262,247610677356250354299502420008),(263,10994736881380184383498),(273,76473450479738993033724076),(274,1053944579064430763),(275,1053937981860438154),(276,1053944578930204810),(277,13724936103170035638291),(280,508960090381475872),(281,1139543211641364653),(286,9150593952644885774368),(292,788208004075282458),(295,102265051004960),(299,265742617873342497),(317,544997684566941737),(320,127005338443921),(322,15089945614031377539106),(326,2271877479334687806636249575604240),(329,1810587),(338,9150639005135377129515),(342,1008908581581832225),(347,1035911485299933273),(348,1135030263613931545),(349,623997044287575754777094971572),(353,100067639189650),(354,626472923480504639755627323545),(365,1134960438317531168),(377,9187487455640946892896),(378,136901480046743),(379,2176927492972508094490),(381,136901547188390),(383,1139548161054572717),(388,9335178467730839502880),(394,72846304054463144421294215),(395,136351858475160),(396,3154378769),(400,9187564043223227007144),(407,1062978719843836079),(408,6577430613),(411,75565981140086302119796890),(412,1022419931495710862),(413,1126002723395068043),(416,75566497648920365718945964),(425,68727597391901),(431,2515266397298923014271456770277404),(440,837770147750133895),(441,1134990675491291168),(442,125904551608353),(449,138550948626464),(453,14794739153262386675778),(466,463914747386011655),(468,1058468520059568296),(470,1777875),(475,8633913992795529773222),(477,1008902533597487137),(481,1117024664017092662),(483,6641602578040793202721),(485,8412544060560386654376),(493,15705186507),(496,58830449418317),(497,51132592922694),(502,75262495293066586417733690),(503,1008885487811043375),(504,14832722058),(505,1126029114627170474),(507,1080987068085764150),(511,1135043460573085848),(512,626473226929705883596731383960),(513,1080963976328511511),(514,1080947480969617441),(515,9298240005709218037820),(530,121502545149984),(531,1008908581582602264),(535,1139547610225057937),(537,1139547611097399374),(538,3959873561),(539,1008908583326973977),(541,247613398214211335396765483031),(554,9187559539076595622088),(573,123314123386399516724035609),(575,9187523502580377649304),(580,131956831289415),(584,8264952087524081336353),(589,819754099772031030),(593,9298275989426595807264),(603,14942313110799596929053),(605,14315123814493904764994),(607,1010196854678518973768973959200),(613,9187505493132355174557),(615,1008889885857873975),(630,8597223194669492920470),(635,1121530462130856089),(638,1917155),(639,1884387),(640,76473561115165242275889329),(641,9150422813660022513722),(655,8634112177562647789606),(657,56631426146342),(668,9298275989429750079520),(672,1139547609419407541),(673,13282196222757367775272),(674,13282196226605859799080),(682,810742502202146832),(683,102261494317114),(687,68727262240860),(701,117269494126185788209430562),(702,9224430507025579278504),(707,68727262289997),(709,720963),(710,1134990677303369817),(711,307042076882487431396084695084),(712,32439284244506),(714,623994626214580098034163835014),(715,9187564043224569217197),(718,8855446045266509766737),(721,1035951069798907993),(722,126456051728438),(723,8855504637148823773366),(725,9224398960386234507403),(726,9261351021170822717648),(727,76171551088751611135754412),(729,1116978477884383260),(730,563012083009773647),(731,4612194978517769216032),(732,544997683829080096),(739,14942407690241203339330),(746,1135039063197065294),(756,8855139800491848597592),(760,13724936103172250435636),(765,138555110105300),(766,9224489064268377325748),(768,138554908508340),(777,8264979100320383057952),(778,8855446063957603205152),(783,1139536065151565969),(789,68726658187343),(790,134702188298408),(796,76171514199764864455123144),(798,74961887318280648151580769),(799,16443482301),(807,14351864145614343323654),(809,14499438098204019736582),(810,163425615864559321056148537350),(811,14315123789751604543522),(812,14942159955973048975366),(814,15089887040847405711394),(818,3350799),(819,15101296721),(821,3350807),(822,508950193299922958),(824,3813556050376204653391370993729676),(825,14499591230488700059682),(827,1135039062928728152),(828,14499591248083033849922),(829,139103590383674),(830,8228090126223656927371),(831,10884029392041627942946),(834,1040433780853498025),(836,3350827),(837,9187564044322335940742),(838,9150666051479267909830),(839,544997684500291663),(840,1035908187906162790),(841,75264524660127665212891353),(842,481939041500487727),(843,1058448728514674830),(845,14942313105852063088706),(846,15052993570294320398402),(847,1080944184179867760),(849,702641815480746012),(850,1116972981198831736),(852,1085468677548400809),(853,1135043461646254168),(854,1053922586415644778),(857,9335178522162705440877),(858,1026919682631073959),(859,76473782561672416254722225),(864,58830784954447),(869,8560329705972183736494),(876,66528037625944),(885,684627416971264024),(915,1116995523670302840),(917,819735405792378934),(919,837749804301860922),(921,80273610948686),(923,1008886590141939808),(925,138553498763290),(927,69520097645399546329940136),(929,819738705199775887),(931,68915745429563624255717533),(933,75566497644411818020651146),(935,1135006073687965820),(939,127558852821201),(942,1675407239156613204),(944,1080947480969617497),(946,76473192009125538680750227),(1012,783705507583279118),(1013,508960089509019718),(1014,6980165667),(1016,13282196222757367775281),(1017,9150621011627119288416),(1021,9335169526511544508568),(1022,463901001410535466),(1023,837753100084912186),(1024,7583686688),(1025,1080949679992873053),(1026,1080966175620202557),(1027,481917598943272974),(1028,8389091376),(1030,1139548161054187691),(1031,15100723342),(1032,1139543212648366288),(1033,1044962122311065775),(1034,9335178533710799323338),(1036,9335137994166656286936),(1037,1134987379708313724),(1038,837755852756664378),(1040,1139536065151606984),(1042,7822338331537795268742),(1043,139105000005852),(1045,1040432131183337622),(1047,1117015865104736310),(1048,14315123807345938333762),(1049,139105000005820),(1051,16980361403),(1052,122057535996043),(1053,122056126701715),(1054,122058341294227),(1056,122058072793223),(1058,999895335081001099),(1059,999901933358727307),(1060,32989308706842),(1061,68010231755555856700014646),(1064,1085494517078286505),(1066,1040432130981970062),(1067,138550948626493),(1068,68722698223645),(1069,1035930179346415677),(1070,1466484),(1071,1135035759427665981),(1072,544997684231585830),(1074,1053968771675086944),(1075,53198934853679317580349574),(1077,1116971880478531599),(1079,1008891538548326433),(1080,66528037503049),(1083,138553498763357),(1087,136904298659993),(1089,68727597662268),(1090,102265051635847),(1091,833263249520951440),(1093,1126002723596443802),(1094,2028448957264014187361744988487686),(1095,1121515066819567671),(1097,481917598876090382),(1100,68727597391927),(1101,8633913992245169733770),(1102,3959873558),(1103,463924642386993199),(1105,1126029114626662539),(1106,1139543212648317098),(1107,3959685149),(1109,1139548159443116093),(1110,1139543212648267957),(1112,6577152055),(1114,1139548159443697781),(1115,2292159898610742275262896822190114),(1117,103915594293390),(1119,8633913992245169840270),(1120,9298244509318174744777),(1121,792729745711652919),(1122,5132068672590003842837173687787665),(1127,1135043453660102734),(1130,131951059410991),(1131,563012083009683516),(1132,563012083009585200),(1134,132506252443793),(1136,851282596235452572),(1137,1121521666642092236),(1138,6752183929749633368111),(1141,122058140213395),(1142,122058072965267),(1143,8121122841),(1144,8389599257),(1145,1121523862846480534),(1147,1126002722925264928),(1148,129204361674891),(1150,8486326530506415587462),(1151,1035949972368244883),(1152,2028404386284037923462673126735878),(1153,1085492869623087313),(1154,1135044010866049236),(1155,122056126636171),(1156,9261238417431947583635),(1157,1117016417545855128),(1158,9187577528178417647654),(1159,123709958095049),(1161,14564253830),(1162,508960090112655377),(1163,123707608735891),(1164,136905573990569),(1165,9187505493132354756753),(1166,8389599320),(1167,8389402698),(1168,247613398214211335395356065798),(1169,127007620407462),(1170,58830449360955),(1171,563012083009732682),(1173,1121528813870252208),(1174,1026944424662892697),(1175,132502963167313),(1176,1085481867526012953),(1180,1058470172212674698),(1182,138555176919241),(1183,84672462856331),(1184,76473192009122789901680778),(1186,1085494518957400233),(1187,76171182131347190803980461),(1189,6510010393),(1190,103916131229846),(1191,68725987016736),(1193,3691397145),(1194,53332488683545),(1195,1466466),(1197,508966138030972975),(1198,8486331036855090659496),(1199,8634112140176970268700),(1200,544997684231815238),(1201,1008889883105959959),(1202,1121523315976634537),(1203,1040455771220271273),(1204,1121523315976364201),(1205,127558852821192),(1206,9335178537559492362413),(1207,1121530463808970968),(1208,75264044810563227898503310),(1209,307042983687456028022492430370),(1212,123155771932705),(1213,1126029664987136204),(1215,1121528812594897041),(1217,123709958037712),(1219,508963389251903562),(1220,1121528814205984976),(1221,53330340872209),(1222,15101264077),(1223,123705394077835),(1224,139100771729565),(1225,563012082808250445),(1226,15089999657226100555808),(1227,2028448958170856148560897942634506),(1228,999920074092609675),(1229,124806851911818),(1232,67103500510853794400239756),(1233,32040297801453765893636102),(1236,75264524642039040540377120),(1237,9335110972568892022937),(1238,15101264080),(1240,1139544862318485724),(1241,76171182126821592487378992),(1242,68727261847581),(1243,6174498845),(1244,15101296856),(1245,8389599261),(1246,1139543212648317149),(1247,5906030617),(1248,842269899086971035),(1249,508960090381549647),(1251,247613398251122837391528837134),(1253,1085491220154228889),(1255,75264524664630714949877934),(1256,20771540470983943131799324541116284994),(1257,15234195511),(1258,277330306866150144393750085666),(1259,9298212978617385713678),(1261,14899331095),(1262,463924093234847758),(1263,20771641892937597656624166710293200930),(1265,48383813828615),(1266,62129655382033),(1267,1121528813870399688),(1268,100616790794378),(1269,130304208887976),(1270,68723436552224),(1271,8389091357),(1274,9335178537559492624589),(1275,123709823844560),(1276,8264843986837359869978),(1277,16442155063),(1278,117570471157442691406618630),(1279,1139543210835968173),(1280,7181402191),(1283,1012659133566734209357168435218),(1284,9335137998015148269772),(1285,1548320),(1287,8855473044874041090065),(1288,1450016),(1290,1121528812863619241),(1291,9335178537559157080281),(1293,1116976278525452348),(1294,1053969871657164975),(1295,15772401851),(1296,1085434037160050720),(1297,128658431598790),(1298,66526963695648),(1299,222108463186019),(1300,13318999609771288756258),(1301,563016481458970716),(1303,1040453572062797962),(1304,1058448728984338571),(1305,9224214310052061986962),(1308,9150598492535846928536),(1310,8892357587953002447060),(1311,74962256266694364788621456),(1312,76170997447705630625464474),(1313,6912933967),(1314,702645113143107612),(1315,837755300987248698),(1318,837770147146154130),(1319,8523233532199885226119),(1320,127006076756103),(1321,74962256293718160435437736),(1322,68725986992208),(1323,127558852821209),(1324,1121521666105114777),(1325,1135044010866090200),(1326,76171514199764864455123160),(1327,1135044011470029001),(1328,1135009369000697907),(1329,1121523315305160857),(1332,16980467934),(1333,8389091360),(1334,1121530463204597941),(1335,1139547610493149365),(1338,8302034749397180588172),(1339,9298276029012973977660),(1340,842273746773524627),(1341,1121523865061089449),(1342,1139539913106366621),(1344,138554908508349),(1346,122058072866963),(1347,9335174030110903435433),(1348,8892357587953001930905),(1352,9150666053128802877545),(1353,626473226929705890196754301137),(1354,117570471080877648846643206),(1355,8892375604000712237256),(1358,15100723215),(1360,837770698043064486),(1361,508963388043436046),(1362,8389599330),(1363,122058072858766),(1364,9150620967647124004911),(1366,819741454247182390),(1367,569483248779083929487837118470),(1368,1058448728716075162),(1369,1085489567732277393),(1371,129205167079563),(1373,8389042208),(1374,14315123789751940145186),(1375,1026944424931295389),(1377,3959857184),(1378,14905419600110645796898),(1379,619038935314278669487212421254),(1380,1126002723327918234),(1381,1085496714558021798),(1384,1040428282691068039),(1385,132502896590993),(1389,1085463729074946190),(1390,8486322025257252274310),(1391,1139548159443640499),(1393,1085463728604979342),(1394,1044962122311000233),(1395,8892389111500186714283),(1396,123707608768654),(1398,1040455768535548038),(1402,1126003273486385299),(1403,1080963972637270070),(1407,8523422707025748263080),(1408,8486322008206566809615),(1409,1080943082922696719),(1410,9150670557827942441133),(1411,1035913683047768091),(1414,98416425255046),(1415,9224214310052397531275),(1416,1040432681274695830),(1417,788210208669253766),(1418,8523413684433464967302),(1419,3959873574),(1420,32438814482449),(1423,842273747645841542),(1424,69520097640890996886749318),(1427,7785111607),(1429,1008908581313396769),(1430,29922832695026112912244742),(1432,6863013036624933150855),(1433,69520097640890996886749327),(1434,127008760782983),(1435,1135030259722166361),(1436,100065759912075),(1437,9150593965844059193433),(1438,1121528812057993369),(1439,101167352037514),(1440,8486511180284925698087),(1441,1121528813870399654),(1443,1237080),(1445,122056327938187),(1447,56630218186766),(1448,62129386938385),(1449,1008892086827352125),(1450,122058341326998),(1451,9224457533572756398253),(1452,4169401060954806116366),(1453,76171182126842483678380079),(1454,68723436568618),(1455,8412526042313250930856),(1456,837768498281513018),(1457,122057535963271),(1458,122057535987847),(1460,102816149790859),(1462,56826413423925238221193362),(1464,842269349062525062),(1465,129205234262155),(1468,1117024664016519257),(1470,9298244509318241452204),(1471,999901931882307726),(1473,99517547561103),(1475,1004405533187612826),(1476,122058072866969),(1477,127008760971398),(1478,1117015865373171770),(1479,9335137998015148032176),(1480,544997684567400496),(1481,1139513522277163178),(1482,1035951066577633318),(1484,9335169526511208620205),(1485,1139539913509036205),(1486,96217603424395),(1487,9224214306203972616334),(1488,138548934877277),(1490,76473450461725696653500592),(1491,833266548525547670),(1492,74961887327249360606584849),(1493,75868655510502512621174958),(1496,1139543212648366256),(1497,8486335539904828006570),(1498,58829241442374),(1499,8302034744999134077076),(1500,96217066496016),(1502,999895334879699079),(1503,1058470169796796554),(1505,1134986279055695888),(1507,9298172445126060310684),(1508,136354475474966),(1509,56826413423925238221193367),(1510,1053968768856514614),(1512,1040455773636190383),(1513,508963389251903502),(1515,9335178504020361101482),(1517,102814606057614),(1518,7583563793),(1520,1058470170803527855),(1522,1892581),(1523,138553297805468),(1524,1135030816055304348),(1528,96768768532615),(1530,1121528814205984944),(1531,9187577558973266985127),(1532,122058341474443),(1535,58829241442318),(1536,96768768688143),(1538,1139544862318485692),(1539,58830046748698),(1540,1085492868750647441),(1541,9150666052578712469672),(1542,486447590205251631),(1544,1450044),(1546,6509953049),(1547,58830784872486),(1548,1116994972370542650),(1549,1116992773347287094),(1550,8855378519866314449039),(1552,9150269687976908865625),(1553,828762946549137542),(1554,123155503849561),(1555,136354475475033),(1556,837770698043023529),(1557,131955691233424),(1558,1135035757279961163),(1559,83569393999950),(1560,9187564043223428407462),(1561,1053965468308422745),(1562,96768768655499),(1563,35),(1565,8634112156669644849190),(1566,128104850071694),(1567,9261387053816064991401),(1568,1044958271201542233),(1570,9187564043223495475352),(1571,68725986951200),(1573,76473708761182573218447534),(1574,1116993322700849286),(1576,76473782548150619974631605),(1577,66528037625953),(1579,563008782595235866),(1580,84122774093878),(1582,122056059527303),(1583,8486511148949582905423),(1584,463924093235093521),(1586,1116979029653635192),(1587,58830852251686),(1589,702640713217220636),(1591,579418809391159452893722058894),(1594,101167352160403),(1595,8412526042863006523531),(1598,102814740168732),(1600,1080966725309087856),(1601,16175112368),(1603,138553901154375),(1604,614091105974070521880817033383),(1605,122058072891539),(1606,96768768565387),(1607,4094074930),(1608,9150666051479267508390),(1609,132499272114208),(1610,8412544060559849750675),(1611,9298276032309361516649),(1612,122057536020619),(1614,123706803404945),(1616,824243954093621272),(1617,828762948495360138),(1618,122057535963281),(1619,824254949210833034),(1620,136904768463029),(1621,1058472368484507787),(1622,8117414168678488023180),(1623,626470506330030858474769252497),(1625,508963939007717424),(1626,8412526041763293757582),(1627,85772108693537),(1628,1116991675178483832),(1629,102266863665287),(1630,1085468127255675049),(1631,481917599413035034),(1632,824258249557745814),(1634,76473450479738993235148974),(1635,626468388938715869480406302854),(1636,1035911482480721942),(1637,1085497268139065425),(1639,9335178533709792256157),(1640,83571004612686),(1642,9298276004824792498293),(1643,124806650757288),(1644,8412557571359201657000),(1645,123155504037921),(1647,481929145895739409),(1648,1058449279075877039),(1649,619038935314314707081465405594),(1651,68915671629080378624761991),(1652,124806852108455),(1653,1058442131310518414),(1655,1080947483117223969),(1656,53331012018201),(1657,74962256293718157952106630),(1658,1126002723126591549),(1659,8120377366),(1661,68727597662237),(1662,101167351849095),(1663,136903225057464),(1665,96768432914478),(1666,563012083009683485),(1669,1135044010865787060),(1670,3691298841),(1671,1053969318881452207),(1672,1121521114201645228),(1674,136904567079064),(1675,810742502202212376),(1676,1053941280395296874),(1677,824254950418882710),(1678,1117015863360159803),(1679,1026919682631098536),(1680,8633724806971932868687),(1681,98967590600782),(1682,1035927975088218151),(1684,75264524642109965081100456),(1685,1035930174782824506),(1686,123152483745867),(1687,56628808704047),(1688,1121528813870399705),(1689,59380809392170),(1690,8633913996085943459883),(1691,9187582063123052830896),(1692,623997044324487282064853745838),(1693,1008905284121591904),(1694,47153494062834282639663137),(1696,70729023428980979902242951),(1698,1035926881885814886),(1699,9150620988537844391975),(1700,9224430507026921242763),(1701,136354475729047),(1702,16711983320),(1703,1053968762011246606),(1704,623989487467996328087736451217),(1707,1135035756071837744),(1708,1080965627274182828),(1709,1121498023584800846),(1710,8486313016408595357767),(1713,1053968763890286634),(1714,103364630249546),(1715,15100756110),(1716,84672664158343),(1717,122408351372412926619615298),(1718,1126023614518747293),(1719,90068884532268669761585190),(1720,544988886527975456),(1721,837755302798901281),(1722,9224218816401206624403),(1725,1044962122310049847),(1726,995412625906122888),(1727,4612231016111686524976),(1728,122056328028307),(1729,1135035757280067610),(1730,122057535996049),(1732,9224430507023834407051),(1733,127008760971407),(1734,122056327962763),(1735,1121530463808970936),(1736,1121530462734835865),(1737,1121523315976298665),(1740,1026944424595398801),(1742,86321931640974),(1744,123154966626337),(1745,1053965467771551777),(1746,8597218666330316988586),(1748,1053965468308422689),(1749,72846193360510996113129629),(1750,9187564041576979874012),(1751,544997684500291622),(1754,8264798946442770391065),(1757,463901001343385614),(1758,9187564045425673085073),(1759,7674638264415126954119),(1760,1121528812863414441),(1761,64080595611957619311370374),(1762,10335993871),(1764,481918149437308975),(1765,8560298156584596602969),(1766,262474119626483820735846744098),(1767,14942159969718018203654),(1769,75264524642111064458494120),(1771,544997684231659537),(1773,626472924218550064532705214649),(1775,7674633759716256391310),(1776,9335174029561080242357),(1778,7181492274),(1779,7583793199),(1781,138548934721597),(1782,8486322008206566809616),(1783,128658363957391),(1785,9187519003928619770025),(1786,13429788193594314154028),(1787,1085494517279621265),(1788,1382798666589732142444542366306068702817484834),(1789,62126433886240),(1790,544997684231667760),(1795,75264524628598619127914653),(1796,136904298651801),(1799,8855491051025005592590),(1800,355810761995796497),(1802,1135043453593067613),(1804,9298275991628773335072),(1806,84672462856327),(1808,1067475719784079514),(1810,548886),(1811,96768164479022),(1812,3288653839),(1813,84672664182919),(1814,2751725585),(1815,9298280541963685273649),(1817,463924642990972975),(1818,8892380105951139266737),(1819,8486322025807343861928),(1820,1121528813870096557),(1822,66526963793952),(1823,9187527987483609186358),(1825,131956428898385),(1826,8486150848334338334799),(1829,9187577550176569983128),(1830,1085494517749383337),(1831,842269349196734606),(1833,71333523232276441975726225),(1835,1139547609419391129),(1836,468430991397412911),(1838,463901001410535438),(1841,9335174030110903509197),(1842,1040427732801208465),(1843,1085491220154286256),(1844,53331616178208),(1846,481941790279524399),(1847,8117274542246364078220),(1848,1121528813870252205),(1849,508960090113040416),(1851,9187564045425672847533),(1852,2028404386284037909953523109478414),(1853,66526963794000),(1857,1134986277444886544),(1859,1008927826593251472),(1860,1135039057962598461),(1861,76472970810329540158881946),(1864,132502896615563),(1865,990878239617589387),(1867,6899911046515867697290),(1868,68915671624572380950765718),(1870,1121496924475957398),(1871,15101296848),(1872,85767141941275),(1873,123707340333203),(1874,8523238031402606968974),(1875,8560298147783671144519),(1877,9335174020214560587957),(1878,1121528813870317752),(1879,85771571437601),(1881,8121024609),(1886,9187505471138766872729),(1887,9335043388333347782801),(1888,8670987650767372263578),(1889,96768433111086),(1891,9187564046524177907889),(1893,9335178504019824165018),(1894,1080966172666945587),(1896,8633778821027248619567),(1898,9335178537559492665549),(1901,9187518980838741131402),(1902,9335043392731394293913),(1903,1139534415682797725),(1904,129205167054880),(1905,76473745654671270729228504),(1910,9335079424828693086347),(1911,1008908581582143520),(1912,1121496924475826326),(1913,563016481458970684),(1916,76472970810342185415057565),(1919,1058470169796796589),(1921,14966702233),(1923,563012082338488352),(1924,7181295642),(1925,139103322177693),(1926,128100688584721),(1927,1139536065151049873),(1929,10133889074),(1931,815235655328219274),(1932,96217603424401),(1933,842269348122992663),(1935,12683968544),(1936,139103322112157),(1937,114905475383328),(1938,59380809195562),(1939,128655074705434),(1940,1062978720112394283),(1941,15052993577442018426946),(1942,53331682918425),(1943,3959767069),(1944,62126433763345),(1945,56630755057686),(1948,53332219789341),(1949,68726725247035),(1951,9261292469422830854289),(1952,1135035759427666013),(1953,132503030833198),(1954,563016481458970683),(1955,32439284351002),(1956,62125561430054),(1957,1085494515534741673),(1958,76473745654670720771915854),(1961,62129386946607),(1962,1058448728514699406),(1963,14027415695),(1964,9335137998015349202993),(1965,9298240005718076784654),(1966,8892357563211104788655),(1968,128658296127538),(1970,563012083009585199),(1971,2028481147634192094949026859925510),(1972,6912860182),(1973,1777815),(1974,8486150840636548497424),(1975,1777686),(1977,1080987066072694873),(1978,1080959577744703520),(1979,11677868092),(1980,1080987066072694806),(1981,702640715096104976),(1983,579424854020289055635369484460),(1984,1121528812326477993),(1985,1080992568865325106),(1986,9335178522162370076818),(1988,75566054927062595078873230),(1990,15101296841),(1993,8670987650767372263562),(1996,9150666050929377050720),(1997,9150666047623862616096),(1999,138544975421518),(2001,76170001039769182944296992),(2003,124806852108438),(2004,1035927980054609999),(2005,123155772473377),(2006,8855274878243026100282),(2011,85767141957691),(2012,837770147750289561),(2013,1053885197717987371),(2014,32438747373585),(2015,481918149437284378),(2019,569496548955595773640415469647),(2022,62129655382063),(2023,16980385979),(2025,100616992145561),(2026,1117015862554853409),(2028,702640713217277984),(2029,3800385095994014294027),(2030,1008908581313945648),(2032,123155772538913),(2033,1053968769124950074),(2034,569520126145240954462455267481),(2037,3948067145969863876622),(2039,614091105974070521880817033358),(2041,1135033560404377661),(2042,9335178522162168692904),(2043,101),(2044,1053968766305976336),(2045,15235530939),(2046,1008885487811026976),(2048,8892172917275381571719),(2050,20771641885508445931559944649900884002),(2052,837765748428578951),(2057,1116978477548396571),(2059,3154452512),(2061,1058448728514551943),(2062,5132068668660404421585347592650902),(2064,9335178467730571067424),(2066,1121528813870399661),(2067,8523229028602338467990),(2068,1040432681274695833),(2070,8191178623677325320289),(2071,72846525437937515333279914),(2072,9335178522158275231769),(2075,94018781536390)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2520326 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd2409684ab066d 0x379c25484a11fc2 0x11ac7b989211002 0x65422f80db08ea) (w 0xbbc0df82ed0566 0x114031803901ee 0x9c26c864b1fee 0x3a9a01bc037025e)) (q (w 0x372c620846303de 0x3dc22f80db08e2 0x27ec6c740398a8e 0xe401f80210de2) (w 0xe601b802709b2 0xae4022ca8708fd 0x151c01c86ef0036 0xde01384d9006e))) (q (q (w 0x1dec01cc4252061 0x2f2202dc0ad0ede 0x49202dc05b01ee 0x1bbc37887032042) (w 0x4437a86e90df2 0xffc613864b0042 0x16c26c8027006e 0x192c01b8c2707fe)) (q (w 0xe201bc02709b2 0xe63d187af0316 0x314427e89451971 0x9d44b68df7171e) (w 0xdf41c090310692 0x14cc4d88a2280b7 0x1ef4305860d0bbe 0x1ef202dc05b0316)))) (q (q (q (w 0x139c250873503f6 0xe6c02d84ab039a 0x117c22e80f501e2 0x2568188f9a80b7) (w 0x1ef46f388ab0c15 0x25604a818b0f76 0x139c058c8010f75 0x16c04a84ab039a)) (q (w 0x2b141c0405b8072 0x2f947fb805a812b 0x38543de405b984e 0x20047918fa2817f) (w 0x32647887bf0316 0x3243de80bf12a9 0x374a02dcc2700b6 0x16747388ead060e))) (q (q (w 0x191a064c4650826 0xd243df859b039a 0x9fc4008de71fba 0x3d22072ce770f76) (w 0x2e2c10487bb036e 0x39427e87b9204a 0x9c3258a510f06 0x2e1a072c4d9006e)) (q (w 0xd2409f80750ce2 0x1eec4008de71fc2 0x1bc01380e50386 0x3960d784d9006e) (w 0xd2403a89211ac9 0x200c20c80f501e2 0x13ac22f837d095a 0x1eb43a287c909ce))))) (q (q (q (q (w 0x1d60c5880108e2 0x39403a8df70b2d 0x192c013806f00b6 0x1ee2072c4d9006e) (w 0x35941e68d2d0af2 0x91403a83811fc2 0xa64121806d048e 0x6bc0d480e504ea)) (q (w 0x1364013806f17ca 0x7b417d40758c96 0x29b2072c29f1ab2 0x1e208bcd3b014e) (w 0x5a422882e31aa2 0x23cc6548ead1b1e 0x11c40c5830714de 0x151c14d81171ba6))) (q (q (w 0x16c1288be501ca 0x1364013806f006e 0x279a03cc0750c96 0x3966228df71a22) (w 0xc2c1838d1115fd 0x29c30d411797ca 0x17a2053c46508e2 0x16bc7498b5b10ee)) (q (w 0x100424a83931db6 0x18b416a8e4b0c36 0xbf44a685330a9a 0x29c22f80ef11e6) (w 0x2f944b48c950796 0x45c03c80e504a2 0x9c037805b00ea 0x1e601b864b09b2)))) (q (q (q (w 0x117c07784ed11e5 0x74c17d40a7814e 0x1e427e80a70752 0x94402d8075022e) (w 0xdc03780270c96 0xc089405b89b2 0x2f944b881171946 0xdc0eb82731cca)) (q (w 0x409a03ac06f012e 0x13f410f8b3f194e 0x9cc65a807514a6 0x25c1408e6515c6) (w 0xdc0378be503ae 0x3bc667901c80df 0x117c25587050e02 0x1d6273894f1ce6))) (q (q (w 0x15342f98ef90235 0x324620861b06e6 0x109c03a8465184e 0x4437b86f50d0a) (w 0x4bc02d803f0042 0x9c5f284d90c96 0x1934010c06f006e 0x3e2201bc623004f)) (q (w 0xfe0a28af504d2 0x1cca02dcb0d02e5 0x1be25486ad07a6 0x2e2a03ac12d028a) (w 0x1e604d80211ff6 0x1d419f82bd0331 0x9a404c809b19c2 0x2d1c06b40a784ce)))))) (q (q (q (q (q (w 0x186c23283ad0332 0xb8416982df00ea 0x270452040c985b2 0x12f448b8a4481af) (w 0xdf2072c88310ee 0x1c8c37281138302 0x44c35140e581ca 0x32439380e51772)) (q (w 0x29c1a4874701ae 0x9a41338be50d6a 0x26404b8079039e 0x2c4a03cc0370136) (w 0x5140a383350066 0x3260108175014f 0x76406bc07502e9 0xdec13a827116d2))) (q (q (w 0xcc0cc40e58042 0x87434b8b73007e 0x324072803f8c4a 0xbbc3bd40e58042) (w 0xe3c4b585330c12 0xc5c17285df0bf6 0x6645bf82bd0196 0xfc27e8ea501de)) (q (w 0x2fe40ec81b70042 0x2dfc78b40cb8042 0x9cc10d80211792 0x14ac71a8c0a8227) (w 0x117c23284630736 0xfc27e81130042 0x3bc13881ab0042 0x32e065802102ee)))) (q (q (q (w 0x247438c8ae91675 0x1d3c65c8cb506ba 0x44c61e8ae48227 0xfc27e80e50196) (w 0x8401b80790192 0xa840158ca48193 0x9c45a18b8b0a62 0xae27e8d930042)) (q (w 0x32e4f38d3114bd 0xac0ec8bf901ad 0x29c564402b8042 0x1a5c7aa803f0d6a) (w 0xac0108625043a 0xae03c80c917ca 0xac0eb833917a1 0xae097802100f2))) (q (q (w 0x313201fc4bd0949 0x192c6508aa71662 0x1b043e34079821e 0xe5428687a712f6) (w 0x160469940a78a22 0x13ec31587a681af 0x6cc0d8874f1a8a 0x12ac4dc40e5835a)) (q (w 0x353466a855f0227 0x149c1cd845d08ca 0x6b43a7850f0a1a 0x45e07281b30362) (w 0x136408b8a1f0f8d 0x46626c8b54822f 0x370a08bcfcf022d 0x5dc64585550126))))) (q (q (q (q (w 0xdf40778375030e 0xe5c1ca839108be 0x1bec0d881b3035a 0x11942898d9109b2) (w 0x5fc3e9411b9a9a 0xe441a48351069e 0x46c092c5110a26 0x2ed208dc1170f0e)) (q (w 0x4f403c41279aba 0x322c78584991712 0x13641cb83910296 0x26dc255864880f3) (w 0x189c03c871906de 0x136428885130c9a 0x1e1c08d81b30362 0x18c203cc55d022e))) (q (q (w 0x176c25a82ab13be 0x4a63cb87391106 0x4a43e58c111905 0x1934310874f19aa) (w 0x49426c80790f8e 0x45c3c3811b0f9e 0x1e60d681b30362 0x46e68a848f1a99)) (q (w 0x2cb2094c4650225 0xc9c07d85e5045a 0xdec09a813703ce 0xac444e8b271162) (w 0x1e1c0928849162e 0x1dcc08d87cf022e 0x63436d407980f2 0x320c2098297188e)))) (q (q (q (w 0x1ed4288850f0b96 0x6c40d6874f00f2 0x145407241178366 0x1f1c312897a81cb) (w 0x14441ca850d01ca 0x12440608aa681cb 0xa7462380af0316 0xb42e58c830826)) (q (w 0x143c28680e50f86 0x1d3c03c87b50a22 0x45c0d981b1035a 0x6b4404874e805b) (w 0x320c13a81b30362 0x1bea016c02d0f0e 0x4b40c587731fa6 0x37247df837f0562))) (q (q (w 0x9d409780790f6a 0x143411187c71906 0x2be18e802d0362 0x9d414b898b0db5) (w 0x1e43da80af1906 0x11944848824815f 0x13942aa8d8d18ba 0x104c274818d039a)) (q (w 0x1c64255864b0b5a 0xd3c3248833180a 0x144c1c880af0692 0x14442878397072a) (w 0x1ed40d881b3035a 0x332a057c02d00f2 0x143c1bf84e904ea 0x209c25583490a22))))))) (q (q (q (q (q (q (w 0xda438c81850c46 0xb405787870cf6 0x29a016c0790f6a 0x846a287a7083e) (w 0x1ed40d881ad0366 0x193401687cb00f2 0x2f9420f8126814f 0x6c40d681b30f4e)) (q (w 0xb43e580790f6a 0x29e05386210f8e 0x1e43da84b10b6d 0x1d3c01687cb0f0e) (w 0x6cc0d881ad014e 0x1f1c1d48d84815f 0x12c425288d7025a 0x1554053874f06a2))) (q (q (w 0x1f2c3c380af031a 0x6b403c87b5005a 0x1f2c7bb81b30362 0x29c3a78351005a) (w 0x1e1c0d881b3035a 0x29c3118826814f 0x2be21589e4814f 0x12ac05384b10e9d)) (q (w 0x6cc0d880790f6a 0x353459d40a7835a 0x1ed43d389c308ca 0x6c401687cb00f2) (w 0xb605381ad0366 0x3c3a03cc0ef1939 0x20043c640a7805a 0x45e59b87e681cb)))) (q (q (q (w 0x45a08dcd1d0f1d 0x496304860d0bc2 0x49e12d8b0104b9 0x2082095c02d0731) (w 0xb44814133805a 0x56e01688e282a7 0x320b0c02d1259 0xb4005400d805a)) (q (w 0x1e01680068017 0x28220b1c02d14b9 0xb451e4169805a 0x5ee0168a9282db) (w 0x1a4a0bfc02d14b1 0xb45af4183805a 0x6b60168cd8832b 0x32520d8c02d19c5))) (q (q (w 0xb464441b3805a 0x7260168ce68387 0x132a0e7c02d1189 0xb474541d3805a) (w 0x7b60168cae83b7 0xf2a0f8c02d1a3d 0xb455f41fb805a 0x7fe0168ebc83fb)) (q (w 0x32d2116c02d1811 0xb430f423f805a 0x96e0168d98848f 0x2062131c02d0b55) (w 0xb47764267805a 0xa06016874684db 0x3cfa14fc02d1511 0xb45d242ab805a))))) (q (q (q (q (w 0x1b6016806c855f 0x3dfa15cc02d1e99 0xb435a42c1805a 0xb6601689aa85a3) (w 0x2a5a16fc02d1d31 0xb448d42e1805a 0xb960168f5c85c7 0x18e20c7c02d031d)) (q (w 0xb47f74317805a 0xc760168ac68637 0x10ba191c02d1b59 0xb46d5432d805a) (w 0xce60168b8e866f 0x31da1b1c02d1c0d 0xb418a4367805a 0xb60168090862b))) (q (q (w 0x103a048c28f1ca5 0x72417d428f938e 0x10420e4c1af060e 0xe142b482011802) (w 0xe021b7c389070e 0xe14208840b0142 0x9d414b86d3070e 0x3054379436f86de)) (q (w 0x95426c8f030f2a 0xe1c1c285690822 0xbba12ac12f0712 0x1044040825913b6) (w 0xe241c383850ad2 0x9561b78255025e 0xd2419c436f8f26 0xdd61c0837d04ea)))) (q (q (q (w 0x9a1c6c3891161 0x1e6c1c6877f0c4a 0x35b4388436f86de 0x6340c083490f2a) (w 0xa5c369838106f6 0xcbc81785d104ea 0xe343bf8625043a 0xcbe1b784ff05ce)) (q (w 0x1e4a1c6c38d0efd 0x104c1c383850816 0x227c3aa432f865e 0x1e641c48385065e) (w 0x9543cd432f86de 0x227a12ac793065e 0xdea197c389070a 0xa8c3d0862319ea))) (q (q (w 0x15a410085dd124e 0x1e7413f8389070e 0x9c3cc436f84aa 0xdbc3cd8625065e) (w 0x3892197c38d0eaa 0x108c369832f00f2 0x1e4c3f5840b0f2a 0x9543ce8387070a)) (q (w 0x4144ab8ef080f3 0x11bc238879f0de6 0x1e43b583890b16 0x18b477840798f2a) (w 0xe1c1c2841084ab 0x5dc0778e24865f 0x1e4197808109b2 0x7440f840798f26)))))) (q (q (q (q (q (w 0xd846ba432f8392 0xe1631284fc86df 0x27520e8c1d1000d 0xe1e306860b0bca) (w 0x8fa1c4c5f70255 0x8747aa8b9f1592 0x9fc13c8972843b 0x5f44534237846e)) (q (w 0x1f94535878c847f 0x224043864e871b 0x290c3eb408780f2 0x1972044c7ad0042) (w 0xe3e03c847b202e 0x101438087450f92 0x9dc60a43918f76 0xb2464743938e02))) (q (q (w 0x136c1c98391072b 0xe4e4de88ac8723 0x22921cbc30b1851 0x7240e842218442) (w 0x7460108bd08393 0x12ea1ccc6231d95 0x12a45ff82ed13fa 0x116c3ba87c10e7a)) (q (w 0x13745da86c10746 0x1e42368a0107a6 0x1e240ff888e875b 0x32ac49c8bbf042a) (w 0x13fc37e87d50fb2 0x137420543bd8042 0x30dc49043bf8942 0x3e407d8ff7077e)))) (q (q (q (w 0x11941de83a108c6 0x119c238846d08de 0x3f21dec021075a 0x176c21083a5018e) (w 0x1a742ef86cf0cd6 0x7fc734861b00ba 0x32ac49c8463042a 0x1bbc3ba87770742)) (q (w 0xef43b880ad105e 0x119401084ff075a 0x119c238846d09b2 0x28c1c0405d80f2) (w 0xf4c5da84110142 0x12c1f1888c8143 0x248420884a10952 0x28e03c847308d2))) (q (q (w 0x10442548a950d41 0x3f603c89210906 0x193c3c183950af5 0xf54040869706f6) (w 0x21940db81bd1c52 0x1474290840b081e 0x1ecc39a83b50762 0xe8423180fb01f2)) (q (w 0x1e0a0ffc0790f6e 0x4b43dc82a31562 0x129450085db164e 0x7fc07e8445088e) (w 0x3dc07c80fb0146 0x843db83a108c6 0x1743b787350f66 0x2d04177405d89b2))))) (q (q (q (q (w 0x13643b786f701ee 0x174781812f0042 0x85613f8cb283ff 0x1d842a38e590b45) (w 0x13646138533042a 0x1a6a10ac4710dde 0xa9c1c08ac51cd2 0x85430b85df0bb6)) (q (w 0x30437786f90dd2 0x7fc236847108ce 0x1740978f03184e 0x17603c84d908ca) (w 0x1eac060c33b177d 0x175c15884fb0f02 0x8427f87a90bb6 0x7fe2ef876d0c96))) (q (q (w 0x85626c80130c2e 0x2e6c5d982430d6d 0x13fc325802f101a 0x7147b342438042) (w 0x3d8463383d10566 0xf34029857d0f56 0x1ec47cf891f094a 0xc3c3088d5b0486)) (q (w 0x1cc43d2864b0622 0x1ebc06d80130eda 0x14cc26c87a308de 0x1e401087a909fe) (w 0x14c0ff861a80a7 0x4c23787af042a 0x119402e80db0f46 0x148c39e405389b2)))) (q (q (q (w 0x2b2a02ec191032e 0x7163258b5719d2 0x7fe49580311209 0x3c92060c64b0181) (w 0x4dc0288d2b0d66 0x12ec3ed871b0c9e 0x1cf4325891f0966 0x12a450084ab0f82)) (q (w 0x11741ce83d313c6 0xefa028c0790faa 0x12a4062805108b6 0x1f5426c87b707a6) (w 0x4146e28bfe80a3 0x117c1d685a309ba 0x4b426c87b700a2 0x1ea41e98a010952))) (q (q (w 0x7cc17d40518faa 0x2c4a0f9c30b14f6 0x1c6c6558d9d1ad2 0x1bf409684b30026) (w 0x1444a584a90942 0x2aba10ac4db0eea 0x3ec07c846d08ce 0x854204846308ba)) (q (w 0x63a10ac0810eea 0x3cec3c4418f8726 0x4c2b980c10afe 0x252c48f86fd079a) (w 0x63c3ed84db0962 0x90e3ba84ff0c96 0x90e12184d90f6d 0x2f5a188c079132d)))))))) (q (q (q (q (q (q (q (w 0xdf2003c007035a 0xba42314393900a 0x201c3ee43a5982e 0x1eec7b98188875b) (w 0x29c04e43bd8e02 0x1f721dfc009000a 0x38f21e0c7ad17fe 0x1f8c38f8803030a)) (q (w 0x1c7c4db878c878b 0x1441d8c810276 0x3cbc7948d4e8793 0x30742098f5707f2) (w 0x243c3d6882b09e6 0x12ac25e87e5077e 0x1eec40780810792 0x35407f8ef1078a))) (q (q (w 0x1c7c0028c810f1a 0x212206ac83b0276 0x1e3406a8779100a 0x20ec0968c810276) (w 0x200c25240d5800a 0x13643dd812d0276 0x248420543bf81aa 0x119c244828f0106)) (q (w 0x1d14044802108da 0x1eb426c87bb0f92 0xefc78c86e11c86 0x3fc06a84d91e06) (w 0x8fc38f40838186 0xb9c2018f7881ab 0xb8c67b87e2877f 0x20c2018701077e)))) (q (q (q (w 0x3dcc04443bf85ce 0x20c1df83c589b2 0xa3c20981d2877f 0x117c23b846b0fc6) (w 0xef426c8d670102 0x30c20183bf0dc2 0x20c38087c90e8a 0xef6173813b0f5a)) (q (w 0x4ec04183c502e5 0xef61de87790212 0xef404180d50e01 0x1f944c8880281ab) (w 0xafc202894f09ce 0x3dcc3dd80d50f1a 0x100c22f42bf8106 0xafe0418f73057e))) (q (q (w 0xd0a1dec1c11a19 0x1e340a286231416 0x3a241be43bf81aa 0x1402d83bf078b) (w 0x3543c681450012 0x1c040be82bf09b2 0x1eb202dc71f0106 0x11ac27a8413051e)) (q (w 0x1d14061845f08ca 0x3bc04187010f92 0x16c08c8ae90102 0x3543c682bf09b2) (w 0x20e03c820a80b7 0x196206ac0790b8d 0x1e41c5420b80f2 0xafe03c869a851f))))) (q (q (q (q (w 0x1a721c5c0791061 0x1e433c43bf80f2 0xf2e03c864e8793 0x281a1e8c0790ca5) (w 0x1e46b543dd80f2 0xfa603c890087bf 0x27421fac0790b1d 0x1e46e743f980f2)) (q (w 0x102603c8654880b 0x3caa20dc0791cf1 0x1e425b442580f2 0x7e603c81f88857) (w 0x11ea217c079097d 0x1e4802443180f2 0x603c80008883 0x12ea00bc079002d))) (q (q (w 0x1e445b444780f2 0xc760a3831c80f3 0x2e22224c1810e3d 0x13646c2444b89b2) (w 0x876312821c889b 0x37a133c4d904cd 0x188440a40df8012 0x114626c8500889f)) (q (w 0x1a1b1c3630645 0x35041db40078c46 0x116626c8dda88af 0x63a0f1c59503c5) (w 0xc18e418f8c42 0x84c122806a863b 0xe2e1e5838a8427 0x206c3be8ab714c1)))) (q (q (q (w 0x1c1407f81050206 0x116e151872302fa 0x30c2230c27d1c21 0x3b1c137446983ae) (w 0x290c451857508ca 0x1f6c325821f0f62 0x7140fd846909fe 0x7140d98ca30d52)) (q (w 0xc2c3a741fb8d52 0x7160e281fb060e 0x5dc26c81850f7d 0xf345f08c2c83f7) (w 0x13fc630840b025e 0x11ee1d085150842 0xf7414786bd0455 0x13ac212846d08ce))) (q (q (w 0x1e4420583cf144a 0x10843a687d108f6 0x8ae1d084630742 0xa3e0a3813d10ad) (w 0x1f6c64381b7182d 0x19404c88550fc2 0x196032809904e6 0xdfc194845b03f5)) (q (w 0xa3c646827500ca 0x51c3c8812d0132 0x2122032c13d0e46 0x51c3c8812d051e) (w 0x7fa032c0650efa 0x1e3a0fdc547005a 0x7fe1bd83511afe 0x203a1eeca6b0dc9)))))) (q (q (q (q (q (w 0xb3a205c10b0136 0xd2c2f780d90552 0x1a041e883c90ce6 0xf2c32b40d9838e) (w 0xaa626d8010838f 0x34ca167c0970da9 0x3bc7b44017802e 0x116e23389208793)) (q (w 0x1de2208c3a10821 0x145c2ec447b9d9a 0x12363258d888907 0x1822248d0271621) (w 0x2e6c4a3449393aa 0xa1614283be892f 0x393224ccba70601 0xb341be449d8536))) (q (q (w 0x12c431744a78be2 0x2a1c5fa877d0afe 0x3ab423f85df03ea 0x12de3bc8e3f12de) (w 0xa3225dcceb025d 0xbac1a5834d03ce 0xfa2146c37d0702 0xca41958203040e)) (q (w 0x220c25e85b28407 0x2d0417844bf8c06 0x1c8c2d9871e8987 0x1ee44038782898b) (w 0x1b940c687be898f 0x1b740c687b68993 0x134e44d812e8997 0x9c413981f500d9)))) (q (q (q (w 0x7d609d8e6e80db 0x2352138c72f1656 0x1b4226ac2750b9e 0x2b4c09744ed830e) (w 0x13c602d869e89df 0x9ae13a826b025d 0x57a27ac297025d 0x2e2070c0e106c2)) (q (w 0x3c0a01ec03d07b6 0x363449f864b063a 0x25c78140b9827e 0x2e43568bdb107a) (w 0x3c0a05cc13f1c56 0x1f520afc1731e32 0x36340298f330042 0x3bc07f81050d5a))) (q (q (w 0x1ab218ec7ab02be 0xc7618e813d0276 0x226c0ec8a430fa9 0x1eac781837100a6) (w 0xc0818c5d0126 0x61438e80b9063a 0x2e626d8da91b46 0xc76275892f0c19)) (q (w 0xf6e2d8859d0ded 0x73427cc4e90ded 0x16ea280c3db0956 0x175c27d85bf0fe2) (w 0x1abc61986470afe 0x1b9c15f8a7d06da 0x192c27c84b3095e 0x11b423386f9184a))))) (q (q (q (q (w 0x442ef83db0dee 0xf6e37b858d0a02 0x108400884ab09f1 0x10cc2f9897f01ba) (w 0x10ce37b8465184e 0x8cc4708d370285 0x1bbc2198647199e 0xf6c7b9802f0b42)) (q (w 0x163461385f50c96 0x7cc02941438dee 0x50c68b8465184e 0x1bdc2c68c270bea) (w 0x148400c8f688287 0x1bd42d189210742 0x1ba437c81350042 0x129437b846d08ce))) (q (q (w 0x190c4f58344826b 0x4d43ff81db1116 0x192c252812d0942 0x246430d86f70b1a) (w 0x309c0a186170a66 0xbfc68b413588ca 0x76e48c864b1d56 0x50c0ed84ab0269)) (q (w 0x119461386f70b1a 0x6b4183895c826b 0x30cc760857d17c2 0x167427f8a01142a) (w 0x104c3ff80630dea 0x192c0088c4714d6 0x247c1e68c2708ca 0x1bdc25884a5025a)))) (q (q (q (w 0x10ec7b44063826a 0x1be401086f50b46 0x1bdc23684670dd2 0x1bdc48f80630dde) (w 0x8440974063826a 0x50e2388062826b 0x128409b83e30715 0x3c407a89210952)) (q (w 0x842d183a11ed2 0x11d43d987350f46 0x6b60a1806308d6 0x104402682c90001) (w 0xf4c0fb8de506fa 0x3da461980f101ea 0x9b42d184ff1f26 0x1cd403187a30042))) (q (q (w 0x34ec0d6878305ce 0x50c61384650a82 0x10440438abc8003 0xdf4490812f072a) (w 0x3c407a8ee10702 0x168c62f8f691866 0x1ecc39a87a30042 0x1e0c031846b08ea)) (q (w 0x43df8143035a 0x842d140018286 0x21e23187a30742 0x40d6c76f01ee) (w 0x6b2000c14300c6 0x40a1806303e6 0x21a000c465184e 0x403184710222))))))) (q (q (q (q (q (q (w 0x8d41c3400189b2 0x1f642dc838106fa 0x1174521839d0f6e 0xe601c84a280c7) (w 0x1e8c043ca430f6d 0x4010818b0223 0x18e02e80628287 0x192c03180390f45)) (q (w 0xe60a180010042 0xe2031c21d025d 0x8437e403989b2 0x6b637a80011486) (w 0x3d2c19040398072 0x328c04a812e83b7 0x105420c8e93057e 0x139c2758e8310ee))) (q (q (w 0x110c5ca84d90312 0x392c2008551092a 0xb4c16a8bf70c36 0xbf40db85330c5a) (w 0x174077849911e6 0x6bc0d5864b08be 0x31d426c8ff7058e 0x2560008039060e)) (q (w 0x1ec42558adf05f9 0x117c4a784e701de 0xc1c04a864b0f46 0x401084d90072) (w 0x7ce4df85a4812b 0x2560108001012a 0x104c04481ed190d 0x13ac739894f0dba)))) (q (q (q (w 0x290c3db80510312 0x7b600084d908ba 0x7c44a58e9d0b49 0x1eac151893914fa) (w 0x1d7425384fb0bb6 0x1c4c1e586bf008e 0x12bc2598447057e 0xe7c2558f9f095a)) (q (w 0x253c07780f101ea 0x1ea422f845d09ce 0x3fdc0f687310f46 0xe4301800109b2) (w 0x50c04a802109fe 0x3dc799400189b2 0x25656d812e8073 0x6b2078cf81025d))) (q (q (w 0x388404840018002 0x3d64b38a528123 0x348a0a0c14106dd 0x5fc30d8a5f0712) (w 0x46ad82b9167a 0x264033816e8287 0x66400080130c96 0x346c1d481010932)) (q (w 0x8427f8b57020a 0x400981070c96 0x7b65218242835b 0x63c0f688cf0f5d) (w 0x8427f81ad00a6 0x1ccc10f83f2835b 0x50e3258b570286 0x11940a1894f010d))))) (q (q (q (q (w 0xea40d982d709ee 0x4140e28c2905fa 0x4c5ab830d020e 0x13fc0c7864b0002) (w 0x63c0f682da810f 0x21c029811109fe 0xb7a043c1ad0042 0x4c0608143820a)) (q (w 0x2d5c04381ad8002 0x13fc00080130c96 0x24fc15040878042 0x346c325848d00ce) (w 0x24e20d9c001020a 0xea408081b30336 0x41c00081051a36 0x4c01084ff092e))) (q (q (w 0x22d47cf41b38002 0x39cc27385db0956 0xc9c1a481110c96 0x22449c82b10402) (w 0x14c65586150b4a 0x13fc00080130366 0x6b2043c021010e 0x4c04381119dfe)) (q (w 0x21e01084ff0002 0x37920d6cfb90001 0x1f7c66081c58546 0x4c0d6846f1676) (w 0x3fd466041ed8002 0x290c2558f9f1a46 0x876000864b09ce 0x11940f6825509ed)))) (q (q (q (w 0x41400981ad043a 0x38c70c41ed8002 0x66456d8ad302d6 0x2a4120824d0496) (w 0x4c7488b99160a 0x177c48640e38002 0x6dc7b085db0742 0xc347788aa10546)) (q (w 0x4140f681af01c6 0x4009810700a2 0x12620b5c021010e 0x8760008d3b020a) (w 0x87414880a90b99 0x147460b8533036e 0x1ee43db88650742 0x21c010816b0f46))) (q (q (w 0x2a60008013035a 0x50e00081430025 0x2640b5c30d1d2d 0x9bc80080e3020a) (w 0x4c0a182110522 0x41400040e38002 0x400433e87368287 0x4c0a182df14f2)) (q (w 0xe843d141ad8002 0x1edc0d681b7182e 0x8405480e30f72 0x1f47cf40a9810e) (w 0x3f64521807d9ec2 0xa5c63740e389ce 0x104c071809715a6 0x14402985a509d6)))))) (q (q (q (q (q (w 0x21c01080010026 0x14c27541ad8152 0x3f9412085cf0826 0x4c0d681a90522) (w 0x6b605480210002 0x1e0c3b788651161 0x2a40438021035a 0x1ee148807a835b)) (q (w 0xa5c6df8bdb0335 0x38c209809715a6 0xcec02885a509d6 0x4c043864b00a6) (w 0x840d680a90002 0x6b60298a4281c7 0x1edc054821d8f46 0x261a054c02101c6))) (q (q (w 0x2de43d787df07a6 0xb1415d40e388de 0x38c1868ef11542 0x87e028800108ca) (w 0x390c38982cf1bbd 0x13ac73989150826 0x6bc10f80891e72 0x4082801303da)) (q (w 0x192c47b41ed80a2 0x87e00082df0422 0x4009816b01c5 0x41410f81ec81c7) (w 0x8405480010026 0x50c181416b810e 0x1fcc1868bf68287 0x177c0a181b70a3e)))) (q (q (q (w 0x21946f285d70546 0x5ac3dc87b70f76 0x21c01080a90002 0x5ae23d8f828287) (w 0x139c739807d0e25 0x14c2d280891e72 0x50c04380210152 0x840d687b680fb)) (q (w 0x1f43d1814300fa 0x5bc0338c2280fb 0xea418281010776 0x192c0d9810716ae) (w 0x346c03e802109fe 0x4440008013020a 0x8427f80010026 0x6dc0e28302810f))) (q (q (w 0x1440008105182e 0x2a603e80b90042 0x5546ce819915c5 0x6344bc8da1059e) (w 0x41403e80a90742 0x4c083802100a2 0x22fc0b740a98002 0x383c60b8081036e)) (q (w 0x367439941018742 0x25e46d08155012e 0x4c08380a90202 0x4082807d0172) (w 0x2a6043802100a2 0x2b4c03a81b11f55 0x24203ac2112002 0x290c4bc8da1027e))))) (q (q (q (q (w 0x6bc131807501c6 0x14468d80a905be 0x4009864b020a 0x1d6043807d0042) (w 0x111430283b501f9 0x14742eb8019018e 0x290c5008de5182e 0x43c3d183a11ed2)) (q (w 0x1edc3d987350002 0x8404388650f72 0x290c6d0407580ea 0x21c05e8556810f) (w 0x14c03e80ad0486 0x4c01084ff0182 0x3d1a048c0750002 0x1e2410a89c316b2))) (q (q (w 0x4b40af40a98f52 0x117c3c080ef0492 0x14c03e80ad1486 0x4009809700ea) (w 0x2240548087017b 0x30449c82010122 0x400980531956 0x1d4056802109fe)) (q (w 0x3c6c22f408980fa 0x21c5218979017a 0x4009805300a2 0x1f404480750042) (w 0x1edc03a821c8003 0x982000c0210002 0xfa009c1930322 0x13640004021829a)))) (q (q (q (w 0xfe0368b108003 0x40a2028ca010f5d 0x38f43d74053861a 0x19fc0ae40758462) (w 0x75c248803e80fb 0x17f40d5829c807f 0x25b419c8c05039e 0x32e2043c5930c42)) (q (w 0xdac1b6837f1eb2 0xa32044c0870692 0xd6c24940918562 0x3b540b482668153) (w 0x453440bd8c42 0x38e53587b08183 0x24743c841018f02 0x2e344a741078f1e))) (q (q (w 0xecc1c341118f06 0x105426084e88287 0x5561058686829b 0xdf423e83570151) (w 0x1e442f0872d020e 0x29ac3f340a98f1e 0x16e423787ae82bb 0x4ba0afc7af0f5a)) (q (w 0x229c38640f581ea 0x1f8a0b7c0b702d3 0x226a0d6ce3d00ea 0xe02034c85500d2) (w 0x242054c7830152 0x2463be874d0fa2 0xee1f5803b07c5 0x35c41df8479085d))))))))) (q (q (q (q (q (q (q (q (w 0x3d243a2414d829a 0xc6c09741b18322 0x105c13d84408367 0x1e4413f8f650b02) (w 0x1e043c7878b0f1a 0x34b425441c58f0a 0x7b61b8812e839f 0x1eba108cf251ac5)) (q (w 0x18f40a8812d1e12 0x73c3dc42158002 0x87611586e4839f 0x253c23c847d07f1) (w 0x15a210fc4b1188e 0x177418f85651bea 0xd2c1a6865d0d72 0x7ac0f38c668483))) (q (q (w 0x13ec1be83810482 0x1c6c14f86fc83d7 0x8342b142438002 0x319c2bf853b1a66) (w 0x1e141db81b70386 0xb0416382510f16 0x13ec1048df8841b 0x1c7438d87070e2e)) (q (w 0x2a442e087dc8493 0xf842c185ba8497 0x9562bf8630849b 0x1eda130c001053d) (w 0x119436c42438486 0x142c284863084c7 0xa367b487d884df 0x21c2148c3d30821)))) (q (q (q (w 0xa7c382429d88e6 0x29c3c8429f8002 0x3b7a15cc6d10de2 0x2ec2131c00104c6) (w 0x17cc11642bb9422 0x164c310881102f6 0x3ab4016888682f7 0x1d5c8128d311256)) (q (w 0x29bc694422d8a8e 0x24ac24e8321052e 0x151c3ab85471ce2 0xb062f9812a852f) (w 0x13f46c5806d1541 0x15040008a6903ae 0x45348a1c858f 0xa2614483808593))) (q (q (w 0x1e02167cc470f21 0x2cc2e742d39f5a 0x13f414b822c85ab 0x193215dc5470576) (w 0x8ec19c42db8002 0x88e66288a50446 0x151c0bd84fd052d 0x2fd42d0849a82f7)) (q (w 0x3ab4016847f061e 0xa5e2a3801b150e 0xd442ef825517e9 0x6c3be896f005a) (w 0x95653587e0805b 0x1bc216fccd10f5d 0x243c21f42ff937e 0x1ee218dc00109e6))))) (q (q (q (q (w 0x35c00b40b98172 0x5c1d38082802f 0x30ec29b82b3054e 0x1e140e081e905e2) (w 0x1e2c3b487890e5a 0x1ebc16f86d8802f 0x1e0206bc7ad0f52 0x198a193c7891ed2)) (q (w 0x23600a808d07a2 0xce607d89a31161 0x31602580c50119 0x1922103c2071e8d) (w 0x176c2b385df0afe 0x87a19dc4ab093e 0x1014513421f8bc2 0x4443c843459162))) (q (q (w 0x40338d488223 0xdb616982ce86d7 0x247c07d80f908b5 0x1e441938419129e) (w 0xdbe61b8781059e 0x39a1b8cb650d49 0x6b47cf80bf08de 0x46558370817f)) (q (w 0x1ebc7cf8e3c81cf 0xdc6623877c835b 0x1c821c3c94b0e09 0x140c0c44389948a) (w 0xe2e37886d10f02 0x5e20bbc00102ed 0x40b941798002 0x5d6000817482e7)))) (q (q (q (w 0x242a1cac0011079 0x441b439d8002 0xea600089a0873f 0x5b21d9c0011331) (w 0x4542416d8002 0xf360008ae6877f 0x2d921e8c001143d 0x462e43db8002)) (q (w 0xf8e0008bc687c3 0x2eda1f5c00117d1 0x447643f38002 0x100600088ea87f3) (w 0x260a208c0011395 0x464544158002 0x74e00081d2882f 0x28fa217c0011471))) (q (q (w 0x451744338002 0x11160008a748877 0x2102223c0011b19 0x40a844738002) (w 0x29600080a482a3 0x20e223cc00111fd 0x431e447b8002 0x11fe000890688fb)) (q (w 0x211a246c0011711 0x45a544938002 0x12660008d84892f 0x3e2224dc0011b01) (w 0x4652449f8002 0x129e0008bbc8947 0x2aca171c00105c5 0x464c44ad8002)))))) (q (q (q (q (q (w 0x12ce0008aa6895f 0x399a191c0010645 0x419b44c18002 0xa60008028866f) (w 0x40b21b1c00106c5 0x442244d98002 0x60008b6289e7 0x178458b84830c11)) (q (w 0x11dc4df44838562 0x1bc407b832689f3 0x3e407d80a28a03 0x1e041938a430742) (w 0x1f6444c87da8a07 0x108c5da45078f12 0x1f9437287b1190e 0xbfe60c82fe8a13))) (q (q (w 0x2472286c19f19e5 0x161c0da86a701aa 0x1e443c785e1154a 0x72c09740d58f1a) (w 0x72e12881dc836b 0x4ba0eac1d5025d 0x26c09741d983b2 0x276128809c8137)) (q (w 0x8920eec295025d 0x944113422584a2 0x9ce139812e844f 0x4ba10dc21b025d) (w 0x26409741d783ae 0x25e04b812e8133 0x4ba134c269025d 0x9440ef426584ca)))) (q (q (q (w 0xa5645f812e83bf 0x4ba287c8bb025d 0x2144097451191f2 0x147e56e812e8a27) (w 0x23f2290c2511641 0x2c4c097452384a2 0x14ae587812e8a4b 0x2c52298c2511281)) (q (w 0x944599453d84a2 0xf6e1ed812e8a93 0x4ba2a8cb99025d 0x6540974555977e) (w 0x155e5dc812e832b 0x4ba2accc35025d 0x329c097455b9946 0x70e0e1812e8abf))) (q (q (w 0x4ba2b2c2510d15 0x2e0c097456f97e2 0x15d65b4812e8ae7 0x4ba2bbc855025d) (w 0x343c0974579993a 0x15f6409812e8af7 0x257222bc457025d 0x944694458384a2)) (q (w 0x162e60e812e8b0f 0x1cfa2c7ce4f025d 0x94423c459584a2 0x165e1288c4a88f3) (w 0x4ba2ccccbd025d 0x2e74097447b88f6 0x16761288cc68b37 0x4ba111c2510445))))) (q (q (q (q (w 0x94469c44938926 0x16ae6c9812e8b53 0x4ba2d6c2510e95 0x37cc09745af95a2) (w 0x16e66d2812e8b67 0x4ba24cc499025d 0x2ac409745bb991a 0x1716748812e8b87)) (q (w 0x4ba2e3c2510ec9 0x9441a042818502 0x1726415812e8683 0x2eaa2e5ce37025d) (w 0x2b9409745cd84a2 0x128e251812e8ba3 0x3f4a253c4a7025d 0x9447ba45e384a2))) (q (q (w 0x78e12881e28bcf 0x4ba2f4cfa7025d 0x9444e742e585ca 0x7460e8812e8bdf) (w 0x4ba256c4ad025d 0x2b8c09745f1a012 0x12be257812e8be7 0x4ba2fbd01b025d)) (q (w 0x944365444d889a 0x17ee393812e8bf3 0x4ba2fec8c3025d 0x9443f445ff9596) (w 0x136626c812e8c0f 0x4ba304cb71025d 0x1ec097436786ce 0x183e655812e80f7)))) (q (q (q (w 0x4ba18ac315025d 0xbcc09740338066 0x326064812e85e7 0x4ba279c4f3025d) (w 0xedc09743bb8776 0x196032812e876f 0x4ba0fdc1fb025d 0x84c097446988d2)) (q (w 0x14e029812e8427 0x4ba036c06d025d 0x124409740018002 0x102e205812e8923) (w 0x4ba0edc1db025d 0x94404442c98592 0xe5e1cb812e8113 0x21a163c2c7025d))) (q (q (w 0x39c097408784a2 0x836106812e81cf 0x4ba034c069025d 0xa5c097403f807e) (w 0xb6016812e84a3 0x1cba097c49b0d21 0xa5e1ed849b095e 0xb062a682c10c35)) (q (w 0x5cc105812d040d 0x5d2103c0ef01f2 0xb6a105c1730e86 0x13c046454d8c4e) (w 0x2362118cde809f 0x5da308c48f1319 0x18561c082750ade 0x1e0c3c48c530f19))))))) (q (q (q (q (q (q (w 0x6dc13a8e268c2f 0x1e3a30fcb170702 0x26c30a46178c2e 0x18b61dd85248c2b) (w 0x18b21fac23907e9 0x12b41ed8eaf0936 0x39ea317c18b0022 0x26c440884ab0826)) (q (w 0x182c30685df0a66 0x11bc33b463188de 0x17b403c46378182 0xa744c983510bd6) (w 0x1e8c3f987bf1f32 0x18dc39a87b30f76 0x39a03cc0c10c2e 0x2f4c0408d9d1bce))) (q (q (w 0x5740c287210f5e 0x1f9c3ec83511436 0x1e43c787bd0fc6 0x183203cc0c105ce) (w 0x5344ca853b171a 0x1e143c487910f02 0x8ac04840e78e5a 0x16c43d887db05ce)) (q (w 0x29ac06080e700f2 0xfa2048c0c101ce 0x70417782eb01f6 0x4043e887db1fb6) (w 0xdf413b827906a2 0x30407380910702 0x39e53587be8123 0x30404881018f06)))) (q (q (q (w 0x5e40408dba8123 0x18ba0a6c12d064a 0xc7c101429d8c1e 0x3bc07d814d05ee) (w 0x183429d82eb05de 0x1e443e887db0382 0x5360a6820285ef 0xbac17780ef01f6)) (q (w 0x80e1bd82790382 0x11bc060891d05ed 0xb9c03c8091053a 0xc7e24d8faa85ef) (w 0xc961ed84ad0e6e 0x258c6128f330f45 0x1edc173860f064a 0x1edc3df83510406))) (q (q (w 0x24417b87830f66 0x572048c0790182 0x1e3c3de8079053a 0x1e604882e70182) (w 0x3bc07d82790299 0x351c177837b05d6 0x1f9c3ec835100f2 0x304048878f0f9a)) (q (w 0x9843fd407985ce 0x15bc40e40919e16 0x5363688579089a 0x1b44101c33711b9) (w 0x80e10186e4853b 0x5da17bc3db0d3d 0x1cb428143378102 0x3ec05187b087d3))))) (q (q (q (q (w 0x120c0cb851b01f2 0xfa4458889d162e 0x19dc7fb8507032f 0x145c30644838182) (w 0xfa40cb8b171162 0x23bc12141979fee 0x1e243ed85e106a6 0x30424184db032e)) (q (w 0x3bc19b419780f2 0x3442b786a48487 0xa2c3718579089a 0xb9c307880904ea) (w 0x1f9c1a88de70fc6 0x1f8c3c780790182 0x404c2c84337832e 0x1e3c03c80910e42))) (q (q (w 0x1b8a1f4c197066e 0x104c21c8b4f013e 0x1ebc40482750982 0x1e41f487e714d6) (w 0xcdc0cb87d90f1e 0xbbc07784a280f3 0xa2c71386d1036e 0x176204fc38104ea)) (q (w 0x5520cbc50b0a0a 0x64c117820f018e 0xbac177804d002a 0x70472e87fd162e) (w 0xd2c0dc8dcc802b 0x1cf4158834d162e 0x9fc6f380150f12 0x9fc00a8de6809b)))) (q (q (q (w 0xa2c04b86d0802b 0x6ea04fc381013e 0xde410085bf0afe 0x5dc09688491e8e) (w 0x104c44e80ef02e6 0xac40cb804c818f 0x5561b68782809b 0x25c37241bb8182)) (q (w 0x1f941c0861f0516 0x6ec060820f94d6 0xcde53587e48377 0x6ec072836d9002) (w 0x207424c41bb8182 0xab40c683db0da2 0x36721f4c7831656 0x1324391881b012e))) (q (q (w 0x3fc1dd448387b6 0x4b428f81730993 0xd445ae88490402 0x62c00883db0906) (w 0x120e15882e7030a 0x5cc0ba84c919b5 0xd44424812d0932 0x183c1f484830f7e)) (q (w 0x120e0dd80c105ce 0x13263c480150f19 0x1f92281c4830aba 0x3bc0b9404d809a) (w 0x141e09682ed0a0b 0x134285c3511092 0x120c281804d8562 0x1e32241c0c10aba)))))) (q (q (q (q (q (w 0x304107809f813e 0x26e41498172841f 0xc9c28080ef091e 0x33ba149c0790906) (w 0x74c06384f107b6 0x31e173860f05c6 0x3a8458385051ed1 0x140e42b8849025a)) (q (w 0x140a28bc12d0a09 0x1e41078293018e 0x682063c4830182 0x1322149c1bf080a) (w 0x3042ae80c7009a 0x31e69787da809b 0x1e0c37887ff137d 0x1e0c48f87908907))) (q (q (w 0x13d41e684ee8993 0xb3c20984210da2 0x13fc0c787830f02 0x6f432e42cf809a) (w 0xdf45618b17069a 0x6f615881970862 0x6f438284ad0439 0x29ac3a687bf0fb6)) (q (w 0xf6c09740e381c6 0x63c07182ce825f 0x42071c04d09fe 0xb9c3178325086e) (w 0x134173860f01c6 0x6f63c2836e81c7 0x4040de8a6b018d 0x38c02684ff0446)))) (q (q (q (w 0x3e420484a4837b 0xc9c25883d501f6 0x1cb43c087910992 0xac428580c6859f) (w 0x88c0de8185059e 0x6f602680e309fe 0x6f43c18b41162d 0x1e02071c0e305ce)) (q (w 0xf720dec7891c66 0x55c1f142cf8632 0x17c4077848f095a 0x63c193850117ce) (w 0x1e402683630646 0x63c28184ff01c6 0x38c1b1804d09fe 0x3f21b7c04d00f2))) (q (q (w 0x123c1da83e30886 0x290c07b80fb01f2 0x14041b183a11cb2 0x1cb43c48781064e) (w 0xbc21dac4db0c06 0xac458385050382 0xd441b18849025a 0xdbc7fb83b5018e)) (q (w 0x13407184ff031e 0x53442b404d80f2 0x1e61be82750516 0xd2c0f3819100f9) (w 0xdf41c08b17069a 0x27c03ec2b1032e 0x21bc316409f8a2a 0x14141ed85110946))))) (q (q (q (q (w 0xbb400881b701de 0xfa4158895305d6 0xb6478540c7841e 0x157417f80d501c7) (w 0x1343c280c70a2a 0x1b4405380d4829b 0x5346b9870f0302 0x83c28a855d0f0a)) (q (w 0x14320a6c0c7009a 0x3bc28280010276 0x4ee25782b105da 0x215c02082d91371) (w 0x15e40968cb70652 0xac417680ef0a0a 0x31c107804d0276 0x1044dc413b829a))) (q (q (w 0x5220a6c2d9014e 0x15e42268b3901a2 0x4e43c841e7996e 0x4e609d878f06ea) (w 0x12bc1ed849b1035 0x145403e8138841f 0x16bc81b4139809a 0x336c27a84ef0932)) (q (w 0xb66257862f064a 0xc967d584ad1fc1 0x4ec026813905b2 0x1e4447886f08273) (w 0x4e409d809104c2 0x2f409d42d98f1e 0x291c67d436f8272 0xb64387836f0f22)))) (q (q (q (w 0x13e414f42d98f1e 0xdbe28b889c853f 0x1c0a14fca6b053d 0x244130829f086a) (w 0xa7c05e8382853f 0xa7e09d813905b2 0x3dc0b980010169 0x2d644e84af01de)) (q (w 0x60437243b584c2 0x30442fe43cd8e46 0x3ac44c83cc87ab 0x2f41da81e7095a) (w 0xb9c09c829f05b2 0x4ee07281398276 0x1f943dd86210611 0x4e44008b7914d6))) (q (q (w 0x20043f1413b8276 0x4ee09c813b053f 0x38c380840319ed 0xe3440082e70726) (w 0xa7c09d81391002 0x38c0a6413b8272 0x138406284a481c7 0x8bc4ad8fcd04ba)) (q (w 0xb3429f835f0472 0xdec305860d08be 0x9fc48e818d030a 0x1e143c68b8d0f06) (w 0x31609d81390e5a 0x3d1c1bc82590835 0x6440b9812d0652 0x3bc07c8b17032e)))))))) (q (q (q (q (q (q (q (w 0x3140a6c2b105da 0x352062c13b0272 0x14542ae82ff01c6 0x1e14062813b009a) (w 0x3561a8811c818b 0x4ec09c814d0189 0x3140a6878e818b 0x2a2062c1390276)) (q (w 0x16c4026851506ea 0x4940a18a248153 0x9dc3df874d022e 0x14541c0837514d6) (w 0x13405485b10272 0x4964538720823b 0x2a408e815d0112 0x2260628139009a))) (q (q (w 0x215a054c3750189 0xc641be8275053a 0x31409c80a90702 0x80c42b40a98112) (w 0xdf4535831904ea 0x224054838106ea 0x41a044c0c50272 0x1e3c3c18b8d0c62)) (q (w 0x3ec0df82f08153 0x4e40a680a8820f 0x1e42054c089018a 0x984071870f0042) (w 0x2243c780c505fe 0x53409c40a98152 0x395a044c0a90112 0xb0430e40a982fe)))) (q (q (q (w 0x295c4b240c582fe 0x13d421e411d8a9e 0x4e64c48bf5127a 0x1f9209dc12d0651) (w 0x3040aa80d51002 0x35bc0dc854281ab 0x109415f86890d5e 0x17041e7858908da)) (q (w 0x12c44ad8a5509ca 0x1e0416984c904fe 0x5343c687830f22 0x157406380d51fee) (w 0x224301804d0a2a 0x11940fd40c78182 0x1e44241894f095a 0x22406380c10f06))) (q (q (w 0x274c06540d5809a 0x30406380d50287 0x32b206ac04d0112 0xfec66d8fab1952) (w 0x13bc0ed893d1d0e 0x15ac2b889890272 0x30406a80cb05b6 0x22402680c70a8e)) (q (w 0x298c187832081ab 0x1e4209cc17f1d5a 0x304044804d0286 0xfb43784143818e) (w 0x11941c78a151d5a 0x139c1ab835b0826 0x1e0425889a909d2 0x29ac39687850f06))))) (q (q (q (q (w 0x31c044804d0286 0x36f4368414381aa 0x1e0c595818d0272 0x31c06a8143029a) (w 0x39da06ac089009a 0x13404481bb1422 0x47c6c7414381aa 0xc40b38601120a)) (q (w 0x91418b8cdb1f56 0x39dc71c893d0532 0x50c06385471ce2 0x13404480d5035e) (w 0x1e41c040c78182 0x3943c680c70182 0x1e41b6807c80f3 0x1e6060804d0a2a))) (q (q (w 0x151c0c18a5b0645 0x304026807900fb 0x1bc203cc089018e 0x24f4276843f0c22) (w 0x12ea06ac1d305c6 0xc3c5b089090aae 0x123c4d682db10fe 0x14cc7a9411f8da2)) (q (w 0x26b452d811f0826 0x123c53189b90302 0x1e3406a8d730e1e 0x263424780b481ab) (w 0x74c171893d087e 0x26b42c58174816b 0xca4247812d131a 0x2d442b81e707d6)))) (q (q (q (w 0x1e406a82b105ce 0x13404480c70182 0x30402680d5029a 0x1f403c8089018e) (w 0x13404480c1018e 0x1e60b28176809b 0xe846f282e91875 0x1e243c583270f02)) (q (w 0x108c7fc407d809a 0x20404b80899a9e 0x1f41588f6100f2 0x1f602682e702d6) (w 0x1eac3ea8aa30dbd 0x31e40087dc816b 0x35614482931e91 0x20c2ee82cb0bad))) (q (q (w 0x14dc07d80f91e92 0x1e2c3c680170382 0x1e143c48fe303d2 0x5e03e804d05ce) (w 0x1343ee80150fa9 0xdbc65f401580fa 0x1f400b8015023f 0x102200bc09f002b)) (q (w 0x117c4f1804b01f2 0x26e4209846517fe 0x1284255814f1d3e 0xfa43c083d30952) (w 0x1f6026872d0f16 0x25c1dd831f19b5 0x3e42b08338813f 0x3d1c44e84a900aa)))))) (q (q (q (q (q (w 0x141c02acc371162 0x145403e81438562 0x1e200bc017002a 0x64c0d8414f813e) (w 0x396072801682ab 0x8240aa819701a9 0x37241a6834b197e 0xcec250415d8562)) (q (w 0xd240ae87ad07a6 0x31c1048cbf1b92 0x39402680170562 0xd3406a87e4818f) (w 0x32fc6e48b5d0696 0x31c0aa82550412 0x5c07282b1032e 0x256c02740c7809a))) (q (q (w 0x20c2c2825d0ace 0x179407d80f906be 0x379c305845f0a7e 0x1e143c78b8d1d66) (w 0x1e0c13f804d0f16 0x23c01e806a809f 0x3afc1388b61044a 0xab426880771dba)) (q (w 0x207201ecb2b1c56 0x28043c0406b87c2 0x298c5b08ebf0956 0x1ac01e80a902fe) (w 0x6140c686d1009e 0x18a43c18b2b055a 0x26e201ec04d0f16 0x12ac07b804f9ede)))) (q (q (q (w 0x1e040468a010572 0x543c5878d007a 0x1340aa8629018e 0x6e40e3403d802e) (w 0x3d241a5834d01f2 0x152025c04b113a 0x12c4034055868a 0x1541048cbf1b92)) (q (w 0xac4083819704fe 0x12c08f87dc8097 0x5428a8155007a 0x1e0a00ac04d002e) (w 0x5c00a827f1366 0x26b201ec78d009a 0x12e0e98d73091e 0x28ac13d83e70881))) (q (q (w 0x104c01e804b0f1e 0x1e4413f8f650b02 0x31c3c2878b0f1a 0x5c0268155002a) (w 0x540268d56807b 0x5c01e811f007a 0x5c063803d04ae 0x16c25782f6802b)) (q (w 0xf60fa86a4802f 0x12e3f0808d0dc9 0x4bc1fd82630079 0x133479084af0636) (w 0x60438e403d87b6 0x1b0436a40558dbe 0x1b0438d40778dba 0x1de03b81810e26))))) (q (q (q (q (w 0x32dc21984cd1f19 0x1b940c387048153 0x1b8400b8448818f 0x83c1e6401799de) (w 0x1c040be871e81ab 0x47e5c6831c81cb 0x1e3c00a838104ea 0x582097c3e90f06)) (q (w 0x57613384c1085a 0x4c420e842b180d 0x2043c083d7081a 0xf2c02382291a06) (w 0x6840ae86f101e6 0x1b44143835f0cae 0xacc15380ef0af2 0xedc0db82eb05de))) (q (q (w 0xe041be8275046a 0x54017862900fa 0x1343c587850e5a 0x9d41db407d825e) (w 0x1341758381036e 0x1f4079c2b1005e 0x1f40a7812f802a 0x1542098f208263)) (q (w 0x145427d8f611a9e 0x20404b88b10286 0x4c409782b100f2 0x3a7a03cc04d00fa) (w 0x15403b84130266 0xb9c0f380a70822 0x237203ec015009a 0x47c3c1412f899a)))) (q (q (q (w 0x4c62028f46823f 0x6440df82530342 0xd2c1588b17032e 0x9dc13a811f0287) (w 0xdf403c838104f2 0x81c562411f802a 0x1d243e68381113a 0xdf41a582b1020e)) (q (w 0x41e08f80790f1e 0x1340a68fe30379 0x117c0358504823f 0xab45c6818d0da2) (w 0x53408387831656 0xae2035c079020e 0x1e43148789077a 0x23746f6410780d6))) (q (q (w 0xb9c1248b17099a 0x229c1a586290b62 0x9dc1be8319020e 0x134035838104f2) (w 0x2372083c079002a 0x41c0a186d1055e 0xdf413a827704f2 0x1ac03c83810632)) (q (w 0x13b43784107802a 0x133413088dd0287 0x5f40c082b882bb 0x576314815d0e1e) (w 0x41c0ae814d00f1 0xd7a035c01500d6 0xbac0f28079854e 0xedc22b81b703c2))))))) (w 0xdf41c08275046a 0xbc314804d05ce 0x41e00a87850e5a 0x1618296))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,10067435566),(3,76471457997162163891142791),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(8,123155503128600),(9,3154403342),(10,16107651127),(11,1080943082922688545),(13,14564114486),(15,9335183041708808675494),(16,68727597178909),(19,2048231),(20,16980074653),(21,127006143774766),(22,623997044324473744316728524846),(23,139104395567159),(24,123159598211216),(25,127005002620974),(27,16980435131),(28,463919145432834073),(29,69823804520026242005196877),(30,42041865998560410488200392761909583918),(31,1040432129304018990),(32,1139532212229767201),(34,626472924403049035414726164632),(36,8264798949741574537249),(37,76170960360534657722867759),(38,15772106807),(39,15101296662),(40,136347495784540),(41,1121523313090437166),(42,1053928084376207393),(45,16107331696),(46,15435685923),(49,1058448727105191982),(50,1134992327577665582),(51,1126029114626760843),(52,579425761341856577560853463086),(53,139104865435703),(54,833264898251276334),(55,1053922586415644698),(56,163354147403327258089220857231943164805154),(57,8486321987867816615990),(58,1116954836505165856),(59,8486204914620282044449),(60,20605062326672777443623765701187354652),(61,8892366574258851520558),(62,626467181414902848742089932833),(65,264949393471234821048244518918),(67,626472622171607642554435346479),(68,70730646598310187164385294),(70,508965587066937361),(72,9335169526511544574109),(74,1085462629361762350),(75,9731956782),(76,9597706286),(77,9597673518),(78,648596970684858415),(79,123154899255329),(80,58829174259729),(81,299611715936428660231006994438),(82,9150666050926625734753),(83,139103321661585),(84,76473708756673471066538017),(85,9298276029014719266904),(86,12214255649),(87,62129655521297),(88,1080987062314065952),(89,16846266539),(90,8634112133582786740238),(91,123707273224246),(92,128657893703713),(94,1139547061341741281),(95,9298276037813630410784),(96,2072811),(98,9335174024611533095065),(99,1134990678645768225),(100,9150625494890412605486),(101,1135044011470151906),(103,131951059394592),(106,9297848143065760776225),(107,1117024664419500110),(108,11053721273032683642795678513014332971750082560006),(109,123155503587406),(110,1008889889079107600),(111,842272646657892496),(112,6899897521421925163148),(113,1139539913441746977),(114,1080949682677350433),(115,1135030257842610208),(117,1116978479159509025),(118,524940984886627431325157736595),(120,1121528812326428718),(121,76473450258970793279340576),(122,74962256293718160636829742),(126,1338180840811147055749049461242982817025114118),(128,1135030263882711072),(131,626467179975480294714500186140),(136,9298276029014986932256),(137,15101263965),(138,1116992771535421494),(139,1135043460572610649),(140,123707608768662),(141,1117015865373720696),(142,136904701657257),(143,1035930172567969825),(144,1121528814205984817),(146,1116978477548396576),(147,8486322008206633984042),(148,15100256345),(149,14228750536),(151,1139543211976663185),(152,14942128442322140282886),(153,139103322218696),(154,102815948431406),(156,9187564043224837619865),(157,85216178167858),(160,1126002723327811731),(161,837753103238774817),(166,32439284391969),(167,1008838755815374881),(168,1035928528602734689),(169,132506252378321),(170,16106512419),(171,547234787217611050929297162374),(172,9150593969141519433760),(173,136904298930380),(174,9335137992514770255905),(175,1117024655493414944),(176,626467179975926152727481401376),(177,9298280541963484373208),(180,819740898048262176),(182,132506252443860),(183,1013409975676354592),(184,1117015863360159837),(185,1261718),(186,1261710),(187,1228942),(188,10335993998),(189,1139547611097522321),(196,436897547668365329),(199,139104396075234),(202,810744701494034478),(203,827442),(204,91819019944070),(205,94018043199622),(206,98416089710726),(207,124804368777350),(209,92918531571846),(210,95117554827398),(211,99515601338502),(214,1135043452049408032),(217,74962293209700666021363758),(218,100616656707630),(225,74962293209700666021568558),(226,623996742056138865509853945890),(228,1121499123834781831),(229,819747502366441519),(230,139103053217825),(231,128657893621786),(232,127008761110574),(233,136904298856605),(234,100616522227758),(235,127005875298350),(236,127004801294382),(238,132503030800430),(239,1035920284480225327),(240,1035927981128999046),(241,76171219020307545581469743),(245,307042983613790675306878877728),(246,837770146072289326),(248,98967590625448),(249,126456051728409),(251,58830784946218),(252,279804675603033005058632851490),(254,123709890822301),(255,9150422798817689403440),(261,100065894138002),(262,22655962936960621873262835407276847861160271527980),(263,1134993428028817454),(264,1053968763890524202),(265,61057284817148273964965934),(266,9150620989088540221537),(269,102815813951534),(270,76167639856517851510333472),(271,37783396479484438514507808),(272,9335137998015013806219),(273,9335137998015013797935),(275,1053936882281431087),(276,1053944578930204810),(277,76166901892176011210260497),(278,1121528813870399632),(280,508960090381475872),(281,1139543211641364653),(283,37480722140563735369343010),(286,9150593952644885774368),(287,3959660569),(288,2515296121764062522643411443712034),(289,188431),(291,139103322177681),(293,74962256307231153172643888),(294,508965588745076813),(295,102265051004960),(296,76473745654668518660423726),(301,123709554925713),(304,132506251927705),(306,97318255845422),(307,139104395993304),(308,94019452526638),(309,765703205647949870),(310,1139513522344231051),(311,8389435452),(313,93469629595694),(320,6973711529760827613230),(322,279804675123381625397363220514),(326,1117019159478788118),(327,138548868112445),(328,58830784946190),(330,8633913987296629211182),(331,837755852621824046),(338,9150639005135377129515),(340,83569393541144),(341,1130527212065464465),(342,1008908581581832225),(347,1035911485299933273),(349,1139547611097522208),(353,100067639189650),(354,626472923480504639755627323545),(355,76473745609624276319002670),(356,1139538264577204270),(359,1134986274894372896),(360,98967590600871),(361,1080966171660525626),(362,1130536011581227179),(365,250),(367,136349643120718),(368,1085495068377948360),(369,136904298438801),(370,1085466478256726062),(377,9187487455639067426862),(378,136901480046743),(381,136901547188390),(392,247613398214215838445227622410),(394,8892371074009248358446),(396,3154378769),(397,1080987620392665232),(398,8892123343589384847392),(400,9187564043223227007144),(401,136905372737756),(402,1085490665967960097),(403,126456319918102),(406,139104932864145),(407,9187320822454533054599),(408,6577430613),(411,1135039055009374240),(416,75566497648920365718929455),(425,68727597391901),(433,136905372737693),(435,810745249437671470),(437,137454725906571),(440,9297978721613478543392),(441,1134990675491291168),(449,138550948626464),(450,16846184635),(451,1134990677303369783),(452,1116978479696420892),(453,9150422813663176695866),(456,72541157491532648067604527),(458,12550611091),(459,1121498574078943278),(460,1139513521673158810),(462,136354543018136),(463,2072763),(466,481941789675544627),(468,8117522241875204046988),(470,72544182757539843632652302),(473,120956816359563),(475,8633913992795328397358),(479,12282183827),(480,1080992560946216974),(481,1117024664017092662),(482,1135039057962598432),(483,6641602578040793202721),(484,10134282319),(486,1134992877669023777),(488,1925307),(490,32989308706862),(493,10268762158),(495,14942425704640249831496),(496,10268844167),(497,1135030815652741276),(500,1008908575005065249),(501,138553566240924),(503,1008885487811043375),(504,14832722058),(505,1013422628717961364),(506,37480722275694266527842365),(507,1080987068085764150),(508,12282282131),(511,1135043460573085848),(512,12349530259),(515,9298240005709218037820),(517,123707340152878),(520,132506252288153),(522,15101239504),(523,12282208403),(530,1837523630058840140),(531,1008908581582602264),(535,1117016416606290072),(541,127005942538378),(546,1013427026764472460),(547,10537279627),(549,123707340308633),(550,123705394077742),(551,1139543212648317130),(552,9335151503315935133873),(554,9187559539076595622088),(555,8633913992795328143406),(556,76473745632147224539922617),(557,2028481147634302815966757558304774),(560,43433863757841),(564,9187564043223428407342),(569,12282110087),(572,126456119320623),(573,10335903790),(574,9150620989089882620001),(575,10335953035),(580,131956831289415),(582,12282183833),(584,1040432131384459310),(585,102814404665390),(587,10537255051),(588,10335952942),(590,1085494517749325969),(591,9224218816399394627726),(593,10067517486),(595,84672664100910),(598,132501419991086),(599,10537230382),(601,12282175630),(603,5050891984896125339891397533900854),(607,702630269467631676),(608,132506252345520),(609,569520124632220564321810636822),(610,1135043461646614556),(611,70730425426523139070091278),(613,1035951069262037025),(615,1008889885857873975),(617,8633913987295756763182),(618,1062963870932803631),(620,824250549150687278),(631,132502560841774),(632,131950657454192),(633,86321730248750),(634,132503030603822),(635,1121530462130856089),(636,8120623129),(638,1917155),(639,1884387),(642,1261591),(644,9298240003513684820075),(647,103915459821614),(648,129203757473838),(649,1085494517078237230),(655,8486322022506594091054),(656,69520097640877802478682159),(657,8486326530504804843567),(658,657603620183785518),(661,9224214310050988122158),(664,76473192009122788559372335),(668,9298275989429750079520),(670,8523413684433464639535),(672,1139547609419407541),(674,13282196226605859799080),(676,69520097640877802478755887),(678,16913350842),(680,9335169526511208603694),(682,1058470169796493358),(683,80273945772048),(684,96768164454446),(685,828762946549137454),(687,824241754467287086),(690,9187564044321865908271),(695,96767157788718),(697,99515601379374),(698,102816149495854),(699,1040432130646196270),(700,123705125642286),(701,1053969318881452078),(702,1044962122311065646),(705,8486331036855090610223),(707,75264524642109965081051183),(710,1134990677303369817),(711,842268247806033966),(714,69520097645399546329890863),(715,76473708761182573218447407),(716,1085468126920122414),(717,84672462807086),(718,626468388938625793089275478063),(721,1035951069798907993),(722,126456051728438),(723,8855504637148823773366),(724,623997044324487282064853745711),(725,1121523315976249390),(726,75566497644411816678342703),(727,1040428280677720110),(729,9187519003928619720750),(730,563012083009773647),(731,4612194978517769216032),(732,8597218666330316947502),(733,96767426256942),(737,1058448728715903022),(738,132502762119214),(739,76473192009125537338515503),(740,1040432131183132718),(741,8486322025807008301102),(742,75868655510502512621174831),(744,1044962122310950958),(746,1135039063197065294),(753,100615649959983),(755,1080943079433035808),(756,124806851903534),(759,75264524664630714949877807),(761,1085458779393343534),(763,1058448726903808046),(764,8560329705972183736367),(765,1116995521522630702),(767,1085496714423746606),(771,648580471902748686),(772,842267148361449518),(777,8264979100320383057952),(778,9060073504),(789,68726658187343),(790,8264798946442770497569),(792,1139543212647456865),(799,16443482301),(818,3350799),(819,15101296721),(822,508950193299922958),(838,9150666051479267909830),(839,544997684500291663),(840,1035908187906162790),(842,481939041500487727),(847,1080944184179867760),(849,702641815480746012),(850,1116972981198831736),(853,1135043461646254168),(854,1053922586415644778),(864,58830784954447),(885,684627416971264024),(917,819735405792378934),(921,80273610948686),(923,1008886590141939808),(925,138553498763290),(1014,6980165667),(1017,9150621011627119288416),(1022,463901001410535466),(1023,837753100084912186),(1024,7583686688),(1027,481917598943272974),(1028,8389091376),(1031,15100723342),(1037,1134987379708313724),(1038,837755852756664378),(1047,1117015865104736310),(1061,68010231755555856700014646),(1067,138550948626493),(1068,68722698223645),(1069,1035930179346415677),(1070,1466484),(1071,1135035759427665981),(1072,544997684231585830),(1074,1053968771675086944),(1075,53198934853679317580349574),(1077,1116971880478531599),(1083,138553498763357),(1087,136904298659993),(1089,68727597662268),(1090,102265051635847),(1097,481917598876090382),(1106,1139543212648317098),(1107,3959685149),(1120,9298244509318174744777),(1130,131951059410991),(1132,563012083009585200),(1134,132506252443793),(1138,6752183929749633368111),(1154,1135044010866049236),(1161,14564253830),(1163,123707608735891),(1167,8389402698),(1169,127007620407462),(1170,58830449360955),(1176,1085481867526012953),(1182,138555176919241),(1186,1085494518957400233),(1189,6510010393),(1199,8634112140176970268700),(1200,544997684231815238),(1205,127558852821192),(1207,1121530463808970968),(1220,1121528814205984976),(1222,15101264077),(1223,123705394077835),(1229,124806851911818),(1238,15101264080),(1242,68727261847581),(1244,15101296856),(1245,8389599261),(1259,9298212978617385713678),(1262,463924093234847758),(1267,1121528813870399688),(1268,100616790794378),(1270,68723436552224),(1271,8389091357),(1274,9335178537559492624589),(1275,123709823844560),(1276,8264843986837359869978),(1279,1139543210835968173),(1280,7181402191),(1285,1548320),(1287,8855473044874041090065),(1288,1450016),(1291,9335178537559157080281),(1296,1085434037160050720),(1298,66526963695648),(1300,13318999609771288756258),(1304,1058448728984338571),(1305,9224214310052061986962),(1313,6912933967),(1318,837770147146154130),(1319,8523233532199885226119),(1320,127006076756103),(1329,1121523315305160857),(1333,8389091360),(1335,1139547610493149365),(1339,9298276029012973977660),(1340,842273746773524627),(1344,138554908508349),(1358,15100723215),(1360,837770698043064486),(1361,508963388043436046),(1364,9150620967647124004911),(1366,819741454247182390),(1373,8389042208),(1377,3959857184),(1378,14905419600110645796898),(1396,123707608768654),(1398,1040455768535548038),(1403,1080963972637270070),(1409,1080943082922696719),(1411,1035913683047768091),(1414,98416425255046),(1419,3959873574),(1420,32438814482449),(1423,842273747645841542),(1434,127008760782983),(1436,100065759912075),(1441,1121528813870399654),(1443,1237080),(1448,62129386938385),(1449,1008892086827352125),(1456,837768498281513018),(1462,56826413423925238221193362),(1468,1117024664016519257),(1470,9298244509318241452204),(1477,127008760971398),(1478,1117015865373171770),(1480,544997684567400496),(1481,1139513522277163178),(1488,138548934877277),(1492,74961887327249360606584849),(1498,58829241442374),(1505,1134986279055695888),(1509,56826413423925238221193367),(1510,1053968768856514614),(1518,7583563793),(1523,138553297805468),(1535,58829241442318),(1542,486447590205251631),(1547,58830784872486),(1548,1116994972370542650),(1549,1116992773347287094),(1552,9150269687976908865625),(1553,828762946549137542),(1555,136354475475033),(1557,131955691233424),(1559,83569393999950),(1561,1053965468308422745),(1565,8634112156669644849190),(1567,9261387053816064991401),(1570,9187564043223495475352),(1571,68725986951200),(1574,1116993322700849286),(1579,563008782595235866),(1580,84122774093878),(1586,1116979029653635192),(1587,58830852251686),(1589,702640713217220636),(1598,102814740168732),(1603,138553901154375),(1608,9150666051479267508390),(1609,132499272114208),(1611,9298276032309361516649),(1627,85772108693537),(1629,102266863665287),(1636,1035911482480721942),(1643,124806650757288),(1645,123155504037921),(1655,1080947483117223969),(1656,53331012018201),(1659,8120377366),(1662,101167351849095),(1663,136903225057464),(1665,96768432914478),(1666,563012083009683485),(1669,1135044010865787060),(1676,1053941280395296874),(1680,8633724806971932868687),(1682,1035927975088218151),(1690,8633913996085943459883),(1694,47153494062834282639663137),(1701,136354475729047),(1703,1053968762011246606),(1707,1135035756071837744),(1713,1053968763890286634),(1716,84672664158343),(1720,544988886527975456),(1721,837755302798901281),(1725,1044962122310049847),(1726,995412625906122888),(1729,1135035757280067610),(1733,127008760971407),(1735,1121530463808970936),(1744,123154966626337),(1751,544997684500291622),(1754,8264798946442770391065),(1757,463901001343385614),(1760,1121528812863414441),(1771,544997684231659537),(1776,9335174029561080242357),(1778,7181492274),(1779,7583793199),(1781,138548934721597),(1783,128658363957391),(1789,62126433886240),(1790,544997684231667760),(1796,136904298651801),(1804,9298275991628773335072),(1806,84672462856327),(1811,96768164479022),(1814,2751725585),(1815,9298280541963685273649),(1825,131956428898385),(1826,8486150848334338334799),(1838,463901001410535438),(1841,9335174030110903509197),(1846,481941790279524399),(1848,1121528813870252205),(1849,508960090113040416),(1870,1121496924475957398),(1871,15101296848),(1872,85767141941275),(1873,123707340333203),(1878,1121528813870317752),(1889,96768433111086),(1896,8633778821027248619567),(1905,76473745654671270729228504),(1911,1008908581582143520),(1912,1121496924475826326),(1913,563016481458970684),(1923,563012082338488352),(1924,7181295642),(1925,139103322177693),(1926,128100688584721),(1929,10133889074),(1935,12683968544),(1936,139103322112157),(1939,128655074705434),(1942,53331682918425),(1943,3959767069),(1944,62126433763345),(1945,56630755057686),(1948,53332219789341),(1952,1135035759427666013),(1953,132503030833198),(1954,563016481458970683),(1961,62129386946607),(1965,9298240005718076784654),(1968,128658296127538),(1970,563012083009585199),(1972,6912860182),(1973,1777815),(1974,8486150840636548497424),(1975,1777686),(1977,1080987066072694873),(1981,702640715096104976),(1986,9335178522162370076818),(1999,138544975421518),(2004,1035927980054609999),(2005,123155772473377),(2011,85767141957691),(2013,1053885197717987371),(2014,32438747373585),(2015,481918149437284378),(2019,569496548955595773640415469647),(2022,62129655382063),(2023,16980385979),(2026,1117015862554853409),(2028,702640713217277984),(2032,123155772538913),(2033,1053968769124950074),(2037,3948067145969863876622),(2041,1135033560404377661),(2042,9335178522162168692904),(2043,101),(2046,1008885487811026976),(2057,1116978477548396571),(2059,3154452512),(2075,94018781536390)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2520326 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13f4293839b19e1 0x5842a382970de2 0x543c1806b009a 0xebc514854482c3) (w 0x78461d8c6703ca 0x9d41db8457036e 0xdf41c0835906aa 0x1cb4301802f0b62)) (q (w 0x1343c4878b0f0a 0x596173801500d6 0x25ba0b3c1610e1e 0x16ac2328b610bea) (w 0x5840b384fd0c26 0x1ac00a802f009a 0x8d413c807882c3 0x1e61be838105d6))) (q (q (w 0x59e10282770ff9 0xe0403c835500e1 0x542d88fe306fa 0x1e1439686030c52) (w 0x1e2403581670382 0x3112038c04d0f16 0x17e42cf81ef018a 0x151c29485ef0b0e)) (q (w 0x58403884fd00f3 0x1ac00a804d05ce 0x3ce0798014818b 0x13f46bd4161818a) (w 0x4c456241678a8e 0x6440df834b04a6 0x65c58b837d0702 0x31606281610562)))) (q (q (q (w 0x59c3c18cf10de1 0xc842fa8d8f061e 0x1e429385d10736 0xbc02682e709fa) (w 0x4c600a806b0a8e 0x1c60388165020d 0x4bc42d40f381e6 0xc640e0837d0dba)) (q (w 0x31400a8b1701e6 0x4e4022407180e2 0x1c42a38e6302b6 0x5401782e7018a) (w 0x47c1f4404580d6 0x47c0a74071808a 0x1142038c071008a 0xf541db84cd0692))) (q (q (w 0x2c5c0a681b700fa 0xac42ed85df005e 0x11400a807102ba 0x7644894045809a) (w 0x14a403c852704ce 0x13417384fd0262 0x5403580450a8e 0x31a00ac04d0a9a)) (q (w 0xb542e5404581aa 0x13d4260404d81e2 0x61c37f406b8872 0x6645a140718dbe) (w 0x2f74368407d833e 0x35627e80f4818b 0x1c52079c81d1ae5 0x41e66d8737088e))))) (q (q (q (q (w 0x54423e8c650249 0x13fc2cb80e6823f 0x4c649886ea825f 0x97209cc3ef098d) (w 0x53615286e304fa 0x61435284170e41 0xd3c6fd414f82a2 0x1da43bc80b70e1a)) (q (w 0x541e1415d802a 0x27b41fa837e82c3 0x128c371828b015e 0x2e34233846d020a) (w 0x107c7398a25184e 0x15740b0807502be 0x75404d84d280eb 0x13f40e880a50006))) (q (q (w 0x144430a869e815f 0x1d43f1805b09b2 0xdc203ac161015e 0x22a057c0150182) (w 0x3c9c33283a3026e 0x10941458bb517fe 0x13a4039803b0702 0x2bc27e877707ee)) (q (w 0x1dc43bc876d15ee 0x1b9201dc0150ed2 0x1c1411581050946 0x3e7c62380738fb6) (w 0x16da045c4e91e5a 0x107c16987b11f3e 0x163453587fe815f 0x2bc275808b00a6)))) (q (q (q (w 0x2be01d80750182 0x41477882c51541 0x3e7c2a08137861a 0x13ac2748465185e) (w 0x58608284a282bf 0x2b0c19881f90701 0x390c0b080db09ce 0x1e943d484fb02be)) (q (w 0x7443c087ab0e62 0x1d405784fd0076 0x30cc36085a282bf 0x13f40e88de1026e) (w 0x39cc0458465083e 0x13f40e8815f083e 0x1d601d8075015e 0x3cca045c0c1066d))) (q (q (w 0x2be07781051ee6 0x1f7460b81b7149a 0x1e343eb84890116 0xec03a805b0f5a) (w 0x1a7c28884fc826f 0x4dc0eb8a5103a2 0xee01d807500b6 0x1b5c0b08c270c19)) (q (w 0x1d63de8ba90fe6 0x354288899b0bd1 0x1d406ac0f503ae 0x1eec3d180150ede) (w 0x30407340f58076 0x6dc1e48a4c81cf 0x1e8c3db83a1182e 0x4de3dc80150ede)))))) (q (q (q (q (q (w 0x4dc0afc4fd03a1 0x1e0c07a82f301ce 0xee00a803b0ede 0x543bc80e79002) (w 0x4de7dd878081eb 0x1b8405784730a41 0x1eb402d87d7141e 0x178c1c885e6815f)) (q (w 0x229c38f813d088e 0x1eb40578a510d3e 0x3d4073878d00b6 0xee01d80b10076) (w 0x75404d830700d9 0x672036c6910ab6 0xfc2e4809b0132 0x5403a876e807f))) (q (q (w 0x5bc3b440758f46 0x1c82057c03b002a 0x375c36840b19632 0x39e3c787810f12) (w 0x28c28880c3001d 0x290c4308019036e 0xa2c36a83a11ed2 0x14d43f6840b0702)) (q (w 0xf641d380d88033 0x258412682390852 0x2e441bf85c1124a 0xa2c71684fb1b5e) (w 0x1fb400a86d50f56 0x1a3c69040a38a6a 0x6629a80190146 0x1b8c051ca9d1545)))) (q (q (q (w 0x662bc80190f5e 0x6406ccbdd0db9 0x117a00cc57901ce 0xadc22f40f585be) (w 0x118c07a83a1051a 0x64077810502cb 0x66057803b1fee 0x1564713809b0d3d)) (q (w 0x5ae508816780b6 0x7540cc8099101d 0x1f5c7b480ef02d6 0x2bc00c805b0f5a) (w 0x91c36740198076 0x27bc1bf877d0516 0x2dc00d870d069e 0x1cca0b7c0150ed2))) (q (q (w 0x3784032417f9ed2 0x219c13a836713da 0x424193817f00b2 0x25c0b080ef0216) (w 0xe5c01d8579089a 0x3bc05141838032 0x61608581ec8147 0x5fc39980a3001d)) (q (w 0x3cc2007cea3095e 0x1b22051c6d51f6e 0x3145ee8191914e 0x5bc0c18185001e) (w 0xf3c142416f8076 0x2b0c235847506fe 0x1bf442d845f0952 0x58417180ef025a))))) (q (q (q (q (w 0x543ba8579089a 0x1ea43e0873d0f12 0x6401d816f01b2 0x305c0db816a8033) (w 0x1f5c04584890fba 0x200cc0190f1a 0x12bc626808b8216 0x306430640d99d46)) (q (w 0x1e24073853502c2 0x57401d416b8f1e 0x200400c415d8032 0x23c1e4817682df) (w 0x16c3d687d70d3e 0x33c0ae847302de 0x146412f40198032 0x1b445a880850cda))) (q (q (w 0x620aec7810f12 0xb1a06ac0af01aa 0x75c1718857003e 0x7e00c803b004e) (w 0x16bc06885bb0a49 0x1b3c2bc844d012e 0xd3c1bf82750516 0x1da43bc80b70e1a)) (q (w 0x34600c803b002a 0x12bc292819f1b15 0x5be0eb8cbb1d46 0x215c3648f0d0591) (w 0xdf41a7816f0146 0x3541be801f018a 0x7e00c80d10076 0x1a4109844d0541)))) (q (q (q (w 0x16cc04c8511052a 0x59c01f810b0d3e 0x3440eb801f00b6 0x6600c803b01aa) (w 0x8fc380401f9002 0x111c047871f0966 0x1f9406083ac8077 0x1e3446a8b0313da)) (q (w 0x11cc01d869e80d3 0x16c3c680690077 0x660578019003e 0x1e04368808d0f15) (w 0x14840778462803f 0x1a600a80ad08f2 0x1d43d187b70742 0x640568473014a))) (q (q (w 0x9fc6fe4075802a 0x132c72184b3013e 0x640568cdb1faa 0x91a03ac075002a) (w 0x27bc032408d9ede 0x3bc046816b098a 0x4242398c4d01b2 0x640568579089a)) (q (w 0x3f32032c075002a 0x285c74f857f0826 0x91c31080a7039a 0x17c23c8c4c8147) (w 0x296239844b0966 0x111c1c489ef064d 0x14846268c8701de 0x28c052847900d2))))))) (q (q (q (q (q (q (w 0x5400c80ad08e6 0x3ca034c06500ea 0x104c0b9824b11ca 0x7340468e9f01de) (w 0x540568473014e 0xa3c40d40a58032 0x5d40968fbf06a2 0x239440381090102)) (q (w 0x55405281c51aae 0x5400c80ad08e6 0x1a4032807504fe 0x1a607180a880cb) (w 0xd4406c84bf01d5 0x1d40738069008a 0x5400c80ad00ca 0x1dc0208666814b))) (q (q (w 0xf6054803d00aa 0x2d47798c6501d5 0x10622584b30102 0x3bcc75184af0d49) (w 0xd440208071196e 0x22c073803d008a 0x29400a8019015a 0x32ea01ec06500ea)) (q (w 0x17c303809d036e 0x2b422584b30102 0x31a020c0150032 0x1a407380411012) (w 0xf403288d50032 0x20405a404180ea 0x11608284b311ca 0x1c40548f45018d)))) (q (q (q (w 0x2b400f8aa9008a 0x10446a8019002a 0x7e03a8065007a 0x12642bb90371fc1) (w 0xf6239809f02c2 0xfe40db827f04bd 0x12cc040805f189a 0x6400a80ad091a)) (q (w 0x105c2238c4c8083 0xf40208fe0808b 0x2b400f8473008a 0xa5201ec0150032) (w 0x75c04b855f0a22 0x379a020c579089a 0x11cc02280a310ae 0x2b400f803d0082))) (q (q (w 0xdea032c0150032 0x1a32034c0a710ae 0x1d627e82471226 0x355c26282091e5d) (w 0x9fc0348d7300ea 0x1940208473008a 0x64056801f007a 0x2944024403d802a)) (q (w 0x336c20b848d027a 0x5400c80ad1f56 0xfa024c03d003e 0x3641fc8cb7020a) (w 0x294404e403f83ae 0xfc22584b300be 0x54056801f0092 0x7fa032c03d0032))))) (q (q (q (q (w 0x118c1cd852f0a66 0x2040778607036e 0x313409e849702e6 0x32dc0548ea3018e) (w 0x12401f88d514a2 0x6400a80ad003e 0x1e3200fc065007a 0x64056805b0076)) (q (w 0x3c843f2403b802a 0x1c7c20788090826 0x23540c681810f76 0xec00b86e11606) (w 0x643d6878d0912 0x12cc0be8700802f 0x1a7c022808f0e3e 0x1a7a01dc05b08e6))) (q (q (w 0x1234259805f14a2 0x16c00b803b19de 0x5400c80ad003e 0x100402f8c22802f) (w 0x7e186848d0966 0x52c20b818b020d 0x11cc00f80111fc2 0x156c21d85488077)) (q (w 0x4f418681050966 0x3eac66d8417091a 0xf600a80ad0076 0x3bc22f81290949) (w 0x23c23f8177025a 0xf42008c23007f 0x54056801708e6 0x3da442d40498032)))) (q (q (q (w 0x379c0778d731f6e 0x2b423984790a42 0xd9c4334065802a 0x25c084814900b2) (w 0xc1c0328579089a 0xf417180490616 0x2b400b8473003e 0x7c0728019002a)) (q (w 0xb8c00a80ad08e6 0x12600c8017007a 0x540568de70081 0xf4171832d10ae) (w 0xb8c00f80e50092 0xf400a80ad08e6 0x5da020c019002e 0x4f4611810b19fa))) (q (q (w 0x10fc0fe83fb0752 0x30ac7518e0919fe 0x3c036404983a6 0x540568ea3095e) (w 0x73418d400f807a 0xd241a883f3018e 0x3a446a837b02ba 0x38247518049060e)) (q (w 0x74c6158015015a 0x5c00c8041007a 0x164045800e80b3 0x6400a80ad0082) (w 0x1047048cef002e 0x640568017007a 0x73422c400f802a 0xdec4048349018e)))))) (q (q (q (q (q (w 0x5bc46a85bf0afe 0x104c704814319de 0xf4020804903a6 0x6400a80ad002e) (w 0x1047048cb7001e 0x640568017007a 0xf7c562400f802a 0x27b455d83511106)) (q (w 0x662ff8cd6802f 0x151c00a82c904a1 0x6427e4041801e 0x15f423481d7072e) (w 0x5401687688033 0x151c00c8041001e 0x16841904019801e 0x398c0ad8dc11dc6))) (q (q (w 0xc72016c54714de 0x1dbc3bd86ef0902 0xb6a020c00f002a 0x12600781b30166) (w 0x10202cd0370931 0x25c25684f50092 0x2892020c00f09de 0x1dec36780498842)) (q (w 0x19600a876f0eda 0x3bba034c18f001d 0x54439b406d9c32 0xf6c20b8c6500eb) (w 0x28e08284f3091a 0x296032806d80da 0x294057c5390201 0x1a602084ff00d2)))) (q (q (q (w 0x1f7c3d580490dbd 0x3f64237811a8093 0x28e03280a31dde 0x75404d822904e5) (w 0x47c1c540a58006 0x3b0c2bf81c28167 0xe04100856304ea 0x21943dc81f707a6)) (q (w 0x29405987a30f6e 0x19400785510146 0x2ba034c0690082 0x104032806900da) (w 0x1ddc69a81f68083 0x35c400b877d0b2e 0x1dbc3b687750ef6 0x543b487290ee2))) (q (q (w 0x1bfa00bc4ff001e 0x1a63c5871d047e 0x1c72036c3190da1 0x1c4a051c6df1f7a) (w 0x642052c6d51f7a 0x28c10480a508c2 0x316435814c8167 0x3460888473023d)) (q (w 0x165c0a882150fbd 0x11cc27f800f01a2 0x1a543dc40d1802e 0x1e0c3d1812f10ca) (w 0x152425940d5801e 0x3864071c105082e 0x13fc0078223015e 0x5e06a80d1002e))))) (q (q (q (q (w 0x3912072c3190da9 0x11bc51280e51486 0x3540688017018a 0x120479c40178082) (w 0x1dbc3bd86ef0e1a 0x16bc02c85f303ae 0x13bc04b84ad09ea 0xeaa020c00f002a)) (q (w 0x15b42e980599246 0x1664289854b128a 0x12442e4800d05ca 0x17fc2888c4d0212) (w 0x57c0eb8a51001e 0x10600b804100ca 0x1dbc007882f1441 0xcaa032c0150ef6))) (q (q (w 0x34609b8ea11f6e 0x5640928c93001d 0x5c0328a51008a 0x29dc06087b881ab) (w 0x1c54797834f0412 0x10402280d50f06 0x35600b806514a2 0x3040628c271441)) (q (w 0x313409e85e3015e 0x2944020800f082e 0x5e06a801700ca 0x1b4092846f1fb1) (w 0x5e06a8041002e 0x4e44f680c10f7d 0x1e8c36b808504fa 0x10406a80170f06)))) (q (q (q (w 0x111c09886a4802f 0x3c21c8261082e 0x2804034404188e6 0x237425580bd014e) (w 0x220c3c84065801e 0x12ac3c0806510ae 0x342034c00f11ba 0x1a403580bd00ca)) (q (w 0x9d42e74065801e 0x135c42b83fd06fe 0x2374020841500ca 0x3c21c89ad0036) (w 0x1292032c017002a 0x104032878f2026 0x10e44d6801b0956 0x5c00788dd002a))) (q (q (w 0xd4c42589ac8083 0x1dec00d870d1372 0x16c400a8769016e 0x30845214065801e) (w 0x22c25787330d22 0x5c0078261082e 0x121c0ab89b880d3 0x41420884c102a6)) (q (w 0x13fc0c78382814f 0x3c00b806500d2 0xf6c50880a6815f 0xa0c10640b7801e) (w 0x1e247f1838104ea 0x290a05ec00f0da2 0x229c42d86e708ee 0x154405e824f06fa)))))))) (q (q (q (q (q (q (q (w 0x3c02080b7015e 0x153400b806500d2 0x3042bd4069815e 0x1a41be80d910ae) (w 0x492034c01700ca 0x194034878f01b2 0x90c22f4069802e 0x3c2c20984651a9e)) (q (w 0x1b416780911e42 0x5c020800f01ca 0x26d437240af80d2 0x9f43688bc30d92) (w 0xa4205bc85706fe 0x1b443c4878b010a 0x2dc11180b30f02 0x10400784ff015e))) (q (q (w 0x114c1d940af80d2 0x133405bcf0b02da 0x105c626806d059e 0x29440348041001e) (w 0x19600b8065015e 0x2be2308f2f0d91 0x82405180c1059d 0x19403680a5015e)) (q (w 0x312032c0690082 0x3c4f687e70122 0x1b8c13e878f002e 0x2c403480650082) (w 0x1943c786e304fa 0x1baa00bc04100d2 0x18b42ab8261030e 0x3c20b84af0a4a)))) (q (q (q (w 0x10600a80ad0116 0x1960208325001d 0x10c06683050245 0x3d0c0ee8149078e) (w 0x104425980a70132 0x1ac65b81050896 0x3c045804100ca 0x10600a8017015a)) (q (w 0x10e00a80e30159 0x4423984471b69 0x293c626406599b6 0x1a600a8017015a) (w 0x414246813d0086 0x2b4020841700ca 0xada021c015002e 0x3d4231845f0742))) (q (q (w 0x3bc2a4880e80db 0x3c130841700da 0x5400b80ad0086 0xc4437a40918082) (w 0x33dc15a84b9096a 0x17841a885db0c66 0x73405b40a388c6 0x28a052c00f04c2)) (q (w 0x31c1a8826f0026 0x5cc04080ef014a 0x50c023813d092e 0x2445288045189a) (w 0x10c0078261082e 0x10400a8017015a 0x11cc22386a48027 0x4c38181870dc6))))) (q (q (q (q (w 0x3c20b804304c2 0x4e00a8017015a 0x3eac239847900e9 0x3f8424684b300be) (w 0x1cea021c015015a 0x6dc44980b90182 0x4b4082806907f2 0x1234259805f0102)) (q (w 0x10400a80ad1fc2 0x1160098017055a 0x1140a780430f79 0x11cc24684b300be) (w 0x540568fab1fc2 0x10e0098041002e 0x2374022c4ab0949 0x12cc096805f013a))) (q (q (w 0x5c056800f0896 0x1060218041002a 0x734023c3eb085d 0x32dc00788dd0872) (w 0x10c00980170082 0x42c44281728083 0x104021c015015a 0x5ca009c0170026)) (q (w 0x1bba00bc4af18b2 0x1b3c21080171e5a 0x543b68aad0932 0x1bbc23885a4802f) (w 0x1dbc00b801507b6 0x65200bc019002a 0x12bc0d281a71422 0x5c0c28397082e)))) (q (q (q (w 0x4c0078363007a 0x1b1c4ee86fc802f 0x332437a40418dea 0xf9411b837e80d3) (w 0x34d460682410ad2 0x1df41118bcd0eee 0x13fc80b8ac314d6 0x1ca43b4803d0b62)) (q (w 0x3c00983630ee2 0x14ba048c017002a 0xc840e58e7100b2 0x25bc16e854714c6) (w 0x3c00a801b1d5a 0x16c40488515096e 0x4c1b1876f002e 0x6e00a801b001e))) (q (q (w 0xf41f083190d9d 0x54007801306c6 0x7ca00dc01b002e 0x29ac367877d02f6) (w 0x6c37784710312 0x543b4876f0eda 0x4c0078363007a 0x1a442388f328037)) (q (w 0x117a02cc7330dd6 0x3747b6409181b6 0x108479680408147 0x111c04880a3010a) (w 0x3da43db404180b2 0x148407780410f46 0x12544824041882e 0x3044c4893d0062)))))) (q (q (q (q (q (w 0x111c11684fd0ad6 0x1042a3802700fa 0x3c1b1803d003e 0x5c00d84170026) (w 0x1b7406e8a428063 0x5da02cc3190083 0xc4528810b0a92 0x5e00b801b082e)) (q (w 0x543b480ad02d1 0x215c31980728037 0x13dc16285df10ee 0x12b40878fd908ca) (w 0x414778824f0602 0x3c43f8053007a 0x4c00b801b061a 0xd3c09d859a8063))) (q (q (w 0xbcc3c187150e6e 0x21fc77882a30062 0x6c0c28105061a 0xb5200dc013002e) (w 0x3f6420984ef09ea 0x3c21384711e5a 0x136c01e82db09b6 0xc600d8013002e)) (q (w 0x4c00b803d1ddd 0x5c12740318062 0x1ce00b838280a7 0x1e243c583a10141) (w 0x7ac38e40858da2 0x1742d888a70123 0x3c243ea40a18c52 0x30404280a1160e)))) (q (q (q (w 0x5c007857900e6 0x14e0188ff700a6 0x1ce00b80c10705 0x119403982670c4d) (w 0xb6c02980ef08be 0x32da029c031001e 0x3c018805300d6 0x4c00c801b002e)) (q (w 0x1da400b81688033 0x165200dc015015a 0x370430d858305ae 0x88c1c14031801e) (w 0x1c6a029c4ff001e 0x1ce45387170122 0x24638d83a112bd 0x2860188f6b0601))) (q (q (w 0x1cc30987ff1ddd 0x17400785b1061a 0xa8c76840a3849e 0x244077834f05fa) (w 0x11940db861308be 0x215a018c0310142 0xc4051837d0c52 0x6400b8053049e)) (q (w 0x1e02018c01b0026 0x2cc042405381a2 0xc4245813311ba 0x13fc007822300a6) (w 0x24600980170032 0x24412380730109 0x18a4111805300ba 0x13fc018800f0b62))))) (q (q (q (q (w 0x5c1c180170032 0x5f401f86a28063 0x14840778069196e 0xf470484790086) (w 0x5c009801b0062 0x15ac09040198032 0x215c31380cb06fe 0x64013800f0576)) (q (w 0xb8200dc013002e 0xc8c016816317ce 0x151c00d80ad007a 0x5400980170032) (w 0x17c04e400f801e 0x32dc082844b101e 0x5610e87da8027 0x3a00bc2bd001d))) (q (q (w 0x1894007401986c2 0xb610c800e8037 0x3a018c147001d 0xcf4007403d827e) (w 0x10e0a2800e807f 0x3a029c343001d 0xda4007405d8c46 0x1ce1a3800e80bf)) (q (w 0x3a042c33f001d 0x86c0074091826a 0x28e199800e8143 0x3a052c217001d) (w 0xcd400740a786ca 0x2c61ca800e815f 0x3a059c917001d 0x2ba400740b7873e)))) (q (q (q (w 0x3061e8800e817b 0x3a062c52b001d 0x29e400740c78a62 0x3465e5800e819b) (w 0x3a06acb6d001d 0x15d400740dd8aaa 0x3962c7800e81c7 0x3a073c59d001d)) (q (w 0x31f400740e98926 0x3d62d6800e81e7 0x3a01bc037001d 0x30fc00741018b86) (w 0x43e2e3800e820f 0x3a088c26d001d 0xd04007411b8502 0x4862e6800e823f))) (q (q (w 0x3a091ca31001d 0x127c00741258b4e 0x4be519800e8253 0x3a098cb93001d) (w 0x8cc00741339f9e 0x4de2fb800e826b 0x3a06fc0df001d 0xa400741398bf6)) (q (w 0x4ee304800e8053 0x3a03dc07b001d 0xac00740c98192 0x46608c800e8057) (w 0x3a09ecb1f001d 0x504007413f865e 0x50e1c2800e8283 0x3a0a2c1c9001d))))))) (q (q (q (q (q (q (w 0x884007406380c6 0x5261cc800e828f 0x3a003c007001d 0x6d417d400f81c2) (w 0x4543be40e18616 0x543d84115979a 0x2d4c3df40158f7e 0x1d603a86a48297)) (q (w 0x5363ba81f70ed9 0x19e00d806701b9 0x31603380c501b9 0x3120a7c5d51ac5) (w 0x2df2062c01b09fe 0x14a0a8c07b0b72 0xc1c17d41538546 0x384048826903e2))) (q (q (w 0x24409f813a82ab 0x1f7c10f87e0827f 0x21dc107838682af 0x55c1e98a01123e) (w 0x6b405f85b1022a 0x2fe0608ff7016e 0x1e8c1d083a51bc9 0x1dbc3db87b902b3)) (q (w 0x34f205fc0c1017e 0x2c40748173007a 0xaa407784a307b6 0x56e056894b08be) (w 0x56c23784df00a1 0x14606080bf0172 0x2b402881590f6d 0x14606080bf0172)))) (q (q (q (w 0x4b40798c570e65 0x5e205fc0430062 0x11f4079c10b0136 0x10c045807482b3) (w 0x4f203ac1590062 0x18c080809b0132 0x147430285d680c7 0xe843dc84fb1486)) (q (w 0x1e8c06081018f6e 0x14602880750f7a 0x7ca032c0651fc1 0x5fc348407588e2) (w 0x4ec28f809902b3 0x5cc077806901fe 0x1d4034415b80ea 0x129c0bc80ef00d3))) (q (q (w 0x27e20adc15b0136 0x10c018803d025a 0x3bc081806882bb 0x56c0ae800102bf) (w 0xec419880fc82b7 0x280407d80f701f2 0x1ee44328463176a 0x1ecc3b780c51486)) (q (w 0x1edc3d183a10e6a 0x3e6028860302b6 0x3f617a80e90279 0x2840aa89e902f1) (w 0x56e200855a82ab 0x4f40b0ca0b0109 0x3c7c042416382aa 0x38c17a827502cf))))) (q (q (q (q (w 0x3cc0b140e381d2 0x14407c815501c6 0x340c04d815c81c7 0x10c09f838104ea) (w 0x38e02880f901c6 0xec045801f19b5 0x7e02880f901c6 0x54a028c14d0eed)) (q (w 0x2cc399408b8692 0x4e404d8d4f00da 0x5d420980ef0102 0x30423d89ad02e6) (w 0x129207cc01f01c7 0x3e409681138226 0x3ea406b40f9803e 0x1ab47e3873281af))) (q (q (w 0x203c05983db0272 0x3bc24480e901ae 0x3e4232845f08ba 0x54206bc0c1003e) (w 0xb6c060803f1422 0x141422f403f816e 0x35c01f80e308ca 0x2a8c34f403f803e)) (q (w 0x26c2ab87330d22 0x20455140d78102 0x155c39986910d3e 0x2cc1ed847b02ea) (w 0x308401c869081c7 0xf1a01cc7330dd6 0x15cc0d281a304c2 0x7c22680b301c6)))) (q (q (q (w 0x3e623d81750136 0x5d4077813900da 0x2036c03f02e6 0x37606e819f026e) (w 0x37409683db00dd 0x37603680310086 0xe400080ef02c9 0xfc0188043015a)) (q (w 0x3a2000c0dd00da 0x22c78940399672 0x14404d817906fa 0x31409782010276) (w 0x1b65058128807f 0x3d82029ca0b00a5 0x20402982a30112 0x113401f805b00da))) (q (q (w 0x15ba01fc01f018a 0xe40bc85251422 0x38c01c80d700a7 0x3da47f94039803e) (w 0x3bc100814f06fa 0x1b605e81790a3e 0x37aa044c0d302c1 0x4641be8ff30b6a)) (q (w 0x160410882010112 0x1b404080b50a12 0x17401c800500b6 0x7c062844d007e) (w 0x4ec1bb80d48073 0x99c23d81a7007f 0xd8c24780b3094e 0x401c807b00a6)))))) (q (q (q (q (q (w 0x15cc01f4053803e 0x7c1b180530136 0x17401c807b0002 0x7dc6f5403f85b6) (w 0x8041be885f1fe6 0x37ac1be40538a3e 0x99400b816680db 0x3c4026800d04ea)) (q (w 0x353c036401780f6 0x14c04080170826 0xb6c02e803f000a 0x400f803906c6) (w 0x123c0894017818a 0x4cc00f4039825a 0x12a41e98f40807f 0x14e036804d894a))) (q (q (w 0x5c01e812d007e 0x8040684017818a 0x101c0a780df0692 0x12ac0e68d4f17ce) (w 0x26344dc8413087e 0x3bc22f8465135a 0x5cc0ba820b0102 0x5c00f844d01f2)) (q (w 0x3bc027403f818a 0x32dc25285790956 0xe601e812d0072 0x400b801f007e) (w 0xe407c8cb6807f 0x5c01f836300d6 0xa82000c01f0002 0x66200bc11b014e)))) (q (q (q (w 0x9a4066403983aa 0x2844f4813b02f2 0xdf201fc00101e6 0xd2406c804f996e) (w 0x7c226844b010a 0x4f201fc03f0002 0x4079803f08f6 0x19c205806e807f)) (q (w 0xfc09680310086 0xfe000801f09fe 0x2141a48017009d 0x3840aa844d0896) (w 0x13e000803f003e 0x19e01f80fd0001 0xc1c1bb83bf0349 0x13c1b1808502b6))) (q (q (w 0x3cc0aa813300ce 0x11ec00f803f0002 0x3bc0858158809f 0xe0404d826a80cf) (w 0x15e41818cb7027a 0x4fc01c830d00ce 0xf4018804302b6 0x7c000803f009e)) (q (w 0x29c00c82d08003 0x7e4dd877c8033 0xc84738893d13cd 0xb6c01b84fd020e) (w 0x32201cc0010182 0x32201fc0010122 0x3440b9404f835e 0x6a4035c499002e))))) (q (q (q (q (w 0x4e4175801e80db 0x21406882a302f2 0x32440db837d0692 0x13140d480c109fa) (w 0xfc015813100da 0x2cc65b401f8002 0x11ec7d581a500f7 0xac036801f0932)) (q (w 0x13c000803f0066 0xcc0d2401f8002 0x10c01880010122 0x400f80c9007f) (w 0x13e04b80e4803f 0x1efc3dd8d050e29 0x390c43b84e90f72 0x34408c406b80d6))) (q (q (w 0x18fc4fb4017802e 0x1b661584850c36 0x2a040768f6b0c35 0x694059831300da) (w 0x9c051850f0132 0xcc060806b002e 0xfc027801f006e 0xac0d781a90122)) (q (w 0xbac36740178002 0xa8c02d83810516 0x6dc00b808501aa 0xcc06084fd1716) (w 0x13c0d78091007e 0x1ea00bc0010056 0x3440d2809f014e 0x5c0b9847b02ea)))) (q (q (q (w 0x24401f8033009e 0x5e000802b035e 0x1784505885d0109 0x183200fc13113ae) (w 0x25ac17585331836 0x2cc50580850546 0x13f4098801f1182 0x4e4040804f0182)) (q (w 0x3d0c76181b7012a 0x32da00fc02b0122 0x5cc05880d1014e 0xe418a81a5003e) (w 0x2442e2803f009e 0x401581af0352 0x18c6f74017802e 0xac048803f0aee))) (q (q (w 0x6000801703ae 0x191a00bc5330b79 0x51c22780af07e2 0x6c27f88a50b26) (w 0xae08b845e803f 0x15940ef81ab1a15 0x484756403385f6 0xe6000854705b6)) (q (w 0x325a01fc30d05f5 0x13e1258f531eca 0x4ba02fc05f010d 0x8c04e40638336) (w 0x5e2035c17502e6 0x1b6000809d161a 0x1ee5c5811d0395 0x4bc16181af044d))))))))) (q (q (q (q (q (q (q (w 0x1b407a408781ea 0x1840ba406d8002 0x22e04981748113 0x1ccc34f8f070e6d) (w 0x39b43dc40919036 0x244400805a812b 0x22c00080b708fe 0x52a048c001019e)) (q (w 0xf146fd8deb0462 0x4048803d10ee 0x2c40314091816e 0xa47d58fe108fe) (w 0x5cc0ba802300ba 0x25e27187b68053 0x3d6c03d88d908be 0x4bc00d81430172))) (q (q (w 0x9fc72e825d0402 0x8c04080ef015a 0x1b8204cc17302ea 0x1eec34f818d011e) (w 0x5cc0ba80230132 0x3040418c328133 0xa9c13f845f04ba 0xbbc17681b9037e)) (q (w 0x264061805b0162 0x5cc07780ad1fee 0xa400081750102 0xf840ae405b8122) (w 0x20e01e8fab1fc2 0x16c082803b19b5 0xee048808302e6 0x2e46c5809711b1)))) (q (q (q (w 0x6dc097801b0286 0x97472e825f0402 0xac61380ff04fe 0x3bc01d800108be) (w 0x2b40ba808102e6 0xae04880830052 0xa40158b790d55 0xae04880830076)) (q (w 0xee1df848d00c9 0xae04880830056 0x16e00080790b51 0x1a4400d8e6d1a31) (w 0x68c0d287330e56 0x403e8063034e 0x18d42bf84d480cb 0x104c635835d10b2))) (q (q (w 0x2a03cc87709d2 0xd24053837f1c5e 0x15c03c800f01aa 0x17400a817500c2) (w 0x48c27e822d05b6 0x39b436f407988fe 0x49c13e86d50dba 0x10841b9405180a2)) (q (w 0x1d403c86f50d8e 0x144100812f00ba 0x11fc09184fd045a 0x219431587b880f3) (w 0x17400a80790f46 0x8b40288201025e 0x194091847f09fa 0x128200ac02b0002))))) (q (q (q (q (w 0x106452184b108b6 0x1bd437e870501f6 0x1a41b986e90dde 0x39b437f405180ea) (w 0x130a032c6ef0dfa 0x19403a876f01ee 0x2543db40699ec2 0x31c02887a30ede)) (q (w 0x13f402d80690546 0x30c0588ff70182 0xac00080150012 0x6c0918062802b) (w 0x4bc044806280a3 0x1740f18b8a80d3 0x247c73687da80f3 0x6b40ab83d3022a))) (q (q (w 0x1cdc23f8ffc80fb 0x1a402e807900fa 0x402884fd1fee 0x1a600a802b0b62) (w 0x139c318805f02e1 0x540158c270156 0x17e00080690162 0x12ac09a849d1fe9)) (q (w 0x2ac07a806d0826 0x13f403c84eb09ce 0xac613800900be 0x403480b1002a) (w 0x1d403286f480bf 0x1a4058805f0182 0x13e437b405f8002 0x2c402f87bd0ede)))) (q (q (q (w 0x1aa00ac01500d2 0x17e00183ff07c2 0xac02d815f02e5 0x17c00a80c109fa) (w 0x4060808700ba 0x17e00a80050006 0x119461380390b45 0xf8407784cf1ed2)) (q (w 0x80423086d71c3a 0xac000801b025e 0x1dbc3d18015000a 0x35a41ff403980be) (w 0x39b43db80cb166a 0x13f43dc808700ba 0x17c3d1876f0072 0x400a8003000a))) (q (q (w 0x178c29c40058056 0x2d1c42e8e9c802b 0xc2c23286190bbe 0xe608885531b82) (w 0x1e8c02fc1010f79 0x39c01c847d00cb 0xe601b8001021e 0x5140a4823b13fd)) (q (w 0x10846f286dc80d3 0x1a402f8f610092 0x2047b08d4f0826 0x387407a81790546) (w 0xdc01c80030216 0x58201cc00100ba 0xbd4033800b014a 0x1647b0400b8212)))))) (q (q (q (q (q (w 0x5e4151813d011e 0xc2c0058523061a 0x40658033060e 0x14060803909fa) (w 0x352c0b9400b8056 0x1b52005c0050016 0xfc1c0827d0082 0x192019c4fd0196)) (q (w 0x940198b35002a 0x2c0858e1d02f2 0x1406084fd0072 0x31a002c02b0002) (w 0x9a005c001161a 0x7c39d40158036 0xf4096802b002a 0x1147c2401f800a))) (q (q (w 0xbc1be8349023e 0x40298f2700ba 0x14021803d025a 0x2ea00fc01f0056) (w 0x3f6404980350536 0x1fc11e841309ba 0x514113800713ea 0x73c5d0813500ba)) (q (w 0x3040ae84a50956 0x4b40158001003e 0x16002803d0062 0x1e626808f19b5) (w 0x440f98dbb0b45 0x27a40cd80ad0162 0xdac58680730402 0x400d801509fe)))) (q (q (q (w 0x5cc0ba80230102 0x1840974011800a 0xffc07f8063002b 0xac014807900b6) (w 0x4427e81730046 0x7e000800502ea 0xefc24680cb000d 0x8c015801f006e)) (q (w 0x13f4002817302ea 0x3fac26540078022 0x39b406d401f9b42 0x11fc0ac80b10b46) (w 0x20407780ad003e 0xec0b981750046 0x4405c800708be 0x14000817301de))) (q (q (w 0x1aa002c0050106 0x21a001c0030116 0x3bc0464007802a 0x1ca008c00502e6) (w 0x263c0b9813d13d2 0xddc0684015800a 0x5cc0d2819b034e 0x1b9200fc005131e)) (q (w 0x9618c837d1ef6 0x1152014c10d02e5 0x26b41f189b90872 0x14f40b2845f08ca) (w 0x96a015c3eb0756 0x3bc005802b1ede 0x1400484fd02e6 0x24035800b8002))))) (q (q (q (q (w 0xa600080c10052 0xa409e819b02c1 0x33c1b180248057 0x1f92017c001000a) (w 0x33a019c7b10096 0x1840424035931e 0xbe401280bd0032 0x4640124039931e)) (q (w 0x25145c580390077 0x3bc01d4039931e 0xbc01a803902ca 0x13f4015898f016e) (w 0x400280c10052 0x2014c029077e 0x7a001c0290006 0x144003805d0556))) (q (q (w 0x5d405981730206 0x7e00080050896 0xd2406a800f0049 0x274030805706fa) (w 0x40c028800700ba 0x112c0ba80b302e6 0xc00f8001000a 0x1bf40be871a8007)) (q (w 0x417180271b76 0x54056801f0102 0x2c3400d80730402 0x5d40118005131e) (w 0x972007c00302e6 0x11a013c4f104fe 0x130414d800d0282 0x3c00880270872)))) (q (q (q (w 0x1cc1058201005a 0x204000801b002a 0x144c78b0d003e 0x360b981750046) (w 0x5cc011800b0415 0x2e006801f02ea 0x2c1df8aed00cd 0x144c7800d09fa)) (q (w 0x2e0b981750046 0x2141a48de719dd 0x2740308b3905ea 0x2c00081730046) (w 0x4a006c00302ea 0x2ce4002800d06c6 0x5d40008023013a 0x3600181730016))) (q (q (w 0x6dc2c080170a59 0x181c03880a90066 0x3e0408cef11aa 0x4ac65b80190889) (w 0x2514460839d1716 0x118c1cd800f006e 0x1459c800d02ca 0x27402b84fd01de)) (q (w 0x5d400581730046 0x3600180c10002 0xbbc2098d4f1a49 0x3bc247807b135a) (w 0x112c05684fd0102 0x8c0608005001a 0x4001817502e6 0xee429e804e801f))))))) (q (q (q (q (w 0x13f446a843f0782 0x1dc02a40118826 0x104c008826100f2 0x117c23289ad131a) (w 0x112c003805d001e 0x404e8009001a 0x8c04080ef000a 0x2c001817302ea)) (q (w 0x92001c0c109fa 0x12f43d84007996e 0x4b402684a50e26 0x2fc40d4009807a) (w 0xcb4004400b8d5a 0x360608003000a 0x32dc00080b70049 0x36001803d001a))) (q (q (w 0x2e02180310015 0x12ac46e8125142d 0x3e1ce805d094a 0x91c007847300dd) (w 0xc0218031025a 0x24002800d0182 0x1a004c0c10006 0x400480b7007a)) (q (w 0x746be40078006 0x1ab2004c103101e 0x240218031017e 0x26e41f184ab1b06) (w 0xc01e812d091e 0x2dc0608005000e 0x840268712800b 0xf8401280eb079a)))) (w 0x1401e812d0016 0x400380c1016e 0x6 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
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
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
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
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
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
  intro h28 h31 h32 h43 h45 h55 h57 h59 h61 h64 h79 h80 h95 h96 h97 h103 h109 h119 h123 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u41 := (R u57 (R u45 (R u43 Z2076 43) 45) 57)
  have u107 := (R u43 Z2170 43)
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u191 := (R (R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63) u64 64)
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3392 u206 206)
  have u142 := (R Z3451 u206 206)
  have u151 := (R Z3540 u211 211)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u166 := (R Z3671 u206 206)
  have u167 := (R Z3684 u211 211)
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u176 := (R Z3758 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2520326 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1023,(R u98 Z1950 98),(R Z3016 u121 121)⟩,⟨Z300,Z1192,Z2242,Z3500⟩,⟨Z541,(R (R Z1392 u95 95) u123 123),(R (R Z2539 u97 97) u121 121),Z3936⟩,⟨(R u32 Z791 32),(R (R (R u32 (R (R Z1631 u28 28) u31 31) 32) u64 64) u160 160),Z2755,(R Z4053 u103 103)⟩⟩,⟨⟨(R u65 Z118 65),Z1069,Z2020,(R u127 Z3152 127)⟩,⟨Z362,(R Z1234 u96 96),(R (R (R (R u45 (R Z2297 u41 41) 45) u47 47) u61 61) u173 173),Z3725⟩,⟨Z611,Z1453,(R (R (R Z2619 u55 55) u59 59) u179 179),Z3959⟩,⟨(R u18 (R Z900 u2 2) 18),(R u43 Z1763 43),Z2794,Z4101⟩⟩,⟨⟨Z187,(R u82 Z1109 82),(R (R (R (R Z2111 u97 97) u107 107) u109 109) u121 121),(R Z3224 u128 128)⟩,⟨(R Z405 u80 80),(R Z1283 u121 121),Z2343,Z3854⟩,⟨Z650,(R Z1495 u95 95),Z2670,Z4007⟩,⟨Z935,(R u98 Z1836 98),(R (R (R Z2884 u55 55) u64 64) u184 184),Z4141⟩⟩,⟨⟨(R u65 Z232 65),(R (R (R Z1155 u31 31) u55 55) u151 151),(R (R (R (R u43 Z2195 43) u47 47) u59 59) u171 171),Z3375⟩,⟨Z497,(R u82 Z1332 82),Z2450,Z3914⟩,⟨(R Z719 u80 80),Z1532,Z2719,Z4029⟩,⟨Z967,(R u34 Z1906 34),(R u57 Z2966 57),Z4161⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1038,Z1971,(R (R (R (R Z3093 u28 28) u59 59) u64 64) u188 188)⟩,⟨Z319,(R u32 Z1200 32),Z2265,Z3525⟩,⟨(R u79 Z550 79),Z1428,(R u34 (R u18 Z2560 18) 34),Z3942⟩,⟨Z795,(R u34 (R u1 Z1669 1) 34),Z2768,Z4059⟩⟩,⟨⟨(R u65 Z128 65),Z1074,Z2030,Z3177⟩,⟨(R Z378 u136 136),Z1241,(R (R (R (R u45 (R Z2302 u41 41) 45) u47 47) u61 61) u173 173),Z3774⟩,⟨(R Z616 u80 80),(R (R (R Z1470 u31 31) u61 61) u157 157),(R (R Z2642 u119 119) u123 123),Z3983⟩,⟨(R u82 Z906 82),Z1769,Z2801,(R Z4108 u103 103)⟩⟩,⟨⟨(R u1 Z199 1),(R u82 Z1119 82),(R u34 Z2134 34),(R Z3229 u128 128)⟩,⟨(R u1 Z423 1),(R u18 Z1293 18),Z2369,Z3896⟩,⟨(R Z669 u109 109),Z1500,Z2679,Z4013⟩,⟨Z940,(R u98 Z1840 98),Z2904,Z4145⟩⟩,⟨⟨(R u65 Z239 65),Z1167,(R u43 Z2226 43),Z3427⟩,⟨(R Z509 u66 66),Z1355,(R (R (R Z2459 u47 47) u64 64) u176 176),Z3920⟩,⟨(R u79 Z763 79),Z1536,(R (R (R Z2726 u55 55) u61 61) u181 181),Z4034⟩,⟨(R u18 Z974 18),(R u34 Z1917 34),(R u57 Z2972 57),(R u18 Z974 18)⟩⟩⟩,⟨⟨⟨Z88,Z1051,(R (R (R Z1984 u47 47) u55 55) u167 167),Z3112⟩,⟨Z329,Z1212,Z2269,Z3613⟩,⟨Z572,Z1440,(R u98 (R u82 Z2586 82) 98),Z3947⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1737 98),Z2779,Z4064⟩⟩,⟨⟨(R Z165 u2 2),(R u18 Z1082 18),Z2053,(R (R (R Z3199 u61 61) u64 64) u190 190)⟩,⟨Z391,(R u57 Z1248 57),(R u45 Z2332 45),Z3800⟩,⟨(R u45 Z627 45),Z1479,(R (R Z2646 u119 119) u123 123),(R Z3993 u103 103)⟩,⟨(R u82 Z912 82),(R u34 Z1810 34),Z2859,(R Z4113 u103 103)⟩⟩,⟨⟨(R u1 Z211 1),Z1129,(R u98 Z2157 98),Z3318⟩,⟨(R u65 Z443 65),(R u82 Z1316 82),Z2375,Z3902⟩,⟨(R Z695 u142 142),(R u32 Z1504 32),Z2690,Z4017⟩,⟨Z951,(R u45 Z1860 45),(R (R Z2910 u119 119) u128 128),Z4151⟩⟩,⟨⟨Z276,(R (R Z1180 u95 95) u119 119),(R u43 Z2230 43),Z3473⟩,⟨(R u43 Z516 43),(R (R (R Z1367 u31 31) u59 59) u155 155),(R (R Z2484 u80 80) u128 128),Z3924⟩,⟨(R (R u79 Z772 79) u80 80),(R Z1548 u96 96),Z2744,Z4042⟩,⟨(R u82 Z999 82),(R u98 Z1936 98),Z2991,(R u82 Z999 82)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1058,Z2016,(R (R Z3119 u123 123) u128 128)⟩,⟨(R u79 Z340 79),Z1224,(R Z2273 u107 107),Z3637⟩,⟨Z599,(R Z1445 u96 96),Z2604,Z3954⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2787,Z4091⟩⟩,⟨⟨Z175,(R u18 Z1094 18),Z2057,Z3211⟩,⟨(R Z401 u80 80),Z1262,(R u45 Z2337 45),Z3817⟩,⟨(R Z639 u15 15),Z1490,Z2655,Z4002⟩,⟨Z922,(R u98 Z1826 98),Z2878,Z4136⟩⟩,⟨⟨(R u65 Z225 65),Z1141,(R u98 Z2163 98),Z3325⟩,⟨Z469,(R u82 Z1325 82),(R u127 (R u79 Z2418 79) 127),Z3910⟩,⟨Z705,(R u32 Z1514 32),Z2697,Z4025⟩,⟨Z962,(R u45 Z1872 45),(R (R (R (R u57 Z2934 57) u59 59) u61 61) u185 185),Z4156⟩⟩,⟨⟨Z289,(R u32 Z1187 32),Z2235,Z3493⟩,⟨(R u43 Z528 43),Z1381,Z2488,Z3932⟩,⟨(R (R u79 Z776 79) u95 95),(R u32 Z1620 32),(R Z2750 u119 119),Z4046⟩,⟨(R u82 Z1009 82),(R u98 Z1943 98),Z3010,(R u82 Z1009 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1025,Z1959,Z3071⟩,⟨Z307,(R u32 Z1196 32),Z2249,Z3505⟩,⟨(R u79 Z543 79),(R (R Z1393 u95 95) u123 123),Z2541,Z3938⟩,⟨Z792,(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),Z2756,Z4056⟩⟩,⟨⟨(R u65 Z125 65),Z1070,Z2021,(R u127 Z3154 127)⟩,⟨Z363,Z1235,(R (R (R u45 (R Z2298 u41 41) 45) u47 47) u173 173),Z3756⟩,⟨(R Z612 u80 80),Z1455,(R (R (R Z2620 u55 55) u59 59) u179 179),Z3960⟩,⟨(R u82 Z901 82),(R u43 Z1764 43),Z2795,(R Z4105 u103 103)⟩⟩,⟨⟨(R Z190 u66 66),(R u82 Z1113 82),Z2117,(R Z3225 u128 128)⟩,⟨Z406,(R Z1285 u121 121),Z2345,Z3866⟩,⟨Z652,(R Z1496 u95 95),Z2671,Z4008⟩,⟨Z936,(R u98 Z1837 98),Z2897,Z4142⟩⟩,⟨⟨(R u65 Z233 65),Z1156,(R (R (R (R u43 (R Z2196 u41 41) 43) u47 47) u59 59) u171 171),Z3384⟩,⟨Z498,(R u82 Z1334 82),Z2453,Z3916⟩,⟨(R Z720 u80 80),Z1533,(R (R (R Z2721 u55 55) u61 61) u181 181),Z4030⟩,⟨Z969,(R u34 Z1910 34),(R u57 Z2968 57),Z4163⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1039,(R (R (R Z1979 u47 47) u55 55) u167 167),(R (R (R (R Z3094 u28 28) u59 59) u64 64) u188 188)⟩,⟨(R Z321 u15 15),(R u32 Z1202 32),Z2266,Z3546⟩,⟨(R u79 Z555 79),Z1429,(R u34 (R u18 Z2561 18) 34),Z3943⟩,⟨(R u32 Z796 32),(R u34 (R Z1729 u2 2) 34),Z2775,Z4060⟩⟩,⟨⟨(R u65 Z129 65),Z1076,Z2031,Z3194⟩,⟨Z383,(R u57 Z1242 57),Z2329,Z3794⟩,⟨(R Z617 u80 80),(R (R (R Z1471 u31 31) u61 61) u157 157),(R Z2643 u119 119),Z3984⟩,⟨(R u82 Z907 82),(R (R (R Z1794 u97 97) u103 103) u107 107),Z2802,(R Z4109 u103 103)⟩⟩,⟨⟨(R u1 Z205 1),(R u82 Z1120 82),(R u98 Z2145 98),(R u127 Z3255 127)⟩,⟨(R u65 Z434 65),(R u18 Z1297 18),Z2370,Z3899⟩,⟨Z671,(R u32 Z1501 32),Z2680,Z4014⟩,⟨Z948,(R u98 Z1841 98),(R (R Z2906 u119 119) u128 128),Z4146⟩⟩,⟨⟨Z244,(R Z1176 u95 95),(R u43 Z2227 43),Z3430⟩,⟨(R Z510 u66 66),(R (R (R (R Z1363 u28 28) u31 31) u59 59) u155 155),(R (R (R Z2460 u47 47) u64 64) u176 176),Z3921⟩,⟨(R u79 Z765 79),Z1545,Z2731,Z4036⟩,⟨(R u18 Z983 18),(R u34 Z1922 34),Z2977,(R u18 Z983 18)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1052,Z2011,Z3113⟩,⟨(R u79 Z331 79),Z1214,(R Z2270 u107 107),Z3632⟩,⟨Z593,(R Z1441 u96 96),(R u98 (R u82 Z2587 82) 98),(R Z3949 u103 103)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1739 98),Z2781,(R Z4079 u103 103)⟩⟩,⟨⟨Z172,(R u18 Z1083 18),Z2054,(R (R (R Z3200 u61 61) u64 64) u190 190)⟩,⟨Z392,(R u57 Z1251 57),(R u45 Z2333 45),Z3810⟩,⟨(R u45 Z628 45),Z1480,Z2647,(R Z3994 u103 103)⟩,⟨(R u82 Z914 82),(R u34 Z1811 34),Z2871,Z4133⟩⟩,⟨⟨(R u1 Z212 1),Z1130,(R u98 Z2158 98),Z3319⟩,⟨(R u65 Z446 65),(R u82 Z1319 82),(R Z2376 u109 109),Z3904⟩,⟨Z702,Z1510,Z2691,Z4018⟩,⟨Z952,(R u45 Z1866 45),(R Z2911 u128 128),Z4152⟩⟩,⟨⟨Z282,(R (R Z1181 u95 95) u119 119),(R u43 Z2231 43),Z3488⟩,⟨Z520,Z1369,(R (R Z2485 u80 80) u128 128),Z3926⟩,⟨(R (R (R u79 Z773 79) u80 80) u95 95),(R Z1549 u96 96),(R Z2747 u119 119),Z4043⟩,⟨(R u82 Z1000 82),(R u98 Z1937 98),Z3003,(R u82 Z1000 82)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1063,Z2017,(R (R Z3120 u123 123) u128 128)⟩,⟨(R u79 Z343 79),Z1227,(R Z2274 u107 107),Z3639⟩,⟨Z601,(R Z1446 u96 96),Z2610,Z3955⟩,⟨(R u82 (R u65 Z862 65) 82),Z1746,Z2788,Z4093⟩⟩,⟨⟨Z176,(R u82 Z1103 82),(R Z2058 u103 103),Z3220⟩,⟨Z402,Z1264,(R u45 Z2338 45),Z3823⟩,⟨(R u79 Z645 79),Z1491,Z2656,Z4004⟩,⟨Z924,(R u98 Z1827 98),(R (R (R Z2880 u55 55) u64 64) u184 184),Z4137⟩⟩,⟨⟨(R u65 Z226 65),(R (R (R Z1151 u31 31) u55 55) u151 151),(R u43 Z2179 43),Z3327⟩,⟨Z486,(R u82 Z1328 82),Z2435,Z3911⟩,⟨Z706,(R u32 Z1515 32),Z2699,Z4026⟩,⟨Z963,(R (R (R Z1899 u97 97) u103 103) u109 109),(R (R (R (R u57 (R Z2935 u41 41) 57) u59 59) u61 61) u185 185),Z4157⟩⟩,⟨⟨Z293,Z1189,Z2236,Z3495⟩,⟨(R u43 Z532 43),(R (R Z1389 u95 95) u123 123),(R u57 Z2499 57),Z3933⟩,⟨Z788,(R (R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64) u160 160),Z2751,Z4048⟩,⟨(R u82 Z1010 82),(R u98 Z1944 98),(R Z3012 u121 121),(R u82 Z1010 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1027,Z1962,Z3085⟩,⟨Z310,(R u32 Z1197 32),Z2261,Z3517⟩,⟨(R u79 Z544 79),Z1423,(R u34 (R u18 Z2551 18) 34),Z3939⟩,⟨(R u32 Z793 32),(R u34 (R u1 Z1663 1) 34),Z2757,Z4057⟩⟩,⟨⟨(R u65 Z126 65),Z1071,Z2025,(R u127 Z3165 127)⟩,⟨Z369,Z1236,(R (R (R (R u45 (R Z2299 u41 41) 45) u47 47) u61 61) u173 173),Z3765⟩,⟨(R Z613 u80 80),Z1464,Z2624,Z3981⟩,⟨(R u82 Z902 82),Z1765,Z2799,(R Z4106 u103 103)⟩⟩,⟨⟨(R Z191 u66 66),(R u82 Z1114 82),(R u34 Z2128 34),(R Z3226 u128 128)⟩,⟨(R u1 Z417 1),(R Z1286 u121 121),Z2367,Z3868⟩,⟨(R u79 Z656 79),(R Z1497 u95 95),Z2673,Z4009⟩,⟨Z937,(R u98 Z1838 98),Z2898,Z4143⟩⟩,⟨⟨(R u65 Z237 65),Z1158,Z2223,Z3390⟩,⟨Z501,Z1337,(R (R (R Z2456 u47 47) u64 64) u176 176),Z3917⟩,⟨(R Z721 u80 80),Z1534,(R (R (R Z2722 u55 55) u61 61) u181 181),Z4032⟩,⟨Z970,(R u34 Z1911 34),(R u57 Z2969 57),Z4164⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1044,(R (R (R Z1982 u47 47) u55 55) u167 167),(R (R (R (R Z3096 u28 28) u59 59) u64 64) u188 188)⟩,⟨(R Z322 u15 15),Z1205,Z2267,Z3559⟩,⟨(R Z562 u107 107),Z1430,(R u98 (R u82 Z2577 82) 98),Z3944⟩,⟨(R u32 Z797 32),(R u98 Z1735 98),Z2776,Z4061⟩⟩,⟨⟨(R u65 Z130 65),(R u18 Z1077 18),Z2051,Z3195⟩,⟨Z386,(R u57 Z1245 57),(R u45 Z2330 45),Z3795⟩,⟨Z618,(R (R (R Z1473 u31 31) u61 61) u157 157),(R Z2644 u123 123),Z3985⟩,⟨(R u82 Z909 82),Z1799,Z2804,(R Z4110 u103 103)⟩⟩,⟨⟨(R u1 Z206 1),(R u82 Z1121 82),(R u98 Z2148 98),(R (R u127 (R (R (R Z3263 u95 95) u119 119) u123 123) 127) u128 128)⟩,⟨(R u65 Z437 65),(R u18 Z1306 18),Z2371,Z3900⟩,⟨Z674,(R u32 Z1502 32),Z2681,Z4015⟩,⟨Z949,Z1852,(R (R Z2907 u119 119) u128 128),Z4149⟩⟩,⟨⟨(R Z268 u2 2),(R (R Z1177 u95 95) u119 119),(R u43 Z2228 43),Z3445⟩,⟨(R Z511 u66 66),(R (R (R (R Z1364 u28 28) u31 31) u59 59) u155 155),Z2463,Z3922⟩,⟨(R u79 Z768 79),Z1546,Z2733,(R Z4038 u103 103)⟩,⟨(R u82 Z997 82),(R Z1929 u166 166),Z2978,(R u82 Z997 82)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1053,Z2013,Z3117⟩,⟨Z332,Z1215,(R Z2271 u107 107),Z3633⟩,⟨Z594,(R Z1442 u96 96),Z2594,Z3952⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1740 98),Z2782,Z4085⟩⟩,⟨⟨Z173,(R u18 Z1087 18),Z2055,(R (R (R Z3201 u61 61) u64 64) u190 190)⟩,⟨Z395,(R u57 Z1254 57),(R u45 Z2335 45),Z3813⟩,⟨(R u45 Z637 45),Z1481,Z2652,Z3999⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z1813 34),Z2872,Z4134⟩⟩,⟨⟨(R u1 Z213 1),Z1132,(R u98 Z2160 98),Z3321⟩,⟨(R u65 Z449 65),(R u82 Z1322 82),(R Z2377 u109 109),(R Z3906 u103 103)⟩,⟨Z703,(R u32 Z1512 32),Z2693,Z4020⟩,⟨Z960,(R u45 Z1867 45),(R u57 Z2921 57),Z4153⟩⟩,⟨⟨Z287,Z1182,(R u43 Z2232 43),Z3489⟩,⟨(R u43 Z521 43),Z1370,(R (R Z2486 u80 80) u128 128),(R Z3928 u103 103)⟩,⟨(R (R (R u79 Z774 79) u80 80) u95 95),(R Z1550 u96 96),(R Z2748 u119 119),Z4044⟩,⟨(R u82 Z1007 82),(R u98 Z1938 98),Z3004,(R u82 Z1007 82)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1064,Z2018,(R (R Z3122 u123 123) u128 128)⟩,⟨(R Z349 u103 103),(R Z1229 u96 96),Z2275,Z3641⟩,⟨Z606,Z1447,(R (R (R Z2615 u55 55) u59 59) u179 179),Z3956⟩,⟨(R u82 (R u65 Z864 65) 82),(R u43 Z1751 43),Z2789,Z4095⟩⟩,⟨⟨Z184,(R u82 Z1107 82),(R Z2059 u103 103),Z3221⟩,⟨(R Z403 u80 80),Z1267,(R u45 Z2339 45),Z3847⟩,⟨(R u79 Z646 79),Z1493,Z2664,Z4005⟩,⟨Z926,(R u98 Z1828 98),(R (R (R Z2881 u55 55) u64 64) u184 184),Z4139⟩⟩,⟨⟨(R u65 Z227 65),(R (R (R Z1153 u31 31) u55 55) u151 151),(R (R (R (R u43 (R Z2191 u41 41) 43) u47 47) u59 59) u171 171),Z3328⟩,⟨Z488,(R u82 Z1329 82),Z2446,Z3912⟩,⟨Z716,(R u32 Z1516 32),Z2700,Z4027⟩,⟨Z964,(R (R (R Z1900 u97 97) u103 103) u109 109),(R (R (R (R u57 (R Z2938 u41 41) 57) u59 59) u61 61) u185 185),Z4158⟩⟩,⟨⟨(R Z296 u66 66),(R u32 Z1190 32),Z2240,Z3496⟩,⟨(R Z533 u15 15),(R (R Z1390 u95 95) u123 123),Z2511,Z3934⟩,⟨(R u32 Z789 32),(R (R (R u32 (R (R Z1629 u28 28) u31 31) 32) u64 64) u160 160),(R Z2752 u119 119),Z4049⟩,⟨(R u82 Z1011 82),(R u98 Z1948 98),(R Z3013 u121 121),(R u82 Z1011 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1037,Z1965,(R (R (R Z3092 u59 59) u64 64) u188 188)⟩,⟨Z316,(R u32 Z1199 32),Z2262,Z3524⟩,⟨Z546,Z1424,(R u34 (R u18 Z2557 18) 34),Z3941⟩,⟨(R u32 Z794 32),(R u34 (R u1 Z1666 1) 34),Z2767,Z4058⟩⟩,⟨⟨(R u65 Z127 65),Z1072,Z2028,(R (R Z3175 u109 109) u121 121)⟩,⟨(R Z377 u136 136),(R u57 Z1239 57),(R (R (R (R u45 Z2300 45) u47 47) u61 61) u173 173),Z3773⟩,⟨(R Z614 u80 80),(R (R (R Z1469 u31 31) u61 61) u157 157),(R (R Z2641 u119 119) u123 123),Z3982⟩,⟨(R u82 Z903 82),(R u43 Z1766 43),Z2800,(R Z4107 u103 103)⟩⟩,⟨⟨Z194,(R u82 Z1115 82),(R u34 Z2131 34),(R Z3227 u128 128)⟩,⟨(R u1 Z420 1),Z1288,Z2368,Z3895⟩,⟨(R u79 Z658 79),(R Z1499 u95 95),Z2678,Z4010⟩,⟨Z938,(R u98 Z1839 98),Z2901,Z4144⟩⟩,⟨⟨(R u65 Z238 65),Z1161,(R u43 Z2224 43),Z3424⟩,⟨Z504,Z1341,(R (R (R Z2458 u47 47) u64 64) u176 176),Z3918⟩,⟨(R Z723 u80 80),Z1535,(R (R (R Z2724 u55 55) u61 61) u181 181),Z4033⟩,⟨(R u18 Z971 18),(R u34 Z1916 34),(R u57 Z2971 57),Z4167⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1048,(R (R (R Z1983 u47 47) u55 55) u167 167),Z3111⟩,⟨(R u79 Z328 79),Z1211,Z2268,Z3602⟩,⟨Z565,Z1436,(R u98 (R u82 Z2583 82) 98),Z3945⟩,⟨(R Z799 u15 15),(R u98 Z1736 98),Z2778,Z4063⟩⟩,⟨⟨Z139,(R u18 Z1081 18),Z2052,(R (R (R Z3198 u61 61) u64 64) u190 190)⟩,⟨Z389,Z1247,(R u45 Z2331 45),Z3799⟩,⟨(R u45 Z625 45),Z1478,(R (R Z2645 u119 119) u123 123),Z3986⟩,⟨(R u82 Z910 82),(R u34 Z1802 34),Z2805,(R Z4112 u103 103)⟩⟩,⟨⟨(R u1 Z207 1),Z1126,(R u98 Z2154 98),Z3317⟩,⟨(R u65 Z440 65),(R (R Z1311 u28 28) u154 154),Z2374,Z3901⟩,⟨Z675,(R u32 Z1503 32),Z2682,Z4016⟩,⟨Z950,(R u45 Z1854 45),(R (R Z2909 u119 119) u128 128),Z4150⟩⟩,⟨⟨Z275,(R (R Z1179 u95 95) u119 119),(R u43 Z2229 43),Z3449⟩,⟨Z512,(R (R (R (R Z1366 u28 28) u31 31) u59 59) u155 155),(R Z2482 u128 128),Z3923⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),(R Z1547 u96 96),Z2735,Z4041⟩,⟨(R u82 Z998 82),(R u98 Z1932 98),Z2981,(R u82 Z998 82)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1057,Z2014,(R (R Z3118 u123 123) u128 128)⟩,⟨(R u79 Z334 79),Z1218,(R Z2272 u107 107),Z3635⟩,⟨Z595,(R Z1443 u96 96),Z2598,Z3953⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1742 98),Z2783,Z4088⟩⟩,⟨⟨Z174,(R u18 Z1089 18),Z2056,Z3209⟩,⟨(R Z400 u80 80),Z1256,(R u45 Z2336 45),Z3816⟩,⟨(R u45 Z638 45),Z1482,Z2654,Z4000⟩,⟨Z917,(R u34 Z1814 34),Z2875,Z4135⟩⟩,⟨⟨(R u65 Z221 65),Z1135,(R u98 Z2161 98),Z3323⟩,⟨Z455,(R u82 Z1323 82),(R Z2380 u109 109),Z3909⟩,⟨Z704,(R u32 Z1513 32),Z2696,(R Z4022 u103 103)⟩,⟨Z961,Z1868,(R (R (R (R u57 (R Z2933 u41 41) 57) u59 59) u61 61) u185 185),Z4154⟩⟩,⟨⟨Z288,(R u32 Z1184 32),(R u43 Z2233 43),Z3491⟩,⟨(R u43 Z522 43),Z1375,(R (R Z2487 u80 80) u128 128),Z3931⟩,⟨(R (R (R u79 Z775 79) u80 80) u95 95),(R Z1552 u96 96),(R Z2749 u119 119),Z4045⟩,⟨(R u82 Z1008 82),(R u98 Z1942 98),Z3007,(R u82 Z1008 82)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1065,Z2019,(R Z3123 u128 128)⟩,⟨Z361,(R Z1230 u96 96),(R u45 Z2285 45),Z3642⟩,⟨Z607,Z1452,(R (R (R Z2616 u55 55) u59 59) u179 179),Z3957⟩,⟨(R u82 (R u65 Z866 65) 82),(R u43 Z1754 43),Z2793,Z4099⟩⟩,⟨⟨Z185,(R u82 Z1108 82),(R Z2060 u103 103),Z3222⟩,⟨(R Z404 u80 80),Z1273,Z2341,Z3848⟩,⟨(R u79 Z647 79),(R Z1494 u95 95),Z2665,Z4006⟩,⟨Z934,(R u98 Z1829 98),(R (R (R Z2883 u55 55) u64 64) u184 184),Z4140⟩⟩,⟨⟨(R u65 Z231 65),(R (R (R Z1154 u31 31) u55 55) u151 151),(R (R (R (R u43 (R Z2193 u41 41) 43) u47 47) u59 59) u171 171),Z3357⟩,⟨Z491,(R u82 Z1331 82),Z2448,Z3913⟩,⟨(R Z718 u80 80),Z1525,Z2706,Z4028⟩,⟨Z966,Z1905,Z2965,Z4160⟩⟩,⟨⟨(R Z298 u66 66),(R u32 Z1191 32),Z2241,Z3498⟩,⟨(R u79 Z539 79),(R Z1391 u123 123),(R (R Z2538 u97 97) u121 121),Z3935⟩,⟨Z790,(R (R (R u32 (R Z1630 u31 31) 32) u64 64) u160 160),Z2753,Z4051⟩,⟨(R u82 Z1012 82),(R u98 Z1949 98),(R Z3015 u121 121),(R u82 Z1012 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
