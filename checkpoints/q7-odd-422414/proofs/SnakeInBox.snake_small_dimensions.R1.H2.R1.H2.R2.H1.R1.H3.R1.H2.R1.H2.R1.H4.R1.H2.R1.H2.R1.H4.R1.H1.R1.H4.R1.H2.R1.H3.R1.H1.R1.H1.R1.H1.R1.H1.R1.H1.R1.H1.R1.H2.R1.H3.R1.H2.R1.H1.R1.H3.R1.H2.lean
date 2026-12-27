import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s2452350 : Store4 := (node (node (node (node (node (lf 548875) (lf 106115557187741) (lf 893029) (lf 3441009)) (node (lf 14161436819) (lf 14564270217) (lf 13577380161132188991536) (lf 10469810204)) (node (lf 1008911880453062800) (lf 62127843385361) (lf 1121531563521933496) (lf 16643981379)) (node (lf 131954281685136) (lf 136903762026649) (lf 3440961) (lf 131954281685136))) (node (node (lf 1138699) (lf 11806492703664571285536) (lf 1108012517094375590) (lf 3449251)) (node (lf 3959660571) (lf 5436448843) (lf 1666395641519685682) (lf 16643981347)) (node (lf 3825541159) (lf 132505178579089) (lf 8658034801) (lf 16241279077)) (node (lf 2007219) (lf 6510321741) (lf 3408207) (lf 2007219))) (node (node (lf 86321394720907) (lf 11953940565911115726914) (lf 136355549880550) (lf 102264245534736)) (node (lf 121506572230797) (lf 1695823) (lf 136905641320661) (lf 13825917006)) (node (lf 128654538793098) (lf 1744981) (lf 3383707) (lf 128654538793098)) (node (lf 1515577) (lf 15034212558) (lf 3490139) (lf 1515577))) (node (node (lf 927820697673220230) (lf 126457260597382) (lf 129207784521898) (lf 1245251)) (node (lf 6510092321) (lf 936862535504150670) (lf 66528306077785) (lf 133053390143546)) (node (lf 96768768655502) (lf 16443416725) (lf 3309861) (lf 96768768655502)) (node (lf 1414163272303001626) (lf 1013431976714764496) (lf 3408231) (lf 1414163272303001626)))) (node (node (node (lf 1204363) (lf 12685107357) (lf 1612345848116297766) (lf 3359091)) (node (lf 86321931657363) (lf 5302231115) (lf 132507057856689) (lf 133051376877596)) (node (lf 811043) (lf 101553901350691461164236816) (lf 16443613405) (lf 128656685744206)) (node (lf 12550856883) (lf 136903761928345) (lf 3547567) (lf 12550856883))) (node (node (lf 2885902347) (lf 106115557105825) (lf 62129454243881) (lf 3359103)) (node (lf 221195) (lf 7315529805) (lf 134706483716275) (lf 1425475)) (node (lf 7046897705) (lf 132506252353681) (lf 8657969217) (lf 133056342933606)) (node (lf 1548437) (lf 53332555767837) (lf 3178833) (lf 1548437))) (node (node (lf 1171471) (lf 14228750536) (lf 1925227) (lf 9664503824)) (node (lf 8117414155484147122316) (lf 1504246261309063238) (lf 16443662549) (lf 15704965226)) (node (lf 3020251149) (lf 6241853525) (lf 3178773) (lf 3020251149)) (node (lf 16711622839) (lf 12987084341976316379168) (lf 3277149) (lf 16711622839))) (node (node (lf 114908697059469) (lf 5973286983) (lf 13429720636300764741676) (lf 15436284006)) (node (lf 88521223381137) (lf 1712209) (lf 13872528070710125199448) (lf 123158187999296)) (node (lf 62126769446957) (lf 680007) (lf 3244331) (lf 62126769446957)) (node (lf 103916399648923) (lf 1013430876934635680) (lf 3211625) (lf 103916399648923)))) (node (node (node (lf 11208351879) (lf 1548445) (lf 128108608413863) (lf 3506547)) (node (lf 119309428007061) (lf 58829174300683) (lf 132506990739632) (lf 12482723875)) (node (lf 100617059360903) (lf 123709085573321) (lf 16376496348) (lf 15033213024)) (node (lf 16308986035) (lf 6241738779) (lf 3260741) (lf 16308986035))) (node (node (lf 11476770955) (lf 106115490054304) (lf 66528037642281) (lf 3473791)) (node (lf 85772310036618) (lf 14832738507) (lf 1108019665060905138) (lf 15436464230)) (node (lf 10994520700901422022666) (lf 1728595) (lf 3227907) (lf 136355146301546)) (node (lf 135802102669491) (lf 123709890928797) (lf 3408215) (lf 135802102669491))) (node (node (lf 1216014781417381898) (lf 6912811079) (lf 1630362445917274154) (lf 133050571571216)) (node (lf 221199) (lf 122609573945547) (lf 16712130803) (lf 105565599039546)) (node (lf 7315365933) (lf 14564368595) (lf 3408159) (lf 7315365933)) (node (lf 12953526425) (lf 123710025212065) (lf 3490145) (lf 12953526425))) (node (node (lf 114910844559501) (lf 14027399367) (lf 15906726093) (lf 16644243576)) (node (lf 123705863938193) (lf 44535523123217) (lf 136905775554793) (lf 131954281152576)) (node (lf 11216124826914660876304) (lf 8120901717) (lf 3277107) (lf 11216124826914660876304)) (node (lf 103366643826842) (lf 106994141352965631956762658) (lf 3441003) (lf 103366643826842)))) (node (node (node (lf 84122371432583) (lf 35737953509409) (lf 1108013067185963206) (lf 3342709)) (node (lf 972878684850651272) (lf 129206509461643) (lf 64329148555347) (lf 15435874339)) (node (lf 100067236438150) (lf 123709085573265) (lf 134156258083004) (lf 133055940280416)) (node (lf 133603213598867) (lf 190221686226970) (lf 3342663) (lf 133603213598867))) (node (node (lf 11476885643) (lf 614467) (lf 132506789404873) (lf 85771570872336)) (node (lf 85837127537679366701088780) (lf 14027432077) (lf 66528306159701) (lf 16644423800)) (node (lf 129204361715851) (lf 942163) (lf 3350935) (lf 129204361715851)) (node (lf 1107986675685277862) (lf 14832803997) (lf 3359067) (lf 1107986675685277862))) (node (node (lf 113809185431687) (lf 113812943986823) (lf 130307900137643) (lf 1425560)) (node (lf 4362346525) (lf 122609439695047) (lf 16577880247) (lf 12483076154)) (node (lf 96218744414351) (lf 16443449557) (lf 3522847) (lf 96218744414351)) (node (lf 1531963) (lf 123709890961617) (lf 3260771) (lf 1531963))) (node (node (lf 7674638256168252850312) (lf 14564335817) (lf 70926084186217) (lf 102265050841116)) (node (lf 123708011454617) (lf 62128917192781) (lf 136905641238745) (lf 15033172035)) (node (lf 132504104607889) (lf 66526963769429) (lf 3506491) (lf 132504104607889)) (node (lf 35738222026797) (lf 16242229475) (lf 3244397) (lf 35738222026797))))) (node (node (node (node (lf 141841429446666) (lf 12953559227) (lf 958565) (lf 3457393)) (node (lf 945853788618653843) (lf 15638012041) (lf 13577380161132188794928) (lf 126454307012636)) (node (lf 319523) (lf 62128917192721) (lf 1121531563521802424) (lf 123159127523406)) (node (lf 1466419) (lf 136904298930377) (lf 3473729) (lf 1466419))) (node (node (lf 1812062219) (lf 11806492703664302850080) (lf 1908841) (lf 3187075)) (node (lf 237595) (lf 6241755211) (lf 1666395090623021106) (lf 1491118)) (node (lf 7046766631) (lf 132506252353737) (lf 8658034785) (lf 16643981413)) (node (lf 1548473) (lf 6510321693) (lf 3440975) (lf 1548473))) (node (node (lf 112710479126669) (lf 1679561) (lf 131957033582792) (lf 105562780467216)) (node (lf 6936696433977169445004) (lf 44535523139655) (lf 16712114419) (lf 15033876576)) (node (lf 128655344099466) (lf 5973385299) (lf 3162383) (lf 128655344099466)) (node (lf 66524816023593) (lf 1843297) (lf 3539291) (lf 66524816023593))) (node (node (lf 1187857) (lf 126457663250566) (lf 1941613) (lf 13825671246)) (node (lf 35736342732817) (lf 999913480378728590) (lf 66528306077753) (lf 136351925076026)) (node (lf 96218677297294) (lf 9003002018649834406036) (lf 3326245) (lf 96218677297294)) (node (lf 1414163272302936090) (lf 1013431976714764448) (lf 3424615) (lf 1414163272302936090)))) (node (node (node (lf 9799024774) (lf 12953559197) (lf 1612345848116068390) (lf 3391859)) (node (lf 10268876947) (lf 7181279307) (lf 132507057660081) (lf 136349911810076)) (node (lf 1315106069726691362) (lf 123709085573325) (lf 16443613373) (lf 131955220676686)) (node (lf 12282388627) (lf 1117012018828214424) (lf 3178821) (lf 12282388627))) (node (node (lf 5033385995) (lf 106115288670369) (lf 66527500755017) (lf 3383707)) (node (lf 483355) (lf 5436448781) (lf 135805995344051) (lf 13825851470)) (node (lf 1400875) (lf 8265082710607389065360) (lf 8657838145) (lf 136354877866086)) (node (lf 2007229) (lf 53332555702301) (lf 3211601) (lf 2007229))) (node (node (lf 1140973579) (lf 1630279) (lf 59930564976683) (lf 126453501706256)) (node (lf 8117414157133615890572) (lf 1504246261309063182) (lf 16712114389) (lf 16107618416)) (node (lf 7315234859) (lf 7852466261) (lf 3490077) (lf 7315234859)) (node (lf 106115288719513) (lf 12987084341976047943712) (lf 3318163) (lf 106115288719513))) (node (node (lf 97317584773263) (lf 7047028807) (lf 13429734148748914294828) (lf 15704719466)) (node (lf 106113677893785) (lf 53331750412365) (lf 13872528070710125199416) (lf 12885729344)) (node (lf 35737416572945) (lf 188022394601542) (lf 3309867) (lf 35737416572945)) (node (lf 103916399583387) (lf 1859683) (lf 3342697) (lf 103916399583387)))) (node (node (node (lf 13355835527) (lf 1581121) (lf 135805190037671) (lf 3228021)) (node (lf 828750302635262088) (lf 7181262859) (lf 132506990543024) (lf 12885426211)) (node (lf 127005875364007) (lf 132505178595529) (lf 16376496316) (lf 126458870415456)) (node (lf 102816619585683) (lf 5570650139) (lf 3293509) (lf 102816619585683))) (node (node (lf 10403045515) (lf 106115489988768) (lf 108807456308923179341512744) (lf 3506559)) (node (lf 102264984453258) (lf 15906480331) (lf 1099011914909499570) (lf 15704899690)) (node (lf 10994736873683535806474) (lf 696403) (lf 3260675) (lf 133057014022256)) (node (lf 135802102669479) (lf 15101305037) (lf 3424599) (lf 135802102669479))) (node (node (lf 96216999387275) (lf 6912860231) (lf 1630361895557480490) (lf 136349106503696)) (node (lf 157232310468622) (lf 114912858300559) (lf 16712130791) (lf 12482797626)) (node (lf 97318524510375) (lf 14832804051) (lf 3440927) (lf 97318524510375)) (node (lf 16711688377) (lf 123710025179345) (lf 3514795) (lf 16711688377))) (node (node (lf 114910844690577) (lf 14564270279) (lf 16175177933) (lf 10469269532)) (node (lf 123708011454621) (lf 62128917192783) (lf 136905775554777) (lf 133053792796736)) (node (lf 106114751783057) (lf 6510288969) (lf 3309875) (lf 106114751783057)) (node (lf 103366643761306) (lf 106994141370980030466244642) (lf 3457387) (lf 103366643761306)))) (node (node (node (lf 110511187370119) (lf 11806208974138999439392) (lf 1108013067185963174) (lf 3252619)) (node (lf 972878685320454280) (lf 113263389532298) (lf 63228563054643) (lf 15704342563)) (node (lf 126455515504774) (lf 132505178595473) (lf 3129472) (lf 136354475212896)) (node (lf 1515699) (lf 190221015138330) (lf 3162443) (lf 1515699))) (node (node (lf 13624369291) (lf 680003) (lf 136904835915977) (lf 9663963152)) (node (lf 85837127663781805736280084) (lf 15906611405) (lf 1675403390463279188) (lf 12483739706)) (node (lf 129205167022219) (lf 133604958691475) (lf 3482023) (lf 129205167022219)) (node (lf 135252279746738) (lf 14832738461) (lf 3391835) (lf 135252279746738))) (node (node (lf 113811198713999) (lf 127007083520135) (lf 129758144512202) (lf 1491096)) (node (lf 6509830173) (lf 113813078204559) (lf 16577781943) (lf 126456320278586)) (node (lf 792729753094504590) (lf 14564368533) (lf 3178789) (lf 792729753094504590)) (node (lf 33539064487979) (lf 123709890961569) (lf 3309923) (lf 33539064487979))) (node (node (lf 10403094675) (lf 15638077641) (lf 62129722695729) (lf 105563585773596)) (node (lf 123708011454609) (lf 62127843418129) (lf 136905641238713) (lf 15435874371)) (node (lf 105564995960976) (lf 66526963769417) (lf 3522875) (lf 105564995960976)) (node (lf 35738222026781) (lf 16242262243) (lf 3342701) (lf 35738222026781))))) (node (node (node (node (lf 1138823) (lf 12685107357) (lf 1892455) (lf 3482023)) (node (lf 1220629) (lf 8560262142083443769480) (lf 13577380161131920359472) (lf 128653330300956)) (node (lf 352291) (lf 101553310987325458780586000) (lf 1121531562716496056) (lf 13825253454)) (node (lf 168229171781666) (lf 123709622395033) (lf 3506497) (lf 168229171781666))) (node (node (lf 2885804043) (lf 106115557171377) (lf 66528037642343) (lf 3219847)) (node (lf 3959660571) (lf 7315497035) (lf 135806129692899) (lf 12483674170)) (node (lf 3825606697) (lf 123709085524113) (lf 8658034753) (lf 128658296356966)) (node (lf 1515669) (lf 6241820701) (lf 3457359) (lf 1515669))) (node (node (lf 85771571798154) (lf 1745097) (lf 136355080093896) (lf 113259361976336)) (node (lf 8117288054694580748428) (lf 44535523139599) (lf 16443662549) (lf 1491045)) (node (lf 3288703019) (lf 6241820755) (lf 3244303) (lf 3288703019)) (node (lf 12953526455) (lf 12987084341976316444752) (lf 3178845) (lf 12953526455))) (node (node (lf 44533509398543) (lf 1646665) (lf 62129722712141) (lf 15033630816)) (node (lf 53330676293661) (lf 999913480378695822) (lf 70926621024345) (lf 12885450816)) (node (lf 1450033) (lf 729171) (lf 3162407) (lf 1450033)) (node (lf 1414162721943142426) (lf 1013431976714698912) (lf 3457383) (lf 1414162721943142426)))) (node (node (node (lf 11208302727) (lf 1581245) (lf 1612345298024710182) (lf 3424627)) (node (lf 10537345173) (lf 7181295691) (lf 132506789224625) (lf 1425443)) (node (lf 1368103) (lf 132505178595533) (lf 16443482301) (lf 133054732320846)) (node (lf 16308953267) (lf 6241804363) (lf 3195205) (lf 16308953267))) (node (node (lf 5033517067) (lf 869298094524989600) (lf 66527500754985) (lf 3408255)) (node (lf 102814874558611) (lf 7315628109) (lf 1108019665061036242) (lf 15033811040)) (node (lf 58827831877675) (lf 8855378520966094717072) (lf 3162371) (lf 131957099724906)) (node (lf 2007189) (lf 12839366271999003951132) (lf 3244369) (lf 2007189))) (node (node (lf 5301739535) (lf 5302198343) (lf 1630362445917470794) (lf 128652524994576)) (node (lf 270363) (lf 1504246261309030414) (lf 2040053) (lf 16241836146)) (node (lf 3288702989) (lf 5973385237) (lf 3522845) (lf 3288702989)) (node (lf 136902151184567) (lf 123710025212121) (lf 3375457) (lf 136902151184567))) (node (node (lf 114909770817679) (lf 5973352521) (lf 16175177963) (lf 16107372656)) (node (lf 123705863938201) (lf 44535523155985) (lf 13872528070710125068344) (lf 126456722931776)) (node (lf 62126769446953) (lf 1777753) (lf 3211569) (lf 62126769446953)) (node (lf 102816351084699) (lf 63229100089443) (lf 3359083) (lf 102816351084699)))) (node (node (node (lf 13356032135) (lf 35738222010417) (lf 127008828350631) (lf 3277173)) (node (lf 972865490711117960) (lf 99740291179273090748661770) (lf 132506722107568) (lf 13825064995)) (node (lf 127005338427527) (lf 114912858284177) (lf 16376365244) (lf 128657893703776)) (node (lf 133603213631667) (lf 190221686292554) (lf 3342661) (lf 133603213631667))) (node (node (lf 11476787339) (lf 106115221553312) (lf 108807751488355205353373736) (lf 3539327)) (node (lf 1286173) (lf 14832771277) (lf 1108019114164240562) (lf 16107552880)) (node (lf 102816082649227) (lf 7718215763) (lf 3293443) (lf 136355548954736)) (node (lf 135801968418983) (lf 123709890863261) (lf 3473751) (lf 135801968418983))) (node (node (lf 113809185431691) (lf 12027736546106405347394) (lf 130307900334283) (lf 10470227996)) (node (lf 1318945) (lf 122609573945543) (lf 16712130743) (lf 113262180548666)) (node (lf 97318524510351) (lf 16443416787) (lf 3473695) (lf 97318524510351)) (node (lf 16711622809) (lf 123710025179297) (lf 3539297) (lf 16711622809))) (node (node (lf 7674566190327676371080) (lf 15638012103) (lf 131957302051020) (lf 11678220316)) (node (lf 106113677861009) (lf 53331750412305) (lf 136905775456473) (lf 136352327729216)) (node (lf 132504104607919) (lf 8120967257) (lf 3326259) (lf 132504104607919)) (node (lf 102816283967642) (lf 133606435250403) (lf 3506539) (lf 102816283967642)))) (node (node (node (lf 110511187435657) (lf 11806492703664571351088) (lf 1044962122311188646) (lf 3375481)) (node (lf 7969822190145161560200) (lf 128656552321162) (lf 1666395641519816786) (lf 16107044899)) (node (lf 126456052375686) (lf 132506252353741) (lf 2023647) (lf 15435874405)) (node (lf 1548467) (lf 1810525) (lf 3342667) (lf 1548467))) (node (node (lf 13624500363) (lf 811075) (lf 136905372803273) (lf 11678122000)) (node (lf 85837127663781805736280076) (lf 15906480269) (lf 1675405039932047444) (lf 12886392896)) (node (lf 102266259726474) (lf 14228807826) (lf 3514795) (lf 102266259726474)) (node (lf 135252279746726) (lf 1008927826794610844) (lf 3440987) (lf 135252279746726))) (node (node (lf 113811198697611) (lf 127007486173319) (lf 129758144512170) (lf 12483493946)) (node (lf 4362346513) (lf 122609439694991) (lf 1117028513516142774) (lf 128655343566906)) (node (lf 96768768688294) (lf 16443482325) (lf 3195173) (lf 96768768688294)) (node (lf 33539064422427) (lf 123709890896033) (lf 3342691) (lf 33539064422427))) (node (node (lf 12013756563) (lf 14027399305) (lf 62129454063665) (lf 113260167282716)) (node (lf 864779649611399312) (lf 62128917192777) (lf 136904835801273) (lf 16107044931)) (node (lf 131954281685166) (lf 136904298930389) (lf 3350935) (lf 131954281685166)) (node (lf 35738221912093) (lf 827491) (lf 3285391) (lf 35738221912093))))) (node (node (node (node (lf 1204359) (lf 1548475) (lf 1612345848116297798) (lf 3506545)) (node (lf 18522734613) (lf 1663051) (lf 132507057856721) (lf 131951865233436)) (node (lf 417827) (lf 101553901283135817486237712) (lf 1121530463204868280) (lf 126457662455886)) (node (lf 168232929878050) (lf 136904298930329) (lf 3522881) (lf 168232929878050))) (node (node (lf 5033287691) (lf 106115557171361) (lf 62129454243913) (lf 3416479)) (node (lf 3959644171) (lf 6241787981) (lf 135806129692883) (lf 12886327360)) (node (lf 7046832169) (lf 132505178546321) (lf 8657969249) (lf 131956831289446)) (node (lf 2007225) (lf 6241755165) (lf 3490127) (lf 2007225))) (node (node (lf 112159850864778) (lf 1745101) (lf 136355549880520) (lf 123154966773776)) (node (lf 8117414157133615939732) (lf 43435743043599) (lf 2007283) (lf 15436529766)) (node (lf 4094009387) (lf 7852433491) (lf 3457297) (lf 4094009387)) (node (lf 12416639129) (lf 12987084341976316444704) (lf 3244381) (lf 12416639129))) (node (node (lf 82209907429036952849072136) (lf 5436416071) (lf 62129722712109) (lf 1245285)) (node (lf 53330676293649) (lf 999912930287337614) (lf 66527500640313) (lf 113262583201856)) (node (lf 35737416605713) (lf 729159) (lf 3211559) (lf 35737416605713)) (node (lf 103916399648939) (lf 1013431976446263456) (lf 3506535) (lf 103916399648939)))) (node (node (node (lf 13355786375) (lf 12953559197) (lf 135805324288167) (lf 3473779)) (node (lf 117108525703317) (lf 5302214667) (lf 132506990739664) (lf 1490979)) (node (lf 161630893957154) (lf 114912858316945) (lf 15906611389) (lf 136353267253326)) (node (lf 12550824083) (lf 6241804315) (lf 3227973) (lf 12550824083))) (node (node (lf 10403029131) (lf 106115490054320) (lf 66528037642313) (lf 3441023)) (node (lf 102814874558603) (lf 14027432139) (lf 1108019665061036210) (lf 1425509)) (node (lf 58827831861259) (lf 8855446076609772716176) (lf 3187075) (lf 133056611369066)) (node (lf 1098981675520901268) (lf 15101305045) (lf 3359063) (lf 1098981675520901268))) (node (node (lf 5301723147) (lf 56630151028807) (lf 1630362445917470762) (lf 131951059927056)) (node (lf 270351) (lf 1504245711217672206) (lf 2007253) (lf 16644489336)) (node (lf 7315267629) (lf 7852499029) (lf 3359007) (lf 7315267629)) (node (lf 136901614297241) (lf 123710025212113) (lf 3440993) (lf 136901614297241))) (node (node (lf 114910844559503) (lf 7047094345) (lf 132507057873101) (lf 16241590386)) (node (lf 106113677893777) (lf 53331750412361) (lf 13872528070709319761976) (lf 128655746220096)) (node (lf 62126769446929) (lf 6510288981) (lf 3162419) (lf 62126769446929)) (node (lf 103366643826858) (lf 106993846205060452603936802) (lf 3391851) (lf 103366643826858)))) (node (node (node (lf 1122313) (lf 35738221944865) (lf 135805189808295) (lf 3309941)) (node (lf 972878685320454292) (lf 129206509478091) (lf 1990771) (lf 15033172003)) (node (lf 127005875298439) (lf 132506252353743) (lf 15839494332) (lf 131956428636256)) (node (lf 133602945163411) (lf 190221686292506) (lf 3162439) (lf 133602945163411))) (node (node (lf 13624270987) (lf 581699) (lf 136905372803303) (lf 10201726992)) (node (lf 51131384602653) (lf 15906513101) (lf 2007157) (lf 16241770610)) (node (lf 129205167055019) (lf 7718215763) (lf 3326211) (lf 136355683172466)) (node (lf 101167352135846) (lf 15101304989) (lf 3490135) (lf 101167352135846))) (node (node (lf 96216999387271) (lf 127007486189767) (lf 130307900334251) (lf 1245219)) (node (lf 2214830097) (lf 122609573945487) (lf 16577880295) (lf 123157785346106)) (node (lf 97318524477583) (lf 14832836821) (lf 3490079) (lf 97318524477583)) (node (lf 136902151184537) (lf 123710025113761) (lf 3162467) (lf 136902151184537))) (node (node (lf 7674638256168252850316) (lf 13490512009) (lf 1974385) (lf 12215091228)) (node (lf 123705863905425) (lf 62127843434513) (lf 136905775456441) (lf 13825065027)) (node (lf 132503030849681) (lf 8120901705) (lf 3391803) (lf 132503030849681)) (node (lf 1548349) (lf 15705358563) (lf 3178861) (lf 1548349)))) (node (node (node (lf 109960827576454) (lf 11806492703664571351072) (lf 1108013067185733798) (lf 3424633)) (node (lf 1269787) (lf 1679437) (lf 1666395641519816754) (lf 16241279011)) (node (lf 3288670247) (lf 123709085556881) (lf 2015454) (lf 16107044965)) (node (lf 1466517) (lf 6510321749) (lf 3359055) (lf 1466517))) (node (node (lf 42333143965709) (lf 630857) (lf 1117024664621465800) (lf 12214992912)) (node (lf 121506840682651) (lf 8707854109071898132620) (lf 16712114419) (lf 1491011)) (node (lf 128655344124075) (lf 16242073746) (lf 3547567) (lf 128655344124075)) (node (lf 135252212596902) (lf 15101321423) (lf 3473755) (lf 135252212596902))) (node (node (lf 113811198697607) (lf 113263121064070) (lf 129758144315562) (lf 12886147136)) (node (lf 6509830161) (lf 999913480378728646) (lf 2039929) (lf 131953878499386)) (node (lf 96768768688270) (lf 14832803989) (lf 3227941) (lf 96768768688270)) (node (lf 32439015923739) (lf 123709622460577) (lf 3359079) (lf 32439015923739))) (node (node (lf 14161240211) (lf 15638143177) (lf 13577380161132188991568) (lf 123155772080156)) (node (lf 1008894837687255184) (lf 53331750363153) (lf 1121531563521933528) (lf 16241279043)) (node (lf 131953275027600) (lf 123709622493337) (lf 3375425) (lf 131953275027600)) (node (lf 12953559227) (lf 860261) (lf 3375473) (lf 12953559227))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ce631e816f0d4d 0x101a39dc2f30591 0x102239ec237047a 0x92239fc1030212) (w 0x9c4171474184f2 0x18ac2ef474385ce 0x153e315854e8e8b 0x109438d47478afe)) (q (w 0x18ac2bf47498e26 0x1d363a382208e97 0x187a2c3c53f0b0d 0x16062c0874f8c42) (w 0x1d4630f86210c01 0x10623a9c0ab0dad 0x18842e7475587ea 0x13b41e587578c3e))) (q (q (w 0x1d6e07083ca8eb3 0x17323aec42509d1 0x18a428d475f8a9e 0x18ac31445418a82) (w 0x146c3b1c5cd0ec3 0x18723b3c3cb0ecb 0x10943ae84070e8a 0x1c9c181864a8ed3)) (q (w 0x164c2e585608ed7 0x17923b6c2410216 0x1dc6206876f8a76 0x146c3b0c7610c39) (w 0x7040dd47738eba 0x1dde15787408eeb 0x18ac2ff477985ca 0x1dee28d84850c52)))) (q (q (q (w 0xc3e18783150491 0x17e23bec53f0ab1 0x11a42af877f8c36 0x1dfc2c747818216) (w 0x58a3bfc24108d2 0x4440de4783826e 0x1e1e1d186868f0b 0x18d23c4c6330a35)) (q (w 0x15662ac851b0a7e 0x6fa3c5c1fb0d0d 0x34a3c6c40d021a 0x1e46070878f8156) (w 0x191a3bcc77905cd 0x1d9a3c9c0e101ba 0x139c242479586ea 0x17fc11183cb0f2f))) (q (q (w 0x2a3ccc57f0b9a 0xc64172479b8332 0x156c311856e8f3b 0x11122b7c10b030e) (w 0x1ba23cfc2750822 0x123a3d0c0eb01da 0x186c2c747a388da 0x1e9e089841a8f4b)) (q (w 0x1af437684d5086e 0x1ea637a86f10d4e 0x1b423d5c46d08b5 0xf9a3d6c20f0412) (w 0x10f427f47af862e 0x1ece10481f08f63 0x16143dac5d30ba1 0x1ee630285a48f6f))))) (q (q (q (q (w 0x1eee28d82cd0c62 0x19923dec32307cd 0x169a3dfc65f0a56 0x18ac2dc45a78ba6) (w 0x15e23e0c5cd0b73 0x189c2bb47c38a7a 0x1f0e3e185c08aef 0x1f16368852b0dad)) (q (w 0xebc3e3c3110491 0x1f261f183e70766 0xf923e5c62f0a35 0xdfc12483b30616) (w 0x1f361df87c9070a 0x1f3e1d983af0491 0x13b23e8c30b0491 0x18842d947d38b02))) (q (q (w 0x1f5631585ae8b67 0x1b3a3ebc113037d 0x155a3ecc6c306ea 0x1f34360453d8a7a) (w 0x1f6e2c582408aaf 0x14e608585390ac5 0x140a2b1c4d90a3d 0xe40f747dd897e)) (q (w 0x1edc11047df83e2 0x1f8609b845e8f6f 0x12ba3f1c175045d 0xfd422e47e5897e) (w 0x1fa61df851e8fcf 0x16c43f5c6270b75 0x92418e83e08b63 0x1414265843d0f9e)))) (q (q (q (w 0x12fc27f47ed8a06 0x1bd23f8c4d10fdf 0x1c6a3f9c5210a52 0x1bd23fac5210a4e) (w 0x1c6a3fbc6e90a46 0x1fde3fb852b0a4a 0x6e23fcc76f0b69 0x58a3fdc113033a)) (q (w 0xce439447fd8226 0x8843a586288fff 0x7ec341474b8a36 0x7ec37048018db6) (w 0xce437948038d12 0x201e212840a900b 0x19fa404c3ed0e29 0x4d40af480b8146))) (q (q (w 0x9ec222480d80ba 0x18ca407c4930922 0x148c39a46338ba6 0x7ba408c7f50e2e) (w 0x20560ff88138312 0x125240bc1930375 0x180a40cc27904fe 0xdd435c481b8a76)) (q (w 0x914123832e903b 0x17b631585ec903f 0xa72410c6210c19 0x208e17282e7055e) (w 0x7c2304c62b0c11 0x14b2412c19b0346 0xc2ad88278c46 0x189c30548298216)))))) (q (q (q (q (q (w 0x182c31385e09057 0x182e140801e8bc3 0x14b6297852d0005 0xb9c171827104c1) (w 0x20b60a181628a5f 0x15ea417c3130491 0xec230453f8a7e 0xdc230457b8072)) (q (w 0x11b422e4831806a 0x14ee29d85829067 0x57a2c1c4b70a21 0x14ec3014835826e) (w 0x20de0fb85148a77 0x11b42884839896e 0x134c26883f89077 0x136426d83f8907b))) (q (q (w 0x2106270849c907f 0x1442421c6050be5 0x17ba422c5170356 0x12dc28945ef8c4e) (w 0x14540ce84b2908f 0x212e18982e49093 0x145a426c48b08e9 0x21460fb884f88c6)) (q (w 0x113430686210be1 0x10e424745f1893a 0x166e311859a8c1b 0x1452429c31707c1) (w 0x59424148558406 0x216612b841890af 0x92242dc6210bc5 0x1114247485d86ae)))) (q (q (q (w 0x21861ac824890bf 0x1bba431c3830491 0xfb4377486588be 0x110c27f48678dda) (w 0x21ae09c816290d3 0x1f42436c84308a1 0xc5c16f486f8622 0x21ce0b2823490e3)) (q (w 0x21d611a81a30465 0x162a300c6010909 0x162e1208003104e 0xf8a413c3230491) (w 0xf8a43bc3e7056a 0x144243cc3e504f2 0x1edc1e3487b86b2 0x21f618183ca8f6f))) (q (q (w 0x12b243fc5d30c0d 0x13443ee488186ba 0x221620a83f89107 0x15420c5c18b0375) (w 0x1d8427646278c4e 0x1d941e348878a36 0x222e3f5862c9113 0x162a446c51b072a)) (q (w 0x107a447c289051e 0x140a448c27b04e2 0x1f4c10f48938346 0x77c25147d38a4a) (w 0x12dc27441df88a6 0xefc43848958846 0x225e21b849490e3 0xe622ddc6270b75))))) (q (q (q (q (w 0x1e942d642c5858a 0x162a313c3050482 0x18c428d47a58666 0x179444cc6050c63) (w 0x226e26985008bcb 0x22761c2837f0491 0x209a431c37d10c5 0x28c1cc4827863a)) (q (w 0x18142df489f851a 0x17ce22983950be6 0x22860d081ab03dd 0x1d7e069875f0795) (w 0x228e01d803305c5 0x22961cb87c1078d 0xa5429b857d0b39 0x21fc2e8459d8006))) (q (q (w 0x109c17e847e90ff 0x22a60c684ae914f 0x8c2264c4c90959 0x22642d248ab841a) (w 0x1ad2457c2cf115b 0x22c617482f7092a 0x1ad2459c19b0a05 0x22de29088b588da)) (q (w 0x22e60e8820f0461 0xf2a45dc2f308fd 0xfcc20348bd85de 0x18b428d48bf8bb6) (w 0x146c31985b68c5b 0x23060e888aa8c67 0x35407086590d4e 0x231610486749187)))) (q (q (q (w 0x232628a88c78746 0x1314465c18d0961 0x23261ce88c8919b 0x1a8a2cac5950481) (w 0x179420348cd919a 0x1f3607c87cc8bcb 0x13fa467c4d10a3d 0x136435148d1890e)) (q (w 0x180a46ac8cd11a7 0x16da301c47f1132 0x4ec3cd48998ba6 0x235e469851e8277) (w 0x18d246cc0f707cd 0x146c0f288db8a7e 0x1d743a8847e91bb 0x1d4635886b5084a))) (q (q (w 0xb7a46fc0a30ce9 0xf12009c2e30026 0xbcc3a848e18eca 0x3e411847518d6a) (w 0xb7c009826091c7 0x239e13082e091cb 0x23a601a813b0279 0x2354475c4710491)) (q (w 0x23b61aa886891ab 0xf82477c0df0c79 0x23b2478c2bb056e 0x1962476c24910c6) (w 0x120439c88f381ee 0x172c30b48f58bfe 0xbe412084bb0b26 0x1874453847f09d2))))))) (q (q (q (q (q (q (w 0x150421285270bfe 0xd5443486b9103a 0x11c4124834106a2 0x125c35786a90a4e) (w 0x1ad435888d508c6 0x23de2128406914f 0x22c41f480f70c79 0x22c61df86ab05d2)) (q (w 0x23e623f848102ca 0x22c41f4822902f9 0x18ac2cf82c905d2 0x196444788f90bfe) (w 0x1454319836b06ee 0xd4c35c843f084a 0x23b41a0835106aa 0x1a3435484710492))) (q (q (w 0x235419884630d5e 0xefc35582530d6a 0x1ac428f88a70d5a 0x1ae423888ec82fb) (w 0x229c356817d116e 0x18cc1b5417d91aa 0x5f6236817c887f 0x1452453c4c31151)) (q (w 0xd441a988a99126 0x22c623884bf0492 0x23522c7c58f0481 0x5412f48ed9162) (w 0x23ee20c88f98836 0x106247ec25d0841 0x2ac0f148ff888e 0x118409d812b0d4a)))) (q (q (q (w 0x7dc1fa82d904ba 0xbcc211847e8277 0x145409d86ab11f6 0x23ac1aa8353095e) (w 0x18ac2e985ff0af2 0x20741b585af0b6e 0x235419884630a3e 0x23b447f824b0d6a)) (q (w 0x23ea09dc17d07ea 0x147c1df82d9888e 0x1ab40be83f511da 0x10dc27f413b8276) (w 0x4ee236813a82fb 0x4ec45b88b10d71 0x144209dc8d311aa 0x73c0de45b7897e))) (q (q (w 0x1ab43e785b69163 0xa5c47248d58a4e 0x109c2e588be91db 0xa3c00187a50a6a) (w 0x167c2d7873b06d6 0x17342e9862b0bce 0xbcc12983c50ba2 0x232e26188ca917f)) (q (w 0xe62480c3eb080d 0xd447349038156 0x22fc09e86ab000a 0xdb422f86ad03ce) (w 0xe7415882b50766 0x16dc28984b110d2 0x1a3435488d5097e 0x4ec22484970d5e))))) (q (q (q (q (w 0x1ad4124829f0d62 0x239e2c98240917f 0x1d8628d876109dd 0x12dc482c3eb0959) (w 0x18742f1875d080e 0x18a4317862b0c42 0x18022f1c4250a42 0x187c2348621029e)) (q (w 0x188c27487510bee 0xfcc25685d7096e 0x1abc34686a907d6 0x10942908449092e) (w 0x11a635a82f30d62 0xf142ebc39d0a21 0x177c25b862b0b9a 0x109429084070ed2))) (q (q (w 0x177e35a82f30d62 0x1d74300c39d0b05 0x14842e6861d078a 0x94c23485de8c3f) (w 0x53c3bf44698d56 0x18863ab84e88bbf 0x18f4258805911d1 0xba418184b705c2)) (q (w 0x92c30e861f0eba 0x148431485e30c56 0x148414b851b08be 0xa7c358881d08d2) (w 0x146a234c6b90d6a 0x17922f1c5210bc6 0x164c2e585db07e6 0x178c1bb83710482)))) (q (q (q (w 0x1ab41df86ab04a6 0x1abc34686a908d2 0x148414f8449092e 0x1ac435a86b9084a) (w 0x4ec12488bf0a3e 0x1034091843488d3 0x6742894123880e 0x164e09d84bf0962)) (q (w 0x2ac05188c50d49 0x10ac199888e8bc7 0x16bc20382c906d6 0x174c31585e70b3e) (w 0x148c1e285d10b9a 0x6ec351459f84a6 0x1a9c07387d30382 0x83c25b84a903ee))) (q (q (w 0xe8c33a85110a2e 0x18f41f5881d0b3e 0xc84355845b0d5a 0xc341578827056a) (w 0x164c35c885f05d2 0x4ec357868d0d52 0x39e23482490d62 0x1694302855501a5)) (q (w 0x12a602682cd08d3 0x146a2c9c5d30b81 0x23c1b1459f91b6 0x116c01e829a8b4b) (w 0x167c0f045af88ba 0x17061d785108b3f 0x1343dd45d1898a 0x39e46680e68bcb)))))) (q (q (q (q (q (w 0x187e28d87630791 0xe5a2f2c2530bc9 0x39a314c51b1116 0x1f3c28840e791a6) (w 0x18be12982c88c57 0x4f23a8c2530e75 0xefc429475783ce 0x207421184e88ec7)) (q (w 0x147a3b4c6b911f6 0xba41e5477f89ae 0xfd426b84c88f77 0x1d5c28b47d381ce) (w 0x1f9c26b84b5007a 0x116c3e982490562 0x39e073813b07ea 0x1ae23abc437091d))) (q (q (w 0x43420447d3897e 0x222e02680d290a7 0x78c35248bf8146 0x235429086b8918b) (w 0x2356026863c919b 0x4ca0bec4d302f9 0x14843ae4133820a 0x10ce1ff84328ebb)) (q (w 0x1d6a25dc4030975 0x8e414a475b8a56 0x10d61ff8434852b 0x61a25ec4030979) (w 0x41c0c24187820e 0x43e081810e830b 0x4c2235c40108d5 0x8dc12a4131820a)))) (q (q (q (w 0xfc608483f084ab 0xfca1f7c10907dd 0xefc3e443f38212 0x21f6293887c8f93) (w 0x1fea2b7c1070add 0x8e42ce4225844a 0x1fee11c888e8b3b 0x1e923dbc52b0f6d)) (q (w 0x14943cc47a58476 0x14d629a80028f33 0xa29bc5370005 0x14cc00145318a62) (w 0x14ce2ad810a8007 0x42a2adc55d0215 0x1584085455d8abe 0x157e2c682408217))) (q (q (w 0x146a120c5910481 0x18142a3451b8c6a 0x152e2e9854a8a8f 0x165a2a6c5890a99) (w 0x188c2a145618c46 0x159631185648a87 0x157a2adc6250ab5 0x186c309455f8c4a)) (q (w 0x14c630d85308b13 0x163a2aec61b0ab9 0x17f42ec458d8c36 0xe2fe80028b1f) (w 0x14d2120c5fd0481 0x172c47345358b96 0x15d62be85748b23 0xfc229bc57d0a6d))))) (q (q (q (q (w 0x8f41f743f1847a 0xfce11e83f287df 0xfba1f8c3fd07e1 0xff41f943ef87fa) (w 0x15f615b884c87e7 0x101a112c4db0449 0xd5431545978ff2 0x172e073813b0492)) (q (w 0x174e1bb83710b21 0x34416745d986d6 0x18c43f587b90736 0x6fc35145fd8c5a) (w 0xcf400380810236 0x172c12380e70237 0x172c253862a8b97 0x1dfc253c0e70276))) (q (q (w 0x4640d381ba8b97 0x20412f84af0842 0xa6c123833d000e 0x116c01e85cb077e) (w 0x129c1fa87e709ae 0x18ba12fc13b01ce 0x1fac2d044a7851a 0x18160fd821e8b97)) (q (w 0x2232309c7eb0c59 0xaec249461b851a 0x1ad4239862a8c47 0x20425746258a42) (w 0x11cc42f462f867a 0x1f9e01c81408c6b 0x34a3fcc5410afd 0x2236026884d8b76)))) (q (q (q (w 0xadc18e88cd0d69 0x233607c8658911f 0x236e29086350d69 0x12d2440c3531101) (w 0x13221aac4af06aa 0x94c14685fd0662 0x1ae445886588993 0x102c27486a3021a)) (q (w 0x13c3d2826d04de 0x12b425382cf096e 0xcc430e87b90ede 0xa7c2fe85410c62) (w 0x1a3435784c90492 0x94c146851d07ee 0x235c35883bf0d56 0x782264c25f0d66))) (q (q (w 0x178c352839b0f86 0x1a9c28a81f70406 0x22cc35c48b18a4a 0x12b419883511162) (w 0x22041aa8183098a 0xa3428e83f70492 0x1acc46b83bf0d56 0x236a458c4c904be)) (q (w 0x11a416748db89be 0x12b446d87d291cf 0x235c12f851d07ee 0x46c26488b1111e) (w 0x235c28e88b1048e 0xb7c01b829c8237 0x1dfc08d44c985ca 0x934156858a8fa7)))))))) (q (q (q (q (q (q (q (w 0x11342298395004a 0x210c2c982cb0592 0x1abc31887890f72 0x22c6146868d0d52) (w 0x120a46dc4750b81 0x23a617483190e72 0x162a483c4c102f9 0x23541654909849a)) (q (w 0x242e174832911ab 0xe6c22683311209 0x18b43f585ef120b 0x14542e085e308c6) (w 0x46c26b87cf098a 0xefc355828d0492 0x170612f86b30fa6 0xc7c486c0f107c9))) (q (q (w 0x1fe4111490f876a 0x244e2bf82209223 0x13ba48ac1250add 0x59421182230b02) (w 0x8c22c0c493091e 0x11a4165491783a2 0x24662f1804d08d3 0x11a602682f708d1)) (q (w 0x15fc2dc85ed1209 0x118c0fb850b043e 0x241602480d28bdb 0x2356174831f11a9) (w 0x78c1a2812d0ed9 0xe641cd8129085e 0x178c44384e90d4a 0x145c25b81f70406)))) (q (q (q (w 0x1a3435486af0c56 0x1ae414683b3053e 0x187431687eb0aee 0xefc35585c10a82) (w 0x246e12f86b30fa6 0x118c22683eb05b1 0x135c1b6891b05b3 0x18b42f7828d0236)) (q (w 0x1acc3e983bf0d56 0x123a48dc6b504be 0x246c239862b112a 0xecc46683e906da) (w 0x23542a0861d0d72 0x1acc14687890b4e 0x1f4c1df86ab04be 0x119c226491b8b82))) (q (q (w 0x23ec2c883eb0216 0x70c211842f068a 0x221c27483990736 0x18ac28b84b70bc6) (w 0x135c34686a90d5e 0xa341d9829f0236 0x18b42f787eb0d72 0x1aac2e085410c3a)) (q (w 0x97c35987d3077e 0xb6448ec91b0d4e 0xa3408d84d706da 0xefc355862d0bde) (w 0x1ad412f87d30d66 0x178c1b2839a85b3 0x18b43f58517123a 0x1acc14683b30d6a))))) (q (q (q (q (w 0x1f4c1df86ab04be 0x108c47a491d8b82 0x118c22683eb11f6 0x1ad416c83e9123a) (w 0x15041d9811b09ae 0x169c46a862d0bde 0x97c359828d0f12 0x17043e983bf0d56)) (q (w 0x131c31542d99236 0xb662e082d908e6 0xfa4315c3870cb1 0xecc16c85b7056e) (w 0x17b435348d58b82 0xf5428181c1044e 0x14542f188d501aa 0xa3416c84bf0b6e))) (q (q (w 0xecc3e983bf0d56 0x46c26b825f0d66 0x60c3ba42278b82 0x1706101851685b3) (w 0x17b6239817b0925 0x24623bac37d120d 0xba4194863d01ae 0x196444e80f907d2)) (q (w 0x1f4c1df86ab051a 0x1a9c10786750d66 0x236c3ba86b90a4a 0x13141d7851504be) (w 0x97e08d82270492 0x89c12f84c70c49 0xe1c07c83e88c4b 0x223c29486a70cb2)))) (q (q (q (w 0x1ae43e7822704be 0x11cc24747758c4a 0x1dd435a87d3886e 0x223c08d86250d72) (w 0xe5208dc22704be 0x28c31442278b96 0xce433a839d04bf 0x46c35b82490762)) (q (w 0x189619c825e8b97 0x179a3bac4d30a3d 0x101c1ca85e78b26 0x87a447c28d04a6) (w 0x98417248d58ff2 0xa7447ac037000a 0x196248cc8e5120f 0x92c2ec491b81da))) (q (q (w 0xfac1f788ff0bb6 0x1e244158899093a 0xcb22ecc4050c5a 0xce4314491d91e6) (w 0x19d41b080c6923f 0x27c2f180a30a2a 0x8cc23188569243 0xdaa42bc2030a2e)) (q (w 0x34c16387fb06ee 0xe6c3c488990a7a 0x120a491c62d0fd6 0x1a8c23181cb10e6) (w 0x1a940f1812b08be 0x364353865910ae 0x9341b540b7816e 0xeb42e3858d06ee)))))) (q (q (q (q (q (w 0xa1c49180b70512 0x15dc3f588990736 0x150431687890bfe 0xfa41748921123e) (w 0xf0c34686a90d5e 0x248a05bc3390682 0x215e48d86750146 0xefc35580b701aa)) (q (w 0xd0434686af0a3e 0x1ad435c85cb0492 0x2de08d86b70672 0x92c439c8ff0d61) (w 0xa3445885fd07da 0xefc17486ab0672 0x9241a083e307d2 0xfec35986b70b96))) (q (q (w 0x215a05bc0b70236 0x147c1df86ab0672 0x1a3435780b701aa 0x1adc35c82490682) (w 0x214447440b78236 0x15042bf85ff0442 0x172c48e83190e72 0x1ad446686a701aa)) (q (w 0x2dc28e83e107c6 0x118c23f40b78b96 0x4400548518a22 0x24760c181ba91d3) (w 0x924492c37f0cb1 0x9343fd40b7816e 0x19d406b8922924f 0x1a343578921041e)))) (q (q (q (w 0x1aac19c82490682 0xfa43b183290c7a 0x245c08d86b70b96 0x248449149298cb2) (w 0x9241a0868d0d5e 0x17aa495c3390d56 0x374495492d8a6e 0xca431e89290d4e)) (q (w 0x1ae42e5876307d2 0x249405b811b0d6e 0x11b42d749298492 0x1a3435788569257) (w 0x136c28f485781aa 0x1aac19c8856925f 0x172c12483410ec6 0x16d242bc11b0d6e))) (q (q (w 0xfb41b5844d1086 0x24c619c828d04a6 0x2dc494892510ad 0x21ca05bc6b90492) (w 0x222a42bc24b04a6 0x1ee448548738ab2 0xca431e888b0aaa 0x24a6050888a9217)) (q (w 0x180a499c3eb10ad 0x68c28a460388c6 0x24de26588a8926b 0x92405b837d0b96) (w 0x24e626a86a28b97 0x144205bc0b70b96 0x23ea2e5c4cb08ea 0x14ec242493b886e))))) (q (q (q (q (w 0x94c203453b8446 0x127449982cc927b 0x1f2c3c488210b4e 0xc7431e804d0b06) (w 0xfa4174831f056e 0x1aac05b83390f9e 0x18f2499c11b0d6e 0x6ac28b48bf917e)) (q (w 0x250615b8844927f 0xe941cb4943816e 0x28c31689230fd6 0xce41d2c91b0cea) (w 0x1aac491c68d0d5e 0x35408d86b70d72 0x250c1f049339266 0x2dc499851d0766))) (q (q (w 0x2516211848e9267 0x1f2c2d9885706d5 0x46c238847307f6 0x46c35b8339016e) (w 0x215e05b83b3108a 0x215c28e894107c9 0xdb435580b70766 0x943d248579266)) (q (w 0xa3445884530596 0x17bc179868d0d5e 0x22c63c485a70c5a 0xdaa4a3c2b108b5) (w 0xfac25683311212 0x1a94228844d025e 0xd3c2eb88c908c6 0x1a3435486af0742)))) (q (q (q (w 0x11aa2ebc28d096e 0x2426229844d0296 0x12b42c683eb0bf2 0xcc419982ef05d6) (w 0x1ed42eb8395078a 0x1e242d987eb0bde 0x1abc14687cb0c5a 0x175e25b84770d52)) (q (w 0x83435380e50f6d 0x7dc249867502ca 0x144428982b50776 0xad442f47b788e6) (w 0xe7446385169293 0xe6c0148536918f 0xf124a5c28d08a2 0x1ed41b583950586))) (q (q (w 0x18b43c485b30fd6 0xbcc470494d8f96 0x13a4094843291c3 0xfb424c8433910e) (w 0x17e448487cb0e9e 0xcdc2af858d0bd2 0x18b42f7828d0c36 0xa341f6844c8bf3)) (q (w 0x2426231846d0d66 0x253e1dc83bb0491 0x12dc33a82110a25 0x108c35384e901ca) (w 0x18f4249848f02f2 0x1d3c1e282e905ea 0x1e243e588890f6a 0x21ee1ab887a92a3))))))) (q (q (q (q (q (q (w 0xe6a0efc1df0735 0xbac2fc49538156 0x12722fcc3c505de 0x5a43b649558672) (w 0x11fc2418431085e 0xe84318881b05e6 0x1ce43cc4431873e 0x196407580e90d4e)) (q (w 0x3541e483a30cea 0x1ae41ba88e092af 0x1a9c107823292b3 0x118c241843102ca) (w 0x255c318881b108a 0xbcc2a087890f6a 0x25641d18675073a 0x1abc354868d0d72))) (q (q (w 0x254623689508863 0x20744a885f90d65 0x1aa435787890f6a 0x17e621886b50d72) (w 0x1aca4a8c1a103e1 0x1aa4231846d1296 0x9342ca88450d1a 0x164c2f7833906d6)) (q (w 0x1abc3c4862d1132 0xe7c1d0839d0d52 0x207421886b50bf2 0x17e612185ae8863) (w 0x252e13a8271091d 0x255e249827b0921 0x12524adc2230d4d 0x8c167495d82f2)))) (q (q (q (w 0x1f6c3fd852d0732 0x169c3da83c505d6 0xccc31687890fd6 0x1ac44afc253129a) (w 0x22d64ac88b492c3 0xa417782eb0f49 0x1ed41cc8451078a 0x18b43c487eb0bde)) (q (w 0x118c45a86b3051a 0x20744a6868d0d5e 0x257c1fa86b0916b 0x39c12182650b5e) (w 0xb0434686a90d5e 0x25664a683310d6e 0xb3c229825307e1 0x176c29680230052))) (q (q (w 0xbbc17585910fb6 0x169c3da8399078a 0x18b43c487eb0bde 0x22d44ac86b3051a) (w 0x1aa4357894d0666 0xa640e84310d1a 0x116a1e2c7550d65 0x12ec27448b587ea)) (q (w 0xdac1c6873a92b3 0xfc445883c48e77 0x176c35b86b109ae 0x94c35486af0b22) (w 0x90430a89590846 0x169c39d824b049a 0x1f2c3c485b30e9e 0xe7c1d086a90d5e))))) (q (q (q (q (w 0x9942eb8768878b 0xfac1f885db0b22 0x11b4359828d089a 0xb0435486af08c6) (w 0x1adc26b839f0742 0x20741e286b50d62 0x1d3c35c84310052 0xfc631685ef0f96)) (q (w 0xfc42ebc2110a2d 0xa41d18675073a 0x11b422886b287e3 0x7dc462476988c6) (w 0x943b48517118e 0xb2416782ef0f4a 0x169c1b5838d071e 0x1e2429f85b30bde))) (q (q (w 0x94c28d87cb0c5a 0x1abc1e286b507e2 0xe841ce86b90d1a 0xa640e84310052) (w 0xb221c7c4c7095d 0x14da1e2c2a70546 0xfc616682c9004e 0x10ca218c0ef0465)) (q (w 0x1a9a219c55f0bd2 0x17a606a80e51156 0x177a3b4c3310959 0x109423f8485055a) (w 0xab4151844c8bbf 0x2316284848e9163 0x257e21082750835 0x7c24b1c20303e5)))) (q (q (q (w 0x101a286c4b10a1a 0xac42d74945928a 0x7ca45ac3f5116a 0x1e8a4b2c1f5033a) (w 0x7ca4b3c27904fe 0x2240414969815e 0x25b641383e492d7 0x19624b7c28d12a5)) (q (w 0xa3c3d24971870a 0xe641cb89738512 0x215c1ea893292eb 0x24ce129836a90af) (w 0x1ac43aac4d70ea9 0xb3414682530d66 0x9c431e804d0596 0x25de174832504f6))) (q (q (w 0x25e611881a90139 0x250e43c894307c9 0xe741db86250ce9 0x1adc01486ad1286) (w 0x25ee23988449287 0x1adc01489230d59 0x248e4a180d50d72 0x1e8c2d7843907f1)) (q (w 0x9fc20c494388da 0x92c12983e90d62 0xa3430d85fd073a 0xc8c4a186b307f6) (w 0xb0442b82430a3a 0xa435689230672 0x21d439c497d8d6e 0xba4192848302ca)))))) (q (q (q (q (q (w 0x1ce642283e908c6 0xe741db88df072d 0x164c40d89710e72 0x25f435a87890c62) (w 0x248c19c82c110ae 0x1ce635b80290d5a 0xce439c80d50749 0x1ae434686af0d6e)) (q (w 0x25d21d2c0290d5a 0xe741db86750146 0x215e26385128e73 0x46a46fc9770235) (w 0xa435683a512e2 0x248c39c83e89247 0x18c43f587b911be 0x99434686af0c5a))) (q (q (w 0xa435683a50236 0x2540cf850c874b 0x1400380b1067a 0x91400e828504c6) (w 0x3dc45f867484c7 0x1e2429e865901da 0xa435683a501aa 0x221c41c821e8053)) (q (w 0x15742b48132874b 0x15a600a81188a1b 0x106239cc4730a21 0x6f22b4c41b0ad2) (w 0x116a41cc1bf0336 0x9cc47d48bf88de 0xe0412448df8832 0x25de32c89238712)))) (q (q (q (w 0x1d061ab82b50e81 0x13fa4bec4cd1075 0x23ac28b497f899a 0x196410783890702) (w 0xf2c35380db0cea 0xbcc3c487b50eb6 0x237a475c36d0052 0x21424c0c4d3086e)) (q (w 0x1402428c42309f2 0x14524c1c4cd0392 0x261e2668985840e 0x26263e588210939) (w 0x5f24c5c1c90a05 0x84428a498d899a 0x26461b787fa931f 0x91c05b499386e6))) (q (q (w 0xfe422d40b7848a 0x265e2668510932b 0x266628181d50cb1 0xa44cdc939099a) (w 0x267e41387a2933b 0x1654352812f0a6d 0x1abc1d0839f118e 0x118c229868d0d52)) (q (w 0xcdc3fd49a1889a 0x269610885189347 0xe741d184630cea 0x17fc17988e108fe) (w 0x13e421b85410d6a 0xa44ce836d0846 0x23841ce88ea934f 0x25f2475c99d06da))))) (q (q (q (q (w 0x23ac35a87a30e82 0x23ae4d3899d0052 0x269c47583fb11bd 0x267401482c109a6) (w 0xce449948eb8d5a 0x269e3c4889912fb 0x1adc1b688eb0d62 0x2674014862b133a)) (q (w 0x26761fa88de91d7 0x262e26884c31315 0x10ec09d88b50b6d 0x145410886748277) (w 0x144a4d4c39d0746 0x1ed41e549ab88c6 0x214433a86070bd2 0x10dc35a821105e6))) (q (q (w 0x258227ec36d09fa 0x1abc073899d04ca 0x1344160868d0d52 0x2534198802911d6) (w 0x12c22f4c36d0d5a 0x101a303c4c30322 0x12bc2da83eb0ede 0xcf4129808106d6)) (q (w 0x39c358833106a2 0xb04211827f0276 0x39e25f836d09a2 0x17a42d388990e75) (w 0x94c1b686ad0f12 0x1344073899d0d62 0x4ee16088eb0052 0x4ec1ce883b0d69)))) (q (q (q (w 0xa425f80e70bd2 0x1edc35a40e791d6 0x12fc1b686ad11c2 0xa44bb88eb0052) (w 0x13f40d185008277 0x134409d839d0a2a 0xa447584bf0d5a 0x12b4198843e8277)) (q (w 0x4ec35883f704a6 0x13441b684bf01ce 0x186a073c02911d6 0x4ee35983f70ed2) (w 0x17fc23f81a31355 0x140c35682f30a82 0x39c25f84ff0846 0x13f601488eb09a2))) (q (q (w 0x13f435a84370275 0x134407384bf09fe 0x144a09dc02911d6 0x1cee23685e98346) (w 0x16de12484730b6d 0x13f435a873b0275 0x134407384bf0a06 0x24d209dc02911d6)) (q (w 0x12fc281813b073a 0xa447584d101ce 0x4ee31784ac81cf 0x216c129840707d6) (w 0x1ac421180b70f96 0xe0c25f84ff0876 0x23ac073811b09a2 0xd409e40298052))))))))) (q (q (q (q (q (q (q (q (w 0x164c066839681cf 0xb7c13988e48877 0x1e2421d888889fb 0x8fc12a443b8672) (w 0xac29b859d0b32 0x16661b58395072e 0x101a317c09f01a5 0x1da6125873b87da)) (q (w 0x5c60b8855b0ad9 0x24da2b6c4cb10d1 0x9142b647b78772 0x16402a800a8adb) (w 0x1f6c2cd829490a3 0x166e25e849c852b 0x256a434c4cb0491 0x166a470c1c103ae))) (q (q (w 0x164430a85db07de 0x73c2b448eb8482 0x172c12445698a0a 0x98400780988b97) (w 0x24e649c851e801f 0x211212ac25506d5 0x16624a6c24908e2 0xd417145998672)) (q (w 0xa1c202899492b7 0x22fe14b88be92c3 0x22aa4cac2450779 0x5b429c499d81ea) (w 0x80c0f749ad82d2 0x207421d86b6935f 0xe5221dc6ad1272 0x112419c859912c2)))) (q (q (q (w 0x26722ccc5b90faa 0x3bc118493983a2 0x2676158885c92c3 0x20ba4d8c29905c5) (w 0x90c476482f861a 0x259c43d824891db 0xa1c17349b388da 0x26de0b5856e936b)) (q (w 0x10ea42cc43910b1 0x2a414a443b91ae 0x15c62b8818491af 0x15a628e84370ad1) (w 0xe541cb82a111ad 0x245e06a891691af 0x17341e4861311ad 0x22241b9836f0a82))) (q (q (w 0xa435486af0892 0xa4c2c548d78672 0x164c1e4839505f2 0x1e241b9836f0b9a) (w 0x1abc35988890a82 0x1ad419c868d0d52 0x16642e648d791ae 0x21a42814599878e)) (q (w 0x5941fc88e1117e 0x1e8c2498437087a 0x15fc2e683c905d2 0x11b401486ab0a82) (w 0x16641b68659103a 0xa434686a908da 0x60c25145998d6e 0x185e2c8861691c3))))) (q (q (q (q (w 0x20ac1ca859b0516 0xfb43c4862d0b26 0xdbc32c85690d62 0xdb41ba881d06e6) (w 0x166435983fb1112 0x1abc35b833911ae 0x140a2b4c51d0d52 0x12fc4cc459983aa)) (q (w 0x1474444836d103a 0x230c356843b0ad2 0x9c069443b8d5a 0x13a413784328ad3) (w 0x10ce2e6861d0796 0x23f2461c12f08a5 0x97420f48d7822e 0x3a4063441f822e))) (q (q (w 0x34c32c85e30112 0xa6409e45e38092 0x11b4463845b08ba 0x26e627c89a89333) (w 0x26e420c84550bad 0x134c1d18675073a 0xe74266898e9373 0x254a4ddc3a30cea)) (q (w 0x13a24dec5cd0b72 0x26a43ea84b70c3a 0x10642b0842304aa 0x211413284550fb6) (w 0xe7435486af129a 0x1adc19c839f0742 0x17624dfc6b9080a 0x91447f84550b06)))) (q (q (q (w 0xe7435486af137e 0xce4356843b0742 0x1ae401484490d6e 0x158431982548bb3) (w 0x1aa435788ff8fb6 0xf2a4dfc3390052 0x1a944de89bf05fa 0x10ec1cf83a11192)) (q (w 0xf2a352c3390d5a 0x188617e842f0c42 0x1ae435284b7137e 0xe8416f82871376) (w 0x1adc356843b073e 0x1ad420280290d56 0x231c073845e8d4b 0xd6c31780c481cf))) (q (q (w 0x9240368069126e 0x1240738471065e 0xe8c33a839d05ce 0x1edc12440698d5a) (w 0x99403482af1372 0x1abc26f84d311d6 0x19d41cf83a10d52 0x1124356843b0746)) (q (w 0x1a620280290d56 0x124428862f0bc5 0x1f6c2b0825480db 0x1a8c26d85d881cf) (w 0x253440f806d05ce 0x1aac1d18675073a 0x10143ea80e704ca 0xa421d83a1073e)))))) (q (q (q (q (q (w 0x182403486af0d52 0xce42ea877d0b9a 0x1a9417483cb0d6e 0x92c21f40698d5a) (w 0x1a635b833900d2 0x23ac07388990c21 0x26a425b84a086b7 0x1a8c0e781bb0306)) (q (w 0xf2c2e686090cb2 0x1abc26f835b05fa 0xce41cf83a10d52 0x26a21adc4050892) (w 0x39c310843f896e 0x1aa435785cd0faa 0x1766202839f0742 0x17641e582fd11fd))) (q (q (w 0x1a428e835b0d72 0xa435486af0d6a 0x1ab421d839f0742 0x1a620286b70672) (w 0xe74034846d0bad 0x1ab421d83a30cea 0xe6c054853680d3 0x165403682e1050e)) (q (w 0xba417e863d0496 0x164c1e5887d06d6 0x1e242e6853d1132 0xfe44cc86b50a82) (w 0x1a3435486af00d2 0xe841ce80290d56 0x10ec1d18675073e 0x1a635b83390d5a)))) (q (q (q (w 0x22641e582fd01cd 0x1ad42a087890b9a 0x1b601486a90d5e 0x106c12e89830231) (w 0x46626984370832 0xdac3ea843f0865 0x1abc4bd84c90496 0x1ae423b839d0d52)) (q (w 0xe7c202806d0232 0x1a41fd843b0742 0x1aac35686b70672 0x121c4d2435b8052) (w 0x12dc35184db0832 0x39c125826b09d2 0x173c3ea874f06d6 0x1abc17483cb0b9a))) (q (q (w 0x46435c84050d52 0x133c12440e78d56 0x10e4219c9a90233 0x106412b8432887f) (w 0xd6c28e897b087e 0x1aac202806d01ce 0xe7c1d0839d0052 0x1ab421d83a30cea)) (q (w 0x1a41fd86b70672 0x2684149853680db 0x17bc1b582510b2a 0xfb43c4862d1132) (w 0x1a4359806d0d62 0xe8434686a90d5e 0xce4356843b073e 0x26ec21d40698d6e))))) (q (q (q (q (w 0x1ab4034881d0d5a 0x1b615b824880d3 0x10ec03484c71351 0x11f411140698d5a) (w 0x1d3c2bf83cb09de 0x1e243e585410f6a 0x21f443f848481cf 0xce41cd435b8606)) (q (w 0xb8c21dc2870867 0x11f619c836a887f 0x196407089390d4d 0x1ab447786ad00d2) (w 0x1e6c0f8406980d2 0x175e3e181e28b9f 0x1a22ecc7cf1299 0x1a405b85d912e2))) (q (q (w 0x21bc1df843e8bc7 0xa43558069016e 0x19d405180d30092 0x1f3c1f280d51236) (w 0x1aac05b886f077e 0x146c3be80690052 0x132221fc7890b26 0x178c21f824304e6)) (q (w 0x1a405b886f077e 0x10fe35b80290d56 0x90c13989670991 0x6142ba85948bc7) (w 0x1adc1ce8624830b 0x10fc1f083b70cea 0x1aac1df80b710de 0x1fa205bc0690052)))) (q (q (q (w 0x1aac03480b711a6 0x133428140298052 0x13e4106851280d3 0x145205bc7a308da) (w 0x15d6106843f899a 0x92410682bb0a25 0x18261ab827f09f2 0x74c44d89310d61)) (q (w 0x182424784630a12 0xdb405b86b30aea 0x148c35c852b0d4e 0x21a205bc5270d6a) (w 0x83428b851508e6 0x13342834621887a 0x144a317c1d30c4b 0x1a96106868d899a))) (q (q (w 0x1a9424481d3045d 0x1402357c62f041a 0x1adc26884bf03a6 0x1abc2ba80b70c12) (w 0x148c35c852b0d4e 0x145a05bc5270d6a 0x24c435b479b841a 0x226c28086b109a2)) (q (w 0x9240e986b306b2 0x1e6c231847308da 0xdb413c87410c42 0x148c35c852b0d4e) (w 0x1ede05b85270d6a 0xad4289835d0491 0x9ec2438621041a 0x141c285822e8f87))))))) (q (q (q (q (q (q (w 0x1f0c352848b03a6 0x1a9c35580b70f6e 0x1ad429186b90a56 0x140205bc6ad0a4e) (w 0xe5a352c1d3099a 0x15443f587b78672 0x1f5646686a68f87 0x207e014881d8a52)) (q (w 0xf9c1f283830f9d 0xf6c238851090a3 0x1ac243fc86309f2 0x12a428f84d304a6) (w 0x19d431e80a305ee 0x214406a80f301f6 0x148435c80b70d56 0x231e01485290d4e))) (q (q (w 0xadc28884f30a3d 0x147a464c8630e82 0x207c1f148d3907a 0x148435c88c90f9e) (w 0x12a240fc0290d6a 0x134c05186b104a6 0x354079851f0cea 0xa3411384a691d7)) (q (w 0x14240e9850691df 0xce447786b30b5e 0x134c41e86b70d62 0xf8c1ce851f09a2) (w 0x9ec192863d11d6 0xba4464881f0486 0x14a435c86a7118e 0x2dc35586b50a42)))) (q (q (q (w 0xfb42cb481f8052 0x1ac4359825312fa 0x123c211843710fe 0x218c08d84730d6e) (w 0x5ea2cbc36d0706 0x1254317887f91e6 0x165c1f087cf087a 0x165e05b86ab10a2)) (q (w 0x1f3c317c8cd07c9 0x1ae429286a704fe 0x131c28a48c78052 0x11cc44e86589193) (w 0x215a32cc8c7091e 0x22dc4a184930452 0x15443f5889f0d66 0x19d431e80a31116))) (q (q (w 0x3ec1ce87cf0766 0xf9c1f080d501e6 0x1ae429286a70cb2 0xa405b86ab0b2e) (w 0x24944134597903e 0x129c2d385f48cb3 0x144441d89090d66 0x1aac265817d0d62)) (q (w 0x1adc41383af05d2 0x1e6a08dc3230236 0x242c14686b3116e 0x1a9c07986750146) (w 0x35408d86b90a4a 0x209c1d7865907c6 0x2dc355881f0b2e 0x14fc0f1411b8052))))) (q (q (q (q (w 0x92415d848e8b2f 0xd5c2f186090cb3 0x1ae429586a70aea 0x15d629386b50a46) (w 0x1ae42ba830d12ed 0x1abc29386b50a46 0x149c35386b90d6a 0x46c014852b0a46)) (q (w 0x123c27c85108aeb 0x1ac635a86af88e6 0x18ae2ba862b0d59 0x148435a83170c5d) (w 0x1ae429286a70236 0x15d435680290c56 0x1ad418b85e30f9e 0xa431586b90a42))) (q (q (w 0x18ae2ba86ad0236 0x46c31588cd0f91 0x1252317c5750d5a 0x14a435a843d10fe) (w 0x46c3e4862f0d4e 0xa431583e10f9e 0x1f52317c5750d5a 0x18bc35c87d58a4a)) (q (w 0x46c31587c90052 0x1ad2317c5750d5a 0xa43178317103a 0x1ab408d862b0f92) (w 0xc2c431411b8aea 0x1a9c0e988aa8aeb 0xf3443186b10a52 0xa405b83d307aa)))) (q (q (q (w 0x69c118462b8236 0x1494353820d0a2a 0xf341ea862b0d72 0x2de08d8029016e) (w 0x1ad435286090c41 0x148c29386a70d72 0x2dc1df86ad0a56 0x2de08d851d0052)) (q (w 0x1f5435646099336 0xa430486b90a46 0x12240d385128c43 0x188410682330462) (w 0x148435a85250d4e 0x188601486090d72 0x242c10780d70ce9 0x122c490863d0466))) (q (q (w 0x2dc1f488270652 0x1e6c45b86b3051a 0x149435385210d6a 0x148c35683bf0d56) (w 0x46c01486090d72 0x1ab429286a7119a 0xa430486b90a46 0x35c446889e816f)) (q (w 0x19d4359863d0146 0xf3c1db87a312ba 0x1aac31080b7073a 0x1ab435386b5077e) (w 0x1ae429185250a42 0xa6014811b0c12 0x147a05bc4f50a3d 0x2941cb411b89aa)))))) (q (q (q (q (q (w 0xe8c10486768c13 0xaac1a6876c8c43 0x2f405d8125029a 0xaae09b81f4829b) (w 0x57a1a6c3f508c1 0x2a429a462b8256 0xed41d882488c5f 0x1a9606c82208ceb)) (q (w 0x1ab62a081fb1225 0x12b2358c3a31149 0x582359c35906a2 0xfac20c479b80ae) (w 0x20760bb815e8fab 0x57a40fc13703e5 0x1f8609b87e10916 0x21fe207848d02c1))) (q (q (w 0x58a446c3510679 0x9c2ce48b7823a 0x221624b8884918f 0x1372466c17702c1) (w 0xe52475c3f70966 0xdaa3e0c3c70f82 0x7ba2d8c39b0b62 0xacc14d48ef8322)) (q (w 0x2562479c46108ba 0xc641f246178c2e 0x24260cc81f091ff 0x1e22485c4d30fb1) (w 0x16c0b049138a56 0x7cc03e81ee9237 0x249605180d29243 0x251249cc10d02c5)))) (q (q (q (w 0xc4c16f49458ede 0x17862f0849c929b 0x6f24aec13512c9 0x38c11049718226) (w 0x4f423040e383f6 0x128641584a092ef 0x212a4ccc1a10a25 0xec4437484b84b2)) (q (w 0x95c3e7499b87ce 0x26a613a82609343 0x123a4dcc27304c1 0x12fc09d49bb887a) (w 0x26fe26886b3137b 0x134425f84af1166 0x117415984609167 0x270e17b84849383))) (q (q (w 0x190a4e2c1370051 0x1a1a4e3c6e901be 0x271a4e4c6df0142 0xbcc16547938f26) (w 0x22ee29388ba938f 0x4c609885350ad5 0x272e32881730de5 0x57c0ae803311d1)) (q (w 0x273609a800a91d3 0x273e0f9892111d1 0x10824e8c111037d 0x94c376442189b6) (w 0x27560d181ee93a7 0x27524ebc3530679 0xc0c38549d58336 0x209c24a49d985ea))))) (q (q (q (q (w 0x1246236849093b7 0xb2a4eec28d0591 0xae406549df851a 0x1b0215cc3b507ca) (w 0xfb436349e184a6 0x27960ff823093c7 0x4dc4f3c2bb08e9 0x27544f4c5150a26)) (q (w 0x4dc47949eb834e 0x27b609b846091e7 0xfda475c4d711d5 0x12cc258813709ae) (w 0x2426484807f1242 0x279e28989e70a29 0xdb41f149ef834e 0x7fc4f5823093e3))) (q (q (w 0x27ce4eb84b293d7 0x9224fac3fb0835 0x6f24fbc31f064a 0x1f3c1de49f98a3a) (w 0x27ee1ae894f056a 0x27f6281827f0885 0x92c3ea49ff8a02 0x280617983c88fab)) (q (w 0x8ba501c4250901 0x24fc41d4a058406 0x27ec28b493f88da 0x169c16549fb8a26) (w 0x144a503c28d0f12 0xf82504c4cd040e 0x28362658a0b904e 0x922507c28d0731)))) (q (q (q (w 0x17842034327864e 0x284601d80b28bc3 0xefc18c805b05c5 0xfb43b886309427) (w 0x285619c86088ee3 0x199250bc27b088d 0x57250cc67106ea 0x11d428c4035806a)) (q (w 0x203a50dc247075e 0xdd437a480f8226 0xd40b04a1d89aa 0xbc15e8046806b) (w 0x11e06380cb0a2e 0xaf6121889d0f79 0x287e121829d0e85 0x8c2510c1d711c5))) (q (q (w 0x2282100c1d70402 0x213c2414a23826e 0x1b1a427c5ff073a 0xa0c04e4a25884a) (w 0x260a13fc44504fe 0x3ac45c444589aa 0x242e26d890a9307 0x8023f2c4d10fc9)) (q (w 0x1354465420181d6 0x289e18989ba9197 0x28022f1c2790bc5 0x8e414a4a018a4e) (w 0x4c60828130852b 0x16023b9c5210ee5 0x66448445818a4a 0x242612189428333)))))))) (q (q (q (q (q (q (q (w 0x1422efc5210bbd 0xfe24a1c5310a8a 0xa72514c4130956 0x44441c4a2b8076) (w 0x28be0bb89da945b 0x1d5426b83f511f1 0x28c61f6840891f3 0x104600a84110239)) (q (w 0x714519c20d045d 0x116401e8142946b 0x57401a8142946f 0x28e60e2822e806b) (w 0xfca51dc83f0a3d 0x44c4ff4a3d8bba 0x287c1304a3f89aa 0x290e01e852e9483))) (q (q (w 0x28fe26a8a3f0379 0xb8c12582870b61 0x291e01c88e8948b 0x106e20d895f088d) (w 0x4f24afc8810275 0x292622e845b007a 0x25c2525c567021d 0x109439b497189b6)) (q (w 0xe7450a4a4d8e52 0xa1c1468864942b 0x1414c852e90cb 0x2946146839a949f) (w 0x273a529c28d08a5 0xc5c07f4a55826e 0xb4c22d4a578636 0x1f9c0f84a598926)))) (q (q (q (w 0x296e09b845c8fcf 0x297626d81130835 0x7fc40a8153045d 0x7cc01d80b0902b) (w 0xf7c27e4a5f9242 0x10942754a61877e 0x299626c84b094c7 0x6ea533c05702c5)) (q (w 0x6240dd4a69832a 0x29b64d6859494d7 0x1412537c38b07c1 0xb82538c27b04f2) (w 0x118c2404a7384b2 0x292e2ad8a4a94eb 0x6e2447c339111d 0x125253bc4db0226))) (q (q (w 0xdd44444a79862e 0x29f610381f094f7 0x1e3a53fc4d30fd1 0x2a0e0268a818ab2) (w 0xa2447c3ed111d 0x1c0a542c20d0fc6 0x74c5424a87851a 0x2a261018512950b)) (q (w 0x1d9a545c5230c3d 0x50c0af4a8d8a46 0x19e2547c0050022 0x2a3c08e4a918146) (w 0x29d60b28a74951f 0x1cd2549c4cd0fed 0x227254ac5290a4a 0x5cc1194a97876a))))) (q (q (q (q (w 0x29960ca8a649533 0xb3254dc3590715 0x175c1cc4a9d84a6 0x2a7e4d686188baf) (w 0x23f21bdc37b1179 0x10406148bd822a 0x23f609c815e8187 0x20b2550c843089d)) (q (w 0x29c296482d80be 0x226e21b889a814f 0x146a551c3870a05 0x38446a45978b2e) (w 0x11bc14b845e954b 0xefc18c83e6954f 0xf8c1d889f69553 0x2aae487889d07ce))) (q (q (w 0xcf24e1c16f1385 0x11821aac4b506aa 0x1243154aad8272 0x130c0e985028c57) (w 0x2abe185889c83a7 0x1f8a218c1730861 0x1252558c19d0336 0x182a559c28304fa)) (q (w 0x6a404b8093001a 0x16ec44f400d8346 0x2ad6008811c8c17 0x182255bc86f07c1) (w 0xd1c25e4ab98746 0x6740d08514868f 0xebc21e89da897b 0x12dc41d4abb8f9e)))) (q (q (q (w 0xf941bf89f6957b 0x12fc28a4abf87c6 0x2b0e0e888e29583 0x298a562c1a70a29) (w 0xe8c30f4a638a42 0x10341358434958f 0xaec124426b8812 0x1eba15dc4931032)) (q (w 0x218c1f34435877e 0xec61d883b510de 0xd1e24f83470945 0x14521dac0270735) (w 0x11b4249449f898a 0x2436194890c8f5f 0x27ca15dc3570575 0xf8a4f9c4b300fe))) (q (q (w 0x75c5514ac98f9e 0x2a962958aa49597 0xc9a453c4d5114d 0x69c2f443278642) (w 0x2b361f684a28bd3 0x27f2567c1f70a31 0x27f626a8445099a 0x13ac277834b0975)) (q (w 0x12ee152846a8697 0x13be31685ef08a5 0x4ac40e4ad187da 0x2b562f1890695a7) (w 0x25a255fc0f7157d 0x14743c24969826a 0x2b5e0b080288f0b 0x2b660b28049021a)))))) (q (q (q (q (q (w 0x299a56dc16b0445 0x17c0b14a67826e 0x1914179864e95bb 0xdd439a49d993b2) (w 0x2b7e1e483c70606 0x1662570c51d0375 0x2b8e28e8599899a 0x2b962c98365072d)) (q (w 0x2b9e39a846d0e61 0x14e2574c24b08f9 0x2b943c441fd83fa 0x71c0dd4ae59112) (w 0x162a576c51d15d7 0x1f9c0f74aef85f2 0x2bc601980b08fcf 0x17da579c0a30d0d))) (q (q (w 0x8144a845f78a5a 0x182e305892492a3 0xea61d583a90b29 0x2b921d5c18915d9) (w 0xffc2744af58156 0x7e40854af78806 0x2bee2c881c315f3 0x249257ec51d14d1)) (q (w 0x2bbc30f4aff8a7a 0xe62577c36f06e6 0x18b430f87eb0542 0x1c0584b018742) (w 0x62453e4b03800a 0x2c1e05586ba960b 0x2bb2584c08d0125 0x8e44734b0b832a)))) (q (q (q (w 0x2b40054b0d846e 0x253a588c0af161f 0x2c4e04b80930502 0x144c28a845712bd) (w 0x7543ee4b158a3a 0x1036129840c8fbb 0x25a58bc0250a69 0xbbc3b3408f811e)) (q (w 0x3943564b1986e6 0x1eb433d40e58a56 0x2bbe57788888f5b 0x19ea58dc3350b15) (w 0xe8c44f4b1d81b6 0x2c86149839a963f 0x25f43924b238152 0x2840694b258e12))) (q (q (w 0xa340518468964f 0x36c06f863888d3 0x2cae10689e69653 0x14740ce81ab095d) (w 0x2cb606b867e895f 0x2c2597c4c713cd 0x197a3efc1f10fbe 0x36c32a4b3181c2)) (q (w 0x2cd612987269667 0x29ca59bc1c900d1 0x295c2494b39853a 0x2cee06f863694af) (w 0x185a4b0c20f12c1 0x11b45244617869e 0x20c64188a4e9493 0x194259ec2f30ecd))))) (q (q (q (q (w 0x1d8259fc70d05ea 0xbf430b4b41884a 0x22243b9861d05f2 0x185e2128541151a) (w 0x2d0e31c83030d0d 0x27ba515c2b11455 0x14a44e149ef8346 0x280e2908a029387)) (q (w 0x11a2555c0e91555 0x148c3ac446981ae 0xd6e293835a8eb3 0x12b21d8c3bf0761) (w 0x29a25a2c3f509ae 0x136c3d34a6989b2 0x181e26886068f4f 0x236a1bdc52306f5))) (q (q (w 0x71440a48db898a 0x8dc23e86fe902b 0x1d9c1d18b42968f 0x2943584b439112) (w 0xef412189488d63 0xd7628b851306ba 0x5fe106817f1471 0x22aa142c24b0509)) (q (w 0x1e8433f43bd838a 0x35406980a10cca 0x27923d0c7890a7a 0x6c40f74949838a) (w 0x279606b89248363 0x25b25a4c89d07cd 0x2a5a5c3e306fe 0xdd436b4b4d8326)))) (q (q (q (w 0x15c60018570969f 0x8c200fcab3003d 0x191a112c225038a 0x293a559cb29165a) (w 0x5d443a4b2980ba 0x44c01a4b2d8052 0x1d144294225844a 0x10a4213876c8e8b)) (q (w 0x10a60aa82e2884f 0x1243c7476d88be 0x8ac40a81b690a7 0x80c51c80290312) (w 0x1f3c28b422b9292 0x8a44d58a02902b 0x21f431b422982ca 0x14da4a4c7890f6a))) (q (q (w 0x2b7c06983a90096 0x1a2c32983730142 0x1a8438087230dc6 0xd9c20343a986ea) (w 0x19c45a086689357 0x5cc5194adf8cda 0x8a207fc02901fe 0x1c4c38d8773096e)) (q (w 0x206c50c80d51292 0x83c117866d0c62 0x3fe0e280ff12c2 0x8a625b82291465) (w 0x2d0c38d87130ee6 0x18c440d80eb0396 0x252606a80ff01ea 0x3ac4a48b430e2d))))))) (q (q (q (q (q (q (w 0x252606a80ff01ea 0x1e243da853d0751 0x2b6417d84848753 0xd9c29688070fb6) (w 0xddc1b889618096 0x1a5c32387490f42 0x1c4c38d87110df2 0x216c06a83a90dae)) (q (w 0xea6318881b0f96 0x1d2639a83750e2d 0x3d407589490752 0x3ae115821301fe) (w 0x19a43ae81c10451 0x1d3c40d8adf0ce2 0x19b407c87cb0c62 0x34a07ac0eb01f2))) (q (q (w 0x14f442d881b12c2 0x1e243e586310142 0x195c33086550c6e 0xdc433484250cce) (w 0x197406a867106ee 0x3e407d80f50cda 0x3ae11580eb01e6 0x1dea07acb4f0dc5)) (q (w 0x3ac1de40ff82ca 0x8a60ba8a3481d7 0x24bc075822b8052 0xea606f887c81d7) (w 0x293a3d0c05311f9 0x2d340f848fd80aa 0x15602a89b09293 0x258604480e90125)))) (q (q (q (w 0x253c063c211018d 0xb843b486ee9363 0x2cf417486e700aa 0x1bac3728a8d0c2e) (w 0x1563e5885b084a 0x1f6a3b4c78714f5 0x14417e839f0a86 0x2cf4546888910fa)) (q (w 0xdd4519c5410b9a 0x1b943c780ab1602 0x1e2429e86d10dd6 0x5445014a4f8042) (w 0x16544d685390e96 0x2d043b981c3069e 0x17fc212873d0e7e 0x187457b87cb10b6))) (q (q (w 0x28cc3c749ad8a82 0xbf44d686fb0db6 0x2a344448af705f2 0x1e2429e85410c3a) (w 0xd2e54f834a9467 0x28ce01083751465 0xa44ae80eb149e 0xbcc45186e6949f)) (q (w 0x19ec1d18a8b05d2 0xbf44d64a7b815e 0xdd4546888905f2 0xbcc4518706935b) (w 0x1a0c1d18a8b05d2 0x3ac0578a7b135a 0x15443e864294f7 0x1bb41ba85410b9a))))) (q (q (q (q (w 0x3ac01d80331466 0x29f202aca4f14f6 0xdaa519c00b0326 0xb9412588f70932) (w 0xba4373864300b6 0x185c5468b3d10fa 0x22642a085cd0ee6 0x1f2c42d873d0f12)) (q (w 0x26b41ba86eb084a 0x60c4b588008933 0x34c01288dd03c6 0x165433480a70a6e) (w 0xdac19883450fb6 0x1c1c02d82e50496 0xba417c82fd0ed6 0x2cf429e88990a7e))) (q (q (w 0x1e2428d8a8d1112 0x1bb438e86fb0d32 0x2c1ba80eb0db6 0xa40758a330932) (w 0x64c0fa405580aa 0x17343dd40a7826e 0xe6c12585b905ca 0x158c3ff42f98b62)) (q (w 0x14bc14382f88f77 0x1dac383805b0f76 0xdd404f8a8d167a 0x3ac014849900aa) (w 0xbe60708b1c80ab 0x6740cf80d50186 0x1bbc1f686f28187 0x384373449981c2)))) (q (q (q (w 0x94c24c88310ed7 0x6dc086840b0812 0x1e4c061849987f2 0x223404740c38786) (w 0x10241f584ad0276 0x23e26c81bd021a 0x35417c8b310186 0x70421287cb10b6)) (q (w 0xdd43b984b71682 0x1eee07086ec8187 0x2522061c00b0186 0x744d847ff8412) (w 0xdd45a081c112c2 0xbe41e187930112 0x1eec07580d51662 0x30e02a80eb0186))) (q (q (w 0x6740cf8b130195 0xbe459880d50932 0x1dcc0e084b7011e 0x2406a83751682) (w 0x216c21282f91662 0x2944373408f8f96 0x23c3dd44998dde 0x253c4c7402f805e)) (q (w 0x70425b8961003a 0x1e4c5988b410ee6 0xdd43dd82f90786 0x3ac061802f0016) (w 0xbfc028402f80aa 0x14c42ca85451632 0x2bec11140558a6e 0x15fc03282ff0e96)))))) (q (q (q (q (w 0x234062408f8a82 0x23c327804101d2 0x2a341ce839f0cda 0x1c7c37e869d1112) (w 0x1e4458087690e92 0x1e2429e83c30156 0x3ac3788b050dbe 0x22407480c68187)) (q (w 0xe7c047866d0c9e 0x1bf434e87870f22 0xe743c4853d0e3e 0x1d244448a8d054e) (w 0x2c07586f10786 0x158c39940c58dbe 0x28cc06240c78672 0xe6a061c02f0186))) (q (q (w 0x1a7402a8027018e 0x164c580871f0dfa 0xe7c3c4853d01a6 0x1d2404f8889151a) (w 0x30e01780c30786 0x30a062cb170215 0x3ac01786f101c2 0x29b2061c6b9005f)) (q (w 0x222458082fd0686 0x3940528ac71572 0x31e3c485930746 0xe7c1b280550ecd) (w 0x1e3c57a8b010736 0x8429782870156 0x1b8c3c485930a7a 0x17435087010e46)))) (q (q (w 0x30e0178b050186 0x12141d0839f084d 0x30c38782f31402 0x1c04350874b03f2) (w 0x173407586f50e46 0x1cd439585410bfe 0x30e0178b050dc6 0xb04028855d0a89)) (q (w 0x39601087230d42 0x169c58c87fb0ea1 0x1734500839f0f12 0x1e3c072870f0a82) (w 0x30c0b7816902da 0x3ac37a87230d42 0x2c1437187890a7a 0x30e01787350e56))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,220456510832650),(6,851272149532614800),(7,69521204522110359302250644),(9,999913480378728583),(15,1085464276884332678),(20,174),(23,5030631862445897054113182163869793),(26,1053944579198673062),(35,8117414157133615890576),(42,174241189181069534706023121154099147563018),(52,136905708208312),(54,130306356682952),(71,95792025025419672044149104870399540384826624940580879),(83,8670811988390866796691),(91,136904835842265),(97,337599989490948412763220101752056842035232),(98,30225580658765484817399823),(99,21269940092461193348683512884507181085),(113,96718788228419618215272465),(115,316949224232501751111798423584),(117,1117014766332076160),(122,1117015865373171770),(127,797207510372909136),(133,1819509227992186914),(135,19730333735),(140,16443343048),(141,16711925943),(145,7302553858654636807934968194465862),(152,297269464196800522),(153,1342130966025822218),(157,1108019665061036244),(166,212523165492200682788326650029407069528578917757329434),(184,33853612518724932483694608),(190,1121530463808970968),(191,1080970025723347088),(194,30226244885683271100743731),(195,20536246323),(197,135252279746707),(204,9003105586046356021395),(216,9113538351959217987754),(233,1121531563454693569),(239,7505387926515887301920928452657211),(254,123616354697178088592392221),(256,1121502422637977753),(274,70730683712514855479402656),(275,184174372339786),(276,132504104657071),(277,16174817463),(288,14794739153262386675778),(298,103375185313602399072010312),(303,70374918864925),(305,184101253368418386973085177396220970347081341590511761),(309,891425031574052344718489354278),(319,74961998034774437586477204),(322,8560262142083443261511),(330,262473514573395310948597170186),(341,1058448728716075162),(348,68010268631032906560807060),(349,1085489020795486384),(350,8892344075503443116185),(354,12765561274708250542095),(364,135252211605555),(380,105563586043937),(391,116562259992721),(403,132505379938449),(419,13726043988680449474610),(421,511805949951477854229682835766944677109794),(422,1094503917571096746),(426,1108019114163978386),(429,34155991763778151360233489),(430,74962293209726507766218908),(445,12987052816778052313120),(455,135256239521970),(466,792348120785633647347479543840),(468,1585329197751664657),(469,122608097353881),(472,9187491980133442781341),(474,1558290552791883787),(478,12953510048),(482,1504253408134668358),(503,194620672491619),(504,123624987840968476691284002),(505,194621209395299),(518,1612345298024783910),(520,128106460790951),(525,9150693078025170075814),(527,9076843046386135392391),(528,1040455772025577638),(532,67103057766502767789465771),(536,869298093920854161),(537,190223229730842),(538,1085491219751624864),(541,190229135646746),(543,16711909564),(546,16712007863),(564,508965587066789905),(565,1639371844329504812),(574,188024206590022),(584,132506923630768),(588,104580717400739001540280346),(591,133605428469948),(592,1878064824006098994),(595,1504261106326700111),(596,2951834874649145196561),(599,133605831205053),(605,1639371844329496620),(606,1802419),(612,8634076139976448901318),(631,576519582752784426),(638,8486502192334641946826),(646,32040223766784440828968970),(653,3539072),(662,213859441065994),(663,8486502186836680622214),(664,218257487577098),(665,1747451633954258978),(666,222655534088202),(667,224854557343754),(668,1842027226129039394),(669,316946806048744554688024018976),(670,3514655),(671,3547451),(672,3383424),(673,3186959),(675,3481873),(677,3514653),(678,3547421),(679,3383583),(683,1013409982455160910),(684,2351232),(685,1769969632091111458),(687,14499591248083033849922),(688,3187015),(689,16309272759),(690,3186983),(692,1288070727261700107),(694,9187586566172521988309),(695,513465336524537896),(696,297269464666488842),(698,1121520016837714127),(699,3416379),(701,129207784136843),(702,130307833077937),(704,596758433233301074223644999712),(705,15839494261),(707,3547457),(708,3252597),(709,30226244885683271100547082),(710,14647165200672710262850),(711,3285347),(712,14942313105852063088706),(713,3514715),(714,15052993570294320398402),(715,576493741612023834),(716,136905708208281),(717,112443752355270242096283730),(718,3911061066183835140106),(719,576493741612089370),(722,73752592536779443454320793),(723,3514703),(727,1062978719843991756),(728,396361852151971866),(729,3449175),(731,9187573055922724569288),(732,3383643),(733,2842911),(736,129757137608891),(741,9187559541275551695048),(743,8965964399367460831366),(744,133606502310101),(745,14942407690241203339330),(747,3394534208924291514394),(748,129207717494984),(751,500915750973232424705161973518060919259202),(752,35063091988392191936053318),(753,1085489570551292105),(754,576517382521610257),(755,2941275),(756,1933497),(758,8892267504963325116560),(759,3416427),(760,35063092006408789468790858),(761,3948044635120364765226),(763,200665301532682),(764,1062978719843991753),(766,576505837582368838),(768,15838650461),(769,1067423488015138896),(770,96718788228419618752167965),(771,136905506832571),(772,1558296054108479517),(773,3948017606372419149838),(774,1085497268072218825),(777,2842752),(779,21270102386405180730532719012201644064),(781,576519582350196815),(783,576514084792041504),(784,851283146124828765),(785,1085489020191482032),(786,136904768684216),(787,2028478670243140771177216585777168),(788,70374918864922),(789,96768767647759),(790,3408000),(791,222655534088219),(792,3473536),(793,2809984),(794,9150670554527931408584),(812,8892375600151817486536),(826,123709890822301),(838,16712040636),(850,11806492703664571285533),(854,4722659249284238802973),(855,9187564037178396377293),(856,38689205292380284388638749),(857,1108019114164297941),(924,134156593627341),(925,13208386729564038815814),(926,196819561537603),(927,196819561537571),(928,14832836817),(929,999912930287362190),(930,1860078462305099874),(931,2629919),(932,1117024664016519257),(933,576496490458251296),(934,10589007594799740878880),(935,3449209),(936,12322934004627232383050),(937,123157785346075),(938,1094503917638443206),(939,1121528814205984976),(940,36574286124865180886564896),(941,1585320401054597185),(942,13872496542763753201752),(943,38689205292379183065022478),(944,576527279736946744),(945,1085491220020134095),(946,2891904),(947,576514084523606048),(949,927847082864787489),(950,584378731125893080478945517743),(951,3481959),(952,4722884455657577693222),(953,544999334170386520),(954,16711999710),(955,119311240405195),(956,8191331766408306016398),(957,576522881690370096),(958,3547423),(959,16309346526),(960,32947139744644018567708706),(961,1058448728514674830),(962,1004403884255731847),(964,3506304),(965,8855139778499468304443),(966,108207937477850171492286534),(967,157234122457102),(968,1288082824104468494),(969,123158188392481),(970,576527279267119136),(971,911162559004888571988586995760),(972,1020099166546597742856454406176),(973,792729752825897095),(974,8302034746099316695182),(975,136355079839911),(976,1058442681200550027),(977,132506923630800),(978,3689722655297256046602),(979,1044962122311065775),(980,8338793078423387160640),(981,132506923581642),(982,864795036599402524),(983,132506923434160),(984,9187586568372283441353),(985,102816283861146),(986,3514721),(987,190223229878298),(988,3481935),(989,1035933474257379361),(990,8892344075504450085024),(991,123158188458113),(992,38689205310397982976852000),(993,157787636858906),(994,1008911882130563130),(995,1013426478418354380),(996,123709555335328),(997,3440768),(998,123708951240857),(999,15101305032),(1000,1013426478418354376),(1001,1121528813870252237),(1002,1108013067184922695),(1003,1108012514208530607),(1004,136354475720793),(1005,14315123807345938333762),(1006,1121531563454693529),(1007,846779546229506194),(1008,72846451542859436610936974),(1009,1085473625686343855),(1010,136905506963634),(1011,1053945679448522926),(1012,16510623951),(1013,3416411),(1014,75264709154586151379206328),(1015,1121531563454824664),(1016,136905507012824),(1017,136352327802993),(1018,136354475286641),(1019,136354475802753),(1020,2629760),(1021,3689727160546352496674),(1022,1040432130981970062),(1023,6899906528621179781254),(1024,8486340029205837258813),(1025,8929061886975671803965),(1026,133053792542784),(1027,13208413754460270542886),(1028,8634085096041432768608),(1029,123155772080155),(1030,932347939015483531),(1031,74962293209700666021634215),(1032,136355549806721),(1033,103366643867818),(1034,129757473210556),(1035,1107988325019869331),(1036,132505715417264),(1037,3481969),(1038,1085463728873414798),(1039,1058449279075868826),(1040,3449203),(1041,8634076139426088599690),(1042,12550873242),(1043,132506252378321),(1044,3689646076509257220106),(1045,3416435),(1046,70729798237268071574225031),(1047,132505379938511),(1049,132506923581610),(1050,1058448728581857422),(1051,16376365117),(1052,16510279846),(1053,134156593750236),(1054,16712130787),(1055,16577749175),(1056,111830102944390724457275474),(1057,3481963),(1058,1933532),(1059,15839232117),(1060,1099011914909581522),(1061,8892330556458223648903),(1062,190767415115790),(1063,124526295972601400738316336),(1064,1121520017173250208),(1065,157239759822880),(1066,134155184119995),(1067,16309387452),(1068,9076883578784056991945),(1069,3449191),(1070,121510599164104),(1071,9150670557827942711496),(1072,134704738697416),(1073,136904298930380),(1074,8707727987383154073664),(1075,8634112159971199967296),(1076,136905641001160),(1077,1058442130840731787),(1078,1914089222441615402),(1079,123709286916303),(1080,1085491219147604166),(1081,576504185160417297),(1082,12953452704),(1083,1013431976446238880),(1084,1013431976714641568),(1085,15839469781),(1087,74660061741312600339505294),(1088,1108019114164330709),(1089,136905506881720),(1090,124807925784691),(1091,576527280542253112),(1092,576514084792107040),(1093,1288072926284955665),(1094,14564352146),(1095,4243233079294843125839),(1096,1108012515953549478),(1097,1121531563521802429),(1098,13873055053439984148568),(1099,1121528813870252208),(1100,3514711),(1101,1121530463808970936),(1102,123709622419609),(1103,1558304301116940317),(1104,16443203754),(1105,999913480378343563),(1106,38689205310397982976507930),(1107,136905506963639),(1108,1121531563521835224),(1109,12953518240),(1110,2744448),(1111,576504187979350030),(1112,1630361895557636173),(1113,16712098018),(1114,8966180598543021744334),(1115,8486322025257252274310),(1116,106113610784921),(1117,13577312604388730871887),(1118,9076838540037728886919),(1119,1085496717980852429),(1120,12953321625),(1121,13355924648406880313355),(1122,1103514415427985616),(1123,3911061066183835140111),(1124,16309256380),(1125,136905506832567),(1126,1085463728604979342),(1127,16712098014),(1128,75264709168105747360973009),(1129,16711966942),(1130,576496490458316832),(1131,9076838540037728952455),(1132,8302034751047790174353),(1133,8966198612391372693708),(1134,576493191252230170),(1135,9076843046387410739406),(1136,1666430276136091730),(1137,1013416031648415897),(1138,8486502187386772472008),(1139,2914918868503589240846),(1140,792729753094414482),(1141,614092919658015431038170742962),(1142,8671005664617535496397),(1143,133603280773290),(1144,1067476821644869837),(1145,8670987641421523443850),(1146,69521425919072440157798539),(1147,13208413754460270772294),(1148,8966176093294126809288),(1149,9076843046387410649288),(1150,8671005664617467879563),(1151,8302034753246746378385),(1152,1612413468148555846),(1153,190221686227003),(1154,157239759601690),(1155,579425459811477041093015068872),(1156,8929309628392195866825),(1157,135805190013017),(1158,8892344075504718160017),(1159,1013431975707648145),(1160,576496490189815840),(1161,28723388481),(1162,4206308040108019163180),(1163,106115489800225),(1164,70730646949643193492799688),(1165,932341891634348177),(1166,135252279746611),(1167,70376462450714),(1168,103366643761299),(1169,136903761952921),(1170,157232310493198),(1171,3689727160546352488482),(1172,10551893426970166534161),(1173,1085496717980844236),(1174,198466278277130),(1175,15503966391),(1176,4243237584543737905231),(1177,1540287703315791951),(1178,16376365241),(1179,1121531561911189717),(1180,96218677100583),(1181,75264709154589450182443208),(1182,1612345848116297807),(1183,16175161564),(1184,14765662413),(1185,2877989331766868041738),(1186,128457260727661745998151750),(1187,1062978719844114637),(1189,132506990485703),(1190,8892330556458291241158),(1191,14832697501),(1192,134702725046426),(1193,190221015138363),(1194,203417436708962),(1195,132506990485680),(1196,931043344366741608341088960596),(1197,8191291231262544846987),(1198,102816082509963),(1199,1108019665061036253),(1201,106115422830746),(1202,12550750362),(1203,132506923507913),(1204,846779546028187787),(1206,8892344075504718610592),(1207,1558304300445851707),(1208,127005942538415),(1209,3689722656946725126178),(1210,104575773159854766781906970),(1211,8670987639222433071242),(1212,7969862735736417230984),(1213,16175038669),(1214,1540294301392240719),(1215,136905708339416),(1216,9187564043226314383566),(1217,12953297049),(1218,16376365243),(1219,16711909563),(1220,576524531696156754),(1221,136905506881719),(1222,136905372786904),(1223,16376365213),(1224,30226724559579831599693858),(1225,3689785712839334912034),(1226,1008927826257715356),(1227,16712040668),(1228,15839232179),(1229,68010268703105896915665053),(1230,121510599155912),(1231,1085496718383653076),(1232,1040455223813464263),(1233,34760307036577535497928738),(1234,134156258082973),(1235,576523981134954575),(1236,128108541304966),(1237,1612345848116297817),(1239,106115422896298),(1241,132506923507916),(1242,999912930018443339),(1243,34458075500593690003734545),(1244,126458401448070),(1245,1121528814205796553),(1246,1121531563454775508),(1247,136905506963673),(1248,129207784546474),(1249,13577312602188029632529),(1250,15772115115),(1251,12322934001327489499150),(1252,1080966175620202523),(1253,8929021365024385925136),(1254,842269349062525062),(1255,846779546095444138),(1256,1107986125593895047),(1257,1035933472713662528),(1258,12550873258),(1259,14832787602),(1260,1080977169931051089),(1261,1085495068646342832),(1262,1504261104783188038),(1263,1504261104783187982),(1264,113261912318023),(1265,1035927977571737699),(1266,157232109068302),(1267,134156526633148),(1268,9003092075247473909931),(1269,1080970025991790752),(1270,1058470170803527855),(1271,16108044473),(1272,1013431976714305625),(1273,9003105606939358675099),(1274,9076888084033354653862),(1275,123709286916241),(1276,122607896027302),(1277,129756399468732),(1278,1121528264047132855),(1279,9187586568372216447160),(1280,12987016787981905813536),(1281,13577348635934797389872),(1282,106115422945456),(1283,576519581544865806),(1284,16712040635),(1285,8892344075504718643412),(1286,75264672261098003960135896),(1287,1558304301116940314),(1288,111612913737874),(1289,1013423729169260689),(1290,1558366974823063581),(1291,136355549880529),(1292,136354475475033),(1293,9003092100538791796924),(1294,9113556364152797864000),(1295,8634076139426289926282),(1296,1121520015226929305),(1297,134705946517679),(1298,1035927977974440041),(1299,1121528814205788361),(1300,135804921208999),(1301,128657693171867),(1302,135252212572295),(1303,8892375602350840471697),(1304,13208386729564038815782),(1306,12953510064),(1307,130305752514731),(1308,106115490046128),(1309,15235530935),(1310,224308023345251),(1311,9187577558970179969199),(1312,579425459811472533091179905158),(1313,69521425914549045226987654),(1314,549708249223177143685128798234),(1315,792729752087707787),(1316,1085496717980680366),(1317,450384154677534754),(1318,9150675058121249792105),(1320,1558304300445851674),(1321,1630361895557521450),(1322,1058449279075877039),(1323,72846488427326089379152024),(1324,72846488553454369823391887),(1325,1062978719843836079),(1326,9150666051479267631279),(1327,914334090999971996),(1328,8486515703133456908449),(1329,13872496542763753201720),(1330,1099011913835569335),(1331,8670811983992216232071),(1332,133603213639863),(1333,135252481081527),(1335,614086269754247216448298090648),(1336,1121531561172869304),(1337,7674777890850203615367),(1338,13577871088677286715496),(1339,1040432681274720431),(1340,1085495068646301872),(1342,12550815898),(1343,136904701649103),(1344,70372703862798),(1345,576504186972405777),(1346,16712081601),(1347,1008919573410086987),(1348,134156257861819),(1349,544988887400448032),(1350,544988887132012576),(1351,70730646787499311175688359),(1352,102265050841115),(1353,134705208361089),(1354,136355549028417),(1355,1013431426757140633),(1356,869298093920878737),(1357,1117027412326547608),(1358,1504258905759932430),(1360,1914089222441812010),(1361,9187586568371209437337),(1362,53330676514872),(1363,1085496716705767594),(1364,1013428677307007121),(1365,1013431972486389905),(1366,1058470170803429515),(1367,1013429227197423769),(1368,132504104624303),(1369,123155772473377),(1370,126456052375695),(1371,8302034753247350784207),(1373,1121528813467705520),(1374,132506923532405),(1375,1013431976714248337),(1376,136905506914492),(1377,123708011675801),(1378,14765490361),(1380,1013431976446197920),(1381,9187586568371209511065),(1382,13651108587333000773682),(1383,134156258082877),(1384,4722884455657577725994),(1385,1085463727195668523),(1386,4888640139939864089745327178481867),(1387,11812520078),(1388,3288653839),(1389,96718788228417968478093329),(1390,932341341542989959),(1392,122607896027314),(1393,136904164704409),(1394,576514084791648282),(1395,1117023007769755754),(1396,188029843955800),(1397,135252212596889),(1398,122607828877465),(1399,2596428233943016883290856271118346),(1400,85772310036623),(1401,131951865233435),(1402,576514084791869472),(1403,1693423836756484184),(1404,122105197422659803399127074),(1406,1094497317548392631),(1407,235847391879182),(1408,576514083785015322),(1409,10470252679),(1410,12550856858),(1411,12483739675),(1412,828750302903738504),(1413,1094497317548384409),(1414,355821206349496334),(1415,842259452384067718),(1416,102814874558598),(1418,9003105611887295299755),(1420,576514083919568928),(1421,284756435243629658350480015370),(1423,1558304301452484637),(1424,1558304300445417483),(1425,190222692925451),(1426,103371791689218462218797144),(1427,1288061931168702478),(1428,8671005664617468125323),(1429,134156526633153),(1430,16174817440),(1431,133606770819260),(1432,105563317608481),(1433,85772108308513),(1434,1080990361922953287),(1435,136905708208311),(1436,579418810166048820720061988999),(1437,83572548182049),(1438,4722875442959758254112),(1439,8929151952371149709393),(1440,4722911480553876947000),(1442,1099011915513651410),(1443,188032729415747),(1444,8302034746649475285145),(1445,8892344075504718184601),(1446,842273747645841542)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2452350,get4 s2452350 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2452350 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xce404181970e6d 0x14bc143839b0662 0x1e3c33880490112 0x14f4061800b0156) (w 0x31c34587890b26 0x3ac37a8b050dc6 0x1a8438087230e6a 0x26443a84083805e)) (q (w 0x20c3878b3d1632 0x1e242d387230d42 0x20e01787350e56 0x1c8c38086a115dd) (w 0x1cd4057868b0746 0x2260418021005e 0x30e17e83730ecd 0x2c0457a839f0b15))) (q (q (w 0x27c39187010d42 0x22437180c30042 0x226041802f0e6a 0x2b434583a315c9) (w 0xbc044800b013e 0xce40c340898106 0x9c012839b11ba 0x16442ca85730a6e)) (q (w 0x164c572878f073e 0x1e2458080c30a7a 0x27c39187010d42 0x22404187350dc6) (w 0xbc37a80e1005e 0xd84064402f81d6 0x42425140318062 0x165429b8083820e)))) (q (q (q (w 0x22619c847d04a2 0x2072061c03d12b5 0xce4566405380a6 0x29e053800a818f) (w 0x1a7c064c0550f1d 0x226429e80890dc2 0xe7c3e588210f12 0x84072c8890742)) (q (w 0x1a6406486da81d3 0xe845a38af701d2 0x14f444c874f073e 0x1e243e58889151a) (w 0x2b6a064c3750042 0x2c1406440e98386 0x41c46e86908193 0x18d41244107820a))) (q (q (w 0x3262b180c8830f 0xba441d88950f45 0x2224546874f073a 0x99c0c241978f96) (w 0x226419c847d0946 0x6163e588210f12 0xce45928b230111 0xd86429852e85ff)) (q (w 0x1b740c2c3ed0309 0x217a213c6db0dc2 0x132416f82430566 0xbfe57b82fe8a8b) (w 0xbfc34c8b230a59 0x99c3ed8545164a 0xba419c847d0496 0x207432842ff95ee))))) (q (q (q (q (w 0x1a7c3c78049011e 0x2d1c21382ff0de6 0x20841cf83a115ee 0x187429e88990b26) (w 0x1e243e588890ece 0xdd401781430a82 0x3ac58280c90052 0x23e0178375032e)) (q (w 0x326123830d030d 0xe92047c563011d 0x6ea0c3c5410afe 0x274c37340818102) (w 0xbfe19c83b4832f 0x2d1c34480890d05 0x1e2444c839f0746 0x1d9c15387cb1042))) (q (q (w 0x187457b83a59112 0x2c01080af0a82 0x61434240af811e 0xe7c1d186890d06) (w 0x2bdc1d28001054e 0x150444487670c3a 0x7ac1ae400183b2 0x41fc846d1066)) (q (w 0xbc1e180af015a 0x1c1a000c375011e 0x2c94044839b051a 0x39439440898672) (w 0xe7c5a3852f0112 0xcc0108a11013e 0x164c44c808f0166 0xa9c3e588210f12)))) (q (q (q (w 0x187457b88890ece 0x2be1ba80010a82 0x984121829d06c1 0x269c37340b38a8a) (w 0x222072c6ed0de6 0x22619c8b251642 0x1c343c7804f00a9 0x2d1c21380b30112)) (q (w 0x226429e8107073e 0x1f2c41087890b26 0x22243b382a705d2 0x27c2a0861d15ee) (w 0x23c05783750012 0xe62000c001005e 0xe741e385cd0b72 0x116c143893f06ea))) (q (q (w 0x23c04f800108da 0x14ba000c02f07f2 0x201dc03b0066 0x1fc25a40018ac6) (w 0x384072405580fa 0x23e1f68a528113 0x7413040af8dce 0x16c18d82e500f2)) (q (w 0x5dc59880d50112 0xdd42b183c30f26 0xbc014800101d6 0x14ba044c6b90003) (w 0x1e242c980b38876 0x2ac39b800b00ba 0x23c39840e58dc6 0x5dc02987a10256)))))) (q (q (q (q (q (w 0x14f42f7888b0ca6 0x39438787890c5a 0x1cac58286e30156 0x2c07586f501c2) (w 0x439b802f0112 0x15c425140538ac6 0x1f2c2c988211646 0x29c39883ed0f12)) (q (w 0xce438086a103b2 0x1e4402480b2814f 0x244c055853d0b26 0x1bd439580a70dc6) (w 0x224029800901d6 0x782029c0010e6e 0x16142bc821f05b2 0xdbc3fd85fc8113))) (q (q (w 0xce44d38b1904a6 0x1a8439b80530e1e 0x1bd4070872b0e46 0x14e2b1800101d6) (w 0x1172053c1111059 0x5940ae40b3938a 0x41e52f846081cb 0x12c20c2c135116d)) (q (w 0x69404d435d91d6 0x184c5074095812a 0x37406c8638834b 0xe96055839686c3) (w 0x1c0a1dacb3b0cc9 0x38437744278ed6 0x12d62dd8a0e8877 0x1c522aec2b50c45)))) (q (q (q (w 0xf9a2b9c703034a 0x36432a4579864a 0xc9619288d88b0b 0x16e637380dd0c89) (w 0x188e37385250e1d 0x1ae63f98a950de1 0xbe437480d90cfd 0x78c0b2862a85f3)) (q (w 0x1da60bb89568ea3 0x26523b5c46d12ad 0x14ac37847878486 0x148438547918a4e) (w 0x3ec2bc47f38e1e 0x35454c83b48af3 0x1e2e3c586f0876b 0x19f2416c5850cbd))) (q (q (w 0x25a42e74831924a 0x214e0c881f08b9f 0x34a3cdc1150f35 0x2c3c2e744b5896a) (w 0xfac4bb45cf92d2 0x5940fb89ce90fb 0x3744454895843e 0x19ec30586ee91b3)) (q (w 0x225644a822291d7 0x1b0a4a4c0e10e35 0x27ec42f495b81c2 0x27540dd496188da) (w 0x27c1cd49698312 0x264657f878892d7 0x14740ea80fd0f79 0x142451784ff0a0e))))) (q (q (q (q (w 0xe0c19189bb087a 0x2a143e783af076e 0x149c5428732932b 0x26c63578862935b) (w 0x23924cac9950d6d 0x14744bf4a0f8eae 0xe0c21e899507c2 0x11cc49b824892ff)) (q (w 0x1f3c1f0851d108a 0x26560dd86cc926f 0x25fc3e789b1126d 0x121c0d18506926f) (w 0x132c288897f8a2a 0x209c1be83230f9e 0xe0c2db4937926e 0x12fc3d885b69423))) (q (q (w 0x10f43f745b789a2 0x28442db47b189a2 0x1fbe0d18ac08b6f 0x140a508c9cf0051) (w 0xdf426884c10fde 0x175a2dbc9370b6e 0x216c48045d7814a 0xb242d188810fdf)) (q (w 0x218c3d845a3850e 0x1f3a3d8c3b30f9e 0x74a440c4ff087a 0x1ec42db41d389a2) (w 0x182c33c45b7926e 0x57a305c6d50dba 0xf542814901956a 0x24040ae43d58a3a)))) (q (q (q (w 0x41e09b81069203 0x1ada519c4cd13cd 0xc743e949cb9396 0x38c3a380d28fa7) (w 0xaec1f347478142 0xbac1d083c8949f 0x29ee265817c94db 0x1a2254ac2df0e19)) (q (w 0x38437980db1306 0x30403a4a998cde 0x1c603880ca80eb 0x272a060c2bb07c9) (w 0x8c4105868901ae 0x74410980d5046a 0x37437942138cde 0x1a2215dc6510426))) (q (q (w 0x2a6438c80d91556 0x84e15d82130de6 0x19ba15dc009148d 0x22741f442138426) (w 0xc344d949cb81ee 0x1cda523c46d0eae 0x238a4d6c523135a 0x4443c148e38396)) (q (w 0x2b7402e800a953f 0x205e28e8816956b 0x2d3255cc0010de9 0x2b1e0de81bb0222) (w 0x1082566c137116d 0x1dac40a44218226 0x1a343fb481588da 0x6740dd86bc8d1b))))))) (q (q (q (q (q (q (w 0x1a3628e868d0346 0x1b0c0ce81a315c1 0x133434685130a56 0x168c1fc468d8fee) (w 0x2b6e0248ad68b47 0x199428e89230b31 0x1ba4294871708e6 0x1af256fc68d0fee)) (q (w 0x2b7c29587f70392 0x140c491865e95cb 0x1fdc28e8a9315ca 0x14ac346879108e6) (w 0x226423e468d95be 0x2ac05187ac95bf 0x11cc44e865e8f5b 0xf4e34683d30926))) (q (q (w 0xf341e984891089 0xe1c32f43d38d1a 0x1a341e986b915cb 0x147426688a887a7) (w 0x2bbe2cc865e9153 0x2bee35c83d30a3a 0x147426685e90a05 0x154c3f785ae95ff)) (q (w 0x13406b888b11d6 0x19ec05183bf0dce 0x1da401447ef8d1a 0x1bb40cb87ef0c86) (w 0xedc3e783b30872 0x1a341df8845073a 0x1bca3b4cafb0846 0x16fc09d876f0e76)))) (q (q (q (w 0x227c376819707ee 0x1f3c284867b0872 0x14741ce83b7075e 0x108c34683bf0dce) (w 0x2bec3b4846d0dde 0x190c4e5865e8e77 0x1af23f7c8e7009a 0x68c582c6a712e2)) (q (w 0x10e412484cf0a2a 0xa3423987ef032e 0xefc373846d0dde 0x121c34683e901aa) (w 0xf4c57d87690e76 0x1da64a8851487a7 0x28c3d686d10cf6 0x1cec1e9809f0156))) (q (q (w 0x123c1e7884487a7 0x1af239dc3d30d1a 0x1bb23d6c65f038e 0x4ec37983ed160a) (w 0x16fc421844d07d6 0xe741d785090732 0xa3423187ad0a3a 0x1b9c39d846d0dde)) (q (w 0x2b8239dc68d077e 0x1af439d84bd0f5a 0x1ae457285048e77 0x1a3428e87ad0e76) (w 0x8443b443d387a6 0x28c368867b076e 0x1a341e9809f0156 0xfa4076867087a7))))) (q (q (q (q (w 0xfb4395843911be 0x92419c83fb0be2 0x1cdc4138449051a 0x2b9c39a870f12f6) (w 0x12dc26684c7099e 0x211410884630a2a 0x1a341df851d076e 0x1cee1e985290a4a)) (q (w 0xfa433880f70ca5 0x1df421c88df1116 0xe6c1f685c30e56 0x209c12483390be2) (w 0x131c267873707f6 0xa3449f80a3096e 0x4bc3d245f18e1e 0x15dc3f581e30736))) (q (q (w 0x12d42a8824d074e 0x28c026888b11ce 0x272c338424d851a 0x1b8c12686530652) (w 0x17c428a81f7040e 0x2114231847315ce 0x93639186a10e1e 0x123c306827f0ce1)) (q (w 0xe9e0d1850f0352 0x17842f8c3ed0e61 0x1cdc48482530672 0x12dc26384230e56) (w 0x1c3c289848f0c1a 0xa456984508ed3 0x12402688430ca6 0xa3444f84b50b7e)))) (q (q (q (w 0xe9c3b4846315ce 0xe743e783d1079e 0xefc387851d049a 0x149434580d90146) (w 0x16ec1cd424d8a52 0x16ee43188a8874f 0x1cec12684730a1e 0x2bfa3b4c68d07a6)) (q (w 0x1cec1268845079a 0x1da63b4868d07a6 0x145c1e789bb0f9d 0x16ec28488808f5b) (w 0x1eb4239851d10c6 0xf4c346824d0ed2 0x1664336424d8e76 0x19b22ddc51d079a))) (q (q (w 0x16ee2dd88a9070e 0x3dc00e81cf0135 0x222c33686cb0c9e 0x3dc18f83e88137) (w 0x19b432787cf0492 0x1ae204dc88b0136 0x14a4346824d0b76 0x17dc235424d87a6)) (q (w 0xa6e158829a87a7 0xa2235c8f30051 0x93428f45bb906a 0x1a360ea80fc8bef) (w 0x73c07e473b80d6 0x1c5c29486e88ed3 0x22c04c47918f22 0x17c07e800b0bd2)))))) (q (q (q (q (q (w 0x255c21a83b702f6 0xb9401b848f0506 0x1d8c3e7894b10e2 0x1ae43fb8317049a) (w 0x1b8c29286d08f5b 0x1bcc29287368fdf 0x21404c86709103 0x153410d80bb0382)) (q (w 0x29430485c30b0e 0x216292868b03f6 0x1bcc09d84d90d79 0x139420383ed0177) (w 0x16f43b785b306d6 0x1bb433d86090b7e 0xe7404286ef0dea 0x10d406a83af076e))) (q (q (w 0x95c1fb82770496 0x132413a8a7902ca 0x9343b187cf0766 0x21635c87f7062e) (w 0x2ee1fb83390175 0x1cdc09d84d90d9d 0x21419c80bb0a4a 0x132412b83f7075e)) (q (w 0x9343b187cf0766 0x21635c87f7062e 0x7cc49088a30161 0x1ae43fb8317049a) (w 0x14241db80850fde 0x1d8c3d6846d0a1e 0x287a042c6b90fee 0x214061814102aa)))) (q (q (q (w 0x11b4264827514f2 0x1d8c1d987cf0f5a 0x9343fb86b9062e 0xa742148140810b) (w 0xecc3e380bb8186 0x141a0a0c24d075e 0x20bc265821b8bd2 0x283a214c48d0916)) (q (w 0x2ec12184730562 0x9340a087910852 0x147c27887388283 0x2ec3c88473091e) (w 0x602272c24d07c2 0x2140a084e50852 0x9241d785ca8283 0x10a63c883110616))) (q (q (w 0x50c002805d1485 0x75432d413f827e 0x121c272c4d50a0e 0x93409f8a0911a2) (w 0x10a44178a7b0996 0x14ac3764429810a 0xa7447245bd8e26 0x12540618473087a)) (q (w 0x1bca2dfc8970926 0x141a3d6c7330a52 0x48a3e3c08513de 0x183c149876f125a) (w 0x1c9c1f6849d0be6 0x1a7437e871f0e5a 0x183c23c8aa08247 0x1bb41f6849d0bc2))))) (q (q (q (q (w 0xce409185290dde 0x1fc43d687c7096e 0x4c47289a904ca 0x30c264829d0496) (w 0xecc1ce812b09be 0x10a42df879107c2 0x48e12680850282 0x48c23cc9a10991)) (q (w 0x16fc3c883e10766 0x21412681410852 0x1af429486ca8247 0x2143f4814189aa) (w 0x175c3e244298f22 0x20f422d82871412 0x7dc449867b0b7f 0x144c1ce894f0f9e))) (q (q (w 0x175e236812b1076 0x20bc124875711d9 0x9342eb84cb0bc3 0x17822ebc46d144e) (w 0x16fc33f45e1944e 0x253c3e781f71126 0x132c41d8513073a 0x289c095824d0bc2)) (q (w 0x11b404285d70a56 0x86a091c1230852 0x1bba10dc57d091a 0xa2214c7150a56) (w 0x175e26a85bf9202 0x178635e852b0d85 0x48c12685d70a3d 0x924265821b14f6)))) (q (q (q (w 0x86e0428313061a 0x175e283848713f5 0x93410d88d31065 0x246210dc123010a) (w 0x225c24a8473087a 0x144a2f9c7af0926 0x13ee2f9848909f6 0x68c27d84450bc1)) (q (w 0x13ee042821b049a 0x96426a873b116d 0x5ec264817d09fe 0x289c21e846d0a12) (w 0x10d41db83b30f9e 0x17cc09184fb0ec6 0x13ee12680850436 0x2112307c4890c49))) (q (q (w 0x20cc14e86258562 0x1d5c47283f911ea 0x13ec441860f144e 0x214126821b0be6) (w 0x50428141238246 0x5060918085099a 0xedc1f3868d0109 0x48c3c883e10282)) (q (w 0x13442584141849a 0x1da4281421b897e 0x1f2404284cb09aa 0x504188830b0492) (w 0x1dd227dc1230f22 0x13ec365460f849a 0x15b227dc1230a52 0x3b4336460f8c1e)))))))) (q (q (q (q (q (q (q (w 0x1e443e4852909f6 0x183c04244fb8246 0x504188830b0492 0x1af2091c1230f22) (w 0x13ec042812309aa 0x48e09f85be810b 0x4fe54981d50a0d 0x50638c852b0de5)) (q (w 0xc2e35c83830f21 0xc4639885250ddd 0xc2a1c1c24d0235 0x13ee042824d0bc6) (w 0x197a2dfc1630051 0x2274307c6710a4a 0x21402e85ed0dfb 0x19c22f6c7f7062e))) (q (q (w 0x11239dc52506fe 0xe2c23982bf01da 0x197a022c7cf0492 0x17b4022837f0e76) (w 0x1f3c1f282e3010a 0x1fdc18b824d09f6 0x2b040ab89f4808b 0xd5c44d81a302f6)) (q (w 0x1d5c239824906b2 0x17cc21b84d3148e 0x13ec02288e505c6 0x12c215fc24d010a) (w 0x9343bf45ed833a 0x1b0c29587a88e77 0x101426f84770392 0x26cc44d873b07f6)))) (q (q (q (w 0x2144178359061a 0x248c26a865a8ed3 0x21402282bf061a 0x134425640458bee) (w 0x17de294865e857f 0x1e4435c8085070e 0x1e441c3866d008a 0x11604280450d72)) (q (w 0x1ae40648317120d 0xdf43c847a98fee 0xa5c4d982490d72 0x1eb602284fb010a) (w 0x1f1e0428ae50f21 0x123c07e84f91349 0x23d4357829c81fb 0x1144ce824d0fe3))) (q (q (w 0x1f1c3d684fb010a 0x1ddc1c0865e8f8f 0x1ea404280450f8e 0x11427d824d0f5a) (w 0x1eb406489068f53 0x9343fb86b9062e 0x3f2064c04509f6 0x214427d899d070e)) (q (w 0x21443182b3049a 0x14a433680450192 0x32404283870f52 0x13ec042837d0fa2) (w 0xe0433240fd8192 0x21402280c90eee 0x1fc407e87a90a56 0x3f43c8899d0f5a))))) (q (q (q (q (w 0x13ec042824d0192 0x24d444d40c9808a 0x2674239824906b2 0x1fdc3c887690eae) (w 0x32402284fb010a 0x1a2c292867a81fb 0xce405585b08ed3 0x22022d8c9850fde)) (q (w 0x92c2d887778efe 0x1ae401b831705ca 0xd5c1be87ad053a 0xdb4126824706b2) (w 0x3240228287010a 0xacc422403781fa 0x2141c5889d133a 0xdc07e804509f6))) (q (q (w 0x1a1c294867a806f 0x3f453f8036808b 0x17dc33640378192 0xf8443187d3010b) (w 0x93401b83e501ee 0x3f603587788193 0xf9407b80c90c1d 0xa72064c037049a)) (q (w 0x91412388f51366 0xf941f086b914c2 0x2062064c0c9049a 0x3241c5827301fa) (w 0xf9407b83e10d72 0x212064c037049a 0x3244d8803701ee 0x32612683e107ca)))) (q (q (q (w 0x11cc1268ad509f9 0x14540d1889b08da 0x1fdc3c888451526 0x12242f940fd8192) (w 0x14540d180fd0a0e 0x1fdc3c888451526 0x1e42064c24d0192 0x3f601b831b0632)) (q (w 0x12541bec1770051 0xdf42f9438b887a 0x1e4401b824d01fa 0x1ac17244fb8fee) (w 0xa2035c4931296 0x132413a83af145e 0x1ef403583b308da 0x32427d87cf0bc6))) (q (q (w 0x1ae126803701fa 0x92418583250109 0x13ec1d783b300d6 0x3f401b824d0192) (w 0x1ae13a84c8806f 0xdc373852b0e05 0x118c4a285b48193 0xfb4129893112fa)) (q (w 0x4bc09683d281fb 0x1e441b680fc8617 0x26fc0a040fd8192 0x19ea07ec7f701fa) (w 0xfdc07e43d38a56 0x1e8a07ec5bd0852 0x1fdc12680fd016e 0x1dfc1fd40b78f22)))))) (q (q (q (q (q (w 0x134c21b87a311be 0x1fdc01b824d016e 0x66c3f240b78f22 0x26042de40fd8fee) (w 0x3241b684631262 0xdc19089b30852 0xd441ac82bf0282 0x1fdc3c880b7064e)) (q (w 0x1e4405b832710f6 0xfec39d83f689f7 0x2dc19084fb1366 0x250419543218f22) (w 0x2dc3a082790642 0x218c18840b7806e 0x218c3114279816e 0x2202190c0b7006e))) (q (q (w 0x218c395432b926e 0x13ee05b86ed0a4a 0xf64126887b12d9 0x1b3a2d8c0b707be) (w 0xc7443145b58a4a 0x16d435e45f7816e 0x1ddc24b83fb0f4e 0x11b42fb824d090e)) (q (w 0xd6442445b58b62 0xf641ef896d06a2 0x16d41fb80b7049a 0xcaa1a8c5b108da) (w 0x16d427d83511262 0x118c236832104f2 0x2dc18e836d0b62 0x12c441f835c84f3)))) (q (q (q (w 0x9e401443218966 0xd461d9897a84f3 0x218c1acc0b70dfa 0xecc357435d816e) (w 0x2dc1ac827906ba 0x1cac29286ec84f3 0x1bb4294872686b3 0x1ae41c3808486bb)) (q (w 0x26f205bc279016e 0x14a4385427989a2 0xf8a1efc0370dce 0x2bba259c3b701e2) (w 0x1ae435e84d5016e 0xce411382c889f7 0x2bcc254422784a6 0x19b455f80ed0c9e))) (q (q (w 0x1ae4269835d04a6 0xf8417484fb0a52 0x93405b83e301aa 0x166435c435d8f22) (w 0x216042835d016e 0x26c2a887eb12e9 0x1ae405b8af301b2 0xebc1ce871f0d3a)) (q (w 0x13ec29487cf04ca 0x1e4404283b7008a 0x2163de8ac8808b 0x13c441388c51415) (w 0x66c283409b8996 0x1f3c287843d03e2 0x2dc07e888286bb 0x189449540fd8fee))))) (q (q (q (q (w 0x129a27dc03708b6 0xe541ce83e105d2 0x11342fa85a70b26 0x1d5a2d8c28d07da) (w 0x179c1cd45b5904e 0xcfc1b145e7880e 0xd8e0b38538867f 0x17d63e783dd1211)) (q (w 0x17de32985250c85 0x249430780ed0ed1 0xcaa312c0d50fee 0x174425b83eb12aa) (w 0xc44236883b1256 0x20ac3dc82cb051a 0x209c31285510aaa 0xdc174831d07ba))) (q (q (w 0x2dc02287f7010a 0x24f41ac432b849a 0x24ac45a842307d6 0xdc23685f5133e) (w 0x154c42d83b3075e 0x21419583e10c4a 0x93405b80450fee 0x227c292868a86b3)) (q (w 0x1fac1ac831111d6 0xe741db86250aa2 0x21406a832b07c2 0x93405b80450fee) (w 0x17dc07b860e8623 0x1fdc0428311009a 0xc4602280b7049a 0xe0c2d8817d0d8d)))) (q (q (q (w 0x1f3c4dd84630a12 0x16dc19c80b7049a 0x5f61ee80450622 0x16843f580d10735) (w 0x24ea195c28d094e 0xce4195864b09a6 0xba41918329009a 0x11241fd817d07c2)) (q (w 0x125c05b8037049a 0x5f602283110b6e 0x13432688691075 0xf8418e83230652) (w 0xd662fa864c863b 0xa41ac81771575 0x9340be831d009a 0x16dc24b80b7006e))) (q (q (w 0x93404280450622 0x190a0bec045016e 0x224a18ec6470a56 0x116c2898359907a) (w 0x20f42d1438388da 0x12441c1892b0846 0x5021c1ca7b0996 0xfdc14682bf044e)) (q (w 0x16f412983830852 0xc9c2658a7b06a6 0x2dc01b82e9056a 0xe7402281770622) (w 0xafc4478140844f 0x10a41fb824906a6 0x16f4211843d0a12 0x12542ae84930f5e))))))) (q (q (q (q (q (q (w 0xc441ce8227112e 0x179a113c04502ee 0x2ac0a0833907da 0xa344c387c501fa) (w 0x108c21483f704a6 0x225c24a87af0b7a 0x50215ac311008a 0xcac1988339057e)) (q (w 0x20ec2de842907ee 0xba419384cb14f6 0xc740bb8227056a 0x2dc0be804d0052) (w 0x263a0bec311008a 0x93404242279526 0xad606a8045016e 0x2dc4a7843d027d))) (q (q (w 0x1efc17c8311008a 0xad417c8227056a 0x22c439f830a844f 0x17bc42d844d08a6) (w 0x154c58684b507da 0x1e3c05581410aa2 0xfdc3e2828d01fa 0x11dc49f89870852)) (q (w 0x16f4211822702fa 0x3f61888045086e 0x50605183d31015 0x2dc07e813f0f7d) (w 0x13542f040fd8622 0x4fe18880b709fe 0x11b4289835909f5 0x253c0a084b50852)))) (q (q (q (w 0x11405b813f087a 0xe74113817d0622 0x3f618884cd01fa 0x26ea09fca0d0a21) (w 0x5061d787cf104e 0x121c26689350a0d 0x50409fc3e1027e 0x28c3e189248283)) (q (w 0xedc0a0846d0d0a 0x19e20a0c13f073a 0x27c05180ab06ba 0xe741db8509096a) (w 0x25fc1f042b59416 0xc4407e84cb075e 0xad412680b7008a 0x89c07e85b70282))) (q (q (w 0x2dc022831102fa 0x180424e42b5849a 0x16843f5882b072a 0xa341f68253059e) (w 0xe9c3c7431d8672 0x282436d43278156 0xd6653d85b48657 0xd641958339064d)) (q (w 0x89c2db8141051a 0x3f415a824d02fa 0xc7405b80450622 0x9341138141056a) (w 0x5f402280fd0b6e 0xb2a022c0b70622 0x4fc31140fd85d2 0x1141ef80c9006e))))) (q (q (q (q (w 0x141a09fc24d016e 0x26ec28481418d1a 0xf7424a83b702ee 0x21409f87cf087a) (w 0x188c064824d016e 0xa402283df006e 0x7242cc865a806f 0x196a022c4cd0a06)) (q (w 0x29240aa82e5001e 0x924419835f1412 0x144447a82b1053a 0x13c427b848911ca) (w 0x17cc41e84d5087a 0x11427280450a3a 0x17a2007c98d099a 0x20bc265850311a2))) (q (q (w 0x123409140458a3a 0x584006865a816f 0x121c05b8a591492 0x4041fc84d5091a) (w 0x81c44185030a0e 0xc6c18b81a30422 0x196a006c4cd008a 0x342eb81d50392)) (q (w 0x3c4c68313099a 0x3e23689fa801b 0x11622d82af0b5d 0x1f2a05bc4d5166d) (w 0x2dc36040c99042 0x160c4c44101801a 0x2252091c70d0672 0x9c420c413f826e)))) (q (q (q (w 0x44c072417d91f6 0x118c22b86c10906 0x206c1f583f50246 0x89436040e58c62) (w 0x12403780d30b72 0x27ea037c16302ba 0x165c22781f708c6 0x1b54448806f0256)) (q (w 0x18b42f787890a7a 0x1b9a037c7090fe6 0x44c36042259156 0x1c2c072806f044f) (w 0x1b5405583eb05d2 0x882037c0290fe6 0x7dc32285b902de 0x174428b86e713ee))) (q (q (w 0xefc38584630b82 0x89c0ae40e5879e 0x120c22781650256 0x17bc40d857f01ca) (w 0xfec31686310a82 0xba43f9870b0e12 0xf3c1eb806f07d6 0x3961df86ab0a3a)) (q (w 0xce44c484b71309 0x1bc07283f50e1a 0xefc3f9851d07d6 0x5f2037c3d7079e) (w 0xefc28e806f142e 0xba43f9877a80df 0x1c2c0378707084a 0x48a072c3bf0e1e)))))) (q (q (q (q (q (w 0x236c231870d07da 0x1c24318881b08fe 0x10941e782e90fe6 0x1c3c385806f0e0e) (w 0x48e1df89f7063e 0x1fcc09186030089 0x1bc383842505d2 0x48e1df870f0e16)) (q (w 0x5bc0bec8750dcd 0x3940b281230c8a 0x3961df870b07ae 0x27e2091c3d710e9) (w 0x70436085ff0e8a 0x16e40b7853b090a 0xba43f981230dce 0x1c2c0378707084a))) (q (q (w 0x191407283eb0e1e 0xba43f980ff077e 0x1c3c3858707084a 0x174207fc06f077e) (w 0x18c440d847f08c6 0x3941fc80ff13ee 0xba40378707084a 0xefc3f9870f0e16)) (q (w 0x396128840680df 0xfa41b685830eb9 0x11fc23187cb0e9e 0x3fe21286311036) (w 0x34c1cc802700a1 0x14cc08585430c5e 0x1a5437b87050432 0x36410f405182da)))) (q (q (q (w 0xedc289867d03ee 0x109402884eb096e 0x1e242c9853d0e1e 0x15042bf87cb0e9e) (w 0xe740a78463077e 0x198c07b806302fa 0x3dc07f83bf02ca 0x18c440d847f0cc6)) (q (w 0x1461df870f084a 0xefc33183ab0d81 0x78c10b878e81ff 0x4ac07f86d50156) (w 0x89c0b0804902ba 0x1e2429e81650d56 0x3fe1df862d0aee 0x3fc37380fb10e9))) (q (q (w 0xefc0b280510e0e 0x120c23185e880a3 0x198a07fc6311036 0xccc12a412381ee) (w 0x14cc08585910ac2 0x211a0bec46708ca 0xfa210bc1f708c6 0x85c276836d076e)) (q (w 0x142409d42178cfa 0xefc28e88b5075e 0x85c10e422787ea 0x206c2bf80d90906) (w 0x18c42a089110e9e 0x1fcc387870b0f96 0x11f210bc06f077e 0x138c27389890faa))))) (q (q (q (q (w 0x226440d84850846 0x147419c87890c62 0xfd42fc88f8843b 0x139c231817d0e12) (w 0x12142418423085e 0x1e2431888991036 0x85c0e1821d0e1a 0x1c2c34a86f70e0a)) (q (w 0xefc38387f30e1e 0x1bc0288123044a 0x3fc1df87f30e16 0x1c2c3f9806f00a2) (w 0x98c33140ff877e 0x14741e683b70f9e 0x1a9433e4123877e 0x7dc10182090dce))) (q (q (w 0x3fc212877a82fb 0x1fcc387870b00a2 0x48a028c06f077e 0x1c341e8806f0882) (w 0xedc33e80a3123e 0x10141ce83bf0fe6 0xe64145862681ff 0x1e2431485930666)) (q (w 0x247c38682270e12 0x1f3c33e82650146 0xf0c07f8707076e 0xefc3f986f70e0a) (w 0x3fe1ce805100c6 0xa8431382650f9d 0x164c31483990666 0x3fc36a87890156)))) (q (q (q (w 0x1bdc38283c3073a 0x14403183bf0fe6 0x2ac41b859e81ff 0x6ec53281830daa) (w 0x70436084e9096e 0x14743e587610e9e 0xefc19c870d0662 0x198c58586c08247)) (q (w 0x9b41378122842f 0x198a091c3bf0e1e 0x48c313829f1396 0x1bdc38283c30666) (w 0x18a2091c063077e 0x9540548773069e 0xc142d485610a5a 0xdb41b582670c4e))) (q (q (w 0x3dc4e583e9053e 0x48c3c488990cc6 0xf0c031805101fe 0x1c2c34a86f70e0a) (w 0x1bc1df87f30e1e 0x6ec0ce823080a3 0x2d0406981c10b72 0x158429682550096)) (q (w 0x1c14314834f0fb6 0xc0417d86950dee 0x18e29e86c10c8a 0x1f6c25c82170e19) (w 0x2ac05486d50a5a 0x1bdc382851d00c6 0xc0417d870f0d2a 0x25c401440638c8a))))))))) (q (q (q (q (q (q (q (q (w 0x1dcc44387070382 0x14540fb874a81ff 0x3e441886e700ca 0x12dc03180d501da) (w 0x1b04322870f01fe 0x18e3c4853d077e 0x80c0be816f0dcd 0x3fe0b7848280cb)) (q (w 0x238c23181238dce 0x48a0bec3bf0a2e 0x16740dd844b0396 0xe6c01681830546) (w 0x2ac1d281e30b3e 0x5f40fb80650daa 0x164c1df86950a3a 0x206c31685770f12))) (q (q (w 0x1b042a0857f0c62 0xefc322863300c6 0x244440d8796805b 0x5bc1df870f0c62) (w 0x1d2c0e181fc80c7 0x18c17d85951222 0xdc434a86f70e0a 0x19f406a870f06ee)) (q (w 0x3e4373816f01da 0xb41b683e9077e 0x19f2016c3bf0c8a 0xe741df83b704be) (w 0x19610188e280c7 0x2bf2016c0630059 0x5bc48886c10382 0xefc32286e70b72)))) (q (q (q (w 0xefc03286c080c7 0xb419c870d00c6 0x1c2c3f9806f00a2 0x21c05c4063877e) (w 0x14b43d28549007e 0x99406b89250096 0x1c141db87cf0cfa 0xe7419986950dee)) (q (w 0x14f42a586d50156 0x191403183bf0f12 0x1bc0288663005a 0xfe1df870b0fe6) (w 0x109438381c712e1 0x1aac001861512b2 0x249402583650d82 0x191434a86f701ae))) (q (q (w 0x1e2429e83330672 0xe1df87cb0e9e 0x12f40468211035d 0x19f436081c7098e) (w 0xce4386870f0006 0x1bc0288663005a 0xfc1df870b0fe6 0xb655186628007)) (q (w 0x198c1df81cf0d81 0x1334001403f877e 0x18e01b878880a3 0xc28e80510059) (w 0x36433e402d877e 0xc01f802c80a3 0xb602a83548007 0x17b201fc4a10c59))))) (q (q (q (q (w 0x7ba02ac51d0356 0x3e432a4065938a 0x21e06b887280df 0x1e205cc31b0925) (w 0x18c203cc0570032 0x19d45a5412390da 0x1fc19e417d857a 0x12bc01681f08357)) (q (w 0xc0c1e4402d8322 0x7f61c283248397 0x87655f82178f9e 0x2b72112c49b0735) (w 0x2284289424d822a 0xb5424a425f840e 0x3b40be42638f3e 0x6444eb832082fb))) (q (q (w 0xa3409141998332 0x6ae1a981aa8247 0xfda138c55901a5 0x1f8a150c1ef026e) (w 0x201424c42af83a2 0xaf619c8a50856b 0x1b3416ac6c10d92 0x1474121806a85f7)) (q (w 0x18fc494867680d7 0xc0606a80fb01e6 0x147447282b1120d 0xac615882de860b) (w 0x240c1a180270b15 0x34c2c98b010c12 0x9b405087890a7a 0x1bb2188c61f1112)))) (q (q (q (w 0x4b4414431d91ee 0x14f406981e3004a 0x78e31685770f12 0xc7e1b783730b29) (w 0x14ca190c8ad094d 0x59e110816702d6 0x26720b5c7a506d5 0x9ce17182e504e6)) (q (w 0xf92192c0f90cd9 0x1f34336432b876e 0xdc460866c86a7 0xc9638b8037064a) (w 0x18121aac4db0fad 0xfb44c4435981b2 0xdc399833906bb 0xeac51a8563096e))) (q (q (w 0x4dc0a9872d13ce 0x19b408987271026 0x364343435f840e 0x6d60da81f48707) (w 0x6fa1d3c5930865 0x6dc0d181b70362 0x27ba0d8c35f0312 0x6240db81b1026e)) (q (w 0x6240dc41b186be 0xf2601b862c86bf 0x2aa21afc4d506bd 0xefc18c805b04e6) (w 0xf4e1df831907ca 0xf5e37a80d90d15 0x1b7a1e9c3d30051 0x9c29643df8156)))))) (q (q (q (q (q (w 0x96e12d841c8833 0xfdc5448457135d 0x10a626b84a50956 0x2ab2217c9b30201) (w 0x15ac09944378532 0x110602485be8267 0xf92229c0ed10f1 0x2bc2243c3b701da)) (q (w 0xa0442e448d80fa 0x1762049c093012e 0x1d2140c37f070a 0x1cc0384075817e) (w 0x1ce22c82e080e3 0x1c4a248cb310cc9 0x6c435a449b9012 0x21bc2ba856c8363))) (q (q (w 0x129626a87e88943 0x27e2253c51d12bd 0x62c00544ab838a 0x276430f44b98a3a) (w 0x12f41fc839d086e 0x132e06a8ae1031a 0x2cac26bc1a10375 0x44408984b90996)) (q (w 0x28d43f181730956 0x148c28e83bd038a 0x1d940e544ab841a 0x5cc40887350ca6) (w 0x71451a80d50fc6 0x6ea0e5c4ab077a 0x72c1ce84ab897a 0x72e10681c50a3a)))) (q (q (q (w 0x144a25cc18d15d9 0x714106851d09ae 0x15042ff8a028997 0x28e438d87f502ca) (w 0x6743898717147e 0x6ec4b88ab10342 0x14742658463038a 0x68451f81ca833b)) (q (w 0x67428e81bb1562 0xb320cec029038a 0x1401d41c585ee 0xe43fe803a8397) (w 0x147426a80ea8073 0x2fc52f403b8a3e 0x80c4d78963097a 0xb8c2be89fa8997))) (q (q (w 0xacc23a44d78e86 0x7c426b8a2b0b82 0x4dc4f381610342 0x28941ad44d78406) (w 0xfec36787d90836 0x5cc5978a330c7e 0x1b0c28e816102ca 0x138e0b9802886b7)) (q (w 0x204429087cd0ce1 0xec3f9881106a6 0x178c3e7403b8236 0xd4e18b87c907ca) (w 0xea272c91d0b3d 0x16c172403b8456 0x8ac001819c89cf 0x444014403b8076))))) (q (q (q (q (w 0x136441281ba89d7 0x31c37944ed832a 0x282a278c6ef0dda 0x1c6227bc2491032) (w 0xdd41e344fb86ea 0x141e02f8028878f 0x190a075c19d01d5 0xd861b0867b01ae)) (q (w 0xda288c9ad006d 0x12fc15f453b833a 0x4065428100857f 0x62a25fc24711b5) (w 0x9ec035418b838e 0x6291800080d7 0xf4a016c51d0059 0x149407443d381ee))) (q (q (w 0xd4e1df835281d3 0x2ae22a1c8f511c9 0x14744b44549806e 0x1436082850c8abb) (w 0x10ba2b5c0d90e8d 0xcc01c442f950a 0x15b611d8b1a8073 0xc2a073c52b01cd)) (q (w 0x147404d430b820a 0x61e29281868137 0x21adc35b0d95 0x14845a0400189be) (w 0xe600280388a4b 0x2cf2295c1c913f9 0x1d3406945758a4e 0x6ac21484b08aef)))) (q (q (q (w 0x80c0f8885513e6 0x1d0c03682e28853 0x8ac40880ea8afb 0x194c290864e81d7) (w 0x164656c88068b07 0x35449280f300dd 0x18dc026806f8ab2 0x3ac07d80f90076)) (q (w 0x1666290866c81e7 0xf0c290822b0649 0x3e4338422b81d6 0x3ac037822b01d6) (w 0x3cc114858280df 0x3ec037804d0c7a 0xee1de80eb0076 0x14ec28f406f8236))) (q (q (w 0x3ae01d84d501f6 0x13340758a3f02fd 0x3ae1de803b039a 0x1dd2079c52b0075) (w 0x7341de84cd07aa 0x1ba079c0f30076 0xec54280f3033a 0x1be59986648077)) (q (w 0x173a079c84d072d 0x2a44069417f8412 0x24030419d8f1e 0x252437a4061800e) (w 0x8a61d18310839b 0x2352115c0ab0b2d 0x115c48043118382 0x131c4c743258926))))))) (q (q (q (q (q (q (w 0xf5655a8162877b 0x19ec321804d1321 0xdc06a80ed01ee 0x128c0c183548a77) (w 0x160e24b83eb07f2 0x71c0c587850015 0x2cd4385459d8a3a 0xd5c3a086588b43)) (q (w 0x1bc417986e686af 0x16a626887dc8b47 0x86e03f807d0435 0x16be1b589e10d8d) (w 0x5322d8c18d0cdd 0x11cc28b414d84da 0x2672136c94f0492 0x284c5548abf03fa))) (q (q (w 0x21e443041fd877e 0xa22dac3b70966 0x83456145b7820e 0x18fc23486c88b7b) (w 0x1b22234c6cb0cee 0xfb447b41a5834a 0x2c540f745c184a6 0x173e1038191165e)) (q (w 0x71421180170509 0x151c3dc89c300ce 0x5e0b782f71036 0x19e0f9848d03dd) (w 0x7161e683d10129 0x108c3768197080d 0x267c42d822707d6 0x23ac2a989091256)))) (q (q (q (w 0x190c373804d13ca 0xecc1d7839d077e 0x1f3c1db8361079e 0x19f44398638844f) (w 0x2ac2a0857f0c0a 0xa160e083b7077e 0x182c00b899f0dbd 0x1236445804d0aaa)) (q (w 0x151e05180ab0cf1 0xa143218a830dcd 0xefc1db8361006e 0x12362468640850b) (w 0x151c14286d50da2 0x1f3c141801d06c2 0xebc1db839d077e 0xa160e283cd079e))) (q (q (w 0x28c141801d0919 0x19e436a86d10f9e 0xebc1db839d077e 0x12360e283cd079e) (w 0x15ac2ca80e906c5 0x1a1c38f869d0e6a 0x5942b5868486c7 0xa241b184950f46)) (q (w 0x15fc11d83331206 0x12d407987eb002e 0x1342a885550a9e 0x18fa00bc2651116) (w 0x14741cc85930112 0x3cc4b9862881e7 0x192431d863903f6 0xf341e7839d002e))))) (q (q (q (q (w 0x9941db80ab006e 0x5e0e2801d0506 0x12540b287f901c5 0x5c33e80030c8a) (w 0xdc1e783b7077e 0x14140e2801d0506 0x7141e6851d0506 0x5e3e7848d050a)) (q (w 0x1f3c00e80870c85 0x2ac00b867b0dce 0xdc1db83bf091a 0x743e74017838a) (w 0x279a071c3b706c2 0x59400f8029027e 0x69c2a0857f0446 0x81c04580970382))) (q (q (w 0xdc1e683d10016 0x6c00e80e3002e 0x24a00dc1c50f9e 0x81c3ef819f0336) (w 0xecc1db801b0012 0x714071801707a2 0x1bcc3aa89d2802f 0x1bc417b891f0952)) (q (w 0x134051822711d6 0x5c321867b0dce 0x1f3c141801d04ee 0xefc01b81c501c6) (w 0x5e2de83b7073a 0x7e01d801b8cb6 0x161c32f86050ca9 0x20b401b851b0cba)))) (q (q (q (w 0x6c0c480648117 0x6ec0d24093840e 0x17a44cc8a7d013e 0xe7428e800308ea) (w 0x81c00f80370766 0x247c33740978126 0x196c0c48a7d013e 0x5c00f8037073a)) (q (w 0x1ec40cc87e681c7 0x25c07184c70322 0x22a049c2070126 0x12c419e80810382) (w 0x147432d84c7031a 0x7c00b83af076e 0x164c04440978126 0x195419c839703f6))) (q (q (w 0x20b401b865d0cbe 0xedc1ce851d0a8e 0x6c049801f002e 0x5e00b80970cde) (w 0x22c2cf82d90cb5 0x195432e81fb006e 0x6e2a3851d0cbe 0xfc0c18aed0d75)) (q (w 0x7e01b86e10672 0x7ec54087510441 0x146c29f858701b2 0x2bb433b803f8052) (w 0x272044c0370a8e 0xa042ec83e904fa 0x69c04482b50a76 0x151c25e81ad099e)))))) (q (q (q (q (q (w 0x7c01b87890b26 0x5c00d8515096e 0xfc373408b877e 0xefc00f808b0cfa) (w 0x12dc00d8547006e 0x167200fc0170a2a 0x59436e80290f42 0x1d2c14686410d76)) (q (w 0xce406c839b1116 0x151c37086790daa 0xfe3c485930a7a 0xfc2cf81830111) (w 0x7c0fb83bf0036 0xad201fc547006e 0xcfa044c0370c26 0x219428581a90316))) (q (q (w 0xfa435e839b13ee 0x14ec32185930256 0xa0404387890456 0x1b4437983390112) (w 0x7dc01f867b0dce 0x5c1df851d003e 0x7e00d8547006e 0x227447b88a90de9)) (q (w 0x11c4376819707d6 0xa1c432834d08c2 0x7c00d8017077e 0x21e1988054807f) (w 0x164c42d803f0736 0x8ac3c487cb0256 0x151c01b86d10de2 0xfe0fb8003003e)))) (q (q (q (w 0x1a3c3fd83770d9d 0xdac1a481bb0d8a 0x36434140898a3a 0x2241638253033a) (w 0x226429e839b0c52 0x2a8c1fa87890b26 0x12f426381a3095e 0xc2a380170a3a)) (q (w 0x6c01b803f010e 0x36433b403f803e 0x1d2a045c19d010f 0x1240af8165010e) (w 0x14f42c984990116 0x62c0a180290f12 0x154198833d0012 0x6c2a380370a3a))) (q (q (w 0xfc00f84bf03ee 0x27dc4e5403f877e 0x5c01f88c880ab 0xca44e5403f803e) (w 0x1b04445863e810f 0x29dc045c7890a7a 0x68c04383610052 0x131c1c7851507ee)) (q (w 0x14742368473097a 0x151c01b8017077e 0x211401f801f0036 0x12dc3b9401b802e) (w 0x196c2de801a803f 0x18a00dc01b0076 0xfbc4c4403f8076 0xeb41a78349134e))))) (q (q (q (q (w 0x14b429a85c50bb6 0xe6c1d28289051e 0xce401f859312de 0x198433780370156) (w 0x196c01d86630cae 0x6c05a83bf0786 0x197400b801b077a 0x11c0218054807f)) (q (w 0xfc07680170196 0x37431f40438036 0x133c02140478d7a 0x5c108808d0a2a) (w 0x194200dc01b007e 0xfe37987331386 0x261a021ca550051 0x259202ac01b002e))) (q (q (w 0x81c03240639606 0x19600d8017097a 0xce412980890735 0x48c3978725123e) (w 0x1e2444c83c90fd6 0x111c04f88fb006e 0x12f4121812b14fa 0x118c23a81a71142)) (q (w 0xfec28e85170a2a 0xc00d83bf040e 0xe00b805500ca 0xc01d85bd0cb5) (w 0x1f9c0d387e28007 0x15400b84bc80ab 0x5c28a80030036 0x69c57082fa80ab)))) (q (q (q (w 0x6c1df81f1013e 0xf243f580170a2a 0x81c00b84bd00aa 0x5c001893f0036) (w 0x18c4421844c8007 0x15601b86ef051a 0x3fa00dc2070035 0x6c464406585ee)) (q (w 0x24d2001c0170006 0x52448a4017834e 0x161c05e821f0442 0x7ec2cb401b8a9a) (w 0x9a42ca4087814a 0x4a409084088113 0x2b040d188828127 0x2761dc849e812f))) (q (q (w 0x185a05ac9e30d91 0x251c49540bd86ea 0x7fc47740cb88da 0x3ce0c481be81c7) (w 0x3fe37880dd0c9d 0x18da090c17d0cbd 0x48609080dd02fa 0x1242094c80f02c1)) (q (w 0xce44a9413f8076 0x6960e381b68293 0x14fc0f2865f0306 0xdc28d812b0076) (w 0x2c0888add0da2 0xec36880ab0076 0x17c54f41a98052 0x6b60d4800b0052)))))))) (q (q (q (q (q (q (w 0x15c20e2c4db11ad 0x7143768ad10526 0x1b9401b86f307f6 0xec37781d90d26) (w 0x89c26c89d0844f 0x44456e812b0306 0x13640ca89d0844f 0x71406484f0832b)) (q (w 0xdc113819507f6 0x6a40d680290076 0x9ec59c40c98016 0x1c820cac0050486) (w 0x6a620183fd12aa 0x1e4a0d6c37506d5 0x6040b041c58076 0xec014805f0222))) (q (q (w 0x3541a981c4844f 0x7040c481b68457 0xec01b82779222 0x59400280070192) (w 0x8ac02f811102c2 0x111a113c2270052 0x136c20f4195832a 0xa408880f28457)) (q (w 0xdc09f827681e7 0x59400380c90076 0xa4088800502c2 0x29ba064c22700b2) (w 0xc6405d8305048e 0x3cc28e8a1f0192 0x8ac0b08add000a 0x44453388cd032a)))) (q (q (q (w 0x16611380590052 0x44402c81890349 0x2b1c01440598052 0x16426a8005039e) (w 0x16426a80f28193 0xbe40e38b0881e7 0xec06a81c50032 0x29e00280a6832b)) (q (w 0x65409f41c58052 0x65621b8028827f 0x30e14c80c308bd 0x616002805d0309) (w 0xd82113c05b0051 0x8ae41682f907a6 0x114210ec0030439 0x61401442778586))) (q (q (w 0xf9455783e284f7 0x124c3b6813c850b 0xc34553829708de 0xa5e0248834827b) (w 0x4140848a530d35 0xb1e0ff8232856b 0x243c4fb85b51435 0xb661db800307ca)) (q (w 0x10d217dc3750e6d 0x293c1f240c18182 0x187c2a0884e860b 0xcf60b783030a22) (w 0x1b3219fc3750ae9 0x132c4f5434d925e 0xd2a1b1c13713da 0xd2e390869f042a))))) (q (q (q (q (w 0x70c154c2a90f01 0xd2c1118481090a 0xe3e390869f03f2 0x1b8452a8a7514b5) (w 0x112435b8425071e 0x1354366438f83ee 0x18741c787370a3e 0x1bcc2a0857f0bfe)) (q (w 0x1ca43998213006e 0x1bca1c7c34d07f2 0x8860b281750442 0x1df40b2829701a5) (w 0xf9a14bc51b0e96 0x1ada139c3bf04e6 0x222c38642218442 0xf363b5800e872f))) (q (q (w 0x20bc4a784cf0a31 0x3a42b743cf8626 0x1c8436684450e6e 0x1bcc0bb84890ca2) (w 0x13ea1e8c6b702ea 0x1cdc13f84e901da 0x2340d784b7099a 0x19bc21186b714ee)) (q (w 0xe5a13fc6cd0382 0xf4413f848f079e 0x19440fc88031222 0x5940ba81770de6) (w 0x1e2429e86b703b2 0x1d3c0fb851b0b0e 0x265213fc1830f96 0x124a1cbc1c10306)))) (q (q (q (w 0xc21e7c95713f6 0xee40a185150576 0x1adc482857d02be 0x48c386403188da) (w 0x11b439784630062 0xa4c4db89428063 0x1bfc34f81231502 0x11b439784510e42)) (q (w 0x9fc0fc83cf08c6 0x210c46e859703ee 0x14741cb42938c62 0xa1c14989110062) (w 0x118c236872f08a2 0x14f40ec8803079e 0x18c442181f70f12 0xc62cb88dd04fe))) (q (q (w 0x1bcc13fc03b0d99 0xda018c0310527 0xd2018c03104fe 0x2f438c42bb821a) (w 0x1ca439b866f043a 0x7043668a770a56 0x60446e89110306 0x1ccc35b87210dfe)) (q (w 0x1bcc01b81650062 0xe5e5268484817b 0x6ea05ec27f0179 0x1b341e8c1cf09aa) (w 0x15bc0e1891087d7 0xfac39b8a4d0696 0x7e43a781830cde 0x1c842cb87cb11ba)))))) (q (q (q (q (w 0x1bcc1a5c0310e66 0x3ac366427f84fe 0xc6018827f006e 0x3ae37980370695) (w 0x194413fc21d0cdd 0xd2e294891102de 0x58401d811301d5 0x1adc06980490d9a)) (q (w 0x14442ac80bd817a 0x3ae37080030e32 0x19bc1f5c3ab0d99 0x1b32075c12b01d6) (w 0x2bb2075c0eb0aba 0x19bc36683ef897a 0x3ac3708af5073a 0x3ae00187190a22))) (q (q (w 0x3ac1f580ab0dc1 0x3ae00187191532 0x19ba1f5c39d087d 0xe740c340eb81d6) (w 0x57c16e846087fb 0x107e0cd83548807 0x1ee44ef804f0a6d 0x1ee44ee80890c62)) (q (w 0xf441140898c62 0xf450f443f85ce 0x1b3201ec2610a5e 0x10fc00a803d0226) (w 0x1cbc044870d02c2 0x1d9c30f83490742 0x1c8407582130a22 0x57c35b869f0dfe)))) (q (q (q (w 0x1cbc044870d00b6 0x1adc39086ff0d3e 0x1d9c30f83a10692 0x22607582130a22) (w 0xc6055834d0061 0x57c41a812b0dc2 0x1adc075821300b6 0xe3c0778874888b)) (q (w 0x4dc37080ab0b2e 0x3be07586b70256 0x1240698391138d 0x111438680ef02be) (w 0x18c43dc86b70112 0x1a2423b87890a7a 0x3ac109861f0746 0x82452a40898a22))) (q (q (w 0x57c0248a8081df 0x144407582130d6e 0xe3c0958030871f 0x1a2435b80ef0dc2) (w 0x3ac109861f0746 0x4ac05e40318a22 0x1e2429e838f0156 0x2f628880eb0426)) (q (w 0xcf437989ef1409 0x1a2405e86e10412 0x3ac109861f0746 0x22432880310a22) (w 0x3ac28f408988ee 0x144417d8766817b 0x77c0eb0426 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8486502173637977514081),(1,1843423),(6,1121528812863611072),(7,1085496716839944380),(9,999913480378728583),(11,1802425),(13,4828285578997270839331807096666725038810177562),(15,1103448436743397464),(20,174),(22,133605831205051),(23,614090803521227667738425557089),(24,8929282574352529498192),(26,1053944579198673062),(27,1572993),(28,8191286714466965872779),(29,1581239),(30,579425459811472533093126094982),(31,911197017781428493072353525839),(33,129205234262192),(34,1062978719844016334),(35,105565331259425),(40,927827290380312609),(41,614087780911355069657749913697),(42,8633940977004730507328),(44,1117006519592214663),(48,113259563843727),(49,102815746982023),(50,111225898279994890541080593),(51,846779545692635279),(52,136905708208312),(53,1112517766459023561),(54,130306356682952),(55,123155772538913),(56,66498631664601462463430801),(57,71637525718743957326094478),(58,66800826086393288456257672),(60,62870636662092568835793031),(64,1108001519159402643),(65,203417369329699),(66,1085491220154351776),(67,576496490391093277),(68,8929016827889587069008),(69,7600878292673944092698),(71,13355960682153647923242),(73,1612345298024603689),(74,118757994471560),(75,136905506914520),(77,9187591072521666699480),(78,133604958503069),(83,8634008573885799587975),(87,896330855206393169521863557162),(89,129758144512187),(90,1053968768856645731),(91,16711876791),(92,1085497266461343889),(93,70730351738687069399425195),(94,16510763122),(96,72846082666528057452789920),(97,8707921670763091452043),(98,30225580658765484817399823),(99,1666395091227172914),(100,932347939485065351),(101,1085496717980967118),(113,133603616317610),(114,1612345848116297801),(115,36574175444400737622622240),(116,11806461178465904492561),(117,16242172018),(119,1117025756146049104),(121,113812004331655),(122,1117015865373171770),(126,1504317179809054734),(127,1080969473349779489),(128,136905372663886),(131,8670987631525918793884),(133,1819509227992186914),(135,19730333735),(140,16443343048),(141,16711925943),(144,72846082666519258004062241),(145,576520133112619050),(148,74962293209700666021634190),(152,297269464196800522),(153,1819512526527094794),(157,1108019665061036244),(158,72846451601408981753872522),(159,123157584338977),(160,616567892599378002564086988944),(164,190223229730875),(166,25942769225122153660669548427196984680334556897306),(179,7870367246531306637117307849277457),(181,846781213263659743892046364682),(184,33853612518724932483694608),(190,1085491220153868441),(191,1094477525533565062),(194,8486434621845811880075),(195,8117112376369988698144),(197,135252212392083),(202,129207784562827),(203,1035941176878358592),(204,614092012926716692373922341039),(206,1288131758478589966),(210,100617260679321),(212,24832262245),(213,14832787611),(214,1540297599524421702),(216,131953946189936),(218,9113533846159560597658),(226,1053956124741918855),(229,1035949973978701963),(230,1117015865776078881),(233,136905506881729),(239,7505387926515887301920928452657211),(241,21269818397994202042170994897256185882),(254,8301967174510170022033),(256,1121502422637977753),(265,133055806062625),(267,1013431976781357201),(269,136905506381971),(270,15100747921),(272,792354774046857912038952763424),(274,12765664867394949373978),(275,13892722831),(276,316942876781513336416477904925),(277,113812339654689),(288,14794739153262386675778),(294,1040445325121503367),(298,103375185313602399072010312),(301,8560329705973458714759),(303,15839223978),(305,74962293151167066548863143),(309,891425031574052344718489354278),(310,1085484071852146845),(312,70370891874318),(313,8302030243050049241230),(315,109411771653773557225807914),(316,136905506963668),(317,1035941726299537547),(319,133056007643250),(320,129207717535897),(322,8302034753246746378393),(329,16241279040),(330,262473514573395310948597170186),(331,581888342203132635405307084826),(333,121509860958346),(336,8486524694388450672815),(340,32947139744646767346778146),(341,1058448728716075162),(343,1085473625686270105),(344,8191349778607792300230),(346,199027308748835),(348,68010268631032906560807060),(349,1053944579198672935),(350,1558308700170084378),(351,136905506963666),(354,12765561274708250542095),(355,106115422879904),(362,12766200854581726830618),(364,72544183266517527542603921),(380,123158188490785),(381,1117025756146049113),(383,1558308694733742091),(384,86446498006573949735526459),(386,8892344075503913009312),(389,33853944821344631574192171),(391,116562259992721),(392,833236304170287136),(398,886434588447054839993682411584),(399,15052993577442018426946),(400,576519583088377935),(402,596758131813980357348623253679),(403,369335855334293518),(405,1013431975908999325),(415,544997683829006368),(419,13726043988680449474610),(421,73148313634990718657691680),(422,133056410927218),(424,16175079629),(425,132506252337312),(426,127005875388591),(427,1085495068377948360),(428,11806492703664504242205),(429,326709956706789564527225105986723041624096),(430,4722888963655520280658),(431,1121499123901980838),(432,105563586428961),(433,8855495625550784323759),(445,12987052816778052313120),(446,16174686353),(449,1080949679992610849),(453,1121528812326690961),(459,7464540825551798430111341952499760),(466,190221686292539),(467,235852962283546),(468,1585329197751664657),(469,122608097353881),(472,9187491980133442781341),(474,8265010643115799937057),(478,16309256349),(482,1504253408134668358),(483,12987084355170791555104),(484,3408064),(486,1085496716839846064),(487,132506990379184),(488,136901480038553),(489,123708950913169),(490,932341341542989970),(491,1116998271174115361),(495,131953878499355),(501,16711647325),(503,122610311946393),(504,123624987840968476691284002),(505,194621209395299),(510,4464530948985931104288),(513,71032730835097308901007530),(518,1612345298024783910),(520,128106460790951),(524,1751941491162628111),(525,9150693078025170075814),(527,127006009647279),(528,1040455772025577647),(531,1008919579114192929),(532,1099011912694718642),(535,1121528814138654798),(536,869298093920854161),(537,190223229730842),(538,1085491219751624864),(539,1058470171138973835),(541,1053947873035296801),(543,8634076139426088837262),(544,11409866767),(553,8302034753246343700633),(564,8855491097759417761871),(565,1058470171071963274),(572,579425762153675467284199104716),(574,188024206590022),(579,1013431975908974745),(584,123158188458017),(589,8634112177563386011744),(592,75264709150085300732174543),(594,136904298848439),(595,1099011914909606109),(597,135254695674039),(601,1013431976445845649),(604,133605629550745),(605,1639371844329496620),(606,1802419),(612,8634076139976448901318),(613,914336839779041441),(619,4868328012822876061128256260456590),(625,12953460881),(626,74355727132347923939418138),(627,8191291231262276444305),(629,12282290311),(630,133603213631642),(631,576519582752784426),(635,72846082666534654858330288),(638,8486502192334641946826),(643,13892706439),(646,3911160127781303812106),(648,133049564938337),(653,3539072),(658,544997684231733304),(662,213859441065994),(663,8486502186836680622214),(664,218257487577098),(665,1747451633954258978),(666,222655534088202),(667,224854557343754),(668,1842027226129039394),(670,3514655),(671,3547451),(672,3383424),(673,8486502187386772455563),(674,614091105900292574227858055366),(675,12483526683),(676,614087780911395617997314596928),(677,3514653),(683,1013409982455160910),(685,1769969632091111458),(686,122608097353898),(687,14499591248083033849922),(688,3187015),(689,16309272759),(690,3186983),(692,1288070727261700107),(694,34760307036575886028849162),(695,513465336524537896),(696,297269464666488842),(697,70730425516612727025139738),(698,508960090113040416),(699,38688024574640083901300750),(700,8302034751047320739985),(701,129207784136843),(704,596758433233301074223644999712),(705,13651613032277540233298),(706,85772108046369),(707,3547457),(708,3252597),(709,30226244885683271100547082),(710,14647165200672710262850),(711,3285347),(712,108203325476538536287412239),(713,3514715),(714,15052993570294320398402),(715,576493741612023834),(716,131951596937337),(717,112443752355270242096283730),(718,1004403333962866826),(719,576493741612089370),(720,1080990368231456839),(721,8855365002463449587776),(722,73752592536779443454320793),(723,3514703),(724,136905506881689),(727,12618608887593540714578),(728,100617327673458),(729,3449175),(731,1058470169864003740),(732,927847086018904097),(733,129205167063182),(734,15101075609),(735,11409866894),(736,108203325485551235583762511),(741,9187559541275551695048),(743,1099011915849130171),(745,14942407690241203339330),(751,500915750973232424705161973518060919259202),(754,576517382521610257),(756,1933497),(759,3416427),(760,9150638968851158327395),(762,73148904475798215396540577),(766,576505837582368838),(770,96718788228419618752167965),(771,136905506832571),(774,1085497268072218825),(779,21270102386405180730532719012201644064),(781,576519582350196815),(783,576514084792041504),(784,851283146124828765),(788,70374918864922),(789,96768767647759),(790,3408000),(792,3473536),(794,9150670554527931408584),(854,4722659249284238802973),(855,9187564037178396377293),(856,38689205292380284388638749),(857,1108019114164297941),(924,134156593627341),(926,196819561537603),(932,1117024664016519257),(933,576496490458251296),(937,123157785346075),(940,36574286124865180886564896),(941,1585320401054597185),(942,13872496542763753201752),(943,38689205292379183065022478),(945,1085491220020134095),(947,576514084523606048),(951,3481959),(952,4722884455657577693222),(953,544999334170386520),(954,16711999710),(958,3547423),(959,16309346526),(961,1058448728514674830),(963,123160135016604),(964,3506304),(965,8855301932278463569979),(966,108207937477850171492286534),(967,157234122457102),(969,123158188392481),(970,576527279267119136),(972,1020099166546597742856454406176),(973,1040428282691068039),(974,8302034746099316695182),(975,136355079839911),(977,132506923630800),(981,132506923581642),(983,132506923434160),(985,102816283861146),(986,3514721),(987,190223229878298),(988,3481935),(989,1035933474257379361),(992,38689205310397982976852000),(997,3440768),(998,123708951240857),(999,15101305032),(1004,136354475720793),(1005,14315123807345938333762),(1008,72846451542859436610936974),(1012,16510623951),(1013,3416411),(1014,75264709154586151379206328),(1021,3689727160546352496674),(1022,1040432130981970062),(1023,6899906528621179781254),(1024,8486340029205837258813),(1025,8929061886975671803965),(1027,13208413754460270542886),(1030,932347939015483531),(1031,74962293209700666021634215),(1032,136355549806721),(1033,103366643867818),(1034,1085496717913587888),(1035,1004405533590347923),(1036,132505715417264),(1038,1085463728873414798),(1039,1058449279075868826),(1040,3449203),(1041,8634076139426088599690),(1042,12550873242),(1045,3416435),(1046,105563586494497),(1047,132505379938511),(1049,132506923581610),(1051,16376365117),(1052,16510279846),(1054,16712130787),(1056,111830102944390724457275474),(1057,3481963),(1058,1933532),(1061,8892330556458223648903),(1064,1121520017173250208),(1065,133603280773274),(1066,134155184119995),(1067,16309387452),(1068,9076883578784056991945),(1069,3449191),(1071,9150670557827942711496),(1073,136904298930380),(1075,8634112159971199967296),(1077,1058442130840731787),(1079,123709286916303),(1080,1085491219147604166),(1082,12953452704),(1083,1013431976446238880),(1084,1013431976714641568),(1086,8670879544034477555811),(1087,74660061741312600339505294),(1090,124807925784691),(1092,576514084792107040),(1093,1288072926284955665),(1094,14564352146),(1100,3514711),(1101,1121530463808970936),(1102,123709622419609),(1103,1558304301116940317),(1104,16443203754),(1105,999913480378343563),(1106,38689205310397982976507930),(1107,136905506963639),(1108,136904164737240),(1111,576504187979350030),(1112,1630361895557636173),(1113,16712098018),(1115,8486322025257252274310),(1116,106113610784921),(1117,13577312604388730871887),(1118,9076838540037728886919),(1119,1085496717980852429),(1121,13355924648406880313355),(1123,3911061066183835140111),(1125,136905506832567),(1126,1085463728604979342),(1127,16712098014),(1130,576496490458316832),(1132,1288072928499548177),(1134,576493191252230170),(1136,1666430276136091730),(1140,792729753094414482),(1142,8671005664617535496397),(1144,1067476821644869837),(1145,8670987641421523443850),(1147,13208413754460270772294),(1150,8671005664617467879563),(1151,8302034753246746378385),(1152,1035927981665935530),(1153,190221686227003),(1157,135805190013017),(1158,8892344075504718160017),(1159,1013431975707648145),(1160,576496490189815840),(1161,28723388481),(1163,106115489800225),(1165,932341891634348177),(1167,70376462450714),(1168,103366643761299),(1169,136903761952921),(1170,157232310493198),(1171,3689727160546352488482),(1175,15503966391),(1177,1540287703315791951),(1180,96218677100583),(1183,16175161564),(1185,2877989331766868041738),(1189,132506990485703),(1190,8892330556458291241158),(1191,14832697501),(1193,190221015138363),(1194,203417436708962),(1196,931043344366741608341088960596),(1197,123157516656673),(1198,102816082509963),(1200,9150670557278186832060),(1202,12550750362),(1203,132506923507913),(1205,190225914150986),(1207,1558304300445851707),(1208,127005942538415),(1209,3689722656946725126178),(1211,8670987639222433071242),(1212,7969862735736417230984),(1217,12953297049),(1218,16376365243),(1219,16711909563),(1220,576524531696156754),(1221,136905506881719),(1222,136905372786904),(1223,16376365213),(1224,70370891898894),(1225,3689785712839334912034),(1227,16712040668),(1229,68010268703105896915665053),(1233,34760307036577535497928738),(1235,576523981134954575),(1236,128108541304966),(1237,1612345848116297817),(1241,132506923507916),(1242,999912930018443339),(1244,126458401448070),(1248,129207784546474),(1250,15772115115),(1251,12322934001327489499150),(1252,1080966175620202523),(1254,842269349062525062),(1255,846779546095444138),(1258,12550873258),(1259,14832787602),(1261,1085495068646342832),(1263,1504261104783187982),(1267,134156526633148),(1268,9003092075247473909931),(1269,1080970025991790752),(1270,1058470170803527855),(1271,16108044473),(1272,1013431976714305625),(1275,123709286916241),(1279,9187586568372216447160),(1280,12987016787981905813536),(1281,13577348635934797389872),(1283,576519581544865806),(1285,8892344075504718643412),(1288,103366643810474),(1289,1013423729169260689),(1290,1558366974823063581),(1292,136354475475033),(1294,9113556364152797864000),(1295,8634076139426289926282),(1296,1121520015226929305),(1297,134705946517679),(1300,135804921208999),(1301,128657693171867),(1302,135252212572295),(1304,13208386729564038815782),(1307,130305752514731),(1309,15235530935),(1310,224308023345251),(1312,579425459811472533091179905158),(1314,549708249223177143685128798234),(1316,1085496717980680366),(1317,450384154677534754),(1321,1630361895557521450),(1322,1058449279075877039),(1323,72846488427326089379152024),(1325,1062978719843836079),(1326,9150666051479267631279),(1327,914334090999971996),(1329,13872496542763753201720),(1332,133603213639863),(1333,135252481081527),(1334,12987084341975443939360),(1336,1121531561172869304),(1337,7674777890850203615367),(1339,1040432681274720431),(1340,1085495068646301872),(1342,12550815898),(1344,70372703862798),(1346,16712081601),(1347,1008919573410086987),(1348,134156257861819),(1349,544988887400448032),(1350,544988887132012576),(1351,70730646787499311175688359),(1354,73148203377913578566598734),(1355,1013431426757140633),(1357,1117027412326547608),(1358,1504258905759932430),(1360,1914089222441812010),(1362,53330676514872),(1365,1013431972486389905),(1368,132504104624303),(1369,123155772473377),(1371,8302034753247350784207),(1374,132506923532405),(1378,14765490361),(1381,9187586568371209511065),(1382,71032878246906568029356166),(1383,134156258082877),(1387,11812520078),(1388,3288653839),(1389,11812519951),(1391,235852962398278),(1393,136904164704409),(1396,188029843955800),(1397,135252212596889),(1398,122607828877465),(1402,576514084791869472),(1403,1693423836756484184),(1404,122105197422659803399127074),(1408,576514083785015322),(1409,10470252679),(1411,12483739675),(1416,102814874558598),(1423,1558304301452484637),(1425,190222692925451),(1427,1288061931168702478),(1428,8671005664617468125323),(1430,16174817440),(1431,133606770819260),(1439,8929151952371149709393),(1442,1099011915513651410),(1444,8302034746649475285145),(1446,842273747645841542)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2452350 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ca219ec4d305f5 0x40405e833d0642 0x84c3b3836d01de 0x224399851101d6) (w 0x265a018c0310e5e 0x5d4399848308c6 0xe742a085ff0d6e 0x3ac10985110c3e)) (q (w 0x226077803102ca 0x1bcc3a581f707d5 0xc40b280ef0112 0x144407582130c3e) (w 0x70426a84aa8063 0x1444444839d1222 0x22636680eb0426 0x3be08884bd036d))) (q (q (w 0x1b3407789710001 0x22241ce80890e6e 0x144448881c10d6e 0x46a044c0eb0426) (w 0x1b3417d80ef81d6 0x201c39440898112 0xb94086824b082e 0x1c34328805b1236)) (q (w 0x3ac35b82f30606 0x448042fb85d2 0x1c32008c1590022 0x57c172812b04ee) (w 0x1e7c394840b0022 0x210c07586b7081e 0x108c24984630c62 0x1cdc17d8733092a)))) (q (q (q (w 0xba428887cb10b6 0xb0c54a40118062 0xa1c17480eb0496 0xb0e1a6872884ef) (w 0x4ac22882770816 0x3ac35b801102ba 0x124c23186311086 0x125421187af0e5e)) (q (w 0x216c39b82fb0e66 0xc417485110f96 0x4605e808902ca 0x2cfa0aec0eb0585) (w 0x1b3400080c900ae 0x5840ae84050cde 0x1ebc008810d006a 0x1cdc05e82fb0e66))) (q (q (w 0x1f2c42d80eb0d6e 0x59401882e90a22 0x3bc36640118112 0x2008c0110063) (w 0xa4a044c1110226 0x104417240118022 0xf343d740c982c2 0x5760ff818081df)) (q (w 0x2532064c0c90929 0x3ac1a6425784ae 0xa4e3e783e084ef 0x2d22161c3b708a5) (w 0xb942fa42fb81f2 0x259c0aa82751416 0x9143d788330f46 0xc8426a885e8643))))) (q (q (q (q (w 0xc861fc851f08da 0x123c26a806b10bd 0xd4c190851f062e 0x3ac0088719062e) (w 0x1ae36682770d6e 0x4438c889d0cdd 0x2ec4098802867b 0x132413a89db0442)) (q (w 0x1f3c1d7850f076e 0x1ac239833d07c2 0xd4c19085410afe 0x9dc0758213062e) (w 0x1c6401d86f3006e 0x1ae36686b70022 0x284c0af845908e9 0x5940b7865100b6))) (q (q (w 0x1fa426a87371406 0x4438c86f30766 0x1ccc2a085ff0d6e 0xdc13b872900d6) (w 0x2ee23186cd0076 0xf8419e82b309f9 0x4438c80eb0176 0x57e42280bb84ee)) (q (w 0x294043801b03c1 0x84c39086e11006 0x146c29f86f301d6 0x1a24366803b006e) (w 0x21e01e81628037 0x3ac10980491249 0x21c51581b483c3 0x16417182e5007a)))) (q (q (q (w 0x2f400d81e114b6 0xe741db86890236 0xfe407580bb02be 0x1df435b80110e32) (w 0xec01b82770a36 0x1354250401b8d9a 0xc64328816f072e 0x15042ff801b05d2)) (q (w 0x4438c806b0e66 0xec379803704ee 0xdc2f2401b8d9a 0x1ca400d870d0076) (w 0x194436682e904ee 0xf600887190652 0x216c1cb85911539 0x1e243e585ff0b4e))) (q (q (w 0x1cdc01e87330a82 0xba405e84d504a6 0x1c34366803b006e 0xf613b87290036) (w 0x1c6407582130695 0x1b3401d86f30022 0x109413f803e80b3 0x9dc39480110e32)) (q (w 0x6c38686cd0076 0xc439b403f88ee 0xdc2a085ff007e 0x18d2018c6cd0076) (w 0x227c397406b8486 0x6c38683f90196 0x1a241ce859304ee 0x6e0088719076e)))))) (q (q (q (q (q (w 0xfc39b84d500d1 0x6c39980590382 0x4438c80eb07c2 0x15042ff8789007a) (w 0x6e366803b006e 0x123c11084f9159d 0x84c43184730926 0xf4008871901d6)) (q (w 0xec01b85410afe 0xc4399801b0d9a 0xf4035833c807f 0xc4399801b04ee) (w 0x21441ed803e8063 0x1c64075801b0062 0x25c2008c03d0022 0xec353801b883e))) (q (q (w 0xf618b80448063 0x1f6a01fc3b707c5 0x199202cc39f0742 0x2a14336406981c2) (w 0x21e29185270ce2 0x10a205dc03b0cb5 0x273c0f6822f034e 0x2f610188530406)) (q (w 0x3ae31f804d0d81 0x57e329804d0e1d 0x5d407184c713d1 0xcba05ec203017a) (w 0x105417087e90f0e 0x4dc1ea81571452 0xc1e0415787f2 0xcc4358a290a3e)))) (q (q (q (w 0x80c09b81ef103e 0x6d4031800a836b 0x24841b1845502ae 0x207c09b80bf03de) (w 0x2a2442a89e708e2 0x27ac0b980bd0406 0x2044045406382ea 0x27ac06a81730076)) (q (w 0x6840f8809f099a 0x2f603181750406 0x2f405fc0f90175 0xd6a05ec17513d6) (w 0x54c05e84d70006 0x18c51188a102aa 0x80c0ba89eb01aa 0x74405d40638076))) (q (q (w 0xa41018063045e 0x1b2c29386c280c7 0x21e0438664817b 0x11e20abc5230795) (w 0x18c01b41b58006 0x1b2c29086ce83c3 0x420f8c0370076 0x21c01b42038efe)) (q (w 0xefc18b80c0810f 0x84e18b82e28183 0x21a110c5990ce1 0x20440148037055e) (w 0xec5478034810f 0x8ba13bc0370052 0x9da117c037158a 0x147c0f08035081e))))) (q (q (q (q (w 0xf7400180ef092a 0x8bc01b80290466 0x8820f0c1f1010e 0xa40f081750b7a) (w 0x196a043c087006e 0xdc01d80871442 0x2a1401d80bc83c3 0x8340f08037010e)) (q (w 0x233c0084037806e 0x58c0248270810f 0x12445b40bd806e 0x14f437a80d30076) (w 0x24840fb8789052e 0x78601b8405000e 0x34c0248a411045 0x27c0f087890a7a))) (q (q (w 0xdc2028009000e 0x1c6c0fe865283c3 0x35406d80d70ce2 0x2b40f081f18d16) (w 0x205c18886f483c3 0xdc49081f70076 0x1c20280bd023a 0x1cac1aa86ce817b)) (q (w 0x1f404f80bd023b 0x47205ec0ad03e2 0x2f603e80bd03c2 0x93400580390d9d) (w 0x2c07986ce823b 0x259208ec11d0396 0x157436740bd817a 0x1b3a05ec0bd023a)))) (q (q (q (w 0x259208ec1ef0312 0x281c39840bd817a 0x6844f341cb806e 0x4740fb829683c3) (w 0xf5c37a809f026e 0x7fc52a411d806e 0x259208ec11d02e6 0x3741384173826e)) (q (w 0x7c601b8ab10dea 0x60411880d50115 0x194c52a80bd03e2 0x62401b813713aa) (w 0x7a403e800b00ae 0x5cc019809f0092 0x1bd406e857680fb 0x1840ae88e883d3))) (q (q (w 0x1f40f78173017a 0x2b408e415d826e 0xcc0ae80570016 0x2c4408e403382e6) (w 0x7a208ec17300ae 0x184474816502ea 0x124019811d0ca6 0x7bc0fb809f017a)) (q (w 0xdc0b9813700fa 0x1cac1a7835c8067 0xfec19b84210c36 0x1f6c36784ed0022) (w 0x92c04f80a90a5a 0x1ee429e82cf1116 0x18c43c482f105da 0x1a8439187010396))))))) (q (q (q (q (q (q (w 0x18601b8731051a 0x1cd437a8175058d 0x18417b80d501ba 0xcc38780490396) (w 0x1f6001830480c3 0x5dc03e88750399 0x874338411d81aa 0x1cd4179871b02bb)) (q (w 0x1240e582e9023a 0x18432980330e1e 0x186c1a18888823b 0x2a429680590fb6) (w 0xbbc175853d01a6 0x1c0402481cb0f12 0xcc39886a10e46 0x7a601b811d0e1e))) (q (q (w 0x1ee416783690c35 0xdc387828d0c62 0x11dc10482d883e3 0x16b40f882a70612) (w 0x2a4345853101e2 0xb3c069892504ce 0x18c43c487b90a7a 0xa3435087010396)) (q (w 0x1c6c329870f0e62 0x18408e81e9006e 0x692019c0330092 0x56436786710326) (w 0x17402f800b017a 0xecc0da40338066 0x1e2c1c1874a80c3 0x47601b86df0de2)))) (q (q (q (w 0xbe4416821d06c1 0x14602886e68327 0x696014805b0781 0x6d632580dd0dd9) (w 0x1e2208ac1150051 0x1e6c01441cb806e 0x7c606e863683d3 0x7f601b8b070115)) (q (w 0xb2a0ffc31d0de1 0x1364008420d924e 0x8be26880108443 0x420c6c18d0021) (w 0x130c00841918322 0x9c626380108467 0x4213bc4ad0021 0xfd4008427f8962))) (q (q (w 0xabe24b83fa852f 0x42111c0370445 0xcec00842c7898a 0xb3e01b84828597) (w 0x1372170c03708fd 0x130400842eb892e 0x87e01b821e85db 0xfe2178c0370909)) (q (w 0xdc44442f7892e 0xc462b180108613 0x229218cc8cb0021 0xdc2fe431d806e) (w 0xcbe01b85408643 0x1f2a19dc0370a35 0xdc316433d806e 0xd2e01b86308687))))) (q (q (q (q (w 0x25621a6c0370c35 0xdc46e4353806e 0x4ee09d801086b7 0x269a1aec98b0021) (w 0x1acc0084363806e 0xe5e01b8766871f 0x26221d7c0370ee1 0xdc35643cb806e)) (q (w 0xf5e01b861e879b 0x167a1edc6070021 0xdc45743eb806e 0xfe601b874a87eb) (w 0x2bd21fdc8a70021 0xdc57b440b806e 0x104601b8b00881f 0x4220ac0370b2d))) (q (q (w 0xdc30b4417965e 0x108601b8a80883f 0x1ac2214cb450021 0xdc0174445806e) (w 0x111e01b87c0805f 0x42029c03700a5 0xdc314445190a6 0x117e01b8a6c88a7)) (q (w 0x244223cc037123d 0x9e4008447f806e 0xafe15f801084f3 0xd620e9c1d30021) (w 0xb40084359806e 0x78e01b81e2805b 0x59a240c0370c09 0xdc4c84167806e)))) (q (q (q (w 0x121601b84ee8907 0x48a0ccc1990021 0xdc1144123806e 0xf1e01b83c68453) (w 0x1392244c4a70021 0x13b4008448d806e 0x124e01b875e891f 0x4210dc21b0021)) (q (w 0xdc04544998b9e 0x5fe0bf80108117 0x23521dec3bd0021 0xdc032449f806e) (w 0x1286534801080cb 0x42253c8b30021 0x38c008409d813a 0x12a601b857281c7))) (q (q (w 0x420d4c4970351 0xdc3ca4097812e 0x125e42b8010806f 0x42255c5a90021) (w 0xc1f140118972 0x12be3c586de895b 0xd0a057c0af0dd9 0x11cc08c44b18fd6)) (q (w 0x1b0208cc5170a2a 0xfb455044b58246 0x1c1c38484b98696 0x12d625a86c8897f) (w 0x1a12260c4251461 0x36c18444c381b6 0x131e2ba86ca898b 0x19da268c6af1365)))))) (q (q (q (q (q (w 0xdb426244d38746 0x18fa262c4d30cee 0xb7c36044d7843a 0x118c15b82b300ca) (w 0x18fc1a888450d96 0xe1444e821d0f9e 0x92c19785ff0006 0xdb40e5889908fa)) (q (w 0x19632d84c50d86 0x196c3e6828105a9 0x1af403186bb014a 0x19dc0e5859300ca) (w 0x277a032c4c50d86 0x1b2407582e90b4e 0xa1424381cb0aae 0x196c0768281043a))) (q (q (w 0x29603283b70006 0x145c59184710d91 0xe7402c86210a5a 0x3843ad830904ce) (w 0x1b1449182010d7a 0x1941b686bf0d1e 0xcbc2e680a50d86 0x34a032c1cb0b26)) (q (w 0x16429680a905fe 0x14f4546830904ce 0x1af2100c1cb0b26 0x1b3c10080e100c6) (w 0x72c44c847d00ca 0x1afc34786c50672 0x196c05286c306da 0x83c21886a280cb)))) (q (q (q (w 0x35c26b86c28567 0x11c632d838581b6 0xedc4ad88b90d79 0x35432d84710cee) (w 0x256c15986bc88e3 0xe1433b42b3843a 0xae2159c65b0566 0x8c4001889d0122)) (q (w 0x83c32d86c3095a 0x11c406a804701be 0x19da023c2b30c7e 0xacc31f804701ae) (w 0x24614b8488808f 0x35e0018aab0cb5 0x196a118c99b0959 0xedc25642b381da))) (q (q (w 0xe1605282b30573 0x35e06b804703f9 0x3b41428a970461 0x35c1df865b0463) (w 0x121c15b851681af 0x12b444e80030412 0xacc32d83b701ae 0xace3dd871281af)) (q (w 0x233215bc4210d75 0x11a238c029034a 0x74411a44ad8076 0xbe4559817900de) (w 0x83c48b406f81aa 0xed4014423580de 0x8d4037820f841e 0x35400e8094846b))))) (q (q (q (q (w 0xeec12487930922 0x7611a806f0772 0x92400e837d1031 0xeec1dc82350f26) (w 0xdd4292401d80de 0x256256882c80df 0x2541db820f0921 0x9f40e88978812b)) (q (w 0xf641b0809501aa 0xd843e782fb1566 0x25455980030766 0xc10b8094841f) (w 0x248c32d420f841e 0xcd41a783ca842f 0x39613780e4846b 0x11f212ac33904a9))) (q (q (w 0x85c2d986cf0402 0x1a3c362836d067a 0x29436180470d7e 0x1f6c20c8432842f) (w 0x10841cf80ab04ce 0xe5c2d987eb08fa 0xdb4184833d0686 0x11c35f868f0d8a)) (q (w 0x85c14f80a50d86 0x2a032c0650d76 0x5dc03c80770082 0x1b0426386c28083) (w 0xdcc3fd4077808e 0x85e410833c80f3 0x11e2137c3a30639 0xba4170427d89a6)))) (q (q (q (w 0xcd60e0848c853f 0x1bc21d9c0a70001 0xdc37a43b581c2 0x21fc01443bb8dd2) (w 0x106621f816287b3 0x254a106c20d0599 0x11fa166c23b0472 0x216c19e443f81ba)) (q (w 0x8ec11b81ac891b 0xb3625882cc835b 0xf8210bc2170945 0x4ea258c3bf00c2) (w 0x25ac247413b871e 0x8ec11c83430fd6 0xb34369448f8d7e 0x8f410b42cd891e))) (q (q (w 0x1aa210bc2cd0476 0x1c0433081cf12e2 0x1c02247c6bf035a 0x1e3435f84d5035a) (w 0xcf40c1889910b6 0x8dc37d82170396 0x6b635f86f9047a 0x128c3088899091d)) (q (w 0xb3411d823d0306 0x1afc1aa81ad0df2 0xdaa0d6c1ad0d52 0x226442d873d09c2) (w 0x8dc0e583cb067a 0x1bec166823b047a 0x24bc35f42178e02 0xc8437b4217842e)))))))) (q (q (q (q (q (q (q (w 0x8dc10b823d877e 0x46c0d6823b0472 0x8e411b823d0d7e 0xa20d6c1ad0476) (w 0x2a4069415982b2 0x219c2424217809e 0x236432542378892 0x5bc21f42398e0e)) (q (w 0x3be10380ee8477 0x197a11ec2cb0491 0xe3c13c41f183e2 0x4ee28e813a84f3) (w 0x10a2065c0cb127d 0xf142c542cb84e2 0xfd41ca839b0046 0xce41bb83710ff6))) (q (q (w 0x103434c4023835a 0x55a081c1030212 0xcd424f42cd86ea 0x12bc24f43358a3a) (w 0x31459343558de2 0x47429e8145024a 0x1a740e5841506aa 0x12bc34386df0e3e)) (q (w 0x3160d686f10706 0x31208ec4e30459 0xe3449940c59392 0x169c44c82c9045b) (w 0x1c2c39385a10396 0x72c2d3820c86ab 0x2b43ff420d85d2 0xa2003c009000e)))) (q (q (q (w 0xefc47f417382e6 0x27dc437832c871f 0xf9c43b8a7105da 0x8bc1c381d71596) (w 0x6b42e941d781f2 0xcb60d6853485db 0x177a1cac1ad0a6d 0x6b42c6440d835a)) (q (w 0x9060d682408853 0x165221fc1ad0fb5 0x6b42af448f835a 0x13160d6852c8947) (w 0x4c21f8c1ad07e1 0x6b420f4131835a 0xc2e0d6830a883f 0xc7a0f1c1ad03c5))) (q (q (w 0x6b4114431f835a 0x131e0d689428453 0x15c20a6c1ad0299 0x6b402c44d3835a) (w 0x6b60d6820080b3 0xa2100c9cd0051 0xec50e417f82fe 0x12ce00184b289af)) (q (w 0x21e2243c003090d 0xc04244d98006 0xb0e00182c2810b 0x2ada180c03b0601) (w 0xefc14244dd877e 0xefe00187ec850b 0xfda24cc2710931 0x36c1144325864a))))) (q (q (q (q (w 0x88e0e0822281b7 0x45e26d81171071 0x4863c9812106c1 0x1af2114c0a10829) (w 0x5bc31f44e187f2 0x52c09844e387f2 0x52e1468a53089a 0xc640e480811119)) (q (w 0x1ff417b408186ba 0x17609c843700ba 0x4f20e4c48d1461 0x30e186846f0186) (w 0xc7a09ac1350051 0x16c466413d878a 0xc66014830d8226 0x23321aec12b0b7d))) (q (q (w 0x28ec479446f80ae 0x1602f8003000a 0x12f41db820f0339 0x672107c33b0efa) (w 0x71c28a81f1076e 0x83c0db81a3034e 0x12419d877d0076 0x16002811100ae)) (q (w 0x164c19c83a50cb9 0x87425e839d0396 0x6040de81b70442 0x143c181610076) (w 0x285433d40578222 0x72c23f85930da2 0x70400b8095076e 0x71c0cd81bf0442)))) (q (q (q (w 0x5840b2803b00ae 0x15e08880050f06 0x11618b848b0089 0x84c425845910bd) (w 0x5840b180450196 0x20e426a811705ee 0x1400180570622 0x230a002c0290222)) (q (w 0x2aac33640458522 0xe0c07f80e10e2e 0x9428640578de2 0x12c0278306812b) (w 0x16425184c50b56 0x1b4207fc39f0742 0xe7423c411781c2 0x58e1c988e082c3))) (q (q (w 0xd8c19c89930641 0x94c1fa419b84a6 0x69e1ce893e8347 0x2a941fc854b0299) (w 0x28c489830907ae 0x8444a78118829b 0x6fe05586d0837b 0xb2413484c500b1)) (q (w 0xa2107c2170722 0x45c36b42698862 0xa464ae8028822f 0x472164c20b0875) (w 0x74421d82c901aa 0x193208ec66b0876 0x37e261811d01be 0xfc208ec32d0265)))))) (q (q (q (q (q (w 0x133450c413386ce 0xb2619c83a483a3 0x164c16488250cb9 0x140c23c81cb013e) (w 0xdb428e8a1903a2 0xdb450c88a9073a 0x22a41ce840a8593 0x197450c836d0cca)) (q (w 0x74e0e98490860f 0xc1c41281ab07b5 0x140c45482c903a6 0xdb450c851d03a2) (w 0xff418441ab8006 0xc6c3f0817a83a3 0x11b42c082d705a2 0xe8c18440ef81de))) (q (q (w 0x74e14b80ca82f7 0x2ac18e839d0979 0x29ac19c81ab0cba 0x196c28e81c10376) (w 0x1d641dc8abc8593 0x1114174882f0caa 0x3bc236865d0b02 0xce416480e70cda)) (q (w 0x3be32f86710356 0x14740e085b10375 0x161c10f42c98cb6 0x55c00785d503ee) (w 0x11b42c082e90626 0x3bc16480e70cda 0xf0432f86710356 0x3e32f866500d2)))) (q (q (q (w 0x25cc1ca8a3d01c9 0x2ec001800e81cb 0x244c0d68ade801f 0xc332806901cf) (w 0x19c432b86670356 0x4bc26240ef8cbe 0x7e42b7853306b6 0x128432e80ab066a)) (q (w 0x7440e0865b0386 0x19c432b86670356 0x1a433280ef0cd6 0x2ec007865f0006) (w 0x1a628e8080801f 0x158402c4081801e 0x226423e826704aa 0x3be0e58309072e))) (q (q (w 0x199c0d583c10582 0x4be20284910cca 0x55e02c8b230989 0x11f426882510cd6) (w 0x16cc1ce82e9001a 0xcf418483970fd6 0x195c333800f0686 0xce41e084910cca)) (q (w 0x3609786690356 0x131405485690735 0x1fac3be82fd00b2 0xd0c19d8309072e) (w 0x6ac19c800d0cda 0x124433286570cce 0x34c01581a2801b 0xbbc499856d009e))))) (q (q (q (q (w 0x1df42d987b9078a 0xcf41a58309072e 0x196a007c2530676 0xc05d800d0102) (w 0x20600d8028801b 0x3bc36140bb8fb2 0xd0c415812f8352 0x10141e082c10102)) (q (w 0x73c4b840bb8176 0x6ae05d800d0052 0x2ec1b68ae30019 0x10cc46380d2835b) (w 0x72c2c9853d0822 0x1944c6807683a3 0x2ee0d681ab0176 0x6b405d82c1025d))) (q (q (w 0x10140d583431056 0x4be01886bc8177 0x106c157805d0b39 0x3428e8113061a) (w 0xf043c98029008e 0x1d4c1ad405d8176 0xd7c0958183022e 0x44c3fe8a7701c2)) (q (w 0x3401481cf0062 0xa402d805d008e 0xc605d83c10f26 0x1ca02ec51d10b1) (w 0x11c405c881d04c6 0xa402d81770636 0x2e62ce800c80e7 0xbdc1e080bb886e)))) (q (q (q (w 0x262089c0290062 0xa0c3c385e9011a 0x10bc3d1885f127e 0x11b43d582d11366) (w 0xbdc1e088bf0582 0x742046c00d0062 0x26635d80ab0d1e 0xf0405d82c10892)) (q (w 0x1b0c014803105ee 0xc417b83c10176 0x6403a41ab8052 0x6045668985020e) (w 0xb444b288a1040e 0x4dc4f6840305ba 0xf0404680bb0356 0xc417b800d0052))) (q (q (w 0x2bb40c180c68033 0x1d600683750e62 0x1044046c395063d 0xe741f740bb81de) (w 0x2ac006831d020f 0xdd405b872a826f 0xce436d813706da 0xd0c4158074826f)) (q (w 0x41e083830880eb 0xc4006813700ea 0xdb405b40758032 0x1d60068075020e) (w 0xcd425b839d106d 0x1d4c415849d08f2 0x1b5c24d83430672 0x6401880750dd2))))))) (q (q (q (q (q (q (w 0x1d41d5800c80eb 0x1a3c00786c080eb 0x55c36440b78d8a 0x9441b485930d1e) (w 0x1c9a083c30908fa 0x3a09bc7070aea 0x3e19e885b0206 0xd9c099813d1401)) (q (w 0x1c3c350872305e6 0x169c19785cd0e92 0x102a099c3750396 0x1cc4350833902ae) (w 0x4f61b9837501ea 0x55e34d80e70ddd 0x6ae378869d01cd 0x26aa05bc0b7026d))) (q (q (w 0x216c28e84ff0846 0x25520d6c36d067a 0x1f6405a81ad096e 0x6436383431056) (w 0x1b1c083803100ea 0x20ac0e588990352 0x1d400c80310686 0x50a00cc0750d86)) (q (w 0x207418d80410012 0xeac1da8009801a 0x6ec0e681c100de 0x31c0d2818307a2) (w 0xf043dd82f90f26 0xd0c41581130876 0xc400680290a3a 0x732020c01901aa)))) (q (q (q (w 0x6e408689ff0982 0xc438980190a3a 0x10438b81130e2a 0x2e2037c00d038e) (w 0x1bc0bb8009101a 0x31c1e58183096e 0x1e4c1e0805b0672 0x6406a802905f2)) (q (w 0x44c24d87150e26 0x216c1a1882b0082 0x640238031067a 0x5841f440198006) (w 0x35423e836d019a 0x19da018c1cb1132 0xbfc210404181ae 0x1b0c35d8b070176))) (q (q (w 0x20ac04181cb0b26 0x20ac0d483390686 0x1f6403b406f8686 0x1de13e86c280eb) (w 0x260c2a380190076 0x64031800d0032 0x36c33b40198006 0x1b1434786c30d76)) (q (w 0x754119889a8173 0x3205dc019001a 0x107a008c0190022 0x4405c40db86ea) (w 0x102c1ce83bc820f 0x44e00c86bb0d86 0x22f402e823d0015 0xa5c1658437117e))))) (q (q (q (q (w 0x105a02ec0190a3a 0xef410882710122 0x4408940918032 0x107c3674107820e) (w 0x22089c6c70d8a 0xf04014809100ba 0x1e4c0d2819301aa 0x1cc004405d820e)) (q (w 0x115c45b40098052 0x1224187845514e6 0x9c404e8497129e 0x105c00c83bd0422) (w 0x17400480190422 0x3541e080290022 0x41c3c981a50326 0x110c0bb83248013))) (q (q (w 0xe0409d8501061e 0x12ac11981d50712 0x64006851d00d2 0x41c3c9800900ba) (w 0x2e2004c3c10052 0x2401d800d1306 0xa5c0cc89848013 0x64016820704e2)) (q (w 0x22008c0290012 0x4400c80bb0932 0x2c41d581848023 0x288c155827f00fe) (w 0x1474016819107ee 0xa41e08019001a 0xa82006c0110012 0x640168191040a)))) (q (q (q (w 0xa40048011001a 0xe542ee40038006 0x103c391400987e6 0x4616283d6801b) (w 0x66014801b0171 0x2112016c0030621 0x2c1c16a846d02c2 0x2041e487eb0582)) (q (w 0x1b14262843e80bb 0x1a60e5853d042e 0x44367839f06f6 0x34c15a87b508be) (w 0x1b0c008c1cb0a7a 0x17bc3f5892f160e 0xb0402e81d30792 0xb458340738006))) (q (q (w 0x7600e83bc80ff 0x6602e801900e6 0x176001892f0d75 0x196a039c0030405) (w 0x2ee0758091843a 0x17421080290036 0x41e00c82c10037 0x4840c983290655)) (q (w 0xc00c810701aa 0x26cc30682928033 0x39a083c351062e 0x874320413b81ea) (w 0x1b04083806e8287 0x20400c840508da 0x101403741078006 0x61605284b082ef)))))) (q (q (q (q (q (w 0x41c3608177062e 0xb7a083c0190102 0xa1c17485b315d2 0x1e3c19384930aa6) (w 0x66600183390156 0xb920d2c0030a3d 0x2be20d6c003148a 0x1314196816701d2)) (q (w 0x1754025858702cf 0xba418d82cd0c7e 0x1a3c0cc8049035a 0x2ac3ec86c30d8a) (w 0xac426441998672 0x41c10141ad8006 0x5f402841078006 0x1460018663084e))) (q (q (w 0x41c02883190241 0x41c02380030032 0x1b3c19f86cb0033 0x20436180810d82) (w 0x6404086ca820f 0x6e00d81068373 0x41e0b783030f31 0x20400d82c102ed)) (q (w 0x7ec1c286768037 0x6e402e809109c6 0x297200dc01b0102 0x20ac02380290b06) (w 0x6c00c83390792 0x190410e865c8033 0x17611881f08037 0x5de32083d30cb9)))) (q (q (q (w 0x660398019025d 0x194a02bc00300ad 0xe3a097c6711556 0xc12b41b9876e) (w 0x70610e86388377 0x71e1ff84011175 0x354118838f03e1 0x2a1c21941d38006)) (q (w 0x48e09184be83ab 0x404f82bd0e1d 0x1cc2029c00300a6 0x5c0db415782ae) (w 0x14c0148111097a 0x4f4184839d02ae 0x20840d481cb0b26 0x6417b80cb067a))) (q (q (w 0x1d4c0ea8714802f 0x32c0e58593002e 0x4200bc01905ee 0x5c36186c1160e) (w 0x72c1e485930bde 0x4600c82f70196 0x32a00bc1fb0451 0x69c223405385ee)) (q (w 0x1eac14380f50672 0x32e00c86d705ee 0x5940a98223036d 0x1240f281290306) (w 0x170c19385870a7e 0x4ac05581490672 0xa1c2368a491066 0x1b3a07ac2f70f56))))) (q (q (q (q (w 0x6406580f50332 0x71400040cb8022 0x1aec00186e301eb 0x32c00880190dae) (w 0x1214185844c8223 0xba409e83968253 0x17bc094828705c6 0xf2420880490b26)) (q (w 0x2ac21081cb07da 0x64391872b0e62 0x3d409ec00308ee 0x44406580110032) (w 0xab409440f58006 0x10fa0abc44d1206 0x3a4215810f0aca 0x191c1a083af080e))) (q (q (w 0xb9c18d882f0496 0x55c143828b05c6 0x161c024885b0bde 0x108419e83c90b26) (w 0x1c6c38981cb0676 0x11dc24d87150e22 0xe3442040e98006 0x92c5458a8d080e)) (q (w 0xa1c17182e705d2 0x216c41085ef0252 0x12419e83c90822 0x2c1c36480b5056e) (w 0x3a409e80f50d8e 0x32c00884770032 0xeca008c0030222 0x1b6409d40cb8006)))) (q (q (q (w 0x3a636b86e30d22 0x1a84395819b0e1d 0x1a5407340f58e46 0x6a41ba81ab0aea) (w 0x4407a833d1042 0x94c01140f58032 0x1c0c19c89330047 0x1a5c388871b0e26)) (q (w 0x164c44c85a701ea 0x742088c0190396 0x4a616086a10156 0xba400982870291) (w 0x72c2c98001006e 0x6409480990006 0xa8c46340998582 0x1084094c4790292))) (q (q (w 0xb0404c87530d2e 0x11240e585930222 0xde4206409981d2 0xbcc2ba8a0106f6) (w 0x71401740e9838e 0x3d400c80110132 0x84263402f8006 0xc02482c11046)) (q (w 0xadc010c8f70496 0x216c363868f016a 0x1b3c3658107067a 0x26419780f5005e) (w 0x15b2017c0110032 0x1144b7824f1162 0x72c2c987030952 0x11638886970e2a))))))))) (q (q (q (q (q (q (q (q (w 0x11401480030831 0x13041258049021a 0x1c4c38b88f70842 0x1d4c38a86d70e36) (w 0xcf442d802f0936 0x4404c83c90bde 0xc27340118032 0x32c014402f8052)) (q (w 0x57c07e870e808b 0xedc259876307c2 0x72c00b85a70d16 0x4ac4d982870006) (w 0x11b4419835108b6 0x12ec242409985ee 0x18641a381db089e 0x20840fc85390bf6))) (q (q (w 0x53c22740f5867a 0xaec13540fd825a 0x3f429c80290bd6 0x24c07a83f902ca) (w 0xfb423b86a10e46 0xcf442d872b0e62 0x722088c6e30132 0x11fc07a8127023e)) (q (w 0x17bc08883ed093e 0x11dc04c87310792 0x1cac35087230022 0x19c204cc6e30032) (w 0x118c16782e9090e 0x85434583b70a2e 0x3d637181f703f6 0xfe40b7815d0ca5)))) (q (q (q (w 0x3d619785ff01ea 0x3c428a84d91535 0x1a2c10e83b70966 0x8ec24081f70ca6) (w 0x15fc37180f5093e 0x4404c8735065e 0x1a0c0be86688133 0xb9414d40f58006)) (q (w 0x145c0aa83231296 0x4e4236881512c2 0xf43d741118006 0x7dc23683f902ca) (w 0x292441987ab0222 0xf6008801905ee 0xc0be804d0339 0xe742a387b6809b))) (q (q (w 0xc5c035889d0ec6 0x874320804d0daa 0x72c2c9853d02fa 0x64008865d0006) (w 0x94c08783ae8223 0x1d8c4dc8544821f 0x43c3318317014e 0x196c2ad83b70ace)) (q (w 0x19ac33386570caa 0x11e2053c00301ea 0x22743b1839d0a8e 0x13433e831700d6) (w 0x5f4026c21d0c72 0x72c29e80a701eb 0x70c01480030032 0x29e0fc81fb0022))))) (q (q (q (q (w 0xedc27b82450231 0x43e407800308e6 0x59432a80d7006a 0x72c29e80f508fe) (w 0xc48640f58006 0x29c07a8028823f 0x26400881f703f6 0x29e0888019007a)) (q (w 0x199c32b80a103c5 0x127c0e186550cd6 0x72c29e804c81eb 0x5c3158b26809b) (w 0x5940e5853d009a 0x1361fc80f50052 0x59401a8211021d 0x134014801101ae))) (q (q (w 0x6408880a707f2 0xd601e80990022 0x280c17881510551 0xf621281c3042a) (w 0x17fc01e823b0035 0x1a4436c8011065e 0x1b6c04c80350dbe 0x50a00dc4490032)) (q (w 0x1361fc865d02de 0x85450184671495 0x1b6419785ff0386 0x292a053c04d0d22) (w 0x29c23f816902da 0x13400d86dd0982 0x1b6434886db0dbe 0x216c01a80990022)))) (q (q (q (w 0x19a200dc019067a 0x19b43338657007a 0xa04076803e809b 0x3d60018683014f) (w 0x12bc33986810079 0x112402680f5014e 0x298c336403d8006 0x19541db8515096e)) (q (w 0x7dc197861d0cd2 0x8ec0e0404d83f6 0x27c40c340f5895e 0x13407a83b701da) (w 0xcbc2ff81fb007a 0x254593403d8006 0x1360e5853d002e 0xf9404ac463053d))) (q (q (w 0x19541db80f1108a 0x5bc0b48637009a 0x19b43338669084a 0xc0e1832f0bfe) (w 0x1a1c0b781c0821f 0x514012811c8223 0x14f400b8b27020a 0x29c08840258396)) (q (w 0x127c1fc810f004a 0xd404c8449007a 0xc00d80110032 0x1464176801e807b) (w 0x42c1db846308ca 0x195c33486551406 0x7e335866d0cce 0x1a04053ca4b0981)))))) (q (q (q (q (q (w 0x12bc40086850ce6 0x42e0e1833d10b6 0x87411880ab0471 0xd5423c410f8006) (w 0x47600183df0462 0x43c08e842505e1 0x121c1f182e906da 0x7c08583b701da)) (q (w 0xcbc2ff81c3042a 0x7ec0fb81cb0a7a 0x29a00fc00303f2 0x1a14339868102da) (w 0xb62053c4af1002 0x1462085c64b01e2 0xdb425b83e1012a 0x42c212852514c6))) (q (q (w 0x29c1db866d0476 0x216c197861d0bfe 0x7e40fd81f7067a 0x256001801f08fe) (w 0x43c1b685250239 0x3b424383e305d2 0x7c04a80f5076e 0xc0e5853d03f6)) (q (w 0x130407e8a4a803f 0x199c32b866907da 0x1c7204ac66b0cda 0x3140f1810d0982) (w 0x4ac024802902b6 0x5c5938025020a 0x72c29e81110142 0x127c0e1833d10b6)))) (q (q (q (w 0x2112053c3f902ca 0x121c1f1837f00da 0x29c1db80ed0586 0x127c1fc81c3012a) (w 0x4400d803d003e 0xcf442d80350132 0xc00c83c90bde 0x6e001817c8023)) (q (w 0x11b428b839d1205 0x105200fc7ab050e 0x4ac00f81f7037e 0x164c36882f71066) (w 0x7e00c80110396 0x1bac065800f0dcd 0x135c516400f8dda 0xa435e8001001e))) (q (q (w 0x7c00c86f50006 0x154373400f8022 0x77406980490426 0x1bb422684b9050e) (w 0xf242f781cb0a7a 0xd600186ef10ce 0xa1c2258213015d 0x6fc069804902ae)) (q (w 0x14f423b86d1006a 0xf242f781cb0b26 0x7c377801910ce 0xc008800f0dd2) (w 0x10b449c81c8801f 0x78c014812b0092 0x3c0df841501a6 0x72c29e801f0dde))))) (q (q (q (q (w 0x1bd436886eb0d26 0x3e00880190dda 0xc17280490841 0xd617483ba803f) (w 0x1bd40ff824b003e 0xf6373833d10b6 0x4ac0df822506b5 0x1b4422d845d050e)) (q (w 0x34a02ac1cb0b26 0x92c0df880715b2 0x280c17082e9003e 0x1b9c01e805508c6) (w 0x1b4417b86e901d2 0x1bb437a86f1084a 0x14f419785ff0b9a 0x3c19e885b0396))) (q (q (w 0xf600884490032 0x1b44125801f032d 0x7e17480110032 0x72c29e8adb01a5) (w 0x201c0df810d02ca 0x109450182e1003e 0x17fc37686f50de2 0x3c19e885b065e)) (q (w 0xa5200fc0110032 0xcdc01382a51346 0x1f3c229890304ca 0x1bac3498517073a) (w 0x15623181cb0b26 0x7dc20a812b08b9 0x118c0df80d300aa 0xbdc224803d003e)))) (q (q (q (w 0x440e5853d0da2 0x26d411b401f8032 0x65c1ae80030092 0x6fc06980490496) (w 0x102408681cb0a7a 0x219c19e885b084a 0x219c0ff86ef0dda 0x1bc419e885b003e)) (q (w 0x6400886f5001e 0xc18886ba801f 0x7e007807e8023 0xf6179820f1401) (w 0x1b3a008c00f0021 0x217a02ac00f005a 0xdec0b5406d84ea 0x13c36187d90822))) (q (q (w 0x1a3c360821d04a6 0x196c04586c70d8a 0x34c44c832f0b9a 0x3c01681cb0a7a) (w 0x12c0b3407f8032 0x11b403687a28097 0x150c13280fe80db 0x1ac14e83c7059a)) (q (w 0xb8c17286c300da 0x12c31f831b07a6 0x1fc32d86c50d1e 0x173429e80d30092) (w 0xb419781cb0afe 0xc007801908ee 0x1b6007802c80d7 0x14f406980bb0d85))))))) (q (q (q (q (q (q (w 0xf0c03a407f8396 0x154035806d00fe 0xfaa036c01f0022 0x9dc0c18455159e) (w 0x92419882c704fe 0xb94125825906d6 0xe7417488ed0026 0x8841ba83c7059a)) (q (w 0x72c44c832f0b9a 0x12402280030002 0x1b40e5853d01a6 0x64007801100aa) (w 0x6345754013803e 0x8843f486650442 0x4e036800f0026 0x1161ba81130d95))) (q (q (w 0x4402a806b001e 0x1ae00c8013003e 0x1a3c02580f70c7d 0x196c36185570d8a) (w 0x15fc29e80d300d6 0xb04009832f0396 0x154008801f00da 0x4e1b685248023)) (q (w 0x3c008802d0d79 0x169c0118362801f 0x25da008c1cb0b26 0x1e4c47e852f00b6) (w 0x171200fc003027e 0x2c8c11a83ad098a 0x109c00f87150936 0x10cc14382a30022)))) (q (q (q (w 0x11c0e584790b26 0x6415982f701b2 0x3843888697039a 0x3843a9800f0672) (w 0x33c106401f801e 0x11e41b180310692 0x1a84395870f04a6 0x8e19e88210352)) (q (w 0x1a0c018caab0cd1 0x3c00f80d9036a 0x40c00880030032 0xcf441081a910b6) (w 0x3c00f80cd0046 0x8742dc40238032 0x3c00f80230cc6 0x2ac06e81768047))) (q (q (w 0x12e011800f003e 0x35414281d30b09 0x8c0258479073a 0x64a00fc01f001e) (w 0x33c0d1401d803a 0xa2417683528047 0x187422983990666 0x176c0e58593065e)) (q (w 0x8b2025c58f0c2a 0x12c1e2802305da 0x72c44c85a70bb6 0xa34011404b84a6) (w 0x8c02583f28047 0x1c5c21288f70097 0x1c443818253003a 0x15619e885b01c2))))) (q (q (q (q (w 0x1ae11f82a70819 0x1624214837706a5 0x1ac036c3ad0b8e 0x10941cd8399068a) (w 0x23dc02d887c80d7 0xc1b482e300eb 0x86400985a480ff 0xc3c178894f058e)) (q (w 0xcc403f82e9062a 0x92c03a4013884a 0x1d600182df05c6 0x86420683770a49) (w 0xba418782f10682 0xa1c009845300ea 0x36422488fd00d6 0xcbc30e85ff01c2))) (q (q (w 0xcf442d81cb0b26 0x1722009c003084a 0xb82035c3ad0482 0xd140368465054e) (w 0x18742ff839b0732 0x1b60e58593065e 0x12dc361822104ed 0x1d619883650eba)) (q (w 0x1fe1bb837100d5 0xdac1a7825100d5 0x1d4229807f0eba 0xfdc38a806d0516) (w 0x12440c980d90026 0x187407087110f26 0x10940e58899065e 0x3c00c82b3039a)))) (q (q (q (w 0x7c02a801d0e2e 0x1d4c0e680190566 0x6d2009c00f01c2 0x3c0c980190062) (w 0x4ba00ec0030026 0x3c009819301ba 0x33400740318006 0x33c0728a9c80ab)) (q (w 0x169c0818023051e 0x8e19e885b0396 0xa1c01184fd00a1 0xdb42298399001a) (w 0xca408f83e7073a 0x18740c980d50242 0xc0e58593065e 0x149410c82f0801b))) (q (q (w 0xfc1f2836d05d2 0xc21280d5076e 0xcbc2ff819300ae 0x740188055001a) (w 0x64007801f0026 0x1ba409f85488027 0x4c00c86bd0006 0x1094025401d801e)) (q (w 0x3442d86f103fe 0x1a4c0df8011067a 0x7437686f50dd6 0x3c00981970dce) (w 0x1740c9400d8032 0xc007801d001a 0x340c980d50372 0x1dd4006c00f003a)))))) (q (q (q (q (q (w 0xc3ba400f8006 0x1b6c0cd86d48027 0x46a00cc6d90d22 0x7e006801d8006) (w 0x1b02011c279012d 0x2dc1b7808300f2 0x2ac0d483390866 0x164c41080530d76)) (q (w 0x7c00781cb067a 0xc4043800c8063 0x2ac16a40318006 0x3c00c81cb0b26) (w 0x8a00cc031003e 0xfdc35d840b073a 0x340188019045e 0x7c361801f001e))) (q (q (w 0x660018086801f 0x3ac1f185790f9d 0x1aec0ce801f8602 0x14f41c280a50d82) (w 0x80c001803b0396 0x9a407540238006 0x1aec05c84210416 0x155a011c0230076)) (q (w 0x196c01d806f01f2 0xec01182c1080a 0x8e25680030406 0x196a018c0df0e29) (w 0xfe01d80b91306 0x1b1436580db0d9d 0x424004404b8d8e 0xc6c02d80c88013)))) (q (q (q (w 0xec35d40518006 0x34c01589c680a7 0x1f3432d402b809e 0x108202ac03f0076) (w 0x14f405286c1003e 0x14c01f803b0396 0x23da00fc00300aa 0x216c02786cf0012)) (q (w 0x94c19e842103ae 0x1b1c36586c10cb6 0x112401f803b003e 0xc011805500a6) (w 0x28dc4d488708013 0x32452b890100be 0xec0ba80c114f2 0xc01f83170046))) (q (q (w 0x30c17d80d70052 0x2401f803b062e 0x5e4182401f8006 0x2fc045804f8652) (w 0x7c01f8b070012 0xec02380030076 0x7e001804e8013 0x13e01f803b01ad)) (q (w 0x14e01f803b0121 0xec02984690d81 0x14e02780550012 0x7e029801f007d) (w 0x6b413982db09f9 0xc18b843507ca 0x151c01d808a80af 0xfc0298057009e))))) (q (q (q (q (w 0x11c00f80230012 0x1540fe40098076 0xec00480d501f6 0xc1f04009807e) (w 0x8e00182de803f 0xb9a01fc00305c9 0xc451404f8006 0x156001890e80a7)) (q (w 0x212a02bc00311e1 0xc50f405b8006 0x17e001852e80bb 0x1512000c0030001) (w 0xc594406b8006 0x1be001882280db 0x13da01cc0030071 0xc04440758006))) (q (q (w 0xe001879c80f3 0xa203fc1550051 0x27ac014408782a6 0x25650980288113) (w 0xa2036c06d0051 0xe40144099849a 0x2961ea80288073 0xa2019c0330051)) (q (w 0x1e401440a7817a 0x2ae45e802880f3 0xa2057cacd0051 0x14401440b988de) (w 0x35415c81928053 0x2ee004800c80a3 0x20b2007c009001d 0xe1c43181f100aa)))) (q (q (q (w 0xec40e9405180a2 0x6405d405581aa 0xa61be8028817b 0x8aa05fc009022d) (w 0x3a4392405580aa 0x1c5439687310e12 0x30619785ff0b9a 0x1a52061c0f10371)) (q (w 0x32062c105011e 0x326004805580aa 0x32e12183570e71 0x1f6194837d00f9) (w 0x34a066c01b06c1 0x14f42c98b070252 0x1aec34786c31226 0x112416080090d7a))) (q (q (w 0x36600e80ba819f 0xe5430c40cf819e 0xce41cf8b230b36 0x137c19e88210816) (w 0x1b24361868f0d76 0x2ec0e58593016a 0x24c0f140cf819e 0x72c2c981de8127)) (q (w 0xd0c2f7833d1042 0x36406740dd8672 0x2ec00980bb0032 0x12440c5800a819f) (w 0x1b405d84d5027e 0x1b606780470012 0xfb402f828701b9 0x4fc3c982b3044e)))))))) (q (q (q (q (q (q (w 0xc405d83f707f6 0x11c05f800900da 0x204023405f819e 0x138202fc0cf00be) (w 0x1aec35e81fb004a 0x5b402640258012 0x7ec00b83f9028a 0x19dc2248024809b)) (q (w 0x364012c05f01ae 0x101a036c05f0192 0xa1c125844d08f6 0x18fc04a82270006) (w 0xf3442d85ef02de 0x1b1c1f6833d0686 0x32001c0d70cee 0x1b2c36480030032))) (q (q (w 0x1b400486bd0d76 0x129405d400380be 0x982001c00300be 0xa036c06f00ba) (w 0xe02f800900aa 0x1af4270816d03c5 0x1b1434786bb0012 0x19dc0fd86cb0142)) (q (w 0x2435e805f01ae 0x9601286c90d76 0x15626d87e900bd 0x11a012c003004a) (w 0xe001802500aa 0x2400680650201 0xc160800d0032 0xe05d801d0012)))) (q (q (q (w 0x3644689d7012d 0x24a007c003001d 0xd640fd876f07da 0xd2c2bf804d0142) (w 0x35c363832f0cee 0x1af435d868f0d8a 0x3c05d801d0012 0x2ec00e86ca804b)) (q (w 0x2ec00980bd004a 0x13606c8046804b 0x1e405c4025804a 0x73c1df40558002) (w 0x9400486bd09aa 0x222c0b8405f870e 0xfe43be8145024a 0x7ec19d8017093e))) (q (q (w 0x1b1436086770142 0x11dc00186bb0d1e 0x6c00e8003804a 0x2ec007805f004a) (w 0xa004c0090cbe 0x364004800f01ae 0xbd401b4003809a 0x2639887090c9a)) (q (w 0xa007c1d90005 0xd4011401780c6 0x8dc0ff82870496 0x1dbc37786f510ce) (w 0xbac0d2401b8696 0x960c480028047 0xa01ac18f0005 0x81c00140378322))))) (q (q (q (q (w 0x17e4e28002809b 0xa031c1ed0005 0x7bc0014079815a 0x2560f980028127) (w 0xa04bc2090005 0x4d400140a183ea 0x2e60f38002815b 0xa05dc1eb0005)) (q (w 0x188400140bd930e 0x3264908002817f 0x4c2067c2910005 0x22400140d9801e) (w 0x37650880028113 0xa06fc46b0005 0x29f400140e194be 0x3a6588800281cb))) (q (q (w 0xa075c4510005 0x97c00140ed8b6e 0x3d60d8800281e3 0xa059c0b30005) (w 0x16ec00140438086 0x3e64b2800281ef 0xa07dc4cb0005 0x38c001406780ce)) (q (w 0x3f613d800281c7 0xa07fc00f09a5 0xcc00140f381e6 0x29e05380028067) (w 0xa081c17f0005 0x2d3400141058402 0x2be05780028213 0xa085c1730005)))) (q (q (q (w 0x3c0a54007800e 0xe3d98002801f 0x51c16783f90b45 0xcbc2ff8467028a) (w 0x27bc0db40d981b2 0x43e3ec85ae821b 0x532088c5f10e55 0x1a3c3628677017e)) (q (w 0x2fe0fb80970d7a 0x25c34583a30299 0x3ac350872303ee 0x11600b80450dea) (w 0x5c17c809701d5 0x44c02286c28227 0x71c38240458046 0x2d401080d28227))) (q (q (w 0xcec3be868f0d8e 0x27c083834b0ede 0x1b3c365805f065e 0x11409580170036) (w 0xdd4574401b80be 0x3f4069804900de 0x72c44c833b0efa 0x11c00d804a8043)) (q (w 0x12e07d80888037 0xe64017839d00e1 0x2c0c0819f002a 0x3b404980c9014a) (w 0x72c05f85930086 0x1184025828701fa 0x27c010809f05ee 0x5600d80a7008a)))))) (q (q (q (q (q (w 0x38c05f80370125 0x56023801b002a 0x304363808f0d81 0xd2c421812b00be) (w 0x15ec06f401b802a 0x2fc0f080928043 0x5417b80210036 0x1b1a00dc017008a)) (q (w 0xcbc2ff811301b6 0x6c00a86cf0d96 0x72a00ac6c3008e 0x42c04f801b874e) (w 0xbdc02f8461050e 0x60c0018676805f 0x208436480c70146 0x3fc0634037867a))) (q (q (w 0x34c013868f0d92 0xcec3be80370036 0xbc363833d1042 0x104418f83a8805f) (w 0x1a3c36584c7072a 0x1df400d80d3004e 0x6a419785cd0676 0xbc04f833d1042)) (q (w 0x37a00dc2c10032 0x20f4013c021019e 0x58c242402f834a 0x1c2433e83ed0006) (w 0x1c1c095833d1042 0xde33e8097012a 0x20c01b803d0d95 0x2dc16a83390146)))) (q (q (q (w 0x169c2c988210352 0x72c19e877d0b9a 0x6c017833b065e 0x6c01783f7094e) (w 0x27c16a403d802a 0xbc0e585930087 0x86c00640458036 0xfdc01e8045057e)) (q (w 0x11c00a801b005e 0xe0c18002801b 0x3c2006c00d0d85 0x56006805f08da) (w 0x3aa00dc2f7004d 0x16c136402f809a 0x25c081809d0a0e 0x19dc3ec817a807b))) (q (q (w 0xf60068023007a 0xb040808065045d 0x11401e86c2808b 0x1e4a01ec00d034a) (w 0xa401e80d5165a 0x117c034400d801a 0x1a3c36786c106f6 0x43c199832f0b9a)) (q (w 0x1b0c00681cb1132 0x16bc041808c8053 0x2a4051803708be 0x226419785cd0672) (w 0x27c19e88210352 0x1b0c0e5859305aa 0x5400680290032 0x4053400d808e))))) (q (q (q (q (w 0x134049401581e6 0x3cc0ca81090053 0x9c17b805f001a 0x9e006802d05ee) (w 0x4056803300d9 0x19fa000c0f3002a 0x1b400380490906 0x282003c0f30016)) (q (w 0x60c00380ad0072 0x1c4c19e8821018e 0x3a400140078e2a 0x1c5400382f9018e) (w 0xcf441080010e26 0x34013803b01e6 0x1b9c09980e68003 0x23c01580d88007))) (q (q (w 0x1df401d80c50006 0x210c0e585a70676 0x17fc07a81130696 0xdd409b4003865e) (w 0xac00740038006 0x1df4001870f0222 0x210c0e585a70676 0xe06080f50696)) (q (w 0xacc21385c10399 0xec07a80030062 0x39a001c34b0ede 0x1e34a86e706ea) (w 0x123c02c83370699 0x85c1bd8395098a 0x2400382b508be 0x173419d877d0352)))) (w 0x20841a58843065e 0x1e01d8055067a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1117019166459158643),(1,5030631863655118206320161523130465),(2,129207717257351),(3,41210956509472331333658783614902214688),(6,15436873910),(7,1630361895557521418),(8,4464630036426419462178),(9,2040039),(11,193),(12,2039922),(13,129208052990067),(14,2039991),(15,123709823844560),(16,129207784554651),(17,136354878374003),(18,1499315),(19,15772467424),(20,1458346),(22,1499250),(23,1261682),(25,16644169848),(26,1466515),(29,1581239),(31,114363102445710),(32,15100985372),(33,12766200854581727158387),(35,1490977),(38,189),(39,113813011087502),(40,136904298725409),(41,114363102093451),(42,8892366572057344811105),(43,130307229155533),(46,1053956125748215946),(47,1925291),(48,8634116681719883628751),(49,12013887643),(51,103365502795919),(53,74962293200719307437891782),(54,8634112168219349434502),(55,1053956125546889354),(57,1892466),(58,8892344074404670046384),(59,1008906382559043610),(60,10537361555),(62,132506251952273),(63,11879669903),(64,1892535),(66,132506252411040),(67,11879669927),(69,927841588460388378),(71,13355960682153647923242),(72,15100985489),(73,12617924778),(76,127007485935751),(77,9187591072521666699480),(82,113810863341714),(85,1108012517094449287),(86,1400971),(87,1058472368484237446),(89,15839617250),(92,12685041835),(93,12684976283),(94,2040028),(97,123708950945937),(100,12617859219),(101,1099010815800582349),(102,8892344059007547342881),(107,15100985501),(110,12617908394),(112,111613048078492),(114,1458330),(116,10537361542),(118,129207784407196),(119,34760380900124920478548000),(120,1933482),(121,13893034119),(122,16107626608),(123,15772024974),(124,1392794),(126,126457730220171),(130,11476811910),(132,100617327558790),(133,1925274),(134,1080992565711749286),(138,15503515783),(140,132505916735676),(145,70730646877534465519607850),(160,616567892599378002564086988944),(172,11476983951),(176,14832001050),(194,70730683856642139793834099),(202,129207784562827),(210,246),(221,1085494517682487497),(222,16174874781),(229,428),(240,131957100347571),(244,127005405356167),(248,105563317993505),(267,157235464634379),(273,1441253589946597408),(301,8560329705973458714759),(311,3579064712148986077210),(343,15705333875),(362,12766200854581726830618),(379,15436898419),(380,123158188490785),(413,432),(421,424),(424,16175079629),(446,16174686353),(453,1121528812326690961),(487,132506990379184),(492,9113777068031323283598),(544,11409866767),(574,188024206590022),(602,1053955574717055018),(622,1013430876934668495),(629,12282290311),(643,13892706439),(670,3514655),(707,3547457),(713,3514715),(735,11409866894),(741,9187559541275551695048),(953,544999334170386520),(969,123158188392481),(999,15101305032),(1004,136354475720793),(1057,3481963),(1073,136904298930380),(1079,123709286916303),(1090,124807925784691),(1100,3514711),(1157,135805190013017),(1223,16376365213),(1236,128108541304966),(1248,129207784546474),(1267,134156526633148),(1387,11812520078),(1409,10470252679),(1423,1558304301452484637),(1430,16174817440)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2452350 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (w 0x16fc07c84eb01d1 0x23c58f812b0d16 0xcc395870f0e62 0xd2c42181cb0b26) (w 0x1543c980068013 0x3401d80030012 0x1c0a001c001004e 0x1c4434b871b0022)) (q (w 0xb400080030e26 0x6006801d001a 0xba001c3ed001d 0x28c02040078046) (w 0x260e5853d01a6 0x30c0c0400d8092 0x3e05780f71606 0x2c40d083b7131d))) (q (q (w 0x134008c0c90126 0x17c07e80070002 0x35c581806c802b 0x3f404f80d30092) (w 0x1c0e5853d0002 0x2440454015802a 0x1c04f80150047 0x7c2003c0470002)) (q (w 0x5606a807d019a 0x44169850f003d 0xa64431810b001e 0x11844e080b30036) (w 0xbdc000800700be 0xdb412384dc801f 0x92c3e7847d0b96 0x1c006806f00ba)))) (q (q (q (w 0x3c0e588990002 0x22006c0fd002e 0x34000802301a2 0x13d427980ca8013) (w 0x10f40a0400d90c6 0xedc3e783dd0716 0x34042809b017a 0x5c0008007034a)) (q (w 0x2600380190012 0x1c004801700a1 0x17c01440078002 0xb417b81950212) (w 0x160038001000a 0x1c01082f70059 0x1252002c10b000a 0x2b403689a900fe))) (q (q (w 0xc5c035800701e6 0x9407240098002 0x85c001400d800e 0x14f437686ef0dce) (w 0xe1a588430396 0x3cc03681590219 0x18c0568005000e 0xdb43b9400f801a)) (q (w 0x48c02b87310e4a 0x145a008c46308ea 0x27c007801102c2 0x12dc00380f50256) (w 0x3405d800513ce 0x3e003802d0002 0x2b5c0db81650445 0x133c28480748023))))) (q (q (q (q (w 0x4141e7807b035e 0x4427580870366 0x14f42c380d30092 0x2400181cb0676) (w 0x18c04f800506a2 0xb401d80150176 0x34000800f034a 0x940144001800e)) (q (w 0x34a000c0070002 0xe0e5853d0882 0x6003801d0001 0x39402f80b903c1) (w 0x104c0d2400581f2 0x10741ec803e800f 0x45412e85070156 0x41401a80e48013))) (q (q (w 0xabc00280010012 0x10e412d400580be 0x144c23184b4801b 0x1402f812b0342) (w 0x1cc07c80e50172 0x1f6407740058002 0x612007c6c50d86 0x3c4f384cf10de)) (q (w 0x2ec007c2c1080a 0x46000800500be 0x440e5859305a9 0x11c02f8005013e) (w 0x1b0c19c826e8023 0x46200bc6771216 0xc5c14e80610376 0x27c0d2801706a2)))) (q (q (q (w 0x41403c80bb015a 0x4402f82af0012 0x32004c0050002 0x1e40de8105022a) (w 0x8c03b400d8002 0x44004800d013e 0x26002805f055e 0x1e41be81e90209)) (q (w 0x2cb400a82f90f26 0x4008800901aa 0x260008073000a 0x3840528885009d) (w 0x13407680c900ce 0x14000809901d2 0x1c001400d8012 0x240068021013e))) (q (q (w 0x3a001c001000a 0x1e0008003009a 0x72c2c980430009 0x372001c003000e) (w 0x14c0054007809a 0x13407880c90916 0x140008099000e 0x22a005c0090006)) (q (w 0x1404f800706fa 0x11c00580090006 0x4040800100e6 0x10026) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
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
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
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
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h11 h15 h23 h31 h43 h45 h55 h59 h61 h79 h84 h86 h90 h95 h97 h107 h109 h114 h119 h125 h126 h128
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u75 := (R u11 Z512 11)
  have u12 := (R u43 (R u15 (R u11 Z519 11) 15) 43)
  have u9 := (R u43 (R u15 (R u11 Z525 11) 15) 43)
  have u3 := (R u43 (R u15 (R u11 Z530 11) 15) 43)
  have u27 := (R u43 (R u15 (R u11 Z531 11) 15) 43)
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u90 (R u82 Z903 82) 90)
  have u26 := (R u90 Z1288 90)
  have u34 := Z1712
  have u98 := Z1713
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have good : Claims4 f s2452350 := ⟨⟨⟨⟨⟨(R u1 Z14 1),Z1529,(R u34 (R u18 Z2560 18) 34),Z3828⟩,⟨(R u65 Z452 65),(R u98 Z1840 98),(R Z2881 u55 55),Z3953⟩,⟨(R Z827 u79 79),Z2030,(R Z3119 u128 128),Z4099⟩,⟨(R (R Z1234 u84 84) u86 86),Z2265,Z3616,(R (R Z1234 u84 84) u86 86)⟩⟩,⟨⟨Z194,(R Z1630 u31 31),(R Z2646 u119 119),Z3861⟩,⟨(R u15 Z621 15),(R u34 Z1906 34),(R (R Z2935 u59 59) u61 61),Z4013⟩,⟨(R u18 Z972 18),Z2053,(R u63 Z3269 63),Z4147⟩,⟨(R u90 (R u82 Z1323 82) 90),(R u45 Z2331 45),Z3682,(R u90 (R u82 Z1323 82) 90)⟩⟩,⟨⟨Z275,(R u34 (R Z1729 u2 2) 34),(R (R Z2695 u84 84) u114 114),Z3902⟩,⟨Z706,Z1958,Z2994,(R Z4038 u27 27)⟩,⟨(R (R Z1072 u81 81) u86 86),Z2117,Z3341,(R (R Z1072 u81 81) u86 86)⟩,⟨Z1394,(R (R (R Z2430 u79 79) u107 107) u109 109),Z3739,Z1394⟩⟩,⟨⟨(R Z348 u79 79),(R (R Z1796 u97 97) u107 107),(R (R Z2752 u119 119) u125 125),(R Z3926 u12 12)⟩,⟨(R u15 Z787 15),(R Z2007 u119 119),Z3085,Z4062⟩,⟨(R (R Z1180 u95 95) u119 119),(R u98 Z2163 98),Z3495,(R (R Z1180 u95 95) u119 119)⟩,⟨(R (R Z1470 u31 31) u61 61),(R Z2482 u128 128),Z3786,(R (R Z1470 u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u126 Z1536 126),(R (R Z2616 u55 55) u59 59),Z3833⟩,⟨Z486,(R u45 Z1854 45),Z2898,Z3958⟩,⟨(R u18 (R u1 Z840 1) 18),Z2037,(R u126 Z3220 126),Z4109⟩,⟨(R u90 Z1262 90),Z2269,Z3620,(R u90 Z1262 90)⟩⟩,⟨⟨(R u1 Z211 1),Z1646,Z2654,Z3880⟩,⟨(R u45 (R u15 Z633 15) 45),(R u34 Z1917 34),Z2947,(R Z4020 u23 23)⟩,⟨(R u18 Z985 18),Z2057,(R u63 Z3273 63),Z4155⟩,⟨(R u90 (R u82 Z1331 82) 90),Z2342,Z3689,(R u90 (R u82 Z1331 82) 90)⟩⟩,⟨⟨Z300,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2700,Z3910⟩,⟨Z722,(R (R Z1979 u47 47) u55 55),(R u90 Z3001 90),(R Z4045 u27 27)⟩,⟨(R u18 Z1082 18),(R u34 Z2128 34),Z3412,(R u18 Z1082 18)⟩,⟨(R u90 Z1424 90),(R Z2459 u47 47),Z3746,(R u90 Z1424 90)⟩⟩,⟨⟨Z383,(R u34 Z1801 34),(R Z2778 u62 62),(R Z3934 u12 12)⟩,⟨Z814,Z2011,(R Z3092 u59 59),Z4070⟩,⟨Z1197,(R u43 (R u11 Z2185 11) 43),Z3521,Z1197⟩,⟨Z1479,(R Z2487 u128 128),Z3794,Z1479⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u126 (R u90 Z1545 90) 126),Z2630,Z3840⟩,⟨Z607,Z1868,(R (R Z2907 u119 119) u128 128),Z3985⟩,⟨Z960,Z2042,(R (R u126 (R Z3224 u125 125) 126) u128 128),Z4133⟩,⟨(R u90 Z1268 90),(R u45 Z2285 45),Z3637,(R u90 Z1268 90)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z1655 u95 95) u128 128),Z2665,Z3884⟩,⟨(R (R Z666 u79 79) u109 109),(R u98 Z1936 98),(R Z2961 u125 125),(R Z4028 u23 23)⟩,⟨(R Z1044 u23 23),Z2064,Z3321,Z4160⟩,⟨Z1371,Z2368,Z3718,Z1371⟩⟩,⟨⟨(R (R Z323 u3 3) u23 23),(R u43 Z1754 43),(R (R Z2724 u55 55) u61 61),Z3915⟩,⟨(R u15 (R u11 Z735 11) 15),Z1986,(R u127 Z3045 127),Z4050⟩,⟨(R u18 Z1094 18),(R u98 Z2145 98),Z3462,(R u18 Z1094 18)⟩,⟨(R u90 Z1432 90),Z2465,Z3762,(R u90 Z1432 90)⟩⟩,⟨⟨Z395,(R u98 Z1826 98),(R u126 Z2787 126),(R Z3938 u12 12)⟩,⟨Z818,Z2018,Z3099,Z4075⟩,⟨(R Z1205 u23 23),(R u43 Z2226 43),Z3559,(R Z1205 u23 23)⟩,⟨(R (R Z1496 u95 95) u125 125),Z2512,Z3805,(R (R Z1496 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨Z172,Z1623,(R Z2641 u119 119),Z3849⟩,⟨(R Z615 u75 75),Z1894,Z2920,Z4005⟩,⟨(R (R Z964 u81 81) u84 84),Z2046,(R (R u126 Z3229 126) u128 128),Z4138⟩,⟨Z1280,(R (R (R u45 Z2300 45) u47 47) u61 61),Z3651,Z1280⟩⟩,⟨⟨(R u65 Z237 65),(R u34 (R u1 Z1666 1) 34),Z2679,Z3896⟩,⟨Z693,(R u98 Z1944 98),Z2968,(R Z4032 u23 23)⟩,⟨Z1065,(R u45 (R u43 Z2076 43) 45),Z3328,Z1065⟩,⟨(R Z1389 u95 95),(R u126 Z2374 126),Z3733,(R Z1389 u95 95)⟩⟩,⟨⟨Z333,Z1779,Z2736,(R (R Z3922 u12 12) u23 23)⟩,⟨(R u15 Z780 15),Z1995,(R u127 Z3057 127),Z4057⟩,⟨Z1167,(R u98 Z2157 98),Z3467,Z1167⟩,⟨Z1447,Z2472,Z3771,Z1447⟩⟩,⟨⟨Z404,(R u98 Z1836 98),Z2870,Z3945⟩,⟨Z822,Z2025,Z3111,Z4085⟩,⟨Z1228,Z2235,Z3595,Z1228⟩,⟨Z1502,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3813,Z1502⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),(R u126 Z1530 126),(R u34 (R u18 Z2561 18) 34),Z3829⟩,⟨(R Z455 u75 75),(R u98 Z1841 98),(R Z2883 u55 55),Z3955⟩,⟨(R u18 (R u1 Z833 1) 18),Z2031,(R Z3120 u128 128),Z4105⟩,⟨Z1235,Z2266,Z3617,Z1235⟩⟩,⟨⟨(R u1 Z205 1),(R Z1631 u31 31),Z2647,Z3866⟩,⟨(R u45 (R u15 Z622 15) 45),(R u34 Z1910 34),(R (R Z2938 u59 59) u61 61),(R (R Z4017 u23 23) u27 27)⟩,⟨(R u18 Z974 18),Z2054,(R u63 Z3270 63),Z4149⟩,⟨(R u90 (R u82 Z1325 82) 90),(R u45 Z2333 45),Z3683,(R u90 (R u82 Z1325 82) 90)⟩⟩,⟨⟨Z288,(R u98 Z1735 98),(R (R Z2696 u84 84) u114 114),Z3903⟩,⟨Z718,Z1959,(R u90 Z2995 90),(R Z4041 u27 27)⟩,⟨(R (R Z1074 u81 81) u86 86),(R u34 Z2119 34),Z3382,(R (R Z1074 u81 81) u86 86)⟩,⟨Z1412,Z2435,Z3741,Z1412⟩⟩,⟨⟨Z353,(R (R Z1798 u97 97) u107 107),Z2753,(R Z3928 u12 12)⟩,⟨Z791,(R Z2008 u119 119),Z3086,Z4063⟩,⟨(R (R Z1181 u95 95) u119 119),Z2166,Z3496,(R (R Z1181 u95 95) u119 119)⟩,⟨(R (R Z1471 u31 31) u61 61),(R Z2484 u128 128),Z3787,(R (R Z1471 u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u90 Z1538 90),(R (R Z2619 u55 55) u59 59),Z3835⟩,⟨(R u90 Z488 90),(R u45 Z1860 45),Z2901,Z3959⟩,⟨(R (R u18 (R Z900 u2 2) 18) u26 26),Z2039,(R u126 Z3221 126),Z4110⟩,⟨(R u90 Z1264 90),(R Z2273 u107 107),Z3632,(R u90 Z1264 90)⟩⟩,⟨⟨(R u1 Z212 1),Z1649,Z2655,Z3881⟩,⟨(R u45 (R u15 Z634 15) 45),(R u34 Z1918 34),Z2953,(R Z4022 u23 23)⟩,⟨Z1023,Z2059,(R u63 Z3274 63),Z4156⟩,⟨(R u90 (R u82 Z1332 82) 90),Z2344,Z3690,(R u90 (R u82 Z1332 82) 90)⟩⟩,⟨⟨(R u15 Z302 15),Z1746,Z2710,Z3912⟩,⟨Z723,(R (R Z1982 u47 47) u55 55),(R u126 Z3003 126),(R Z4046 u27 27)⟩,⟨(R u18 Z1083 18),(R u34 Z2131 34),Z3456,(R u18 Z1083 18)⟩,⟨Z1426,(R Z2460 u47 47),Z3756,Z1426⟩⟩,⟨⟨Z387,(R u34 Z1802 34),(R Z2779 u62 62),(R Z3935 u12 12)⟩,⟨Z815,Z2013,(R Z3093 u59 59),Z4071⟩,⟨Z1199,(R (R (R u43 Z2191 43) u47 47) u59 59),Z3524,Z1199⟩,⟨Z1481,Z2488,Z3800,Z1481⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1606,Z2635,Z3845⟩,⟨(R Z612 u75 75),(R u45 Z1872 45),(R (R Z2909 u119 119) u128 128),Z3987⟩,⟨Z961,Z2043,(R (R u126 (R Z3225 u125 125) 126) u128 128),Z4135⟩,⟨Z1273,(R u45 Z2294 45),Z3639,Z1273⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1656 u95 95) u128 128),Z2670,Z3885⟩,⟨(R (R Z670 u79 79) u109 109),(R u98 Z1937 98),(R Z2963 u125 125),(R Z4029 u23 23)⟩,⟨(R Z1046 u23 23),(R u45 (R u43 Z2065 43) 45),Z3323,Z4162⟩,⟨Z1376,(R u126 Z2369 126),Z3719,Z1376⟩⟩,⟨⟨Z329,(R u43 Z1763 43),(R (R Z2726 u55 55) u61 61),Z3916⟩,⟨(R (R (R u15 Z748 15) u31 31) u47 47),Z1988,(R u127 Z3049 127),Z4051⟩,⟨Z1156,(R u98 Z2148 98),Z3463,Z1156⟩,⟨(R u90 Z1433 90),Z2466,Z3763,(R u90 Z1433 90)⟩⟩,⟨⟨Z399,(R u98 Z1827 98),(R u126 Z2793 126),Z3941⟩,⟨Z819,Z2019,Z3100,Z4076⟩,⟨Z1216,(R u43 Z2228 43),Z3560,Z1216⟩,⟨(R (R Z1497 u95 95) u125 125),Z2513,Z3806,(R (R Z1497 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨Z176,(R Z1627 u31 31),(R Z2642 u119 119),Z3854⟩,⟨(R Z616 u75 75),(R (R Z1900 u97 97) u109 109),Z2932,Z4007⟩,⟨(R (R Z966 u81 81) u84 84),Z2047,(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),Z4139⟩,⟨(R u90 (R u82 Z1316 82) 90),(R (R (R u45 Z2302 45) u47 47) u61 61),Z3661,(R u90 (R u82 Z1316 82) 90)⟩⟩,⟨⟨(R u65 Z238 65),(R u34 (R u1 Z1668 1) 34),Z2681,Z3898⟩,⟨Z694,(R u98 Z1948 98),(R (R Z2990 u26 26) u62 62),(R Z4034 u27 27)⟩,⟨Z1069,Z2100,Z3335,Z1069⟩,⟨(R (R Z1390 u75 75) u95 95),(R u126 Z2375 126),Z3735,(R (R Z1390 u75 75) u95 95)⟩⟩,⟨⟨Z336,Z1782,(R (R Z2747 u119 119) u125 125),(R (R Z3923 u12 12) u27 27)⟩,⟨(R u15 Z781 15),Z1997,(R u127 Z3062 127),Z4059⟩,⟨(R Z1176 u95 95),(R u98 Z2158 98),Z3488,(R Z1176 u95 95)⟩,⟨Z1452,Z2474,Z3773,Z1452⟩⟩,⟨⟨(R u65 Z437 65),(R u98 Z1837 98),Z2872,Z3946⟩,⟨Z823,Z2027,Z3112,Z4091⟩,⟨(R (R Z1229 u84 84) u86 86),Z2240,Z3596,(R (R Z1229 u84 84) u86 86)⟩,⟨Z1503,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3817,Z1503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u90 Z1532 90),Z2594,Z3830⟩,⟨Z459,Z1850,(R Z2884 u55 55),Z3956⟩,⟨(R u18 (R u1 Z836 1) 18),Z2033,(R Z3122 u128 128),Z4106⟩,⟨(R (R (R Z1256 u9 9) u26 26) u27 27),Z2267,Z3618,(R (R (R Z1256 u9 9) u26 26) u27 27)⟩⟩,⟨⟨(R u1 Z206 1),Z1643,Z2652,Z3868⟩,⟨(R u45 Z628 45),(R u34 Z1911 34),Z2940,(R Z4018 u23 23)⟩,⟨(R u18 Z981 18),Z2055,(R u63 Z3271 63),Z4153⟩,⟨(R u90 (R u82 Z1328 82) 90),(R u45 Z2336 45),Z3684,(R u90 (R u82 Z1328 82) 90)⟩⟩,⟨⟨(R (R Z294 u66 66) u86 86),(R u98 Z1736 98),(R (R Z2697 u84 84) u114 114),Z3906⟩,⟨Z719,Z1962,(R u126 Z2997 126),(R Z4042 u27 27)⟩,⟨(R u18 Z1077 18),(R u34 Z2122 34),Z3385,(R u18 Z1077 18)⟩,⟨(R u90 Z1421 90),(R Z2456 u47 47),Z3742,(R u90 Z1421 90)⟩⟩,⟨⟨Z363,Z1799,Z2756,(R Z3931 u12 12)⟩,⟨Z793,(R Z2009 u119 119),Z3088,Z4065⟩,⟨Z1182,(R u43 (R u11 Z2174 11) 43),Z3498,Z1182⟩,⟨(R (R Z1473 u31 31) u61 61),(R Z2485 u128 128),Z3789,(R (R Z1473 u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u126 (R u90 Z1539 90) 126),(R (R Z2620 u55 55) u59 59),Z3837⟩,⟨(R u90 Z497 90),(R u45 Z1866 45),Z2904,(R Z3981 u23 23)⟩,⟨Z917,Z2040,(R u126 Z3222 126),Z4111⟩,⟨(R u90 Z1265 90),(R u45 Z2281 45),Z3633,(R u90 Z1265 90)⟩⟩,⟨⟨(R u1 Z213 1),(R Z1653 u95 95),Z2656,Z3882⟩,⟨Z650,(R u34 Z1922 34),(R Z2959 u125 125),(R Z4025 u23 23)⟩,⟨Z1032,Z2060,Z3317,Z4158⟩,⟨(R u90 (R u82 Z1334 82) 90),(R Z2355 u62 62),Z3691,(R u90 (R u82 Z1334 82) 90)⟩⟩,⟨⟨(R u15 Z309 15),(R u43 Z1751 43),(R (R Z2721 u55 55) u61 61),Z3913⟩,⟨(R u15 (R u11 Z725 11) 15),(R (R Z1983 u47 47) u55 55),(R u126 (R u90 Z3004 90) 126),(R Z4047 u27 27)⟩,⟨(R u18 Z1088 18),(R u34 Z2132 34),Z3458,(R u18 Z1088 18)⟩,⟨Z1427,Z2462,Z3758,Z1427⟩⟩,⟨⟨Z388,(R u34 Z1810 34),(R u126 Z2781 126),(R Z3936 u12 12)⟩,⟨Z816,Z2015,(R Z3094 u59 59),Z4073⟩,⟨Z1200,Z2223,Z3546,Z1200⟩,⟨Z1490,Z2499,Z3801,Z1490⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z1617,Z2636,Z3847⟩,⟨(R Z613 u75 75),Z1875,(R (R Z2910 u119 119) u128 128),Z3993⟩,⟨Z962,Z2044,(R (R u126 (R Z3226 u125 125) 126) u128 128),Z4136⟩,⟨Z1274,(R (R (R u45 Z2297 45) u47 47) u61 61),Z3641,Z1274⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1657 u95 95) u128 128),Z2673,Z3886⟩,⟨Z671,(R u98 Z1942 98),(R Z2964 u125 125),(R Z4030 u23 23)⟩,⟨Z1063,(R u43 Z2067 43),Z3325,Z4163⟩,⟨Z1382,Z2370,Z3721,Z1382⟩⟩,⟨⟨Z330,(R Z1769 u3 3),Z2732,(R Z3918 u12 12)⟩,⟨Z777,Z1989,(R u127 Z3051 127),Z4053⟩,⟨Z1158,(R u98 Z2151 98),Z3464,Z1158⟩,⟨(R u90 Z1436 90),Z2468,Z3764,(R u90 Z1436 90)⟩⟩,⟨⟨Z401,(R u98 Z1828 98),(R (R Z2802 u86 86) u114 114),(R Z3943 u23 23)⟩,⟨Z820,Z2020,Z3105,Z4077⟩,⟨Z1217,(R u43 Z2229 43),Z3561,Z1217⟩,⟨(R (R Z1499 u95 95) u125 125),Z2525,Z3808,(R (R Z1499 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨Z185,(R Z1628 u31 31),(R Z2643 u119 119),Z3858⟩,⟨Z617,(R (R Z1903 u97 97) u109 109),(R (R Z2933 u59 59) u61 61),Z4009⟩,⟨(R (R Z967 u81 81) u84 84),Z2051,(R u127 Z3258 127),Z4141⟩,⟨(R u90 (R u82 Z1319 82) 90),Z2329,Z3670,(R u90 (R u82 Z1319 82) 90)⟩⟩,⟨⟨(R u65 Z239 65),(R u34 (R u1 Z1669 1) 34),Z2690,(R Z3900 u23 23)⟩,⟨Z695,(R u98 Z1950 98),(R (R Z2991 u26 26) u62 62),(R Z4035 u27 27)⟩,⟨(R (R Z1070 u81 81) u86 86),(R (R (R Z2112 u97 97) u107 107) u109 109),Z3337,(R (R Z1070 u81 81) u86 86)⟩,⟨(R (R Z1392 u75 75) u95 95),(R Z2377 u109 109),Z3737,(R (R Z1392 u75 75) u95 95)⟩⟩,⟨⟨Z342,Z1791,(R (R Z2748 u119 119) u125 125),(R Z3924 u12 12)⟩,⟨(R u15 Z785 15),Z1999,(R Z3068 u107 107),Z4060⟩,⟨(R (R Z1177 u95 95) u119 119),(R u98 Z2160 98),Z3489,(R (R Z1177 u95 95) u119 119)⟩,⟨Z1455,Z2476,Z3774,Z1455⟩⟩,⟨⟨(R u65 Z449 65),(R u98 Z1838 98),Z2878,Z3949⟩,⟨(R Z824 u79 79),Z2028,Z3117,Z4095⟩,⟨(R (R Z1230 u84 84) u86 86),Z2261,Z3613,(R (R Z1230 u84 84) u86 86)⟩,⟨Z1514,(R u34 (R u18 Z2551 18) 34),Z3823,Z1514⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u126 (R u90 Z1533 90) 126),(R (R Z2615 u55 55) u59 59),Z3831⟩,⟨(R (R (R (R Z483 u2 2) u9 9) u12 12) u26 26),Z1852,Z2897,Z3957⟩,⟨(R u18 (R u1 Z838 1) 18),Z2034,(R Z3123 u128 128),Z4108⟩,⟨(R (R (R Z1259 u9 9) u26 26) u27 27),Z2268,Z3619,(R (R (R Z1259 u9 9) u26 26) u27 27)⟩⟩,⟨⟨(R u1 Z207 1),Z1644,Z2653,Z3875⟩,⟨(R u15 Z632 15),(R u34 Z1916 34),Z2941,(R Z4019 u23 23)⟩,⟨(R u18 Z983 18),Z2056,(R u63 Z3272 63),Z4154⟩,⟨(R u90 (R u82 Z1329 82) 90),(R u45 Z2338 45),Z3686,(R u90 (R u82 Z1329 82) 90)⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),(R u98 Z1739 98),(R (R Z2699 u84 84) u114 114),Z3909⟩,⟨Z720,Z1971,(R u126 (R u90 Z2998 90) 126),(R Z4044 u27 27)⟩,⟨(R u18 Z1081 18),(R u34 Z2125 34),Z3395,(R u18 Z1081 18)⟩,⟨(R u90 Z1423 90),(R Z2458 u47 47),Z3745,(R u90 Z1423 90)⟩⟩,⟨⟨Z378,(R u34 Z1800 34),Z2757,(R Z3932 u12 12)⟩,⟨Z797,(R Z2010 u119 119),Z3091,Z4067⟩,⟨Z1196,(R u43 (R u11 Z2179 11) 43),Z3500,Z1196⟩,⟨Z1478,(R Z2486 u128 128),Z3791,Z1478⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u126 Z1542 126),Z2629,Z3839⟩,⟨Z498,(R u45 Z1867 45),(R (R Z2906 u119 119) u128 128),(R Z3983 u27 27)⟩,⟨(R (R (R Z938 u3 3) u23 23) u27 27),Z2041,(R u126 Z3223 126),Z4112⟩,⟨(R u90 Z1267 90),(R u45 Z2283 45),Z3635,(R u90 Z1267 90)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z1654 u95 95) u128 128),Z2664,Z3883⟩,⟨Z652,(R u98 Z1932 98),(R Z2960 u125 125),(R Z4026 u23 23)⟩,⟨Z1043,Z2063,Z3318,Z4159⟩,⟨(R u90 Z1337 90),(R u126 Z2367 126),Z3716,(R u90 Z1337 90)⟩⟩,⟨⟨(R u15 Z315 15),Z1752,(R (R Z2722 u55 55) u61 61),Z3914⟩,⟨(R u15 (R u11 Z729 11) 15),(R (R Z1984 u47 47) u55 55),(R u126 (R u90 Z3010 90) 126),(R Z4048 u27 27)⟩,⟨(R u18 Z1089 18),(R u34 Z2134 34),Z3460,(R u18 Z1089 18)⟩,⟨Z1430,Z2463,Z3760,Z1430⟩⟩,⟨⟨Z389,(R u34 Z1811 34),Z2782,(R Z3937 u12 12)⟩,⟨Z817,Z2016,(R Z3096 u59 59),Z4074⟩,⟨Z1202,(R u43 Z2224 43),Z3553,Z1202⟩,⟨(R (R Z1495 u95 95) u125 125),Z2511,Z3803,(R (R Z1495 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨Z141,Z1620,Z2640,Z3848⟩,⟨(R Z614 u75 75),Z1881,Z2912,Z3999⟩,⟨Z963,Z2045,(R (R u126 (R Z3227 u125 125) 126) u128 128),Z4137⟩,⟨Z1277,(R (R (R u45 Z2299 45) u47 47) u61 61),Z3642,Z1277⟩⟩,⟨⟨(R u65 Z233 65),(R u34 (R u1 Z1663 1) 34),Z2678,(R Z3895 u12 12)⟩,⟨Z687,(R u98 Z1943 98),Z2965,(R Z4031 u23 23)⟩,⟨Z1064,(R u45 Z2070 45),Z3327,Z4165⟩,⟨(R (R Z1388 u75 75) u95 95),(R u126 Z2371 126),Z3722,(R (R Z1388 u75 75) u95 95)⟩⟩,⟨⟨Z332,Z1778,Z2733,(R Z3920 u12 12)⟩,⟨(R u15 Z779 15),Z1993,(R u127 Z3055 127),Z4056⟩,⟨Z1161,(R u98 Z2154 98),Z3465,Z1161⟩,⟨Z1439,Z2470,Z3765,Z1439⟩⟩,⟨⟨Z403,(R u98 Z1829 98),Z2859,(R Z3944 u27 27)⟩,⟨Z821,Z2021,Z3106,Z4079⟩,⟨Z1218,(R u43 Z2231 43),Z3591,Z1218⟩,⟨Z1500,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3810,Z1500⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),(R Z1629 u31 31),(R Z2645 u119 119),Z3860⟩,⟨Z618,Z1905,(R (R Z2934 u59 59) u61 61),Z4011⟩,⟨(R u18 Z971 18),Z2052,(R (R u127 (R (R (R Z3263 u95 95) u119 119) u125 125) 127) u128 128),Z4145⟩,⟨(R u90 (R u82 Z1322 82) 90),(R u45 Z2330 45),Z3680,(R u90 (R u82 Z1322 82) 90)⟩⟩,⟨⟨Z262,(R u34 Z1719 34),(R Z2694 u114 114),(R Z3901 u27 27)⟩,⟨Z701,Z1955,(R u126 Z2992 126),(R Z4036 u27 27)⟩,⟨(R (R Z1071 u81 81) u86 86),(R (R (R Z2116 u97 97) u107 107) u109 109),Z3339,(R (R Z1071 u81 81) u86 86)⟩,⟨(R (R Z1393 u75 75) u95 95),(R u127 Z2416 127),Z3738,(R (R Z1393 u75 75) u95 95)⟩⟩,⟨⟨Z345,(R (R Z1794 u97 97) u107 107),(R (R Z2750 u119 119) u125 125),(R Z3925 u12 12)⟩,⟨(R u15 Z786 15),(R Z2005 u119 119),Z3071,Z4061⟩,⟨(R (R Z1179 u95 95) u119 119),(R u98 Z2161 98),Z3491,(R (R Z1179 u95 95) u119 119)⟩,⟨Z1464,Z2479,Z3784,Z1464⟩⟩,⟨⟨(R u65 Z450 65),(R u98 Z1839 98),(R Z2880 u55 55),Z3952⟩,⟨(R Z825 u79 79),Z2029,(R Z3118 u128 128),Z4097⟩,⟨(R (R Z1231 u84 84) u86 86),Z2262,Z3614,(R (R Z1231 u84 84) u86 86)⟩,⟨(R u90 Z1527 90),(R u34 (R u18 Z2557 18) 34),Z3826,(R u90 Z1527 90)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
