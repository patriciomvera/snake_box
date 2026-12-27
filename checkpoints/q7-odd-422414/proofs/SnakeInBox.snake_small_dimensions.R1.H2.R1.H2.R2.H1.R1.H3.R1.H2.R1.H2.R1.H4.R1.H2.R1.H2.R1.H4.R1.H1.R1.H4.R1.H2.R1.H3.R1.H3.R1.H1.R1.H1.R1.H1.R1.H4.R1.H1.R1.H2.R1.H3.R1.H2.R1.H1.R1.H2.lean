import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s2461054 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 63225878454323) (lf 53332555817037) (lf 3539325)) (node (lf 113811198697607) (lf 1116994424628740264) (lf 127558852821158) (lf 1876003)) (node (lf 50031738724379) (lf 1663051) (lf 1990875) (lf 136354072559706)) (node (lf 6715398561535624495238) (lf 102158438002440724053245970) (lf 3178821) (lf 6715398561535624495238))) (node (node (lf 10134610055) (lf 3825639475) (lf 123709890928797) (lf 119856431841296)) (node (lf 10134659219) (lf 103915929829532) (lf 6644391979) (lf 15369355310)) (node (lf 8117288054694580748428) (lf 6241787981) (lf 3350935) (lf 8117288054694580748428)) (node (lf 3959808043) (lf 6241820755) (lf 3424599) (lf 3959808043))) (node (node (lf 2885902347) (lf 1396146674501828646) (lf 53332555800657) (lf 119856968712216)) (node (lf 954862087519273109) (lf 1876181) (lf 1666395641519685682) (lf 117660227125306)) (node (lf 123156108083344) (lf 114363102445710) (lf 3227941) (lf 123156108083344)) (node (lf 12684992653) (lf 12617996333166656798742) (lf 3457383) (lf 12684992653))) (node (node (lf 918828891648401546) (lf 3825655833) (lf 1876069) (lf 133051376877596)) (node (lf 819738705199775878) (lf 127008023044231) (lf 136905641074869) (lf 15369617486)) (node (lf 1482925) (lf 123709085573321) (lf 3408183) (lf 1482925)) (node (lf 1450033) (lf 66526963769369) (lf 3359091) (lf 1450033)))) (node (node (node (lf 1204363) (lf 92487031319405306755432466) (lf 6241869901) (lf 3441023)) (node (lf 88520417992841) (lf 172627285393450) (lf 1908841) (lf 16241279011)) (node (lf 6107127819) (lf 6107553867) (lf 25502318684) (lf 133055940280416)) (node (lf 3825606697) (lf 118211795902611) (lf 3162439) (lf 3825606697))) (node (node (lf 13355901063) (lf 12685058227) (lf 995415378645057692) (lf 126453501706256)) (node (lf 12013723795) (lf 21475295280) (lf 199018181902378) (lf 102266795671606)) (node (lf 1812127759) (lf 14832771277) (lf 3547567) (lf 1812127759)) (node (lf 102816082665643) (lf 16443416787) (lf 3490139) (lf 102816082665643))) (node (node (lf 13624254603) (lf 101717107957927) (lf 1585320401457315920) (lf 126454038577176)) (node (lf 5838659603) (lf 56630151028807) (lf 16309182643) (lf 15369453626)) (node (lf 811043) (lf 5436465229) (lf 3162407) (lf 811043)) (node (lf 1360113478899417126) (lf 14430126230) (lf 3391851) (lf 1360113478899417126))) (node (node (lf 5301739535) (lf 8120639541) (lf 1876195) (lf 12214255651)) (node (lf 963870385950048390) (lf 1646665) (lf 66528305946681) (lf 119861129461846)) (node (lf 1368103) (lf 123709085524113) (lf 3359035) (lf 1368103)) (node (lf 401455) (lf 51133398212635) (lf 3342709) (lf 401455)))) (node (node (node (lf 1105927) (lf 102816485367955) (lf 6510321741) (lf 83572547584016)) (node (lf 7674638256168252850316) (lf 12685107371) (lf 66527500755017) (lf 100067235512366)) (node (lf 102814874558603) (lf 99739700883462732043010058) (lf 3129438) (lf 16242221170)) (node (lf 15637749927) (lf 133605092909203) (lf 3359055) (lf 15637749927))) (node (node (lf 110511187435657) (lf 12416622741) (lf 794719) (lf 10200834072)) (node (lf 14161436819) (lf 811075) (lf 24696717360) (lf 119858981978166)) (node (lf 157236471218190) (lf 12322848423588720623686) (lf 3244315) (lf 157236471218190)) (node (lf 783720904639398026) (lf 16443416725) (lf 3375457) (lf 783720904639398026))) (node (node (lf 11476885643) (lf 828762948696850582) (lf 15101296800) (lf 10940022812)) (node (lf 84023517546404981246148614) (lf 98531217785703672605851654) (lf 7852679253) (lf 14630469699)) (node (lf 1859747) (lf 5436465169) (lf 3359023) (lf 1859747)) (node (lf 97318524510375) (lf 53332287348821) (lf 3285391) (lf 97318524510375))) (node (node (lf 5301985295) (lf 101717107974297) (lf 1612345848116297798) (lf 13825064995)) (node (lf 101715631349897) (lf 5973352521) (lf 1693419988130136120) (lf 126458199326806)) (node (lf 100617059377319) (lf 50033618231379) (lf 3522875) (lf 100617059377319)) (node (lf 401449) (lf 12765570287405265141786) (lf 3449251) (lf 401449)))) (node (node (node (lf 4764917767) (lf 6863008549520194945170) (lf 123709890978005) (lf 102264245534736)) (node (lf 5570224147) (lf 846779546229620890) (lf 136904835915945) (lf 117659421818926)) (node (lf 981870491076804746) (lf 113263389532298) (lf 3227907) (lf 136354877866086)) (node (lf 15637881001) (lf 1089990970819895442) (lf 3162451) (lf 15637881001))) (node (node (lf 1138699) (lf 16443154581) (lf 6376054863) (lf 102264782405656)) (node (lf 99516339626131) (lf 1745097) (lf 64329148555315) (lf 126456051843126)) (node (lf 123705863938193) (lf 114912858300615) (lf 3473695) (lf 123705863938193)) (node (lf 11879686315) (lf 48934106488855) (lf 3342691) (lf 11879686315))) (node (node (lf 86321394720907) (lf 100617260679318) (lf 7718363235) (lf 113260167282716)) (node (lf 118207768879239) (lf 127008023060679) (lf 112434528969722038816768052) (lf 117661569302606)) (node (lf 1482915) (lf 5436416017) (lf 3277107) (lf 1482915)) (node (lf 96768768688294) (lf 66526426882073) (lf 3457393) (lf 96768768688294))) (node (node (lf 96216999387271) (lf 136901614297241) (lf 128108608643271) (lf 14630469667)) (node (lf 828750302635278472) (lf 15638012103) (lf 136905574121656) (lf 14630559834)) (node (lf 100617059360903) (lf 50033618214931) (lf 3473729) (lf 100617059360903)) (node (lf 97318457409704) (lf 14698569931) (lf 3391869) (lf 97318457409704))))) (node (node (node (node (lf 1138823) (lf 63225878470707) (lf 6510321755) (lf 3359103)) (node (lf 783705509597364358) (lf 1116994424494424216) (lf 1044962122311188646) (lf 1876131)) (node (lf 3959644179) (lf 50033081294923) (lf 1990843) (lf 15033213024)) (node (lf 8486285992611741450374) (lf 102158438020455122562727954) (lf 3260741) (lf 8486285992611741450374))) (node (node (lf 11208351879) (lf 7852171315) (lf 123709890863261) (lf 123154966773776)) (node (lf 12013707411) (lf 21475295280) (lf 24294211658) (lf 126455514972206)) (node (lf 8117414157133615939732) (lf 14027432139) (lf 3449251) (lf 8117414157133615939732)) (node (lf 3154468875) (lf 6241853525) (lf 3490135) (lf 3154468875))) (node (node (lf 5033385995) (lf 1396146674501828630) (lf 12986944728738600517712) (lf 123155503644696)) (node (lf 1237015) (lf 125358554317000) (lf 1666395090623021106) (lf 119859250413626)) (node (lf 319523) (lf 113813011087502) (lf 3260709) (lf 319523)) (node (lf 1433647) (lf 12617996332616565440534) (lf 3309929) (lf 1433647))) (node (node (lf 1171471) (lf 8120639543) (lf 827491) (lf 136349911810076)) (node (lf 963853893275631750) (lf 963883583378350214) (lf 1103514964915290292) (lf 126457662455886)) (node (lf 1876141) (lf 114912858284177) (lf 3424567) (lf 1876141)) (node (lf 3288719405) (lf 1794139) (lf 3391859) (lf 3288719405)))) (node (node (node (lf 1335435) (lf 102816619602099) (lf 6241869853) (lf 3473791)) (node (lf 114910844690577) (lf 172627285393434) (lf 8121032807) (lf 16241680498)) (node (lf 6107389979) (lf 50033081278475) (lf 3113076) (lf 136354475212896)) (node (lf 7046832169) (lf 133605361361107) (lf 3342663) (lf 7046832169))) (node (node (lf 13356032135) (lf 12148170901) (lf 6510338139) (lf 133050571571216)) (node (lf 14161207443) (lf 581699) (lf 7047094321) (lf 12214362166)) (node (lf 6375563287) (lf 14832738445) (lf 3383707) (lf 6375563287)) (node (lf 96218878664843) (lf 14295916693) (lf 3539291) (lf 96218878664843))) (node (node (lf 10403045515) (lf 101717107957911) (lf 123709890896033) (lf 133051108442136)) (node (lf 3691175943) (lf 56630687948871) (lf 1099011914909499570) (lf 126456320278586)) (node (lf 1368227) (lf 53331750412361) (lf 3162411) (lf 1368227)) (node (lf 1360113478899417102) (lf 118211594469526) (lf 3441003) (lf 1360113478899417102))) (node (node (lf 5301723147) (lf 3825541145) (lf 1908965) (lf 12215148598)) (node (lf 1253401) (lf 5436416071) (lf 66527500640313) (lf 123159664394326)) (node (lf 56628540203047) (lf 941365585509941392) (lf 3391803) (lf 56628540203047)) (node (lf 3288719377) (lf 12765570287955625001034) (lf 3252619) (lf 3288719377)))) (node (node (node (lf 1543626759) (lf 102816619585683) (lf 53332555702301) (lf 10939924496)) (node (lf 1204243) (lf 12550824107) (lf 66527500754985) (lf 102266258800686)) (node (lf 120407060603019) (lf 120410416455883) (lf 3162371) (lf 16643981413)) (node (lf 12416589993) (lf 133605361344659) (lf 3408207) (lf 12416589993))) (node (node (lf 756688309946753158) (lf 16443187381) (lf 6376087639) (lf 10939990040)) (node (lf 7748434236364146507923) (lf 630857) (lf 202317119488048) (lf 123157516910646)) (node (lf 157236471185422) (lf 12322848423588720623630) (lf 3359007) (lf 157236471185422)) (node (lf 837764100167843978) (lf 1098999269653364884) (lf 3490145) (lf 837764100167843978))) (node (node (lf 13624369291) (lf 101167352135846) (lf 123709823778976) (lf 95667980976156)) (node (lf 100615582834835) (lf 98531217821732469624815622) (lf 7852679221) (lf 1876035)) (node (lf 10773348927599370633250) (lf 6510223437) (lf 3457327) (lf 10773348927599370633250)) (node (lf 97318524510351) (lf 53332287348809) (lf 3375473) (lf 97318524510351))) (node (node (lf 81605370723237347941498886) (lf 136901614297269) (lf 1612345848116297766) (lf 13825761358)) (node (lf 720660063086346376) (lf 7047094345) (lf 1693419987324829752) (lf 133055269191766)) (node (lf 127005338443943) (lf 63227757764691) (lf 3350935) (lf 127005338443943)) (node (lf 401425) (lf 121510733439179) (lf 3187075) (lf 401425)))) (node (node (node (lf 4765048839) (lf 8929043885775664726162) (lf 123709890977997) (lf 9664225296)) (node (lf 3422773267) (lf 103916399665309) (lf 136904835670185) (lf 119858445107246)) (node (lf 981886983818403986) (lf 119860459298954) (lf 3260675) (lf 136355683172466)) (node (lf 1400875) (lf 1089990970954113170) (lf 3277139) (lf 1400875))) (node (node (lf 1812062219) (lf 9002857885867424759956) (lf 778327) (lf 10201096216)) (node (lf 117108525703317) (lf 1876169) (lf 64329148424243) (lf 133053121708086)) (node (lf 123705863905425) (lf 114912858267791) (lf 3490079) (lf 123705863905425)) (node (lf 12684992683) (lf 47834326425623) (lf 3359079) (lf 12684992683))) (node (node (lf 112709673787531) (lf 1515577) (lf 106994141352965631956762658) (lf 119857237147676)) (node (lf 118209782161559) (lf 127008023109831) (lf 136905641320661) (lf 119860592590926)) (node (lf 1417385) (lf 6510223377) (lf 3309875) (lf 1417385)) (node (lf 96768768688270) (lf 66526963769429) (lf 3482023) (lf 96768768688270))) (node (node (lf 113809185431687) (lf 136901614280857) (lf 128108608413863) (lf 14631067738)) (node (lf 1269787) (lf 13490512009) (lf 16712106168) (lf 15369715802)) (node (lf 127005875364007) (lf 63227757748243) (lf 3506497) (lf 127005875364007)) (node (lf 97318323159184) (lf 990912328639266970) (lf 3416479) (lf 97318323159184))))) (node (node (node (node (lf 1204359) (lf 92484965266054652776169490) (lf 53332555816989) (lf 3383707)) (node (lf 927820697673220230) (lf 1531963) (lf 127558852591782) (lf 15435874339)) (node (lf 6107127827) (lf 5302231115) (lf 1794235) (lf 15369764960)) (node (lf 8486322021408760414342) (lf 120410953392339) (lf 3293509) (lf 8486322021408760414342))) (node (node (lf 13355835527) (lf 7852204085) (lf 1008927827197329564) (lf 9664503824)) (node (lf 14161191059) (lf 2621496) (lf 24294211626) (lf 133052584837166)) (node (lf 8117414157133615939724) (lf 14832738507) (lf 3482023) (lf 8117414157133615939724)) (node (lf 3959775243) (lf 7852499029) (lf 3359067) (lf 3959775243))) (node (node (lf 5033517067) (lf 1396146674501730326) (lf 1585320401457348696) (lf 10201374744)) (node (lf 3691192343) (lf 1630279) (lf 16443662547) (lf 123157785346106)) (node (lf 352291) (lf 1712209) (lf 3309861) (lf 352291)) (node (lf 26941189349391) (lf 118211661586583) (lf 3342697) (lf 26941189349391))) (node (node (lf 1140973575) (lf 66524279136281) (lf 860261) (lf 11677319203)) (node (lf 963870386017198226) (lf 1035941177416278150) (lf 2039929) (lf 133054732320846)) (node (lf 1876149) (lf 123709085573265) (lf 3473719) (lf 1876149)) (node (lf 3288719401) (lf 51133398278219) (lf 3424627) (lf 3288719401)))) (node (node (node (lf 1335443) (lf 100617462112403) (lf 6510321749) (lf 3506559)) (node (lf 7674566190327676371080) (lf 172627285327898) (lf 7047274569) (lf 16643981347)) (node (lf 85232590957988797898440714) (lf 5302214667) (lf 25502318684) (lf 15436914790)) (node (lf 11879653543) (lf 133605361377491) (lf 3162443) (lf 11879653543))) (node (node (lf 7305658333200028598407) (lf 16443154611) (lf 6510338135) (lf 136349106503696)) (node (lf 12013756563) (lf 614467) (lf 24696914000) (lf 113261912113206)) (node (lf 157231907782670) (lf 1695823) (lf 3244303) (lf 157231907782670)) (node (lf 102815948431499) (lf 16443482325) (lf 3342685) (lf 102815948431499))) (node (node (lf 11476787339) (lf 101717107859607) (lf 15101296848) (lf 136349643374616)) (node (lf 5838659591) (lf 47834057990151) (lf 2007157) (lf 133053390143546)) (node (lf 1400995) (lf 5436465225) (lf 3309867) (lf 1400995)) (node (lf 1360113478899384334) (lf 14430027926) (lf 3457387) (lf 1360113478899384334))) (node (node (lf 3154239495) (lf 8120639529) (lf 2007269) (lf 12482723875)) (node (lf 101715094462613) (lf 5973286983) (lf 1693419988130267224) (lf 14362124374)) (node (lf 56628540137479) (lf 1008921229187940496) (lf 3473723) (lf 56628540137479)) (node (lf 401453) (lf 12765570287955625000986) (lf 3375481) (lf 401453)))) (node (node (node (lf 2617368583) (lf 133603213631667) (lf 6510321693) (lf 95667175669776)) (node (lf 1812127763) (lf 12550824091) (lf 108807751456828358694338600) (lf 11677491246)) (node (lf 120409073868947) (lf 113813212455051) (lf 3187075) (lf 16644874360)) (node (lf 11879653513) (lf 1089990970954121427) (lf 3457359) (lf 11879653513))) (node (node (lf 900812294115631238) (lf 12685058197) (lf 6376087631) (lf 95667712540696)) (node (lf 86321931657363) (lf 11953940565911115726914) (lf 1990771) (lf 12214640694)) (node (lf 88521223381137) (lf 12322848423588720590862) (lf 3408159) (lf 88521223381137)) (node (lf 1417261) (lf 1761367) (lf 3514795) (lf 1417261))) (node (node (lf 13624500363) (lf 101167352135830) (lf 15101198496) (lf 100066027552796)) (node (lf 118207768879251) (lf 118211393167559) (lf 8121131093) (lf 16241279043)) (node (lf 1384611) (lf 5436448785) (lf 3522863) (lf 1384611)) (node (lf 96218744414351) (lf 66526963769431) (lf 3408241) (lf 96218744414351))) (node (node (lf 96216999387275) (lf 101717107875993) (lf 1612345848116068390) (lf 14362001443)) (node (lf 828750302635278484) (lf 7047159881) (lf 136905641238713) (lf 136353804124246)) (node (lf 100616656707719) (lf 63228026200147) (lf 3375425) (lf 100616656707719)) (node (lf 97318524526737) (lf 14832853203) (lf 3219847) (lf 97318524526737)))) (node (node (node (lf 9597689991) (lf 8929061900174174208146) (lf 123709890977949) (lf 113259361976336)) (node (lf 5570256915) (lf 103916399599773) (lf 1049465172316979368) (lf 123156980039726)) (node (lf 981886983818403978) (lf 5436448843) (lf 3293443) (lf 981886983818403978)) (node (lf 3154485291) (lf 1744981) (lf 3342675) (lf 3154485291))) (node (node (lf 2885804043) (lf 1499191) (lf 778319) (lf 113259898847256)) (node (lf 810733705035423890) (lf 1745101) (lf 1666395641519816786) (lf 136351656640566)) (node (lf 88521156264080) (lf 114363102478534) (lf 3522847) (lf 88521156264080)) (node (lf 12685025453) (lf 12617996333166656897094) (lf 3408231) (lf 12685025453))) (node (node (lf 95118293049483) (lf 3825655861) (lf 126459139874978) (lf 123155772080156)) (node (lf 118209782145171) (lf 118211393151111) (lf 136905641320629) (lf 123159127523406)) (node (lf 1482921) (lf 123709085573325) (lf 3326259) (lf 1482921)) (node (lf 96768768655502) (lf 66526963769417) (lf 3506545) (lf 96768768655502))) (node (node (lf 113811198713999) (lf 136901614182553) (lf 127008828350631) (lf 15033172003)) (node (lf 3959660571) (lf 15638077641) (lf 136905574121656) (lf 126458467762266)) (node (lf 127005338427527) (lf 63228026183699) (lf 3522881) (lf 127005338427527)) (node (lf 1466419) (lf 1810525) (lf 3441021) (lf 1466419))))) (node (node (node (node (lf 1335431) (lf 92487031301390908245950482) (lf 6241869909) (lf 3408255)) (node (lf 1187857) (lf 32439015923739) (lf 127008761233574) (lf 15436374118)) (node (lf 3959644171) (lf 6107537483) (lf 16242131130) (lf 126458870415456)) (node (lf 8486322024707295297670) (lf 133605092925651) (lf 3342661) (lf 8486322024707295297670))) (node (node (lf 11208417415) (lf 12416622771) (lf 1008927827197264028) (lf 15369109520)) (node (lf 10403111059) (lf 2621488) (lf 24294015018) (lf 136351119769646)) (node (lf 8117414155484147122316) (lf 13758980237) (lf 3514795) (lf 8117414155484147122316)) (node (lf 90067113590792198824411146) (lf 14832804051) (lf 3391835) (lf 90067113590792198824411146))) (node (node (lf 9597722763) (lf 1396146124410372118) (lf 1585320401457348688) (lf 15369175064)) (node (lf 5838675991) (lf 47834058006599) (lf 16309313747) (lf 12483076154)) (node (lf 417827) (lf 53331750412365) (lf 3326245) (lf 417827)) (node (lf 26941189316623) (lf 14430126278) (lf 3359083) (lf 26941189316623))) (node (node (lf 3154255887) (lf 3825639449) (lf 958565) (lf 11678277678)) (node (lf 963870386017198214) (lf 1035945575462789254) (lf 66528306077785) (lf 136353267253326)) (node (lf 1026919682631073954) (lf 123709085556881) (lf 3522871) (lf 1026919682631073954)) (node (lf 3288719377) (lf 51133398278171) (lf 3309941) (lf 3288719377)))) (node (node (node (lf 89070240874630) (lf 133602945179827) (lf 53332555767837) (lf 3539327)) (node (lf 7674638247921714299016) (lf 12685107379) (lf 7047274537) (lf 16644333688)) (node (lf 102814874558611) (lf 6107521035) (lf 3113052) (lf 16241279077)) (node (lf 12416524455) (lf 120410953375891) (lf 3342667) (lf 12416524455))) (node (node (lf 84122371432583) (lf 12685090997) (lf 6510338127) (lf 85772107743256)) (node (lf 14161240211) (lf 680003) (lf 24696913968) (lf 117659958689846)) (node (lf 157236471218198) (lf 44535523139599) (lf 3211543) (lf 157236471218198)) (node (lf 102816082649227) (lf 14832803989) (lf 3318163) (lf 102816082649227))) (node (node (lf 13624270987) (lf 100617327796375) (lf 123709823778976) (lf 10469269532)) (node (lf 5838921751) (lf 56630151012359) (lf 8121131123) (lf 136351925076026)) (node (lf 1466531) (lf 6510223439) (lf 3326251) (lf 1466531)) (node (lf 1360112928808026126) (lf 118211594469526) (lf 3539307) (lf 1360112928808026126))) (node (node (lf 5301723143) (lf 8120639513) (lf 1892455) (lf 12483584058)) (node (lf 101715631349911) (lf 7047028807) (lf 1693419988130267192) (lf 15369683030)) (node (lf 88858040197222780681601030) (lf 1728595) (lf 3506491) (lf 88858040197222780681601030)) (node (lf 3288670225) (lf 12765570287955624935450) (lf 3424633) (lf 3288670225)))) (node (node (node (lf 4764852231) (lf 133602945163411) (lf 105180088500219139439820828) (lf 100065222246416)) (node (lf 3422740499) (lf 12550758555) (lf 136904835915977) (lf 113261375242286)) (node (lf 837755303000948874) (lf 120410416439435) (lf 3195139) (lf 133056342933606)) (node (lf 15637815465) (lf 981902380739747986) (lf 3490127) (lf 15637815465))) (node (node (lf 900812294652502150) (lf 16443220149) (lf 778331) (lf 100065759117336)) (node (lf 99516071190675) (lf 1679561) (lf 64329148555347) (lf 15369420854)) (node (lf 123705863938201) (lf 12322848423038629232654) (lf 3440927) (lf 123705863938201)) (node (lf 3288703019) (lf 48934106587159) (lf 3309923) (lf 3288703019))) (node (node (lf 7453250302387237781643) (lf 101167352037526) (lf 1859683) (lf 102265050841116)) (node (lf 100615582834823) (lf 127007486189767) (lf 8121131061) (lf 16643981379)) (node (lf 1417379) (lf 6510223433) (lf 3162419) (lf 1417379)) (node (lf 792729753094504590) (lf 53332287348761) (lf 3441009) (lf 792729753094504590))) (node (node (lf 113809185431691) (lf 136901614297257) (lf 1612345298024710182) (lf 14362632278)) (node (lf 828746454143238280) (lf 14027399367) (lf 16712106216) (lf 123159932829786)) (node (lf 127005875314855) (lf 63228026216531) (lf 3408193) (lf 127005875314855)) (node (lf 97318524493969) (lf 14832853195) (lf 3375485) (lf 97318524493969)))) (node (node (node (lf 13355786375) (lf 1482805) (lf 121510733455517) (lf 117657408552976)) (node (lf 5570453523) (lf 103916332548268) (lf 1117020815994978472) (lf 11677769774)) (node (lf 6936696433977169445004) (lf 6241755211) (lf 3326211) (lf 6936696433977169445004)) (node (lf 3959791659) (lf 5973385299) (lf 3408215) (lf 3959791659))) (node (node (lf 5033287691) (lf 31339772796951) (lf 1843297) (lf 117657945423896)) (node (lf 954862087250813074) (lf 1876173) (lf 1666395641519816754) (lf 113262180548666)) (node (lf 123156108116112) (lf 114363102478478) (lf 3178789) (lf 123156108116112)) (node (lf 11879686285) (lf 12617996333166656897046) (lf 3424615) (lf 11879686285))) (node (node (lf 112710479126669) (lf 3825655849) (lf 133056209641634) (lf 15369207836)) (node (lf 118209782145159) (lf 127007486173319) (lf 134706483601589) (lf 13825253454)) (node (lf 1876137) (lf 114912858316945) (lf 3359031) (lf 1876137)) (node (lf 96218677297294) (lf 53332287234073) (lf 3539313) (lf 96218677297294))) (node (node (lf 113811198697611) (lf 833265998702641304) (lf 127558852821190) (lf 15033720928)) (node (lf 6107144219) (lf 1044949476249747592) (lf 16712007864) (lf 133055537627226)) (node (lf 127005875298439) (lf 102157552558725185994768402) (lf 3547567) (lf 127005875298439)) (node (lf 32439284441139) (lf 53332555817045) (lf 3473789) (lf 32439284441139))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1c7631181eb0d39 0x1c7e0f981e90c29 0x1c861a7842f0661 0x1c8e15582b108e1) (w 0x1c960a1814908e5 0x1c9e1a182f7067d 0x14ca394c6050b75 0x1cae2ba85338c0a)) (q (w 0x1cb6383848b0e15 0x122c397c3e10c91 0x1cce30285748e63 0x4ba39ac72b054d) (w 0x1b3c21587378216 0xd7c19f47398e02 0x14a42be473b80fa 0x1c6439787068afb))) (q (q (w 0xaa4293857a8e5f 0x17c42f7457b8a76 0x1cfe08586c48e7b 0x13b23a0c6050aa1) (w 0x183428847438916 0x14ec3a2c5270c1b 0x14423a4c1330e8f 0x17b43a5c52b0c06)) (q (w 0x1d3e30285b08e9b 0x1d462d886050c05 0x1d5622487538a22 0x15122b4c6050ad1) (w 0xad40a985850b5e 0x1d663a684f08eaf 0x11dc3adc5250b81 0x1d7e0c782548ebb)))) (q (q (q (w 0x15423b0c74d0e85 0x96c12a45518e66 0x1d960c8849e8ec7 0x174a3b3c0210681) (w 0x1dae30187698c0a 0xb0a3b6c2b70635 0x14f23b7c35f06c6 0x1dc6098853d8a52)) (q (w 0x14e23a0c7410ba5 0x9523b9c5530bb6 0xd6c22447758186 0x1de608581308eef) (w 0x1dee21884370ded 0x12ca3bec1a10395 0xaa422484eb89d6 0x1dfe2ba85b10ba6))) (q (q (w 0x155a3c0c3650681 0x81c29f85578be6 0x135c285478382a6 0x1e1617b83cc89af) (w 0x12b43c3c7690b75 0x1e2e06281328f13 0x15d210cc2270431 0x5ec240478d8ad2)) (q (w 0xa9c39581328f1f 0x1e4e33b800e8f23 0x16ca3cac52b0bed 0x176c2ca47978b6a) (w 0x165e2da85968f33 0x15da2b1c5230ac5 0x16923cdc5f90bf6 0x149c2b7479d8c0a))))) (q (q (q (q (w 0x1e862fd856a8f3f 0x3a3cfc79f0b51 0x19fc007467b8cf6 0x19be337800e8f47) (w 0xcf23d2c3610585 0x106c3d247a785b6 0x182630485108f4b 0x46a2a9c5250aa5)) (q (w 0xb0a08dc11d0012 0x10ec36c411d86ba 0x1a0c00747a9887a 0x157e302855e8d07) (w 0x17c42d047ab8aea 0x3a29bc5370b43 0x14a42aa466b8cd6 0x1abc13186f48aab))) (q (q (w 0x1ebe0bd82588f5b 0x1acc35783d50d79 0x1ece2fd85f88f63 0x1c2a293c5270a75) (w 0x95229dc6b304c6 0x19dc0b347b584f2 0x160415a46778dde 0x54c29085468f6f)) (q (w 0x151e1c783c88a43 0x1ee60a5814f04b1 0x169a3ddc6050b21 0x167e2cf87bd8bf6) (w 0x20a3dfc7990a71 0x1f061a0833d009e 0x15a3e1c43b0ddd 0x46e192841b0236)))) (q (q (q (w 0x1ba23e2c43d0d2d 0x77a3e3c43b086e 0xb9c02a87c982f6 0x1f2e03f8341067e) (w 0x144415387330c05 0x1f3621b87008e67 0x1b9a23ac48b08e9 0x10ec37a47cf887a)) (q (w 0x1f4e2bd81328fa3 0x3a333c667001d 0x19cc00747b98f72 0x10ec21886ea8ce7) (w 0x1f5e21887068fab 0x1f6621884590e11 0x19fa3edc4310e09 0x6bc0ed467f8862))) (q (q (w 0x4ca3efc07f0fbb 0xf223b9c1cd0ee6 0x52c0c147e18712 0x11ac23684f88307) (w 0x34c10982548fc7 0x1f9e29285d88fcb 0x1fa632e840b0ded 0x1fae15c82bd06d9)) (q (w 0xa322e3c6050b8d 0x1d0425747ed8342 0x17962f885e48fdf 0xd041a183230635) (w 0x181630285e08fe3 0x1fce286879b0549 0x15823fac6050ba5 0x17822b0c5e30bf6)))))) (q (q (q (q (q (w 0x17b427945e18f2a 0x143429185fc8f2b 0xa92291c4ef0bde 0x1e3414545ef8aea) (w 0x144a3fcc2a50fef 0x429f87fb8be6 0x6740d187fd82a6 0x68e2fd85e2833b)) (q (w 0x158625f85610485 0x178e2f185fb0b79 0x14ac24485bb08e5 0x145428980008b77) (w 0x145617b82e68a27 0xd022eac7b30ba9 0x133c26047ff8052 0xd0c28a833e8983))) (q (q (w 0x20060dc81b28a2b 0x200e13082630c99 0x73a402c78d0519 0x14a42b8480782d6) (w 0x15c6267850c8a53 0x1592404c5690bed 0x122c3ca480b8a4a 0x16463b485908f2b)) (q (w 0x1b72292c5250af1 0x77a3b4c431087a 0x14942ec480d8336 0x190a2ecc2a90a4b) (w 0x10c4359480f8862 0x1c743f781ca9023 0x19fc00747ef8d3a 0xa943d582428cff)))) (q (q (q (w 0x16642f9853e8f57 0x10c434e481382a6 0x17362ed85cc902b 0x6f40ed456d8ada) (w 0x6340ed48178376 0x170640585c0831b 0x1722405c2030515 0x15b425245c98bf6)) (q (w 0x14a4144456d851a 0x72e3a081ca9033 0x16042ccc5f30b31 0x206e24484708e83) (w 0xc442c085f30b19 0x10643d2458d856a 0x207622884550f4b 0x16fa40fc2d50799))) (q (q (w 0x1d7c0c145bf8be2 0x1d7e025833e8be3 0xf32410c41b0585 0x209601388238056) (w 0xb0a413c1fd04b1 0x8cc2714829874e 0x2082415c4f709fe 0x122427f48218832)) (q (w 0x13ec0cc849c905b 0x1734253482f89ee 0x4761b0811c9063 0x3a2f8c5f104b1) (w 0x17dc28746338c66 0x1fec2c0452b8a56 0x3a2c0c2b50002 0x6842b6415582aa))))) (q (q (q (q (w 0x1fee10a82588adb 0x20ce22a832908a1 0x20d634c84330d35 0x117241bc40b0a1d) (w 0xaf4213445d88d2 0x14c1a14425884a 0x17762da85dc884f 0xa9a41cc38d0791)) (q (w 0x19c30b47f78fee 0x31c09746918d22 0x17ec29a483b8876 0x1d662678758907b) (w 0x181a41fc7530889 0x14441f588418f7a 0xc0c18585809087 0xbf417b84848607))) (q (q (w 0x114409c836a8617 0x211615e82b9089a 0xda295c52b0b49 0x169a00fc01f05f6) (w 0xfbc39b8037907a 0xdc42c045a58216 0x3fc1f7437986f2 0x3f409745a78612)) (q (w 0xf3e16d83ce907b 0x1d7a0c6c18d03bd 0x181c288475f80a6 0x1d163a285a8908f) (w 0x16ca424c71f0551 0xd5c25645b38bba 0x182c28845dd891a 0x16562ca85db0c17)))) (q (q (q (w 0x1d222edc747025d 0xd3c256484b80d2 0x1d1e3a38736909b 0x17e4427c5fb108d) (w 0x100c41f48518a12 0x17e42fd860690a7 0x161e2c382b48bf3 0x4ca2fdc79b0a1d)) (q (w 0x1e24238460780c6 0x180c3a784428f13 0x168e2da85a28887 0x17e628885f90a1d) (w 0xf222b3c57f0acd 0x13f22bfc3c70052 0x9419e460384f2 0x841a1474f867e))) (q (q (w 0x21562b382468f37 0x215e2bf82e5078d 0x1d3e19e874f05cd 0x94c12a80270305) (w 0x2166067812e8307 0x216e16183a9105d 0x18d23b5c76b0a21 0x122c238485d8276)) (q (w 0x21860bb848090bf 0x1d9623f8765090d 0xa342b5c84f0ad5 0x218e2d88446909f) (w 0xf2a432c4370e91 0x64424e43cb858a 0x21a608583ee90cf 0x14422c2c5850569))))))) (q (q (q (q (q (q (w 0x9bc152486b886e 0x110e221851090db 0x16a23a0c7410569 0x33c12145a98b6a) (w 0x21be03081268b6b 0x111a2b5c56b0515 0x1d46201886b0ea2 0xfb23a9c753088d)) (q (w 0xcc2420c5111082 0xb2c390486b8596 0x21c616d83c68e43 0x87222ec15108b9) (w 0x52c0c0421d829e 0x61e0a581868303 0x117a271c46d09c5 0x53c10d445f82a2))) (q (q (w 0x6ce0a681b28437 0x6120d8c14d0361 0x11ac24e41858296 0x127e235849e893b) (w 0x200210cc14f0431 0xaac1694801829a 0xc46156831085a7 0x136224ac4650929)) (q (w 0x51c10444d988ce 0x81e0a382068413 0x5ba102c1470409 0xabc1c141438286) (w 0xdfe157837e82df 0x69a1c0c2af0701 0xaac16841a7828a 0xe0e0a4845a85a3)))) (q (q (q (w 0x1f8222dc4310f15 0x10dc39b478b81aa 0x1e0e0a387828e6f 0x46a422c4211089) (w 0x5140ce411b8846 0xc0e1568302833b 0xde2429c42b10a5 0x10c43a84379855e)) (q (w 0x147628e80008ea3 0x228fc51f0001 0x146400045178a2e 0x628d80008a33) (w 0x54a28dc53f02a5 0x150c0a9453f8a82 0x54e2a281528a83 0x144215ac5830569))) (q (q (w 0x17cc2c445118c1e 0x15162f985488a87 0x145a2a4c5f30a95 0x17ac28c45178bea) (w 0x14fe2f5853e8a33 0x1502000c5d10001 0x174415a45418ba2 0x14762d7851c856b)) (q (w 0x153a2a5c5af0b09 0x15cc2ae454f8ae6 0x147e2b9851e8abb 0x3a0a5c14b001d) (w 0x544007415982b2 0x5360a6800e82a3 0x3a0a7c14f001d 0x1a1c007415782ae))))) (q (q (q (q (w 0x160e345800e8ae7 0x3a2c2c651001d 0x184c00745898d1e 0x1e0038166801f) (w 0x59a005c00b02cd 0xac41c1400d801a 0x11a422f416788c6 0x117e21d88588707)) (q (w 0x46a2d2c4370b49 0xc3e5411b8656 0xf0c09483368b5f 0x1ef42d0879907e2) (w 0x4a642386090c16 0x12b22e8c30910d5 0x216c35385eb8916 0x164e3de85928be7))) (q (q (w 0x108432981010ad5 0xd1422645f583fa 0x17d430587e70bd6 0x1a6c35082c30d4e) (w 0x17d635188350d26 0x17d2307c1010515 0x20da2fac6a1105e 0x40414585690bee)) (q (w 0x1cda309c4210ca6 0xd142f585df0a7a 0x1a8c3538613089a 0x862309c0c303fa) (w 0x184c27d86518496 0xb0c2fa83c90152 0x1a4c265869b0d42 0x1d2a2fac45d0a06)))) (q (q (q (w 0x12b42e98613886e 0x1a9c22683450916 0x1a8c2fa84db075a 0x17d634d86a10586) (w 0x211c343c7b30a15 0x182c3f385f28d17 0x11341a286a30d42 0x17d41c38835074e)) (q (w 0x17ce28086a10586 0x17d60058007029d 0x4dc31a810b1075 0x17ae1a285ea8d1f) (w 0x194c211868f08a6 0x1f9c29387a10c1e 0x20d4305860d108e 0x2192307c69b0d32))) (q (q (w 0xd7418a833f00c6 0x215c06180a90cce 0x1a4c30783c90afe 0x1174265850303fa) (w 0x183e351869b0be6 0x108c1f681010ca5 0x16a42f5844d07fa 0x1a9c305860d0fce)) (q (w 0x140c349843706de 0x17cc35186a70c1e 0x1a8441745eb8d36 0x124c3ab45eb8bd6) (w 0x16542e8460f8922 0x1a5c42b84350d32 0x1a3e226834506ba 0xff428686130bed)))))) (q (q (q (q (q (w 0x17cc351868f0d36 0x13142f584cd0d36 0x1d2c2ba45eb8bd6 0x184e29284b08be7) (w 0x17aa2adc51d0ab5 0x159c12145eb8a02 0x1f2e07f845e8d1f 0xc6a3dfc7bf0261)) (q (w 0xd0419e8837809e 0x216e438869690b3 0x219625185cd0c15 0xe2e1c583871069) (w 0xd94435c71f0961 0x32428f4873868a 0x1c7c1534875819a 0x4043a283ee90ef))) (q (q (w 0x211432948798816 0x1a5c184869310f2 0xb0c28185010d36 0xff42fc487b8d42) (w 0x21fe0f082a690fb 0x21cc440c525054d 0x1134441c3650e3e 0x21b2443c87d110b)) (q (w 0x21ea444c74b0aea 0x10d442d487b910e 0x1a6c43d838b106a 0x1a8416185eb0a02) (w 0x17ae3b584ac8717 0x102c2d348358912 0x102c29585a690b7 0xaa2443c65310f7)))) (q (q (q (w 0x1654199488b8be6 0x184e30982a68b2b 0x1672446c5d50a15 0x1a4199488f8a3e) (w 0x1a5c30683090b2e 0xd141b3835d0c2a 0xd443df833286bb 0x67c3ab461580d2)) (q (w 0xd761ae838a8f7f 0x40428787710c01 0x18c1fe84230ca6 0xc041848697067e) (w 0x1d8e0fe87628ee3 0x194a3b8c7710899 0x1dc4226842310f2 0xe2c281869306ba))) (q (q (w 0xe2e280869a86bb 0x10dc34d435d86ba 0xd761ae85010ee3 0xa9243cc7b30b79) (w 0x133c42848918be6 0x1a6c21b887c9127 0x225635082c30832 0x1dd244bc0c30799)) (q (w 0x152c2e1477583fa 0x226606483028b87 0x215a333c04f0ccd 0x31c2ed489b870a) (w 0x1d2c2e98872913b 0x1a9c267868a90e7 0x11643c4489f8d4a 0x228e12d82a49143))))) (q (q (q (q (w 0xb0c34b8845110d 0x162c16848878d42 0xdbc1e448a58a3e 0x22a626684fa914f) (w 0x12ca455c50d04b6 0x221a292c2a90a4a 0x21ce44a844d10e6 0x1a6406183850791)) (q (w 0x18d407e889d0bb6 0xdac422813b0ca6 0x11442828693089a 0x1a6c44a86a10586) (w 0x2254226888310e6 0x194c44287c48ca7 0x102c1f64653912a 0xc24421484581fe))) (q (q (w 0x1d063a083809087 0x1202439c01705a5 0xd3c221488382d2 0x1ecc20185708887) (w 0xf1a442c6a7108e 0xfac443c2c506de 0xf1c0558398912b 0x115c25f489d879a)) (q (w 0x4142cd8380915b 0x1ef41a383ef056a 0xc2442188470ea6 0xf541ed86950d3e) (w 0xe06353888507ba 0x21ce19988730661 0xe0620183810885 0x110e190831f0661)))) (q (q (q (w 0xcc401f80130a3d 0x2640b74885866a 0x22b2457c3bd0782 0xd3c3aa48ad83fa) (w 0x12f404f837e9163 0xc9c046409f897e 0x22ce267850a864f 0x227a18fc31f0945)) (q (w 0xe0434d88b58a02 0x171629085c48703 0x22de24382f90901 0xaa2170c2e10799) (w 0xff428648b98aea 0x7c413682a29177 0x1436274850c917b 0x217643b886d10b9))) (q (q (w 0xd741a2836910d5 0x21b61a484ac90d7 0x14442be885d08a1 0x217635383810d3a) (w 0x21de15c82f71139 0x22fe15c82d91139 0x227c22a876b10d5 0x18d23b5c3810d3a)) (q (w 0x22d421481371112 0xd7415c82b70d4e 0x1a7442e876b113e 0x85412943818702) (w 0x21761a787528ed7 0x103420885c30929 0x111c224818b05ea 0x1f9c3cb84ad0962)))))))) (q (q (q (q (q (q (q (w 0x1d4a0c5c60b0c1a 0x89c10e45c3882a 0xaa2435c25904ae 0x125c23f488984b6) (w 0x22d61d6882a913f 0x139434a869f0315 0x23061c0834f08de 0x69c2698201097d)) (q (w 0x199434f854f0a42 0x103426885088a9f 0x6dc247854f0b0e 0x177425284ad0962) (w 0x21941a7830d060a 0x174c22c86950d3e 0x18242f2874b0bee 0x230435188470b92))) (q (q (w 0x20aa182c69d0d4a 0x20aa186c2b905fa 0xc3432982bd106a 0xe0422683450d42) (w 0x15240d34305860a 0x21f4182448f8a36 0x18242f284bc860b 0x20d603487d28a9f)) (q (w 0x962460c48908fd 0x9dc27f48c38426 0xae415e8652918b 0x220644084b28ca7) (w 0x231e24e815d09c5 0x17dc27b84cd0a11 0x232620183810e96 0x2132465c0c5025d)))) (q (q (q (w 0x1a74244874b0ba6 0x2334464869c919b 0x22421c5c3050716 0x23261c084fb04b6) (w 0x232646484cd10a1 0xc141ae82fd0899 0xda442448cd8716 0x96c3a58575089a)) (q (w 0x23241fe88cd09fe 0xe04182838b06ba 0xd7616d847e860b 0xf321c0c0450b19) (w 0x14821c5c2dd0ece 0x199c1a0452183e2 0x163616d87a70716 0xefc1de801905a1))) (q (q (w 0x163405583cc8ccf 0x22722c6c87105b6 0xcfa3b3c2b905aa 0x7b42904849809a) (w 0x232606781328a43 0xcfa3c1c2210f05 0x179c26c48cd8602 0x5c16845e78a96)) (q (w 0x233e17c833c85a3 0x23461c880dd0791 0x132c28180a90431 0xd0210cc3c909f6) (w 0x20de16d87a7106e 0x2162469c0cf0e6d 0x20a246ac2b705aa 0x1d342794829864a))))) (q (q (q (q (w 0x235e2ac82048e9b 0xd1425685b30891 0x16361ae84890b1a 0x1f9c25285dd0701) (w 0x211c30588650b92 0xc1434a869f08b2 0xd0c29e86068703 0x12b41fc80c30bbe)) (q (w 0x122422083c7079a 0x1a7416d835d0b1a 0x163618286970bf2 0x16841e082d10e91) (w 0xfc09842d18c12 0x181e0d28107094e 0x1edc2a1887505a1 0x103422083570b0e))) (q (q (w 0xf5422442d18822 0x16c430382d10316 0x14443a585c90a7a 0x1a8c2c68699108e) (w 0x199434a869f0702 0x1a4c208840d060a 0x17e4201869b0a0a 0x62e35283830d3a)) (q (w 0x62a168c2030f55 0x17e4201869b0a02 0x2ac438418b8d3a 0xf3a1c0c2db079a) (w 0x227a2c6c0af014e 0x12ac15445f985ae 0x1cf42ba844909e6 0x1834304874b0f2e)))) (q (q (q (w 0x13ce1bb83be8893 0x1152303c3770779 0xe441e34665823a 0x474226469385aa) (w 0x1a6e3a587948d2b 0x167e1f5859f0785 0x113234ec79f0519 0x1a84329811d10fa)) (q (w 0x62e0c583050d2e 0x20aa182c2d5078d 0x4041f646978a02 0x9c055814a8d3f) (w 0x1a8e16e83cc8d43 0x76a3cac26f0d79 0x1fc19f479f8336 0x40c083851e8f57))) (q (q (w 0x21d613482a490cb 0x21f60f181e50a35 0x1472402c805054d 0xb0a44fc1050212) (w 0x113446cc4230842 0x78c0f2815291b7 0x34005866a83c7 0x230246ec0070d6e)) (q (w 0x1fc1a148c188ae 0x6340c281de91bf 0x238e01581de91c3 0x20060ee880103bd) (w 0x2372472c1730901 0xd9422948dd8d6e 0x2e4087812288a7 0x23a60c8818491cf)))))) (q (q (q (q (q (w 0x12c2475c17303b1 0x10dc09848ed83c2 0xb5c16148ef81fe 0x23ce413881091e3) (w 0x143a47ac2591021 0x23de3f688099012 0x1f5406e80df0cfd 0x22d645a84f691f3)) (q (w 0x231e41588c7105d 0x23d23fac7f50959 0x130c0b481fd0406 0x174c394860508e6) (w 0x8b410d48f5895a 0xf1c35083cc91f7 0x23fe1c1848691fb 0x1f52480c5010ef5))) (q (q (w 0x1f52481c76910e2 0x170423b4905878e 0xf243ea45c1848a 0x133c1328560920f) (w 0x13dc3ad881a84cb 0x158412184cd0aca 0x11c42f184be8ac3 0x13fc27d8489099a)) (q (w 0x994385856104b6 0x30c47c88110406 0x203c28286c5120e 0xb143bd867f0f16) (w 0x1da43ea890505ba 0x24043ec84310e12 0x94a132c9030fae 0x7f4101881110ce)))) (q (q (q (w 0x1da416a8709097e 0x68c21887db0faa 0x1f6424484710b7a 0x1f5c48282c51202) (w 0xb7627f88a91206 0x3f41fd841f0cb9 0x1f6c417441f81f6 0x23b40ed4561899a)) (q (w 0x15b42ff88150fce 0x1443af83450a16 0x13342b2c3fb0096 0x24043ec84f7116a) (w 0xc5c20f89030fae 0x1f6c3bd84310ed2 0x3b405e456d84ca 0xfec1d981130462))) (q (q (w 0x11c42de87b31176 0x15b424484f50ac2 0x24043ec82c505ba 0xc5c00489030fae) (w 0x1da448282d504ca 0x2f63ea83c90ef6 0x67c10084931025 0xa341458471013e)) (q (w 0x17dc29487290c0a 0xf8c21d88bb0c02 0x10c433e87030ef6 0x76a04fc4cf073a) (w 0x27c2b240ed90fe 0x107c05e870b099e 0x99418b85050d8a 0x240c3eb877b0fb2))))) (q (q (q (q (w 0x1c243b48905058a 0x142a04fc4311202 0x1cb4267847110f2 0x1c2416288c70e16) (w 0x240c3eb89010fb2 0x1da448282d5013e 0x27e21887db0faa 0x1b1425881a10395)) (q (w 0x1fc40a871d0a0a 0xd0c03180210cfe 0x1dec04f838f079a 0x1da41af83450faa) (w 0x1cb447a40bd8862 0x1f6c28288c70d8a 0xe34384838506de 0x10c43ea877b013e))) (q (q (w 0xf143eb87d90fae 0x1da41a280bd05b6 0x27c1c282c3071a 0x2f63ed877b0faa) (w 0x201c261816911e5 0x172c2aa85e5039e 0x1b140d084a50b9e 0x1fc40a87d90a0a)) (q (w 0x19fc1e287d700c6 0xe2c19e87a7067e 0xe3c1b78769017a 0x1dec04f838d0e12) (w 0x1fba05ec4310faa 0xd74362872d0342 0x20541c185050d2e 0xbf41b1867f00fe)))) (q (q (q (w 0xd0c19e80630042 0x1f6c05e82d5079a 0xe341c784310ed2 0x1dec3ea809f070a) (w 0x2f41fc809e817b 0x2a40a7409f8ef6 0x6140ad81b2817b 0x2384028880111c2)) (q (w 0x73e0f986128397 0x95a100c31907f5 0x52c0ef426582f6 0x15447042dd829a) (w 0xc661a0833f05b6 0x11fc24381910301 0xd7e16d84868303 0x12f20c0c2db0301))) (q (q (w 0xb54463438f88b2 0x133444684ae87c7 0x107e27f84fb0912 0xdb2249c7e30e29) (w 0xd74386436d8652 0xf3227ac46908d6 0x15440e4456185b6 0xac423187fc8393)) (q (w 0x159616d84848aa3 0x121a2b6c2f90799 0x13ba012c023004a 0xd1425845bd899e) (w 0x7fe0ff82888b97 0x173e22a84210239 0x114404f45e388a2 0x19fe0b488268cbb))))))) (q (q (q (q (q (q (w 0xb9a34bc3250635 0x19c30e471d85f2 0x1f140c5472d80e2 0x1dee16583348ed3) (w 0xcca3c5c0710e91 0x206428847d5869e 0x69c28e854c8faf 0x6ee0dd81b28a9b)) (q (w 0x1c0a6814b03b1 0x140c10d47d98016 0x343ec47db8532 0x16462c883328fb3) (w 0x7623f7c8b705c5 0x121a403c193031e 0xe9c1cb480f858a 0x204e1fe844c9023))) (q (q (w 0x205638083e10c81 0xf2240cc3090661 0x5e412c481b8722 0x21e623d84f6904f) (w 0x223620184150cb5 0x10a245dc4cf0dc9 0x1f6a419c4511066 0x1ae2476c2990152)) (q (w 0xcac03048f388b2 0xadc15c842880c3 0x1fa644687e88657 0x382446c32b08a1) (w 0x77247ac3c90afe 0x120247cc02502fa 0xb0a480c5030706 0x772481c36706d2)))) (q (q (q (w 0x13fa482c021004e 0x13ec27182b910ce 0x24261a78446920f 0x201c0ee804d0365) (w 0x56e0c9818f02b6 0x7a40d9c48b095d 0x11e623c83c6900f 0x165621a83090b29)) (q (w 0x20fa485c5e50985 0x1292486c43f013e 0xfba487c8470b92 0x20405e49118612) (w 0x774129825700fe 0x227400282e49227 0x126424049158732 0xd9403e833e922f))) (q (q (w 0xb9c19288589233 0x1d74305474f8e9e 0xbf424f475d88b2 0xf541ec86429237) (w 0x19341eb870a923b 0xf8431f491d923a 0x2c410e491f8dd6 0x248e12781de9243)) (q (w 0xdaa492c2fd0939 0x249e22682b9057a 0x247648e891f0de9 0x215a48fc22d04a5) (w 0x762494c3c705f2 0x2a410e404d809a 0xc6210ec25704a6 0x1340ee431980fe))))) (q (q (q (q (w 0x1c744928340809b 0xadc18d87269257 0xf1c17c84fe856f 0x11b423584f6925b) (w 0x24c61a786ac925f 0x219a499c3b50f8d 0x10dc434486788d6 0x239e14d88e690d3)) (q (w 0x13ca2fac00d0be9 0x37c41344f38866 0x169e21a85a6904f 0x21122e8c4350ba1) (w 0x10d442d4845886e 0x1de621b877890b7 0x1832464c43b1191 0x5242a849358862))) (q (q (w 0x1d0615787408aa3 0xc622f3c4670bcd 0x5142a643198006 0x185621e86148a9b) (w 0x183a2cfc4330b3d 0x10f4094460f88ca 0x39400280e68253 0x39e219860681cb)) (q (w 0x2422219c42f0fa9 0x10d4421442f885e 0x1f560c6892a8c0f 0x210e28c852d00e5) (w 0x23a2484c45908e5 0x50a474c02b08f6 0x1c7419e401b8036 0x18c0b481dc8287)))) (q (q (q (w 0x24ae17283cc8e3b 0x127a49bc2b705cd 0x113224fc481116e 0xae415e83a706d6) (w 0x12562e284949273 0x1b7227cc23709f1 0x1ffa2e2c62306a2 0x122c38d47ff8102)) (q (w 0x3416e493b8e2e 0x2c0068588927b 0x121a49fc715000e 0x13cc37547ef8fde) (w 0x1bca4a0c7090dee 0xc242544943899e 0x137e26f84ca928b 0x9524a3c4cd0995))) (q (q (w 0xddc25e494981b6 0x1c5426787109297 0x11341e4874e929b 0x17d610585f48e9f) (w 0x13ca4a7c00d0295 0xeb44634951818e 0x127417e88ce92a7 0x25561c6857e919f)) (q (w 0xa622eac5d50961 0x95a4abc29b0416 0x9c12a49598052 0x9523b5c2150ed6) (w 0x256e01381750bea 0x95a4aec5210b0d 0x138a011c0230042 0x255a4afc2150416)))))) (q (q (q (q (q (w 0x29c12a49578222 0x9524b0c2130532 0x5ec129496381ba 0x259e101824292cb) (w 0x138e27183a90afd 0xfce1e383f30679 0x19024b4c0770279 0x34319496b886e)) (q (w 0x191c00386470016 0x34003814c92db 0x25c607e865a92df 0x1bf24b9c1310ef2) (w 0xc2437b497588b2 0x42c4b849778dba 0x169618485a492e3 0x25e606780c50c7d))) (q (q (w 0x2c00680070f45 0x25ee07f86568f47 0x25e431b80c70d5d 0x25fe005800e92fb) (w 0x15ca3d1c7050f45 0x1c34005800d000e 0x260e06782449303 0x17660f485d9100d)) (q (w 0x5324c2c1e9054d 0x38206cc0d501b2 0x24001827b04e6 0x25062d18940930f) (w 0x81c26c855d0bd1 0x17ec15142078446 0x2340ca81f88abb 0x98c445408d8122)))) (q (q (q (w 0x65634e83ee8123 0x12b234ec40d0a95 0x14842f4488b86a6 0x104420685869313) (w 0x8944c484d89317 0x1a76208869c9313 0xd024c6c4b50439 0x18c466498f80c6)) (q (w 0x217c00d8472919b 0x146c39485450916 0x151603a87dc8037 0x76a3eec403088d) (w 0x1a1c2bb499180fe 0x2040bc81dc8d0f 0x17dc286883e9327 0x14363a585ef0e96))) (q (q (w 0x144a4cac3170d41 0x7843994997820e 0x10c621888909333 0xa2a48bc173122d) (w 0x15a43a589670256 0x4ae37982030abe 0x240a2afc36508a9 0x259e22a84510842)) (q (w 0xd141b281cf0c3d 0x4ae09585ee9337 0x1504268859b06fd 0x40c08584bf0986) (w 0x1f5c2b581a3033e 0x4ac3574541908e 0x91c00a87488257 0x67c08185510196))))) (q (q (q (q (w 0x15ac2a08567034a 0x1bb404f85110fae 0x1ea22a8c2030cea 0x17dc09d874b0abe) (w 0x107c0f9850b0c3e 0x176a2cdc4fb099a 0x42c448856b047e 0x1abc28086e90f8e)) (q (w 0x18fc2cd85508bdf 0x1eb412f825d04c2 0x17bc379812b04b6 0x1e7a095c6c10d5e) (w 0x1546098828d00c6 0x15422cdc06303b9 0x75a2f7c53d0a52 0xd6c3ee41d782d2))) (q (q (w 0x14cc2b485508f3f 0x267612d84308fbb 0x14424cfc35312b9 0x101434f49a18bde) (w 0x268e04f87328d3f 0xcfa4d2c2030ad5 0x1d4a1b6c72706da 0x7a43994727880a)) (q (w 0x26a628087c6934f 0x143a4cbc103132d 0x180428749ab8f66 0x17ec15381e10bde) (w 0x140437484030216 0x17be37586c1013e 0x1a644d6c09f134d 0x26c3c145ef8bde)))) (q (q (q (w 0x2f2144c28d0512 0x994129804d120a 0x134c2a0478382f6 0x17dc143c2870a16) (w 0x11643a5890f1342 0x1bb44ce87830de2 0x1b04375809f0cea 0x17bc09586990de6)) (q (w 0x26b44d181f103c2 0x13ec11689068a83 0x1cdc3ba828a8bdf 0xa9c2ba85330ad2) (w 0x116426146eb8216 0x34e0698792920b 0x15423c9c19910c1 0x1b0428086e90216))) (q (q (w 0x21864a1850a8aa3 0x17dc29387a10aa2 0x1d2c306884703c2 0x1e0a2a8c6f50e66) (w 0xa9c15281e104b6 0x11c417684ec933b 0x17dc0f6801a9347 0x142c43a82a7117a)) (q (w 0x1bcc4a184590d0e 0x1bb437887c70a02 0x4ac37a823d0cea 0x218200dc6990aa2) (w 0x15dc3d987c70a02 0x1a642a8801b133a 0x1ba200dc6f50256 0x201436085010216))))))))) (q (q (q (q (q (q (q (q (w 0x6c36081a103d2 0x7a434382a68aa3 0x1bd400d85511286 0x154603887788037) (w 0xa2c04b82070a15 0x15a43d984070e6e 0x15d42bb85fb0a66 0x42c09584e5047a)) (q (w 0x22a428542078d82 0x96c3ee85f70ad3 0x81c15382a503c2 0x12d400d86c10216) (w 0x2012103c6e90a0e 0x1a1e0d0810b03d2 0x1b0437482070d32 0x17dc143890e840f))) (q (q (w 0x62437884590e96 0x17cc15382a5133a 0x1bcc36086750dda 0x4ac10386990a02) (w 0xa9c0f089a0840f 0x1b04103874b0aea 0x204a103c9a70d32 0x1ecc143c50f1336)) (q (w 0x19d62a085f38aee 0x17dc0b485bb09fd 0x1bc4143891308b2 0xa944ce81e104b6) (w 0x14043798675054e 0x81c2a087a90f8e 0x1ea200dc12b0036 0x6c34c89850be6)))) (q (q (q (w 0x129a00dc541040e 0x4ec2284207919a 0x15061318654850f 0x822260c3770981) (w 0xa7446e42098ab6 0xb14242455b8536 0x1464298810c8b77 0x146604081dc821b)) (q (w 0x5a40e381dd0315 0x8220e3c1e100c6 0xaa204dc1470136 0x632104c25f03de) (w 0x19c3c8453180fe 0x19d604081de8be7 0x18722f9c1e70be5 0x111a34cc35b069e))) (q (q (w 0x126424246f386b6 0x1e461d6895e8933 0x1f760d481f503b5 0x1e5640187950c6d) (w 0x4322ddc1690b75 0x1c4099410d8cf2 0x7dc0b881dc9027 0x22a6005896e90c3)) (q (w 0x176c2d483b707d9 0xefa1dbc83f0c1a 0x20fc2ed85a307ce 0x98c30b43e78c1a) (w 0x52c12948bd8c5a 0x244e2018620919b 0x103e209840f0b0d 0x872209c10b076d))))) (q (q (q (q (w 0x1194276421d82ee 0x33c35844ed88ce 0x4142c0496f8dd2 0x267629388ee9337) (w 0x1d4c3de831d07dd 0x4624d0c401108e 0x25fa08cc003000a 0x1aa24bfc007001a)) (q (w 0x53c46649ad8216 0x2196432898a919b 0x179a068c52f01a1 0x7a4048452f85e6) (w 0x26be112850a8bcf 0x198a4d8c95f09f5 0x98c37345418a82 0x98c49f49b38d5a))) (q (q (w 0x342c248dd91ba 0x1d522c2c00b000e 0x1d5a4dac3d30696 0x1d5e37c86790da2) (w 0x70614f81c10241 0x160214fc169101d 0xc3c1f8437386e6 0x6e4454430f8212)) (q (w 0x26de0b58908901f 0x185618480ff0c29 0xf5e1eb80c707cd 0x3400580070cf5) (w 0x189c4bf43e78df6 0x105620a866292ff 0x47c09283af017d 0x9341e28486817f)))) (q (q (q (w 0x18840858618824b 0xebe099812f00ce 0x21c445f89950f4d 0x13d41ae87651236) (w 0x1d9624f846f05b6 0x22720aec15d0439 0x87616d88710752 0x22fe0058007129d)) (q (w 0x253e32b80ff0d85 0x1c5a4cac48b0bd5 0xd6c25849b99166 0x20f439b865a9377) (w 0x5dc0cb84808cb7 0x161632f858482ef 0x1dea4dec4cf0ec1 0x10d440c44398872))) (q (q (w 0x1a7e215869e8ef7 0x1e7a187c437061d 0xaec186442b8856 0xc3623284948577) (w 0x432247c145091d 0x10f43c5410d8da2 0x10b621686f2892b 0x17ba379c7e3120d)) (q (w 0x10d448845ef8fc6 0x1b8c45d8742886b 0x95449083c88f17 0x206616586fc8f3f) (w 0x53a45dc3510871 0x5ec24f49078426 0x1b041ea86c49223 0x600088d68d83)))))) (q (q (q (q (q (w 0x1d363a687591275 0x152a26ac4d50b0d 0x1e1c23b435986b2 0xd0c1a282c50962) (w 0xb1444b454b867e 0x54c1aa83588eb3 0x74e0e9833e86ab 0xd7c2b081910ec9)) (q (w 0x3f4145419186ba 0x24fc1ea87a286b3 0x1b04367435d8cee 0x130c33f84768d83) (w 0xf241e6836f058a 0x19fe109896288ef 0x11da3b2c1a91151 0x1540ed478788b2))) (q (q (w 0x122c2de47a3867e 0xf8439785ed0c96 0x151a2dec74d0e96 0x133c3a1454781ba) (w 0x9bc2f686490c96 0x192e21f85bd0e96 0x17dc274c4e90a15 0x10fc3a585bd0c96)) (q (w 0x1904137869a8b7b 0x20fc28084030dfa 0x21d429045bd8b7a 0x15d444585870e66) (w 0x18ec305874b0fce 0xf7439886450c62 0xf862de83e107b6 0x16f62c189bd0ae5)))) (q (q (q (w 0x1f7a325c9a70315 0x17b43c5869b9332 0x1d32397c74b1162 0x1cbc2de87e504b6) (w 0x6ca2dec3e10c96 0x1a2436a871712ba 0x119c27384cf1116 0x21d434583dd07b6)) (q (w 0x139e3a585d30aea 0x1cca2dec5030b7a 0x1d841d285870a42 0x26e424587230e4a) (w 0x9a41a9835709da 0x20fc2f685f70b7e 0x1d2c304874d0eaa 0x964058886a8c97))) (q (q (w 0x139e273864a8e5f 0x7b443a85010ead 0x1044206835703e2 0x1d5442987330aea) (w 0x192e273874b107e 0x161c12b85211111 0x11d4445846302d2 0x122c391872508e2)) (q (w 0x100c287472390ea 0x16fc39186fd0e4b 0x18242ba85d30bee 0xb141ee83db0e96) (w 0xf5400d80db079a 0x6c06d83c9071a 0x16f4273864b07aa 0x36c06943db87c2))))) (q (q (q (q (w 0x7260e482a681a7 0xf861ea83c90035 0x47a273c0dd1185 0x269c35345bd826a) (w 0x1a6c373464b87b6 0xf6c2028753069e 0x1f7449f469b8c96 0x10ac3168075031a)) (q (w 0x255c3a585b1035e 0x6bc1ed869b0cc6 0x1414380469b8c96 0x1a6e1ed869b0d4f) (w 0x1d2c2fb84050a1d 0x1bd406e80b28e47 0x2e41f5837706de 0x140c49f83010e36))) (q (q (w 0x1f43ee8861067e 0x10bc31683450dce 0x198c201842b0ea6 0x16c42c482130e46) (w 0x1a9c30685a90e96 0xfae32583db0d36 0xd5c1cf822112b9 0xa9441f89a10ad6)) (q (w 0x1ccc08087270d3e 0x16a43a58575080a 0x17dc39241018c1a 0x87c49f469f8e96) (w 0x76c29681ab0a7e 0x1a34196807310c2 0x1d401c81c30e26 0x226439040738c5a)))) (q (q (q (w 0xffc3068597136a 0x14b63a585b1085e 0xb943c282fb011d 0x1b9c296801b079a) (w 0x1de4061801300e6 0x18b403a80590e72 0x7840f981ed03e2 0x1c0408086630e66)) (q (w 0x192c38986d70d1a 0xfac367860d0a4e 0xfea039c3db0e32 0x11641fe8477078a) (w 0x14041a2871b0ea6 0xc5c28a833f0686 0x211c0d1864b00fe 0xf6c38c86090b7e))) (q (q (w 0x26bc15242fb80e6 0x110c2c387330a42 0x17dc2ba89b50596 0x10bc1d1860d0b2e) (w 0x11de458874b0b62 0x193403783df10c9 0x30c06d87490bb6 0xf7e38986d70d1a)) (q (w 0x1e7c114822b024d 0x96c1ef850104aa 0x1b3c3a58575054a 0x18b402c83fd0dce) (w 0x11dc00d873303e6 0x1b9c458842f082a 0x1d2c2d8807305f6 0x1c6438986d70d1a))))))) (q (q (q (q (q (q (w 0x1c6a039c3db07d6 0xdbc1bb80b3042e 0x2d428a830107e2 0x1de4061864d00c6) (w 0x162439c83d70216 0x16a429386f500e6 0x1c0408086630c1a 0x1b5c38983eb0d9e)) (q (w 0xf0a080c3db0d1a 0xf441f283030026 0xb2c21c8721085e 0x1b9c1a788b1136a) (w 0x1c4c34687010202 0x1bd403985890126 0x168c2cb874b0b62 0x4061ed87190c1a))) (q (q (w 0x5a43ae85010e35 0x1f41a08801058a 0x10b41a282178c5a 0x1c643a585b10ea6) (w 0xd141ad82168453 0x15ac1108520842f 0x1ccc07e840f0862 0x76c0dd812285f7)) (q (w 0x7cc316807d026a 0x198c39980b503c2 0x1d5448e83d305f6 0x10fc11483fd042e) (w 0x192c38986d70d1a 0x1b3c37a80730b12 0x4041ed871907d6 0x2d423b86e6816b)))) (q (q (q (w 0x1c4c36b868d0dea 0xfb205ac3db0e32 0x40630685a9114e 0x16fc46887870e35) (w 0x37442386090346 0x1c640398589016a 0x30c080407387b6 0x164c3bd40b58bb6)) (q (w 0x15ac06187628203 0x6ee36785db0862 0x1cc07d83db0d36 0x2d41db86f4842f) (w 0x4543318701080a 0x85c2c480fb021e 0xf6c0dd807307b6 0x24aa039c07301f6))) (q (q (w 0x130a0ddc3990572 0x212210bc1470292 0xddc482422980aa 0x6ee0dd83c885f7) (w 0xc0e029804b0a29 0xdca1dbc4591289 0x207404f437386f6 0x141421d801a86f7)) (q (w 0x10dc21e86da87af 0xf7e0c981fa87b7 0x20021f5c0df0d45 0x1b82202c1790102) (w 0x10f4371440f887a 0x14411886a882b 0x10b628083d701be 0x7740ef81930ec9))))) (q (q (q (q (w 0x10b6282842c8873 0x10dc37e44778f8e 0xf6c1f584768a5b 0x10dc37d442d885a) (w 0x14fe21e867288ef 0x164e49985030035 0xcf2325c4370cf5 0x13c1a0469b823a)) (q (w 0x1b0c4b887f68d47 0x1a6a353c1e9086e 0x1a6e04f8387078a 0x1c86245826f0a49) (w 0x4741e286a30d35 0xf6a34dc09f070e 0x1a9c3b846a392d2 0x132c0fe824f03be))) (q (q (w 0x1a8c08d8429075a 0x113422a82d511b6 0x36c04f8229078e 0x192c23b869b0a06) (w 0x1a8e1ed842d01ba 0x20ba107c20f09bd 0x6ac45444df89b6 0x1c7c02681db02e2)) (q (w 0x1f3423b872103c2 0xf1c19d820f09be 0xd141b28361023a 0x25ac22e869b0d46) (w 0x14b41ed864b08ee 0x10b404f80dd01b6 0xf220d5c5010b26 0x1eaa107c11d070e)))) (q (q (q (w 0x132416185f1062a 0x234432583c9070e 0x207c2168477041e 0x14042c9809f0356) (w 0x23320d5c50107b6 0x5540ac80db0506 0x221c1c74593885a 0x17dc394860510be)) (q (w 0x10dc37f45f188b2 0x1a8e089813c8d37 0x1c54353c5f10ae1 0x1b92390c711129a) (w 0xdbc1c74723887a 0x1c9e44d88c68e4b 0xe3a353c4cf0d4d 0xf1a2f0c5090bc2))) (q (q (w 0x76c32947258e4a 0x7ae04f81e103d6 0xce41fd86a30b25 0xe141e483c701b6) (w 0x11341b283d70a8e 0x189a2c9c09f08a2 0x164c08e46a3839e 0x11341a283650d46)) (q (w 0x1c841614593813e 0x10641fa83c705aa 0x164c04f83fd0836 0x17522c9c3d70356) (w 0xcec02889b903d6 0x18a41c283c707f6 0x11341a28365023a 0x7ae18b870d013e)))))) (q (q (q (q (q (w 0x10641fa83050585 0x1c342b981eb0836 0x27c2a385930e32 0xc161eb81ab085a) (w 0x174c16286050e49 0x11341a284ad0f12 0x116426786a707fa 0x105439187cf0916)) (q (w 0x6ac04f83d7060a 0x44c0e7800e860b 0x36c19c83fb027a 0x4741c283c9078e) (w 0x24bc1bd834506ca 0x27c1eb844d0a8e 0x20aa089c305085a 0x27c3e1811d0286))) (q (q (w 0xf1c49783e28287 0x10641fa83f70286 0x6ac216809f0226 0xfd44944113860a) (w 0xaec415844d0287 0x1ea420787270572 0x6ac04f83050226 0xdbc3fa838e8227)) (q (w 0x11341a2852d0916 0x44c34d84cf013e 0x6ac28343058356 0xb14450437b8226) (w 0x11341a28305078e 0x6ac34d87c7013e 0xc16089852d0916 0xc141c7c3fd0d4d)))) (q (q (q (w 0x6ac3e3869b0a5a 0x44402b43058226 0x2c09e81ad00ba 0x11643c48489118a) (w 0xce419d864b06f6 0xd9406e80db058a 0x19741e483c7068a 0xeb41d484e1089a)) (q (w 0xc143e6882f118e 0xf6c23b869b0ece 0x27c08987c70a5a 0xdaa02ec1ab085a) (w 0x10f435f41118576 0x6ae226809e8227 0xd7a0d6c3d70f8d 0xb6c1c088fd02a2))) (q (q (w 0xb6c1a0804f060b 0x6b402e842d0f4e 0xf5e1fa83c686f7 0x106c20c82c305b2) (w 0x27c20781ab07c7 0xf6c1bd81ad00ba 0x10f430e437b86f6 0xdec1a281cf07eb)) (q (w 0x7a40d081c88b27 0x1740b4817b0f8a 0x44e1ed85050226 0x12243e281e91101) (w 0x22c0898481009a 0x151c29f834500ba 0x10b41ed87a906f6 0x27c22883830b26))))) (q (q (q (q (w 0xf6c1f183db0a02 0x17404f87a9081e 0x44e1c2811c8117 0x13d41bd809f10e2) (w 0x726045805d08de 0x21c40c8812509f5 0x72410e83cd0706 0x6b4045805d05b6)) (q (w 0x4741c38870824b 0x22c02e846f09ea 0x26a4092809f06f6 0x1e4c0ae405d824a) (w 0x17421e86ac8117 0x240538200824b 0x57419183fa82bb 0x1741e488f5014e))) (q (q (w 0x240c14383850f52 0x1ea404f81cf07ea 0x5760d58345081e 0x6b624481690905) (w 0x4aa0e4c2630249 0x14cc096412b8876 0xa9c10185750d22 0x2202096c05d0fee)) (q (w 0x7a408b81eb0916 0x72c47a8653026e 0xcec19c83fb014e 0xe142bf83c9078e) (w 0x11341a2850500ba 0x45e04f845102ba 0xd1408b86a30239 0xe0c0c8844d06ca)))) (q (q (q (w 0x18b208bc09f02ba 0xd941a28117039e 0x45e04f815d089a 0x4b609681cf0c55) (w 0x1b2c0b584590a95 0x7a409686a90d9a 0xfec07d81cb0ca6 0xf1c061833b0672)) (q (w 0xe142bf88710792 0x17408b892f023a 0x11341b283450a0a 0x1414095809f02ba) (w 0x10ec357411780ba 0x10ec4a1412b80ba 0x17421b86b0825b 0x14b42f8850a82bb))) (q (q (w 0x133c1ed87c70322 0xe0c08b869b0f9a 0x7ae0f081d88397 0x382100c26302b9) (w 0xf3427d802701de 0xb6c10e838106be 0x8763e383db00ba 0x5a40b584390ee1)) (q (w 0x1704283815d08ee 0x1e2424484ff04b6 0xf1c06182c50676 0x11641d484e10792) (w 0xe0c10e852d105e 0xd1415d815d0d36 0x27c23b87c7023a 0x72c226845107b6)))))))) (q (q (q (q (q (q (q (w 0x4aa08bc117013e 0x140408b412b84c6 0x20dc18a83048397 0x7f44a3421d8f4e) (w 0x1cf4131824309de 0x12b42ef85d70ace 0x117426f87cd0916 0xe1c06188710a5a)) (q (w 0xd141b0811d041e 0x11dc1ed809f0356 0x45c0e587c702ba 0x125c2f08414822f) (w 0x13ec27f836f099a 0xff40e487cf125a 0x6ae12d8723022e 0x1cf412281ad09dd))) (q (q (w 0x30c30085fd0ace 0xff416c83cd0ae2 0x4962678125022e 0x49420a838f022d) (w 0x106c20784190586 0x50a092c09f022e 0x4943e7882b092e 0xb0c0d583830e46)) (q (w 0x27c20d840f0832 0x1c843864125822e 0xb0c16a83f28287 0x6b616d83f28357) (w 0x6b40d5892f0285 0x49420c841b07fa 0x496280809f022e 0x106c16182f707ad)))) (q (q (q (w 0x103c04f81170832 0x1c8427a4143824a 0x27c1fe87a5125e 0x140409281170286) (w 0xff409587f2824b 0x4ae0928117025a 0x125c24d83f7119d 0xb0c09587d11056)) (q (w 0x45c3e184190836 0x1404092809f0f52 0x1e9c1928836824b 0x644353852c8257) (w 0x1a6c3e683fd0706 0x49408b87c707b6 0x50e0928200825b 0x49410085d90ee1))) (q (q (w 0x1d3c05e84ca8357 0x6ac18c864b0722 0x148c266845d00ba 0x874296848b0402) (w 0x27c3e383db025a 0x45c1fe81250f9a 0x4943e383db0716 0x4941ed87c711aa)) (q (w 0x177c0a1868e8357 0x122c26584ad03fa 0x30c438852d08ba 0x4741078387075a) (w 0x45c04f81ab068a 0x1f340ae847707b6 0x4b609287c7025a 0x11dc0a1c953105d))))) (q (q (q (q (w 0x4b41c5821d022e 0x6ae09287c707b6 0x1741c383ad0431 0x4943e3812d022e) (w 0x5ac0f481cc835b 0x4f20aec12502ba 0x192c1c883c901aa 0x5743b8873b00fe)) (q (w 0x133428486010aaa 0xc9419f882f00c6 0x11740d581ad0586 0xff41c5821d0a5a) (w 0x4b446d845507b6 0x27c08b84770f8e 0x4dc195415d824a 0x6ac1c580e08357))) (q (q (w 0x5743b38693103e 0xf6c08b805d08aa 0x17609287c7013e 0xe9c1d68871105d) (w 0x4b402e8361023a 0x4943e383db08ee 0x73a02ec09f022e 0x1ab430b809f86a2)) (q (w 0x96c26687f2822f 0x2382092c4ff09ee 0xc6c1a1412d835e 0x6ae17b83c682bb) (w 0x186418481a10329 0x62c0f3861d0c42 0x65602e81e103b6 0x10d20d6c05d0e95)))) (q (q (q (w 0x40636186bf0202 0xbdc27b84c5078d 0x1d1421a41c985fa 0x80647488fc8397) (w 0x1cca107c7950fe5 0x8760f0821980ba 0x35426584cd041d 0xe4423e83c9017a)) (q (w 0x23f4412814b05ca 0x140c19583fd1002 0x1da44b888f6841f 0x83e1fe820f050f) (w 0x1b0c35f887b0cad 0x26ac29a42d580ba 0xb54172c97305b3 0x18c18cc05d0a06))) (q (q (w 0x140c1fe82d5041e 0x7a40d08804841f 0x804400828685ab 0xb92100c503024a) (w 0x804031828780ba 0x14f446586388403 0xb9630c85ab0276 0x195c07f86150b4e)) (q (w 0x80435486c30d7e 0x17428183fd041e 0xa9c0cd81948403 0x14cc3d08575051a) (w 0x46c21441958a6a 0x1a445e411b8336 0x26ac2bb82a51366 0x1e542fd82a4841f)))))) (q (q (q (q (q (w 0x83e18c820f0276 0x83a18cc8090519 0x203418c420f87fa 0x62c06183cd11d2) (w 0x25c40ca872d0cb6 0x46c18c419580ba 0x4ec47a811b874e 0xff41438125032a)) (q (w 0x25c410780090a06 0x6561fe828700c6 0x185442d80ff05c9 0x1aa436186bf0cae) (w 0x1742818201032a 0x19cc2d2867a832b 0x962100c0c301be 0xf243dc84c9104a))) (q (q (w 0xf22100c8d10402 0xb6432d80c30236 0x140c1fe828700c6 0xff4100805d12e2) (w 0x14ac2d3411b832a 0x46c36186bf0cae 0x196a08dc50307fa 0xff4061805d05b2)) (q (w 0x46c41983a70792 0x195c07f8100832b 0xf1c16281950d86 0x11544198345074e) (w 0x40628183fd0236 0x1bec370810b0395 0x1bec2d286e08237 0x26cc0f9855c832b)))) (q (q (q (w 0x1a431041cb8c3a 0x72c02e87470e92 0x14e42a9877c8397 0x1da439683af03d2) (w 0x137413f815b0403 0x140c17c84ff09ee 0x2004100415b80ba 0x38400188250042)) (q (w 0x72c0ad83c70722 0xff4061819511b2 0x40409c81370a06 0x200c152415b80ba) (w 0x174288857d022e 0x13dc17c88d8822f 0xf342628117125e 0x4dc09c815b0792))) (q (q (w 0x42c1f641178202 0x265437e415b80ba 0x18342d4815b0e02 0xf1c1b784c708fe) (w 0xd1417e82f70392 0x46c46c419580ba 0xff408b8455032a 0x181a08bc05d0202)) (q (w 0x98441a411b86de 0x18e430c81f3018a 0x65602e81370272 0x115417b811b078d) (w 0x1afc46c81950237 0x45c36486a90d86 0x45e080850307fa 0x65639b803702b5))))) (q (q (q (q (w 0x236c370809f0c4d 0x7cc137855c8397 0x80630e86e70c7a 0xf241b7852b02b5) (w 0x18820adc5a50186 0x8040ad809f813e 0x157412d86ea82b7 0x80636d861d03e6)) (q (w 0x83e1e480c30b49 0x65427b80c30ad9 0x27c107836f098a 0x4e40e5815b0402) (w 0x45c1fe844b026e 0x36c0ad409f8202 0x56e1b587850392 0x1b84085852b0869))) (q (q (w 0x11540ad89030df6 0x108c21083fd013e 0x12c204fc101022e 0x7cc03483510b22) (w 0x46c02e81390c32 0x1b0c35f88d90612 0xff4080809f0d92 0x22543bd409f8a06)) (q (w 0x17418487bb0f3a 0x1b7434f86da8203 0x404431411780ba 0x25dc29588688203) (w 0x174080411b8dee 0x45c02e885c8203 0x45e04f83fd0236 0x2d41cf81050e81)))) (q (q (q (w 0x12d41da8607107e 0x4041a3834b00ba 0x1b1c35f86c307fa 0x140c08b809f0d8a) (w 0x2d602e8744813f 0x2302080c05d0a19 0x1dec251884d058a 0x17fc3dd85c70fce)) (q (w 0xc24287834f0bee 0x2a60548650822f 0x128a08dc92f105d 0x42c145415b8612) (w 0x72602e8890832b 0x72e02e87951121 0x185a100c8450cb1 0xf2a0b5c62902d6))) (q (q (w 0x5cc24c420f86de 0x174184833684c3 0xa2e0d7814c850f 0x46a16cc3a710ad) (w 0x17430442e5875a 0x24602e809085ef 0x245217ec05d1081 0xb6604f885705b2)) (q (w 0x9140f0806303ad 0x14f42b382a90266 0x53218cc05d0afa 0xc9612c882701ba) (w 0x96412d81fd0ff1 0x4ba195c17b04ca 0x174099412f80ba 0xce602e83bc8267))))))) (q (q (q (q (q (q (w 0x4c21b5c05d0889 0x1743bb413180ba 0xe0602e83ee86f7 0xf021c5c05d088d) (w 0x1741e1438f80ba 0xef602e83be875b 0x1dfa1dfc05d07e1 0x17419943c180ba)) (q (w 0xcd602e83348667 0xcda198c05d0661 0x1743a4433780ba 0xf5e02e87728787) (w 0x20f21edc05d0fa5 0x17434543e380ba 0xfbe02e851087db 0x18321f8c05d108d))) (q (q (w 0x17430543f380ba 0xfde02e887287eb 0x22ba1fdc05d1109 0x1742ed440f80ba) (w 0x106602e8442882b 0x62a20dc05d0b85 0x174333418b80ba 0x10a602e87548847)) (q (w 0x17aa216c05d0fad 0x1743ae443780ba 0x10ee02e854e8873 0x214221ec05d0ea5) (w 0x174449444380ba 0x111e02e856a888b 0x269a225c05d121d 0x174209445d80ba)))) (q (q (q (w 0x71e02e81c68827 0x213a23bc05d1341 0x1742f9447d80ba 0x126602e884a8907) (w 0x269224dc05d0bcd 0x17432d44c580ba 0xebe02e83ae898f 0x22c2039c05d00e5)) (q (w 0x17422444c980ba 0x137602e87468893 0xfca02ec05d1025 0x2d442d44ef933a) (w 0xb6641082d8816b 0xe3a283c1db0315 0xac4ac45098b46 0x14460ee818a8a1b))) (q (q (w 0x802291c5370759 0x80636c86db06ee 0x14ae097873712f5 0xcd2296c0690265) (w 0x16409045378eb2 0x8ce119827e8a7f 0x9fe3bc872b0549 0x7842a3c7830315)) (q (w 0xa9c4c282a504b6 0x9cc48f84fa8a97 0x5fc16f88fe8a9f 0xb7e03b834082ff) (w 0x1f82106c20d12c5 0x174c258455581ba 0x20b4257435386a6 0x15ae03883348abb))))) (q (q (q (q (w 0x15b61a384010715 0x4c22b8c1f30c55 0x24071457781fa 0x2742c0457f8006) (w 0x15f415343a18742 0x164e29e83ee8b23 0x260a2d2c7b307e1 0x117435245a78ace)) (q (w 0x170603a87dc8b57 0x53e33a807f029d 0x9540bc82130295 0x5ec24345c384ae) (w 0x175e01587f08bab 0x3061ca80c10165 0xefa2ecc5a301cd 0xdc1df45db86ee))) (q (q (w 0x2c003893c806f 0xc6c0e981b0800f 0x22a20d8c1b90452 0x62a0dcc27d04f6) (w 0xc042ed41d383b2 0x185c048862c84f7 0x9f648a83948123 0x10522efc1ad1171)) (q (w 0x96c2ef45e181f6 0x17ae03183c28bcf 0x131e263852b0d85 0xfca0aec00302b9) (w 0x1f9c275452b8b46 0xeb2275c3f50bbe 0x33c20a45f18b46 0x17ee0f485de8be7)))) (q (q (q (w 0x266a2fec3090665 0x102420383bf061e 0x181c16682c70f7a 0xb1e184812907e2) (w 0xb3623384630875 0xc3e0a281490951 0x4a416682ab058d 0xfc42e4830f06ee)) (q (w 0x1e641fa41298612 0xb1e12d81c88557 0xdaa166c83107e9 0x8bc27c430f8806) (w 0x13dc11984fe86d7 0x13e62e683f48467 0x11ce239875b07e9 0xcfc1a0831311e1))) (q (q (w 0x2c410d43138ede 0x15a612d85688437 0x17fe0d685f70f5a 0x722300c2c50871) (w 0x7cc4dd45ff8bfe 0x18260f982a68c0b 0xb32305c2630391 0x164c09842cd8612)) (q (w 0xa7414d87d88c1b 0x187618483be8c2b 0x1ff22d2c5a50a1d 0xa3401e8013033e) (w 0xfcc29384150262 0x161a146c3f10f42 0x1742325c3d107a6 0xd242c345d18556)))))) (q (q (q (q (q (w 0x7cc10c4349869a 0x142628483f28ca3 0xb6422646538596 0x74078803285b3) (w 0x12141a0818f0112 0xb5c22a84ff05fe 0x8740ed401d892e 0x3c601287c88067)) (q (w 0x63e03180c30785 0x13ea17fc26f0391 0x13e42544485846e 0x39c4b7838e8953) (w 0x195e13186ce89f3 0x136232cc85507dd 0x17dc2d2850b074a 0x164c3bc44d9835a))) (q (q (w 0xc9e19183268a17 0x34a2e5c1f30b95 0x22407a40d381ae 0x19c1eb408981ee) (w 0x13fc0cb804c81ef 0x17121ebc24f0496 0x1f9c25985c58d32 0x240424481330a72)) (q (w 0x18c061878303c2 0x26c229cc07500fe 0x92c27f849d0572 0x93c12583d70a72) (w 0x1e44493895e87af 0x1fc1eb824b09f6 0xd3c30943d780ea 0x196e14981de8a73)))) (q (q (q (w 0x1b9437182fb0db1 0x1164383465d8db6 0x19ce0f484b08ccf 0xbdc2f287f10cb9) (w 0x7f41c18487092a 0x37c011824f0186 0x241c10a85050052 0x196c0c542158496)) (q (w 0x92c011824f042a 0x6bc4914023920e 0x8e01183d70046 0x62a10ac3a90731) (w 0x7a420f40238046 0x13ea011c24b0046 0xe0c1af424b842a 0xd9437082c287af))) (q (q (w 0x7a4259436986d2 0x104e2018412883f 0x62a32dc6650d59 0x19cc25881eb83d6) (w 0x19ce23d84fe8ccb 0x19ee17582ef0959 0x14602887c90605 0xc0e1a183230681)) (q (w 0xc8e20a8775088d 0x8e129802304ad 0x38a0bac17504ee 0x1f021c6c393071a) (w 0xd8400e42df85be 0xd9e1b38368803b 0x22d21b4c13b0abd 0xae426f4393925e))))) (q (q (q (q (w 0x146025805089bf 0xe8216fc00305bd 0xed427c43a1855e 0xabe157837289f3) (w 0x231a1b9c6b70cb5 0x24bc0a1455f925e 0x196e39a81328287 0x137a345c4e500e5)) (q (w 0xc02844df8582 0x45e201811680a3 0x1ba22cdc1e10b35 0x1a3e2fe83351032) (w 0x1c1c384866708e5 0x190406286b088e7 0x48e0e081228d27 0x65e472819711d5))) (q (q (w 0x70636d810b0d7d 0x1b7230ec10b0c39 0x1d0234cc6f7059a 0x195c354469b873e) (w 0x1a7e13182a48caf 0x35405946a38e02 0x1a9620186da81ab 0x1ae20a7c14f03bd)) (q (w 0x1c7c10c46a7819e 0x1bae20585a48d5f 0x13fa279c52b09e5 0x116442f452b8bce) (w 0x25c44a7470d8596 0x1a3e155868e8e3f 0x1bf2390c9ad0d61 0x1ba638086e90e1a)))) (q (q (q (w 0x10a218ec31d0945 0x165c19b470d87aa 0x19660b486588e47 0x251402082cf0b01) (w 0xc74175837d06ea 0x181c22c8435066e 0x17343cc83090bfa 0x1061f985a907ea)) (q (w 0x1642167c5f504b1 0x199c251431d83ce 0x5fe281817e886b 0x1bb22c0c9930315) (w 0x118c37c870f1296 0x1304316446388ce 0x96c2fd44678c42 0x7740d483de8983))) (q (q (w 0x62c04081790cea 0x6cc38d43df8982 0x14343f844c18e2e 0xf7c28280030102) (w 0x10a44a043df8d5e 0x6642fa450d87e6 0x1646235825704b2 0x1c6c38089510c99)) (q (w 0x11740c546af8dea 0x82c137896c8ddb 0x177c12d82530d5e 0x7740f087dd123a) (w 0x5e443083f30b46 0x14141ef807b0dda 0x1ffc15f82ce8417 0x218433a83650362)))))))))) (q (q (q (q (w 0x1ec3ee817903ba 0xb3c281820a859f 0x82e37683df0a0a 0x4ec48c83270361) (w 0x9c412841b186ca 0x39a167c80f0bea 0x1bbc38886fb06ba 0xb140d882cf02ca)) (q (w 0x35c01787fb005a 0x1f741f985a30416 0x5e433a886103ba 0xf7c03d85050dda) (w 0x8c2f78182805b 0xb1c01681750ed6 0x60e2818382805f 0x179a017c17f005d))) (q (q (w 0x5e40ee802303c2 0xf7c03d802d005e 0x20400181791002 0xbe18e83ee805b) (w 0x1bb203dc5fb0315 0x1cac39b402d805a 0x4e44b3417f854a 0x82e00184048363)) (q (w 0x4b2016c3eb0059 0x15a096c00300fe 0x1d7c18a805b0452 0x7cc2ef405780ee) (w 0x7a4275842880b7 0x12040cc849e8453 0x6b42fb88b28333 0xa3218ac663059f)))) (q (q (q (w 0x25c11f86b50d56 0x10540f78221028a 0x8640e4847d088e 0xc7618182c283df) (w 0x132a04fc12b013d 0x136c1e484fb0152 0x6ac42b40a9870e 0x6ae0e786108257)) (q (w 0xe1c16d84f50639 0x11e4054431d90e2 0x5244a240a9870e 0x17a426c4149828a) (w 0x10b429084b9064f 0xfd42e681ff094a 0xf7e1f683ef0a52 0xa92193c521064d))) (q (q (w 0x9761f7857d04ba 0xd5c1ac810b082d 0x16b42c382031016 0xfbc2948521064e) (w 0x101612e85a50642 0xf7c25c852f095d 0x1f9c0ff84a5085a 0xfbc29483f50b9a)) (q (w 0x169419083ed074a 0x7fc17987be83ff 0x184c257825f0642 0x15f41fa87e70546) (w 0x16941f683a507de 0x3ff 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1338782651207984607975840436797446),(3,8412526041763293757582),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(13,14362820694),(14,1121523315909451977),(15,109412682498185),(17,1121499123901980838),(18,127008760782983),(22,13893034119),(23,385041),(25,11745443982),(27,1292583126337929242),(32,2332732150294574988236856272109582),(38,96768768655499),(40,7896138809287613046923),(43,936862535705043083),(45,458769),(46,157235464757270),(48,995390085313699978),(57,1117019163707097185),(61,1425464),(68,6789090952341408063631),(69,8929264587446643253417),(70,62870562861605474578579596),(72,1116992772810080272),(77,282270278373146871828672757766),(79,8966158072847431033040),(84,75264598438096210168029370),(90,6107553821),(94,98416425255046),(95,465519862336850895076083253388),(96,329429556983314167756427346892381201023123),(104,118477903405421912725274630),(105,824242854582894678),(106,64987511238522682488291475),(108,968367938397724810),(114,117659959230615),(115,12618090910408166268998),(118,175933605888142),(120,8523413676186657964167),(123,216198623187353617),(128,8120967260),(134,539769060099315557196938428422),(136,9187568534729971564688),(137,68917073739273562312286415),(139,127000103313487),(140,119857237680263),(141,136905574105288),(142,1026944424327389391),(145,66497783078335928956305556),(146,16712007772),(148,63228026216527),(149,1035946125889773774),(150,8486434621845811880075),(151,19193348118),(152,19193348110),(153,19193315342),(161,1121529363559063752),(164,199017712181283),(165,91819019944070),(166,94018043199622),(167,7637758287067730985106),(168,124804368777350),(169,14905419600110310195234),(170,92918531571846),(171,95117554827398),(172,99515601338502),(173,199018182041679),(174,8043712773423704948871),(179,194621209362531),(181,8486322008206566809616),(183,12470512453668838203410),(186,1121499123834757255),(187,1040455771018895529),(191,50031738945558),(192,69823804979453883109982342),(193,1859771),(194,1035927981128999046),(195,1035927981531652230),(197,1425454),(198,96218677321870),(199,1237135),(200,9150675058678522634447),(202,172629432950834),(203,1040455770481967273),(204,1117019716349010086),(206,247607957051772772851671777286),(209,3416435),(211,10994520702001000833034),(213,83572548042776),(214,413),(216,125359426347153),(217,202318260527152),(220,9187505471138766872729),(221,599232500292500697545736077446),(224,981897980947316763),(227,3288653839),(228,56),(229,16644489368),(231,655377),(233,96768433111086),(235,792729753094307879),(241,14905419600110645796898),(245,93469628833838),(247,100059517763601),(255,297135835009217592052892958754),(256,104580127140965141401460814),(258,11289668611578937106450),(259,1630417428209287183),(260,175925551767569),(261,932347389729431687),(262,968375087236817043),(263,118207566995527),(266,1103514964244193426),(267,203417369329699),(268,48),(269,1089987120515678387),(270,177),(276,66526963695663),(281,1121523862779265176),(293,9187568539678109270162),(302,450613),(304,1121523314097250473),(306,1040432681274695830),(317,12766061192959392145434),(318,73148498570860252624437448),(319,50031738945550),(323,1504252308622983182),(324,6368958896100904042723409526079528),(325,842269349062525062),(326,247607957310049706232072323090),(335,127008760193063),(341,335),(343,2332724718724998253256490438705158),(346,14794739153262386675778),(347,981898531710288010),(349,136905439715529),(355,185),(358,6107553834),(359,991347),(360,517946396499173398),(361,12027736550504451858438),(362,3959808026),(364,69521647356566916719821000),(366,788210208669253766),(367,936862535235518603),(368,127008022642823),(370,1121522765885251784),(379,420),(381,13651108585133172252722),(382,50583642456090),(383,991257),(385,113813212414094),(386,1040449725315235974),(389,127007620407462),(390,297137347494716228791800496162),(391,193520556793944),(392,12175256455500821782538),(393,69823878784447326914224270),(394,136349911769116),(396,15975668591229508444182),(398,73450766905738508937314406),(399,199018182058061),(401,101167351160858),(402,64986515114354248252702858),(403,4427732043026884075554),(405,8523220017002955890714),(408,1504246261309063238),(409,1504246261309063182),(410,1504246261309030414),(411,1504245711217672206),(412,1540279456911474758),(420,15052993570294656000066),(425,226505905512496),(426,2028448958774950037906251193794577),(428,172627285393437),(430,74961665921321318558793817),(431,1040455773166624934),(435,1013426478417846350),(436,123708950913169),(437,136904768463029),(438,8265136754352538648718),(441,8301989696356596957238),(444,2028466291749516060052333485178886),(445,193520556769297),(447,12470404365078758055954),(448,1558296054712582170),(449,1982691),(453,193520556802128),(454,8966104024149914738822),(455,1540279456911376406),(457,136905439903965),(464,2028471242300489109506482273075206),(470,1540278906820018198),(471,10552519497144875737110),(475,13355960679953819361322),(478,1540279456911474710),(479,1558295504352788506),(480,1855549573440340016),(481,180238),(485,118211594076231),(487,1040449725517127830),(491,1089998117846769830),(493,30789546983438),(495,36271464202996235024810018),(496,7748470262960195641433),(497,157234122432534),(499,981883686357368922),(501,118211393020039),(502,116),(503,432),(504,416),(505,428),(506,424),(507,827042477460455760500823244872),(509,8296332496021207130562548075782162),(514,2434136765836488408645818286219298),(519,846853145309220565352855535686),(521,53332421566523),(522,213014),(524,1504253408134668358),(525,6510215197),(527,202317119488047),(529,846849518089030855946956030024),(530,123160135155868),(531,932353984919879819),(532,6510280784),(533,193520556793873),(535,193520556802127),(536,794680),(537,1504255607157899278),(538,13356478660433031200842),(539,852048),(540,63228831383590),(541,63779392733266),(542,6510313552),(545,950364),(546,8121114716),(547,3959832602),(548,66526963761208),(549,802858),(553,1013430876330262673),(557,1288082823433101326),(558,47),(559,157236001693722),(561,1666464917665529957),(563,916150590515426508145647042576),(569,8929260082742000615462),(570,1612355193964904486),(571,53332421484570),(574,3959767066),(577,3154296849),(578,136901882740917),(583,247605539200129040543652315146),(585,15369437304),(586,5301985302),(588,5301780497),(589,8120623151),(590,128108541313192),(596,6577274922),(608,13577920664014160805936),(610,63225878470682),(611,1288149352678916118),(612,6510280783),(618,123314898239734150616121410),(619,25502359605),(622,6107389974),(623,136905506996437),(625,1103514964042612871),(627,968376736504135827),(628,208915330179129),(630,206716307021912),(631,6107144206),(633,517963990832963606),(634,125908511481958),(636,103371201177185291808202822),(643,96768432914478),(644,48384350666774),(645,6107389966),(646,73148277209932459366023190),(648,96768164479022),(649,14351864145614343323654),(650,8486466158039661658246),(651,14499438098204019736582),(652,932341891634348167),(653,14315123789751604543522),(654,14942159955973048975366),(655,15089733908562725388294),(656,1842027226665984034),(657,1292580927314640918),(658,57179973812272),(659,3514655),(660,3547451),(661,16712007728),(662,157235464552465),(664,932341341543014539),(665,3383583),(667,12323393359143632035854),(668,6510207024),(669,1117015865104793657),(670,3547423),(671,66496823744058005491163275),(672,1116992773615460380),(673,3187015),(674,842269899086766219),(675,1040432681274703918),(676,3186987),(677,21476729015),(678,163425616307353245215308726278),(679,136901480063142),(680,1288079526509109295),(681,3481903),(682,118211795673235),(683,3186995),(685,6973711533059362496566),(686,202326851125296),(687,1121529363558990024),(688,127008023109782),(689,3449143),(690,1044962121573064870),(691,3547447),(692,25503408185),(693,1504246261309030447),(694,1585320401255915597),(696,133050571571249),(697,1035908187906162790),(699,157234122432526),(701,19260702768),(702,3547457),(703,117657945956491),(704,932345739991900206),(705,1089951383434608754),(706,810742502202245148),(707,15052993570294320398402),(708,1116972981198831736),(710,1040449725315375251),(712,8597025012095827361942),(713,287),(714,50033148420110),(715,3514703),(716,3187027),(717,96218407903247),(719,27808651550416138681237526),(720,3449175),(721,3514711),(722,92),(723,1950106471165780006),(724,3514715),(725,16241770610),(727,64685206127272410331078795),(729,3023201),(730,1396163716999209010),(733,127558851551271),(734,56825306493165181198278796),(735,3449191),(736,842269349196734603),(737,6899911046515867697290),(738,123159127916625),(739,3383659),(740,3416427),(741,24697774097),(742,3481963),(743,8412728729037641613469),(744,463920795237351503),(746,1040455772025577647),(747,8043712753078981705863),(748,15827824379233628250182),(749,12765664862997775466522),(750,202317052518473),(751,458800),(752,1269782),(753,1026944423991443613),(754,3449203),(755,1515568),(757,1171478),(759,9187568546273367056551),(760,1932092074401251350),(761,5838921754),(762,8412557571359201657000),(764,1121523315976560841),(766,1504252308690165774),(767,14362787926),(768,109409125326886),(769,1121530463204597913),(770,24696856593),(771,50583642456143),(772,2621457),(773,991287),(774,213006),(775,2454431560583041301546289728946210),(778,68915745429563624255717533),(782,1558295504352829499),(793,684627416971264024),(805,123314123386405015691821122),(808,17),(809,463919145969901590),(811,1116994974383554617),(812,91812912316438),(813,3221405710),(814,916148777569752264777151397938),(818,202321549377616),(819,1035951067315855456),(821,819735405792378934),(823,837749804301860922),(825,1121523314164433063),(826,932341341542989959),(827,963869287847886934),(829,24696660039),(831,968376736571383955),(833,125903880405126),(835,6107389999),(837,1035928528602734689),(839,8486484176278274039822),(840,819750799357165583),(841,981884784526180375),(842,1026944424864284879),(843,121510666264714),(844,1008926177123631146),(845,282280555386464868729455443986),(846,14942313113000029519938),(847,21475827767),(848,116009685147786),(849,1441288234830872631),(850,981897974974750798),(851,1035927976699158551),(864,9150593984536695742522),(884,886440030015632560117227667535),(885,745501),(886,174),(889,9187568546273367064743),(902,66526963753040),(910,96768767614991),(911,119859250954267),(912,981886985562406939),(913,1932087675817869326),(919,8929174493463661822102),(923,157236270161942),(926,3449209),(927,1008908577555570715),(936,6510305360),(941,3481959),(947,1089990971021189321),(950,119860392173706),(951,1026937277300465809),(956,157236270161934),(957,1504252308690165830),(960,1013423728900579470),(961,1040432681274704047),(966,2629947),(967,1044962122311065775),(970,136351656902713),(971,3514721),(972,3481935),(973,932356186828890247),(976,3416379),(977,7674777876554807623819),(983,1040432131183337622),(984,9150593984536427307062),(985,3416445),(986,1121496924475826326),(987,14315123807345938333762),(990,3416411),(996,1040432130981970062),(997,1288079527045947421),(1002,576949579437753854169768378502),(1004,8412526042313250930856),(1005,56826413423925238221193362),(1006,842269349196734606),(1007,932347939015483531),(1009,16711983288),(1011,3481969),(1012,123159933321309),(1013,123159598211216),(1014,172627285368858),(1015,8523413693231168536710),(1016,981898531508961418),(1023,936862533691826311),(1027,202318260527151),(1029,1414193508872806426),(1031,1026919682966642856),(1032,995415378779332754),(1034,9150566928848098377817),(1035,103915594293390),(1037,133605092409491),(1040,1026944424931451080),(1043,968374537145409671),(1044,1026942225236975816),(1046,16711614569),(1052,133605361377430),(1053,157236001456153),(1057,1582191371073917348503010435743750),(1058,190221619183645),(1062,202317119627343),(1065,6510305368),(1067,1035946125889749192),(1068,981899081869263046),(1069,190221619159069),(1071,1612355193965133894),(1075,128108541313191),(1078,202317119479885),(1079,4462635249165255837419295248351370),(1080,127008023134415),(1082,21475827765),(1083,1089990971021205705),(1084,1121530463137620135),(1086,14315123789751940145186),(1087,2621617),(1088,6979977264),(1089,127558852821031),(1092,21476352048),(1094,1013429776415981724),(1095,12507189738243388162054),(1102,1089990971021230278),(1103,14942272563556993163270),(1105,2621625),(1106,2068998919981883390543564107759622),(1108,1026919682631098536),(1109,208923920138297),(1110,1666456668710273139),(1115,127008761258150),(1117,12322888959833657188366),(1118,1116992772810154000),(1119,1026919682631073959),(1121,842273746773524627),(1124,157236001693710),(1126,828762946549137542),(1128,133605092679827),(1129,1288079527045980215),(1132,1026944424931295389),(1133,1026944424058880157),(1134,9150404814659709632569),(1135,932356186829086859),(1136,8486322025257252274310),(1137,896312544523829383),(1139,8117409665079062012051),(1142,56826413423925238221193367),(1143,157236269916174),(1145,1035927977571672118),(1148,1040455770549117063),(1149,1103514961828012178),(1150,118210788909194),(1153,1026944424327389329),(1155,842273747645841542),(1156,1612351895497400358),(1157,1896078671618916402),(1158,6510313560),(1160,9150625516330956480680),(1161,981863890114289680),(1163,1121523315976298665),(1164,1013423729169260689),(1165,136355079921832),(1170,128108541386920),(1175,2040037),(1176,927841585306673206),(1178,3506273),(1179,569518312424582741825109966982),(1180,1013427028308377744),(1183,1116991675178483832),(1188,968375087236792473),(1194,133605361377415),(1195,6899906541816393212043),(1197,68915671629080378624761991),(1200,6936818046012461760659),(1202,1040432681274720431),(1207,981902378725490711),(1210,1035947768780972122),(1212,117657945169943),(1214,117659959230487),(1215,810742502202146832),(1216,1035926881885814886),(1217,1396163716999208998),(1219,1121498024188764299),(1220,297140974715023048830978760738),(1221,15052993577442286829634),(1222,6863017558368784269427),(1223,114363102445583),(1224,932341891634380939),(1227,14351864159359312551942),(1231,2028481146123219314910669719347234),(1233,931039112868096016611281748041),(1241,1117005969499996217),(1243,13208386727914703872047)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2461054,get4 s2461054 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2461054 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xce437381910035 0x165c25084b70662 0xe3a151c4b50b46 0xdfc28e83350026) (w 0x128c1f2809d0622 0x123438c82a30986 0x1a342c382ef05ea 0x168c2cb87130dae)) (q (w 0x68c1fa85cd07e6 0x16941f683a507e2 0x16742c786cf034a 0xc7c22c830c834b) (w 0x173425581a50566 0xc9c29085a507ea 0x7c434681ed02a6 0x101421b41a58e26))) (q (q (w 0x80c4058383034a 0x7fc1ef8327096a 0x14a438986d70d1a 0x16941f683a507de) (w 0x265a0d2c25d0d9e 0x196099812f00ca 0x181a0ffc345039d 0x15c212ec40706e2)) (q (w 0x173410342a38272 0x177a103c3f50786 0xefa0f2c1e504d6 0x16a408284150132) (w 0x8744c8409987e6 0x1512135c5ab035e 0x6b4315857510fe 0x30c13586e50932)))) (q (q (q (w 0x18c076426b8b56 0x3b60d683c30aea 0x81a159c0c30b56 0x81e37f8751068a) (w 0x15b430383790d35 0xbc410386e500de 0x1bfc3a888530806 0x6b42d8870f0d12)) (q (w 0x141420a83c30076 0x160c04982b30336 0x1b92103c0c304d6 0x10f41a287ff085e) (w 0xbbe0d685b10b56 0x59c1a582c90ef5 0x144c2db84a90f6e 0x227c1ff83e90dca))) (q (q (w 0x1bfc3f881050802 0x165c38786d50d12 0xbbc01d850507e6 0xa401084150786) (w 0x66c06182070022 0x18aa103c26b0566 0xc0448c833f0b96 0xacc0cd85ab094e)) (q (w 0xfd42e681ad0ba6 0x1b92103c2070e12 0xacc0cd8207059a 0x30c2f585050dfe) (w 0x9ae0618132840f 0x1fc2159c2270f5d 0x722164c34300aa 0x89629083ed044a))))) (q (q (q (q (w 0x10a4177c2f51316 0x12c421b86d5087a 0x1a2438781ad0ba6 0xbce0cd84a685e3) (w 0x1a2a17ac17b1185 0xbca186c17902f6 0x1f419f81db0602 0xd3c1ad86e50c56)) (q (w 0x17342d5821903c2 0xbc6178834507ea 0x9fa179c0630cb5 0xaac3bd427f80d2) (w 0xc461fe85a48557 0x1c6c27d84cd07d9 0x15d4152825b04c6 0xce635d8327835a))) (q (q (w 0x16ac19c82c70f05 0xff428742c7843a 0x96c2ae84c08673 0xb1c0d685d30bbe) (w 0x16ac45185c2858f 0xc9c35d81ad0aea 0x7842d58545040e 0x81e16381f30c56)) (q (w 0x1bfc151841d08a1 0x18c2bb87790cc2 0xa94144819b03b6 0x7b40f882070d9a) (w 0x16ac38782c703c2 0xfcc29382f10e12 0xfbc29481ad0aea 0xa262808207864e)))) (q (q (q (w 0x2592151c503040d 0x141432042c783fa 0x6c407e862e85e3 0xa9c0f986110646) (w 0x96c26286370c8e 0x6c431782a501fa 0x6b42ba86510c22 0xc9e31c82070c8e)) (q (w 0xb8432080c309b9 0xca404f42e192aa 0x2a424b82c31042 0x190204fc3fd024a) (w 0x184413f81258a02 0x96c34a89030c7a 0x191c27b84ff09b6 0x9fe2268639064e))) (q (q (w 0x220448181f30c21 0xd1413f84890152 0xc9c323809f089a 0x1f9c0f084ae813f) (w 0x5ec3198579009a 0x12240e588d10a96 0x27c31c832705c2 0x18f40ad8124809b)) (q (w 0x15d42b284570b8e 0x72c2a5817b0f1e 0x13604f8327009a 0x17432080c31071) (w 0x1cdc320405d8aa2 0x158443880c3071a 0x15d4299805d0c7a 0x13431a81e9054e)))))) (q (q (q (q (q (w 0x136193863905c2 0xd9403e87a30c65 0x78430888d107d6 0xc9c10c86510396) (w 0xa9202ec45d0316 0x137c34a83fd1156 0x191c2ba85f700ba 0x6aa02ec04d064e)) (q (w 0x137c22683451206 0x27e02683270c8e 0xd341f6852109a9 0x864256886d10ea) (w 0x18c404f864d0916 0x13432486450c76 0x17431e85d30aea 0x6b42fb8339035a))) (q (q (w 0x18bc05a82f0809b 0x18441b281b10c7a 0xd140268647039e 0x14b2026c311089a) (w 0x44202ec0690a6e 0x10043db409f8652 0x1a435640a987fe 0xf6438040b58c2e)) (q (w 0xe3c1d683770c82 0x25e4062804c8223 0x49603488ba818b 0xb6c2c4805311bd) (w 0x6bc2c441ab8b1a 0xf2a0e7c4e703be 0x6bc0a68439015e 0x7842f3867e84ff)))) (q (q (q (w 0x14c30088de85c3 0x9fc0ed82e10b12 0x140c10381cf02d2 0xadc17381ab0e32) (w 0x4c403188e10fe2 0x1407d83f30a4e 0x11bc08a80a70012 0x1bd42f986bc822b)) (q (w 0x45438c858d0f5e 0x29e07d80a7015a 0x2b604085d70ce9 0xcf208ac21d03b1) (w 0x1734251830103fe 0x116421c83f5058a 0x4540b481730e32 0x1f43168503040e))) (q (q (w 0xd543324115831a 0x134426981b50412 0x1f425f893f0c5a 0x23840c281fd0422) (w 0x1b5c4b082990d7a 0x1408a868d0e26 0x140c103845908de 0x17941f7857d014e)) (q (w 0x6160d685d305ee 0x198c10c81e10c29 0x1c0438a806311de 0x6361f7853d0a0a) (w 0xadc49f820d05cd 0x63440b88e10fe2 0x1408a846f030a 0x3b20c2c5050012))))) (q (q (q (q (w 0x6ae37a80ed819e 0x63428287f105b6 0x45414789650d7a 0x6d60c287190012) (w 0x2f405883cf0355 0x6d44b082990d7a 0x2400281850e32 0x8441404005814e)) (q (w 0x63440b40b18426 0x2c414c822f127e 0x160538115000a 0x128a053c0ad0b11) (w 0xb142e688df0602 0x1c6422c843907ea 0x11fc48d8340815b 0x5ec07686bc8163))) (q (q (w 0xe0c05882db0dea 0x77c0b480ad022a 0x81c00280a700fe 0xa0a002c5050a06) (w 0x165438040a781b6 0xfd42e684a2815b 0x116438083090163 0x1c6428182070a0a)) (q (w 0x162205ec0050dce 0x2b203cc07900ea 0x1414373806306a2 0x10440d820681db) (w 0x181c1dd86f505a6 0x30c34687130dae 0xfd43cc83370032 0x1eda020c6e70612)))) (q (q (q (w 0x162c0208321080e 0x6408485130a3e 0x149c19b813105d6 0xfd41f983c30f32) (w 0x1a3438986d7015a 0x24c37387010612 0x1414076862d00f2 0x9c4454401980c6)) (q (w 0x1934109825104ea 0x1c5406780c70d7a 0x116422540418186 0xd7c38c820700f3) (w 0x2042c480410dea 0xe0c0ea81a900fe 0x64002819b0a06 0x239a00cc0630786))) (q (q (w 0xa6c05c811f00c2 0x1832020c161021e 0x1944310406180e2 0xddc267843a815b) (w 0x3b62658206818f 0xe62087c4b50705 0xe1c1034115896a 0x61625a8394823f)) (q (w 0x81a0c6c4b50735 0x12d444e41ab8722 0x73e25a82ba836b 0x1d9a0edc4b510ed) (w 0x12d42af41ff896a 0x94625a83928413 0x138a138c4b50de5 0x12d42f74275896a))))))) (q (q (q (q (q (q (w 0x64625a819084ff 0x6ea140c4b50e5d 0x12d404541bb896a 0x50e25a81428117) (w 0x30213ec4b504f9 0x12d447d40c1896a 0x92e25a824a8577 0x11ca169c4b50cb9)) (q (w 0x12d41eb42e1896a 0x85625a821485e3 0x81a188c4b508c5 0x12d410d4207863a) (w 0xc7625a850c8437 0x45204fc4b5013d 0x1e437141159272 0xb344ba84a4864f))) (q (q (w 0x1c02194c3f50b9a 0x215a19bc6f707aa 0x122c484427d84fa 0xcf61ab899e8673) (w 0x4c41a5c03f0bb5 0xbac05485130212 0x3240668429121a 0xfcc2d4852709e6)) (q (w 0x2ec481844e869b 0x1ac2018c03111b2 0x1adc0d840bb8512 0xdc616281b486ab) (w 0x4941a883350bfe 0x10842e78373016a 0xd542288617083a 0x1ae41f985970d6e)))) (q (q (q (w 0x4e43048616824b 0x4960d68575024a 0xcd612d882d0965 0x165c35680b50bf9) (w 0x1ab430b835107e6 0x113205ac6b106aa 0x25f21b9c0b5083a 0x14b4228805d026e)) (q (w 0x149c20e86ad0c2e 0x2d41f983550b2e 0x177a02ec373068a 0x4dc0f981cb066a) (w 0x23640d685d308a2 0xd141b283610c2e 0x72a05ac05d0d6e 0x115446d8137003a))) (q (q (w 0x17405a81250d6e 0x7bc08580ba803b 0x1aa400e83550c2e 0x9f202ec01d0546) (w 0xa7c12240b583b6 0x4961bb84228177 0xfca0e5c8530d65 0xc24380427d8be2)) (q (w 0x31e22c80c6853f 0x24bc38a86fb0546 0x5940b186771302 0x31c4c0433582be) (w 0x57c0b281630cee 0xff409b8122818f 0x211417e80af0cbe 0x191c1b78397014a))))) (q (q (q (q (w 0x149c0fe883b01da 0xfcc22380c70f7a 0xcd4364810b07e2 0xb0423684690cee) (w 0x58c49787150df6 0x237a052c16502be 0x209c2388683058a 0x62c37084d70c1e)) (q (w 0x128420484070602 0xefc0d0861d033e 0x3b41b781ab05fa 0x16fc3de87b303fa) (w 0xbdc1f8844708fa 0x1b4c340846d08d2 0x29c12c40c78216 0x16fc19c8169131a))) (q (q (w 0x31c22381fd05ee 0x5940af89810e2a 0x1bec364810b02c6 0x217a053c0a5125e) (w 0x1c54160845906e2 0xbdc2df80a5125e 0x58c4c080a70546 0x189a052c16502be)) (q (w 0x16ec2b540a7805e 0x29c1b38071039a 0x62c0f482c1068a 0x29e234846b0f1e) (w 0x11a403888830399 0x4ec00f407188d6 0x57c0fc808d011e 0x12418d401f82c6)))) (q (q (q (w 0x19c19f897f003e 0x11fc0b481cd00c6 0x29c03886e10902 0x7a41fa85530f32) (w 0x11a4052878f0316 0x5940af846b057e 0x13f446e401f82c6 0x1f8c46e407184b6)) (q (w 0x58c0af816504b6 0x7e00f808d8392 0x232047c25b0645 0x141400f408d847a) (w 0x5a419c8492814b 0xbdc12d85bf131a 0x11a43c789810392 0x58c04686b708d6))) (q (q (w 0x1bb4052815f02ca 0x112200fc01f0512 0x262a046c26307aa 0x1a0423082250bba) (w 0xa9c00f87050da6 0x6b42ba85d30b4a 0x58c0af8981014b 0x1c412040a782ca)) (q (w 0x57c23683ef0ace 0x12040b4816502c6 0x80c35b846908d6 0x11a4376878f0d6e) (w 0x1c605386c908d6 0x169420182890df5 0x1c6038801f0e0a 0x132421782ef1099)))))) (q (q (q (q (q (w 0x1b4c34084610a72 0x6b42e9801f0e0a 0x1b8405284f4814f 0x1c1449a8797014e) (w 0x141437d40a5803e 0x1c400f87050806 0x594497835c80e3 0x29400f816302be)) (q (w 0x1c400f8705121a 0xa8c282818c803f 0x13ec12682f080e3 0x17ac1a140a58236) (w 0x7841ed40a78186 0x20c46681d904b6 0xda041c6a1029a 0x18641d780378216))) (q (q (w 0x99c15440c78c42 0x1b42ba819d038a 0x6b40f280990952 0x31c15184590786) (w 0x3c31483170c42 0xc04312861b0c22 0x81a036c36f0906 0x3b623782f10616)) (q (w 0x18b207bc1e701ed 0x31c151824b05fe 0x5a407b824d0c22 0x1b4182831701da) (w 0x29c1a0830106de 0x30c05583eb01b6 0xde01b873680db 0xfac16e80550065)))) (q (q (q (w 0x29c036818b0156 0x18c02780828067 0xfac05580c30066 0xb7403d4033814e) (w 0x17ac05583eb04b6 0x77c03d406d8186 0xcc03b824d04b6 0x29c036805500da)) (q (w 0x13f4244841e80db 0x1794261866700e6 0x7f40d682f70ba6 0x77c07682530316) (w 0x47c1a283eb06de 0x122c170407b8752 0x13f4039870b0e0e 0x642041c16910ce))) (q (q (w 0xfac03d8083014a 0xd8c08f810f0752 0x1b41a083650ede 0x29c02a803300ee) (w 0x1c7c20a4033803e 0x20e4c783c280f7 0xfac03680331199 0xb407140338156)) (q (w 0x180a036c0330156 0xd8c1ae83a9093a 0xd041de83650ede 0xbc03185a1001e) (w 0x5541b783c305ee 0x3e00f815902ae 0x62a017c5eb05b9 0x35c069802f001e))))) (q (q (q (q (w 0xcc05580c300da 0x121c0168150801f 0x3e35080ab001e 0xbe02480530241) (w 0x12637b80370d89 0x124228813700f5 0x249412684fd00e6 0x16bc3e481df0a62)) (q (w 0x15fc001836f0186 0xe5c1d482b91022 0xc04055803300e2 0x13e007804f00aa) (w 0x1ef41df87ed0d85 0x131c38f85350f42 0x4d424180c680db 0x13c0c5806d005e))) (q (q (w 0x15fc1b780c30602 0x1c41cb83ab1022 0x13e0558033001e 0x237c0c58593075d) (w 0x1642f0812080db 0x13c03d806d026a 0x20441cb83ab00e2 0xcc007857f0186)) (q (w 0xc5c05340338156 0x9f2007c00f0066 0x1c400d82c506de 0x3c1e280ab0186) (w 0xce09a853e801f 0xd940f480670121 0xa41fc8342809f 0x3c05580e90042)))) (q (q (q (w 0x185c4db862880b3 0x84014815c80db 0xe5c15e800f01d2 0xe2a010c0ab00b2) (w 0x1eda014c6231226 0x19e437c86c300ca 0x149c20184110da2 0xfcc21483a31226)) (q (w 0x18c0994059887a 0xf1405340658186 0x1aa2038c3f90042 0x1c02048c6b1006e) (w 0xfba01bc0370c16 0x24401b86570632 0x2460c08186806f 0x644005898709f5))) (q (q (w 0x24409681730b82 0xcc03d801f004e 0x1fac03b834300a6 0x23f401380e110b2) (w 0x2ac10a800f0186 0xe9c1d582bd021e 0x1c401083c5036a 0x1fc16481de8017)) (q (w 0xebc01984c6804f 0xbc023834280a7 0x12c213402f8242 0x62c1f9852700a6) (w 0x30c00180e1004e 0x6d41d383ab0156 0x840058071078a 0x80c4854027801e)))))))) (q (q (q (q (q (q (q (w 0x15cc337845905ee 0x9c18d879b0cd6 0x6d415e80ab06de 0x2c1af8071078a) (w 0x9e007810f0042 0x6d415e831b014d 0x11e0388021078a 0x6b42fb87e90a1d)) (q (w 0x122427e88bc8097 0x5ac03680ef048a 0x12c019802f0d22 0x10541e180fb00ce) (w 0xfbc17b85670b7e 0xc09680e10316 0x2c1af8027008e 0x85408783ab074e))) (q (q (w 0x3c05580c3036a 0x2e0108071078a 0x30c04140278546 0x1241748058805f) (w 0x237c18183010586 0x149c03183af0316 0x7c1b783f30786 0x7c08f83450ede)) (q (w 0x1c40618027005e 0x2e01083c50016 0x30c1e180630fe1 0x840058071078a) (w 0x9e08983408017 0x841e2818f0fe2 0x9a017c01f0016 0x13c1e14027803e)))) (q (q (q (w 0xf1406182df0316 0x84005800f005e 0xbc1e282de8067 0x3bc22840478042) (w 0xe1408f83a70496 0x840198047023a 0xbc00180e10016 0xce00f80ab001e)) (q (w 0x13ec0c8812d006d 0xea4087845101de 0xd8408e8829023e 0x9c1a0830100aa) (w 0x384019807f11be 0xf14005802f0006 0xdbc061800f0042 0x10aa001c01f0156))) (q (q (w 0x2e1ad84b10b66 0x472007c01f0585 0x7c0064021803e 0x9e00f8828801b) (w 0x17d2017c01f0fb1 0x7c4ad4033803e 0x11e00f88a8806f 0x6e2024c01f11b1)) (q (w 0x7c003404f803e 0x14e00f8614800f 0xb6202ac01f101d 0x7c3b74059803e) (w 0x1b600f88be80cf 0x6c2038c01f0625 0x7c34a4077803e 0xc600f803080f7))))) (q (q (q (q (w 0x5ba00fc01f0bc5 0x9f41cf809d111e 0xec03782cb0ca6 0x2622041c3c3082a) (w 0x16940e48219074a 0xdc011409187da 0x2c201bc16104e6 0x158204ec2b1055a)) (q (w 0x4ca001c8710006 0x15f429e82a90b36 0xdc0ba8046814b 0x1ac0848130806f) (w 0x11c410784c2814f 0x2c62bd81308157 0xef2063c1bd03f5 0x194431140d38742))) (q (q (w 0x41400b88a481c3 0x105413e83d30076 0x2741bb84f30786 0x3a624889a281c7) (w 0xaaa047c08f0391 0x27422080a905da 0x17e02f85bc81db 0x147200fc137003d)) (q (w 0x27428f40ef813a 0x44e04e82b481ef 0x161a08ec09d0f6d 0x274289411f813a) (w 0x48e04e85168243 0x153209ac09d07f5 0x27434e413b813a 0x54604e8996829b)))) (q (q (q (w 0xa3204dc09d0135 0x2743254155813a 0x57e04e834882bb 0xcf20b1c09d1085) (w 0x2740004165813a 0x2a604e80a88003 0x20a0b5c09d0699 0x240204083813a)) (q (w 0xa940f988bc8083 0x2761f7857d0432 0x5be067852308bd 0xf220b9c0cf04f9) (w 0x5d61f9852704d6 0x90a0c0c41902b9 0x61e13184f10976 0x63e223823f0829))) (q (q (w 0x67606185610035 0xfca0cfc1690871 0x9920d0c2cb0e46 0x1e3434f41ab8566) (w 0x1bc00041b19016 0x149c05383c309ba 0x484054400187e6 0xcc4199801705da)) (q (w 0x486053810507d2 0x1cdc037812301a1 0x190a068c0a70ef2 0x102c18a404d809a) (w 0x152091c4e5088a 0x1560ee81df0326 0x62a0c9c4cd0235 0x5c21c41b980fa)))))) (q (q (q (q (q (w 0x33c1234015802a 0x3241dc8134838b 0x6a60d4818a826b 0xef20e6c2610315) (w 0x1cf42b185a1030e 0x24d40b585d8830f 0xec19080d282d7 0x24342d182eb002e)) (q (w 0xfcc28484150786 0x19e437c831d0dee 0x150c054401789e6 0x168c07382eb024a) (w 0x2a61f9890d0852 0x2442069c73f0ded 0x33407b408b8116 0x38c23b815d0192))) (q (q (w 0x1a9c07140a98152 0xaba073c6850dfa 0xb2c037827d0832 0x1b9c3468713085e) (w 0xfcc2cb81ad0b62 0x105401d83d307aa 0x132437141258786 0x4d40c0842e83b3)) (q (w 0x1a34389834f0772 0x6b42d881250dce 0x4961ea83f30b2e 0x10a209ac353055d) (w 0x3bc0f1418186ae 0x79609486b083bb 0x142a0f3c05d0ca9 0x1aa439080a90696)))) (q (q (q (w 0x85c1f985a90d66 0x2a61bb83f10346 0x33c22f80e301a5 0x68c18882170152) (w 0xddc1f983f10a4e 0x2c30b40a98bfe 0x38e02a82648017 0x38a0f4c4ed0e25)) (q (w 0xe02071c17b0356 0x38a0d5c43d065e 0x105409880c300c6 0x6aa071c3f30a4e) (w 0xfcc29381310806 0x7e634f86b28357 0x1af2103c69f0d61 0x30c195420f9016))) (q (q (w 0x8fe03b8618842f 0x9061f7857d040d 0xb1a121c28107c1 0x1e840bf819504b6) (w 0x42c10b87370a6a 0x656001801a82ff 0x85e373869f0d59 0x5fe343817f0315)) (q (w 0x149c39b88d30339 0x42c35e820f0ade 0x1b14360830e833b 0x92e20986b2841f) (w 0x165c0c5812101c5 0xfcc114843d0a4e 0x1b3c362834f0992 0x1b0c363866d0d7e))))) (q (q (q (q (w 0x184071818a8243 0x36c0bd824280c3 0x1c3440a818b0036 0x1bdc1a784c90452) (w 0x4840bf86db0e02 0x1b141a7875081c7 0x131435e41218d7e 0x16a40d542298216)) (q (w 0x1ab20d5c10b07e6 0x42c0d586e70362 0x1c2a0d5c0e30242 0x42c0d586b30362) (w 0x1c02090c0e30242 0x38c09081ab8482 0x12fc22b808a81c7 0x8f424a80010316))) (q (q (w 0x1eba000c061020a 0x11740c5808b115a 0x133c43a80010186 0xfbc1f8857d0346) (w 0x5fc33686bf0d9e 0x18632b81c88003 0x8a4262801d0245 0x38c00080610216)) (q (w 0xfbc2be854a8003 0xfbc2be8207003b 0x600080e38e02 0x4860f9835b0781) (w 0x114a091c0030d81 0x112436241398272 0x2a20bfc6cf0cae 0x4196846f0006)))) (q (q (q (w 0x48c0bf40a9803a 0x1ac404681948247 0x405487010dee 0x674367408d803a) (w 0x1c7c1fe81388153 0xddc067816f0b3e 0xc18082c50036 0xd9403e89190682)) (q (w 0x126c0c5805b0c32 0x23405486a90cae 0x6a02dc001003a 0x18c001833f04f6) (w 0x42c1f9850b0b52 0x402d809d06ca 0xb4202dc08d003a 0x1ac4131800312de))) (q (q (w 0x7402d86c30e02 0x33c0ca40018002 0x59c0ad405b89ba 0xc2404c80f70b72) (w 0x524030850b00de 0x17241f7853d014e 0x15f4071821707e2 0x4237801d07de)) (q (w 0x1acc3d884488003 0x27600e8060811b 0x55202dc05b0d79 0x1ad433484dd0192) (w 0x42c131826904da 0x16c001801b0392 0x6ac00e8001013a 0x10441c54001803a))))))) (q (q (q (q (q (q (w 0xbac207401d868e 0x21f40f18599029a 0x40413485a3081a 0x1c3421889350432) (w 0x33c0c3405b87aa 0x2a62ea818a813b 0x22e087808b0dd9 0x2132071c1a50d79)) (q (w 0x13a4152410188ca 0x6b42fb85750992 0x4e44d984308273 0x6b42ba80e303f2) (w 0x59415341398116 0x7a42ba8071073a 0x1c340d685ed07aa 0x1c403e86ec80e3))) (q (q (w 0x23409082690c2e 0xbdc1ea809d0cd2 0x80c2da4071835a 0x38c03886b30a76) (w 0xbdc2b1808b0246 0x43c00081910036 0x63c15240718272 0x1f60d6857501fa)) (q (w 0x1c600080710511 0x6000808b0511 0x19a4110809702a9 0x1f41ac83e30d6a) (w 0x8642a0818901fa 0x14a41f985270392 0x1aa402e807d87de 0x692000c00100e2)))) (q (q (q (w 0x600081c904c6 0x62a038c329064d 0x1be428d408b83ae 0x95a046c10b02a2) (w 0x11d40b481c70bce 0xbdc2df83cd058a 0xc0404c8162813b 0x70c3f883430072)) (q (w 0x11c2071c063065a 0x134408f848d0cf6 0x16941f68225063e 0x1f9c3ad85cd08b2) (w 0x1a3438c83f50432 0x3f600082cf0e26 0x1a2a08fc1df0315 0xc3412b412187d6))) (q (q (w 0x37e06f868a8247 0x145417380390ed9 0x70c10580e302c6 0xa2201cc063065a) (w 0x16c2c0413981fa 0x16e10c81e10d16 0x16c06983690159 0x4240b6809a80b7)) (q (w 0x195c22f89830b6a 0x436586c30d52 0x7c4247409b81fa 0x11740d982cd03da) (w 0x21d42e986cb0d8e 0x42436781ad0aea 0x7cc11f41498d86 0x70409080d30366))))) (q (q (q (q (w 0x1b2c367871f0292 0x272090c1ad0ba6 0x48420a81310186 0x1b3c36583f30a4e) (w 0xc4056409d8002 0x1c7c09b80f501f2 0x440ee818a8063 0xc4069868b0246)) (q (w 0x9a4137864101b6 0x1be410c81c904b6 0x41c08187010cf2 0x404e808f0216) (w 0x27607b815e8063 0xc2412e81a100de 0x42433686c70ba2 0xc0448c40ad820a))) (q (q (w 0x7cc2478619094e 0x6cc0c581ed03e2 0x42405681c1100e 0x21d436186c70ba6) (w 0x2b60d685750d9e 0x1744053825d0139 0xe204ec66d0d8e 0x201c0d9818b03e6)) (q (w 0x324066809d0d7e 0x83c05684150262 0x19b436786cb0d86 0x6b42e985b10036) (w 0x23201cc3f30a4e 0x62404180cd03da 0x21d433c86fd0432 0x42c0d68575054a)))) (q (q (q (w 0x20c02d81c08107 0x19e437c826f0c82 0x15d4152810b0e02 0x172401c808f035a) (w 0x4018801b07e2 0xc6030800181fa 0xe6390810b0d45 0x4c0b180d10d61)) (q (w 0x63c0a38097007a 0x111c23e813105aa 0x3ac01c81ef082a 0xed401882a50f2a) (w 0x6b42ba83f30a4e 0x21d404d40138002 0x17412540318d9e 0x1f401c845f0d62))) (q (q (w 0x158c009801b0062 0xfcc17b85750a4e 0x609c8001035a 0xa92009c2730419) (w 0x6b42fb85750ad2 0x6dc10c40018002 0xd0c47188e08037 0xe61ee81808063)) (q (w 0x158c1e1871d048d 0x10c219403d85ee 0xfda021c06b0262 0x62a02dc0ed0a86) (w 0x5e40c5406182e2 0x1f6040818a80d7 0x62a040c17d0315 0x5ec0c54083835e)))))) (q (q (q (q (q (w 0x23e0ea818a811b 0x62a03fc07f0315 0x7dc0c5407580ea 0x26e0fa818a812f) (w 0x62a04ec1d10315 0x205c0c540a78fbe 0x346470818a815b 0x62a069c8270315)) (q (w 0x1f540c5402f805e 0x3b63c7818a81d7 0x62a07ac7dd0315 0x245c0c540f99222) (w 0x40e192818a81fb 0x62a083c5c30315 0x14c0c54007800e 0x3c6078818a80a7))) (q (q (w 0x62a028c0510315 0x53c0c541098a8a 0x4860cb818a8217 0x62a091c8f90315) (w 0x14640c5412d825a 0x52617a818a8273 0x62a05ec0bd0315 0x140c540198032)) (q (w 0x536145818a800b 0x62a052c0a50315 0xf40c5405580aa 0x38e071818a807b) (w 0x50a018c0310315 0x53e22a8451039e 0xf2408d83a90411 0x19e41db867082a3)))) (q (q (q (w 0xb942284145828a 0x57e16b800e82ab 0x18820b2c4030b49 0x155410441678c0a) (w 0x24dc3f8416d83fe 0xd0402b815e82df 0x1d44358405780ce 0x115404f845080cf)) (q (w 0x35c0358256813f 0x57e142800081af 0x1c620b8c5050001 0x1e4383417980f2) (w 0x5f6108800082f7 0x20bfc29b0001 0xa5c0004181852a 0x62614c8000830f))) (q (q (w 0x69a0c5c15f0409 0xa8c000418f82be 0x65e1488000832b 0x20cec1a90001) (w 0xa4c00040838106 0x68e10980008343 0x20d2c28f0001 0x29c00041a7853a)) (q (w 0x4ee0af813a814f 0x20d4c8c30001 0x1f6c00041ab91da 0xce0198000835f) (w 0x20c1c1830001 0x57c08641b192ae 0x3d607a8000821b 0x20afc67f0001))))) (q (q (q (q (w 0x14c0004107820e 0x6ce2ad800080a7 0x2011c0230001 0x164400041098212) (w 0x4b609680008383 0x20a4c1490001 0x2f400040418082 0x6600c8000817b)) (q (w 0x2002c0050001 0x241c000414d829a 0x601b80008387 0x4ea01bc6510c2d) (w 0x18c045401b8036 0x14f406788c9048e 0x184011408b8ace 0x116438c413b84ee))) (q (q (w 0x1f42eb8138838f 0x4e603c86b880fb 0x5e60cd82cf02f1 0x5e60bc82cf0179) (w 0x19a080c1010dbd 0xa7c37340679262 0x66c34c41cf894e 0x5e60bc819483a3)) (q (w 0xda0eac6e90db5 0x25ba01bc3c3019e 0xfcc20a85a90bb6 0x19e409a41d78bfe) (w 0xb140f0827d06ee 0x5bc3f8801100fa 0x5c031803b07a6 0x14f40d680cf1192)))) (q (q (q (w 0xbdc2f2831107de 0x11dc0ae837a802f 0x334334816301ee 0x4c401f896f0192) (w 0x17fc0eb812f08be 0x6b42d883ef0a7a 0xfe17b85e50622 0x32c1ad841b0219)) (q (w 0x4c41e18621012a 0xc0401880630372 0x1e4251819b008a 0x14f435886fd08b2) (w 0x1161fa85cd07de 0x11420181930885 0x155c08e407d83fe 0xf44111818b060e))) (q (q (w 0xbec25184bd07a6 0x5c08288f30396 0xc4401f80e706ee 0xcb4022807d0bfe) (w 0x17941fa85cd025a 0x6540bc817105ee 0x4742a4818e802f 0x14e420685dd036e)) (q (w 0x74217804300f2 0x14f436d86f90dfa 0x6b42e985b107de 0x760b283f30b2e) (w 0x5e0b88017032a 0x18c28783e90261 0x10d40cd83010062 0x14f437b819502f6))))))))) (q (q (q (q (q (q (q (w 0xfd42e681ad0bee 0xc600b817107de 0x1b740ad86670121 0x13941fa85cd0062) (w 0x1bdc33e870302f2 0x67a00bc171002e 0xb40394031858a 0x44c2048444807f)) (q (w 0xdd41be818b0ab2 0x21d421d84bf01d2 0xfbc2be823d099e 0xfd43ad81ad0bda) (w 0x1c0c38382f70bca 0xfc38586670dee 0x2aa01fc01702e2 0x122c06f80d303fa))) (q (q (w 0x1c0437e86e908b2 0x17941fa875b0db6 0xf32022c07305ee 0x4940b5407d81be) (w 0x26400d40918db2 0x24418483b70086 0x51442f82c500fa 0x165c1f7853d08b2)) (q (w 0xfd42e6875b07e6 0x440d685d30202 0xf5402d401180e6 0x764184842f069e) (w 0x16c401c80110dc6 0x174c08083f30b2e 0x71c0ad4011835a 0xfd42e680110dce)))) (q (q (q (w 0xfc00b8171008a 0x199c0ad86dc8023 0xfd42e680110dee 0x460ca8171007e) (w 0x66c1a18031023d 0x128c03c81b90602 0x6e37e845902ce 0x5407f864f01c5)) (q (w 0x10e41e18415058a 0x5340b480c30362 0x4c0118255119a 0x3d4003803304e6) (w 0xb409d80870372 0x624075836a802b 0x5bc019808300a2 0x4ec0dc80f5000e))) (q (q (w 0x59400d4007805a 0x6b42e983f50b9a 0xc60dc80f48037 0x674047854f008d) (w 0x5c400d40398276 0x38400a80068037 0x5c400d87070dee 0x532008c0170022)) (q (w 0x72000c19d0002 0x56a00ac01102e2 0xfd42e6801788b2 0x5438386f70dba) (w 0x460ca81710022 0x149c09984ef0d25 0x9c19f401587e6 0x6e1c4802100f6))))) (q (q (q (q (w 0x13ba00ec0790df9 0x25f4088402180c6 0x31432a40278bfe 0xfcc2938133002a) (w 0x25bc07f81e6802b 0x17fc1e181311192 0x1ab201fc3f30a4e 0x1ac402e865510b6)) (q (w 0x11605782148087 0x47a028c2cf0d79 0x4b406887f10056 0x16e08a83c88057) (w 0x18c02e811902dd 0x4b407d813108be 0x117c02140738bfe 0x17fc1f985a90a4e))) (q (q (w 0xeb416287f080f3 0xddc01f80cf00c6 0xfcc2d1801d0272 0x4f203dc5ff025a) (w 0x53406a836510de 0x9d415e83a9089a 0x8240a184e10762 0x1ec0ff814f0236)) (q (w 0x66c0ce81a1032e 0x440bc8171025a 0x7fc061815080f7 0xac031803f0786) (w 0x5c40bc801100f6 0x2d41d4811a80f7 0x6d203ec1db0256 0x113415c825105f2)))) (q (q (q (w 0xc9a02cc07d00b2 0x141a03ec01d0252 0x1f40cd808790fe 0xfbc2be803f00c6) (w 0x5e403d80590bfe 0xf1a03dc1710022 0x114226802b0676 0x7fc08d8143030e)) (q (w 0xae1f9852700e6 0x3ec015805900f1 0x5c40bc801100f6 0x70c129402b832a) (w 0x78401780a700c2 0x69c0e4821904b6 0x2ca017c02d02fe 0x23c141801b0172))) (q (q (w 0x57c06e81ff00c2 0x4400f81950206 0xac016814d0106 0x4cc06181a8808b) (w 0x1140b78063011e 0x5c404181a1029a 0xac01683f30a4e 0x190417d8648808b)) (q (w 0xaa4137804d0c7e 0x7f40e180a703c2 0x7c02280050312 0xb4008843f005e) (w 0x17941f7857d02e2 0x16015819505ee 0x1840598231008d 0x30c081815f0036)))))) (q (q (q (q (q (w 0x18c20a816f056e 0x53400e84ef01fe 0x66c0ce80830342 0xc540b8802d0022) (w 0x160158195000a 0x96c13789490099 0x194283401b8392 0x86412d81e104aa)) (q (w 0xbe1f985270392 0xbc0e1821d014d 0x16015802d000a 0x53401c816d02dd) (w 0xac0ca802d0106 0x93419d8054805f 0x13fc27083c9078e 0x12741048215089a))) (q (q (w 0x5b40ff811b0286 0x7ea022c13b032a 0x30202cc053034e 0x52c139888d02aa) (w 0x1ed412c8107027a 0x5bc03181330186 0x6541f98527005a 0x1c017818900b2)) (q (w 0x4ec0b88011008a 0x29a016c02b000a 0x4ec0c4802d018e 0x440228007005e) (w 0x1e015800502e2 0x68c085824904fd 0x654002802f000e 0x187a002c1710056)))) (q (q (q (w 0xd44347400788ce 0x30c052402d80d2 0xbe129825904b6 0x5c40cd80710329) (w 0x36c0dd4045800a 0x96c137804d01ae 0x1ac12781ba809b 0x1342ef81e103a6)) (q (w 0x65405e801b0346 0x141c01083148037 0x86403081e100a6 0x6541f78189005e) (w 0x25c04d80328043 0x74c03581c28067 0x1c019c0330212 0x840fe82d3005a))) (q (q (w 0x1d6c2f2801b03aa 0x1140ca83f505ee 0x14008843f02e2 0x5c37840078056) (w 0x5c42e6807d003a 0x654009832707ea 0x66c0ce8001008e 0x9c2000c02b0276)) (q (w 0xbc12d84fb046e 0x6540c483ef0392 0x4e13f80228023 0x96c12481eb0bbd) (w 0x40ca80110026 0x6002802b000e 0x2002c1e11111 0x142834007830e))))) (q (q (q (q (w 0x4c4061806304aa 0x1c00080fb082a 0xfbc2be83f30a4e 0x600081810056) (w 0xcdc3d8837702e5 0xfcc2d185ff09f2 0xb240478486800b 0x43c0c88005058a)) (q (w 0x1a8a002c00102e2 0x1e18a80510f96 0x25f43ca80bb004d 0x159c003805d003e) (w 0xfbc29385a30afa 0x40c885ff07e6 0x6540028171021e 0x26cc08b8700800b))) (q (q (w 0xfbc2be81c90d3e 0x40b881d100ce 0x182c0e74007800a 0x66c00381710086) (w 0xfd42e683f30b52 0x642834005800a 0x72410c826303c2 0x69c0bf806c800f)) (q (w 0x65400380508023 0x23c1644005800a 0xb22003c2db06be 0x1ab2009c51108f6) (w 0xc000401783ca 0x784179811e8033 0x6cc0298011019e 0x86c0d583c88023)))) (q (q (q (w 0x6640bb85468037 0x140c1808d01f2 0x13c11940058002 0x67407e801309fe) (w 0x43c000800502e2 0x2cc27081848027 0x2dc00ec17d0476 0xf0c061897d009e)) (q (w 0x5c4003801300c6 0x43c07e8047032e 0x1e002819d0002 0xf3400e823909f5) (w 0x67408780fd008e 0x4002819702e2 0x4e00080050ce6 0x10f401480690d49))) (q (q (w 0x10409b86990b8a 0x761f9879700be 0x3bc0a981ed0431 0x97c00e820100de) (w 0x51c01d82450622 0xf0c2d485670bca 0xbdc00b803d082a 0x17fc07283f307de)) (q (w 0x11fc24b800f036a 0x5c4049821f0336 0x2840618007032e 0x43c07e804709c2) (w 0x19cc002819d0002 0x5f400980a10476 0x43c07e8047032e 0x5a4002819d0002))))))) (q (q (q (q (q (w 0xfbc2d38016801f 0x23f423d82328027 0x96c02780130bfe 0x5c40418169001e) (w 0x674000810f01fa 0x18f2007c007000a 0x19c22d8693050e 0x7441e185270b2e)) (q (w 0x7603b801387e6 0x4e00e80150025 0x11c27d82390112 0x5c40ce810f01fa) (w 0x560318001000a 0x20c00a80d90025 0x4a00ac06302e2 0x18c0428015009e))) (q (q (w 0x121c28887ef058a 0x20c0b88007001e 0x4002810f029a 0x174c2574007833a) (w 0x120424481e1035a 0x43c003809d001f 0x3c09140078002 0x1c08780010102)) (q (w 0x1fc0ab4007830e 0x1bac2c2400f815a 0x6bc008800f07ce 0x60c00185ff0242) (w 0x3e0008171000e 0xaec009c22709f5 0x60c09080110312 0x7611a83b2802b)))) (q (q (q (w 0x740c4822b0765 0x1e0200ec4e1084a 0x15c270801d10f2 0x1fc08f801503f6) (w 0x3c0b08159014e 0x48400185ff031a 0x1c00080050306 0x86c1e7400382e2)) (q (w 0x340d381890356 0x185a007c2db039a 0x22c2e986b30c0a 0x1aca00ac3ef035a) (w 0xf0c067896f0016 0x49c34b836d00c6 0xc400a81e1037e 0x484008818903fa))) (q (q (w 0x74a005c5ff021e 0x25f409381bf0cb2 0x2c00f805d0092 0x440c481fd0146) (w 0x43c09085f9001a 0x4002800f0bfe 0xc0048171000e 0x141c03180368017)) (q (w 0x1fc423d852a801f 0x3cc4be4011823e 0x28c00880630786 0x6f409f81890356) (w 0xc4004800f03c2 0x48400680190bfe 0x40028007021e 0x56031803e801f))))) (q (q (q (q (w 0x54008401d8a0e 0x64007801d03c2 0x17e40068031006a 0x14005810f0242) (w 0x240b880070002 0x8bc242400b8006 0x2c0be8189001f 0xe00380050006)) (q (w 0x2e0d7821d00a5 0x159c008c1c5002d 0x17fc3f7816907de 0x6ac0fe821b0792) (w 0x2c00681a70312 0x1c000810f0242 0x622005c00302e2 0x2c02540158036))) (q (q (w 0x4540ba401782e2 0x55c056807500c6 0x96c33940198542 0x6f40e982a511fa) (w 0x48400c8009001a 0xfbc2be8001021e 0x1c00b8015000a 0x26005800302e2)) (q (w 0x62402581bd0039 0x2c00487ef00da 0x43c090800302e2 0x42005c0070002) (w 0x1fbc0b4800b03fa 0xfbc00485670bfe 0xc0b88001021e 0x62411680128007)))) (q (q (q (w 0x1c0028003001e 0x4c403180868007 0xfbc2be83f30a4e 0xe003800301f6) (w 0x20408f81830049 0x65400080070006 0xb8c02d81408007 0x69408581bf017e)) (q (w 0x52412c81c10066 0x22dc05480f104f2 0x74c08780ed02e2 0x9cc02a8039032a) (w 0x4002808d0046 0x30c32d40078006 0x74c0f08063000e 0x8c13980550072))) (q (q (w 0xc0008005011a 0x149404f85c4800f 0x964019810b027a 0x1c1ed80c30292) (w 0x65408780ed0912 0x784031827904b6 0x9cc02a803903a6 0x404680050046)) (q (w 0x18c05840078006 0xe40e981e104b6 0x9cc02a800701f6 0xc04680050046) (w 0x45d0002 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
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
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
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
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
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
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h15 h16 h30 h31 h32 h53 h55 h56 h59 h61 h62 h79 h95 h96 h97 h108 h117 h123 h125 h126
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u54 := (R u62 (R u56 (R u53 Z2755 53) 56) 62)
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u125 Z3248 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u64 := (R u63 (R u62 (R u56 Z3266 56) 62) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2461054 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1242,Z2331,Z3879⟩,⟨Z345,(R Z1442 u96 96),(R (R Z2642 u119 119) u123 123),Z4002⟩,⟨Z628,Z1852,(R u127 (R u125 Z3162 125) 127),Z4131⟩,⟨Z964,Z2088,Z3632,Z964⟩⟩,⟨⟨(R u65 Z125 65),(R u18 Z1290 18),Z2368,Z3908⟩,⟨(R u65 Z434 65),(R (R Z1552 u96 96) u126 126),(R u53 Z2719 53),Z4027⟩,⟨Z719,(R u34 Z1916 34),Z3328,Z719⟩,⟨(R u53 Z1038 53),(R u34 Z2122 34),Z3719,(R u53 Z1038 53)⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z1363 u31 31) u59 59),Z2446,Z3930⟩,⟨(R Z511 u66 66),(R u98 Z1742 98),(R (R Z2935 u59 59) u61 61),Z4054⟩,⟨(R (R Z828 u79 79) u96 96),(R (R Z2009 u111 111) u119 119),Z3491,(R (R Z828 u79 79) u96 96)⟩,⟨(R u82 Z1119 82),(R Z2195 u59 59),Z3789,(R u82 Z1119 82)⟩⟩,⟨⟨(R Z296 u66 66),(R u32 Z1400 32),Z2541,Z3958⟩,⟨(R Z559 u79 79),Z1792,Z3007,Z4107⟩,⟨(R u82 Z910 82),Z2042,Z3574,(R u82 Z910 82)⟩,⟨Z1182,Z2242,Z3833,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1260,(R u62 Z2337 62),Z3883⟩,⟨Z384,(R (R (R Z1469 u30 30) u31 31) u61 61),Z2647,Z4011⟩,⟨(R u15 Z633 15),(R u53 Z1866 53),(R (R u62 (R (R Z3198 u54 54) u61 61) 62) u64 64),Z4138⟩,⟨(R u18 Z981 18),Z2094,Z3642,(R u18 Z981 18)⟩⟩,⟨⟨(R u65 Z129 65),(R u82 Z1319 82),(R Z2380 u126 126),Z3912⟩,⟨(R u65 Z446 65),(R (R u32 (R (R Z1631 u16 16) u31 31) 32) u64 64),(R (R (R u53 Z2726 53) u55 55) u61 61),Z4034⟩,⟨(R u15 Z735 15),(R u98 Z1942 98),Z3339,(R u15 Z735 15)⟩,⟨Z1051,(R u98 Z2151 98),Z3739,Z1051⟩⟩,⟨⟨(R u65 Z227 65),Z1369,(R (R Z2460 u16 16) u64 64),Z3934⟩,⟨(R u15 Z525 15),Z1752,(R u125 Z2957 125),Z4058⟩,⟨(R u18 (R u1 Z840 1) 18),(R u56 Z2014 56),Z3498,(R u18 (R u1 Z840 1) 18)⟩,⟨(R (R Z1151 u31 31) u55 55),(R (R (R Z2219 u108 108) u111 111) u123 123),Z3803,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨(R u15 Z309 15),(R u32 Z1407 32),(R u98 (R u82 Z2577 82) 98),Z3983⟩,⟨(R Z564 u79 79),Z1799,Z3087,Z4114⟩,⟨Z917,Z2055,Z3589,Z917⟩,⟨(R u56 (R u32 Z1191 32) 56),Z2285,Z3849,(R u56 (R u32 Z1191 32) 56)⟩⟩⟩,⟨⟨⟨Z88,Z1267,(R u62 Z2343 62),Z3895⟩,⟨Z403,(R u125 Z1482 125),Z2655,Z4017⟩,⟨Z652,Z1874,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z4148⟩,⟨(R u82 Z1000 82),Z2106,Z3680,(R u82 Z1000 82)⟩⟩,⟨⟨Z185,(R u82 Z1328 82),(R u63 (R u15 Z2392 15) 63),Z3920⟩,⟨(R u65 Z452 65),(R u34 (R u1 Z1669 1) 34),(R (R u56 (R (R Z2883 u54 54) u55 55) 56) u64 64),Z4040⟩,⟨(R (R (R u15 Z748 15) u16 16) u31 31),(R Z1979 u55 55),Z3445,(R (R (R u15 Z748 15) u16 16) u31 31)⟩,⟨(R Z1072 u117 117),(R u98 Z2163 98),Z3758,(R Z1072 u117 117)⟩⟩,⟨⟨(R u65 Z237 65),(R Z1388 u95 95),(R (R (R Z2484 u108 108) u111 111) u128 128),Z3942⟩,⟨Z536,Z1769,(R u62 Z2971 62),Z4083⟩,⟨(R u82 (R u65 Z866 65) 82),(R u56 Z2021 56),Z3536,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1156,Z2224,Z3823,Z1156⟩⟩,⟨⟨(R u15 Z320 15),Z1423,(R (R Z2615 u55 55) u59 59),Z3993⟩,⟨Z608,(R u34 Z1810 34),(R (R Z3094 u59 59) u64 64),Z4118⟩,⟨Z948,Z2065,Z3596,Z948⟩,⟨(R u56 (R u32 Z1200 32) 56),(R Z2302 u61 61),Z3861,(R u56 (R u32 Z1200 32) 56)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1282,Z2356,Z3902⟩,⟨(R u1 Z421 1),(R Z1494 u95 95),Z2682,Z4023⟩,⟨(R Z666 u79 79),(R (R Z1901 u97 97) u117 117),Z3321,Z4156⟩,⟨(R u82 Z1011 82),(R Z2115 u97 97),Z3697,(R u82 Z1011 82)⟩⟩,⟨⟨Z194,(R u82 Z1334 82),(R u63 Z2399 63),Z3924⟩,⟨Z491,(R u98 Z1736 98),Z2921,Z4044⟩,⟨Z818,Z1985,Z3464,Z818⟩,⟨(R u82 Z1103 82),Z2179,Z3774,(R u82 Z1103 82)⟩⟩,⟨⟨Z275,(R (R Z1393 u95 95) u123 123),(R u53 Z2499 53),Z3949⟩,⟨Z547,Z1780,Z2989,Z4103⟩,⟨(R u82 Z903 82),(R u56 Z2030 56),Z3559,(R u82 Z903 82)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2233,Z3829,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z332,Z1430,Z2623,Z3997⟩,⟨(R Z616 u108 108),(R u98 Z1828 98),(R (R Z3119 u123 123) u128 128),Z4125⟩,⟨Z960,Z2077,Z3617,Z960⟩,⟨(R (R Z1230 u96 96) u120 120),(R u125 Z2319 125),Z3874,(R (R Z1230 u96 96) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1248,(R u62 Z2332 62),Z3880⟩,⟨(R Z347 u79 79),(R Z1446 u96 96),(R Z2644 u123 123),Z4004⟩,⟨(R u15 Z630 15),Z1854,(R u127 (R u125 Z3163 125) 127),Z4133⟩,⟨Z966,Z2089,Z3637,Z966⟩⟩,⟨⟨(R u65 Z126 65),(R u18 Z1297 18),Z2370,Z3909⟩,⟨(R u65 Z440 65),(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64),(R (R (R (R u53 Z2721 53) u54 54) u55 55) u61 61),Z4028⟩,⟨Z720,(R u98 Z1932 98),Z3333,Z720⟩,⟨(R u53 Z1039 53),(R u34 Z2128 34),Z3722,(R u53 Z1039 53)⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z1364 u31 31) u59 59),(R Z2456 u64 64),Z3931⟩,⟨Z512,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2938 u59 59) u61 61),Z4055⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z2010 u111 111) u119 119),Z3493,(R u18 (R u1 Z833 1) 18)⟩,⟨Z1129,(R Z2196 u59 59),Z3799,Z1129⟩⟩,⟨⟨Z300,(R u32 Z1401 32),(R u34 (R u18 Z2551 18) 34),Z3959⟩,⟨(R Z560 u79 79),(R Z1794 u97 97),(R Z3016 u126 126),Z4108⟩,⟨(R u82 Z912 82),Z2044,Z3575,(R u82 Z912 82)⟩,⟨(R u32 Z1184 32),Z2276,Z3835,(R u32 Z1184 32)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1262,(R u62 Z2339 62),Z3884⟩,⟨Z399,(R (R (R Z1470 u30 30) u31 31) u61 61),(R u56 Z2652 56),Z4012⟩,⟨(R u15 Z634 15),Z1867,(R (R u62 (R (R (R Z3199 u30 30) u54 54) u61 61) 62) u64 64),Z4139⟩,⟨(R u18 Z983 18),Z2096,Z3651,(R u18 Z983 18)⟩⟩,⟨⟨(R u65 Z130 65),(R u82 Z1322 82),(R u63 Z2385 63),Z3915⟩,⟨(R u65 Z447 65),(R u34 (R u1 Z1663 1) 34),(R u56 Z2878 56),Z4036⟩,⟨(R u15 Z737 15),(R u98 Z1949 98),Z3341,(R u15 Z737 15)⟩,⟨Z1052,(R u98 Z2152 98),Z3741,Z1052⟩⟩,⟨⟨(R u65 Z231 65),Z1370,Z2476,Z3937⟩,⟨(R u15 Z529 15),Z1763,(R Z2962 u123 123),Z4059⟩,⟨(R u82 (R u65 Z859 65) 82),Z2016,Z3517,(R u82 (R u65 Z859 65) 82)⟩,⟨(R (R Z1153 u31 31) u55 55),(R (R Z2220 u108 108) u123 123),Z3805,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨(R u15 Z315 15),(R u32 Z1411 32),(R u98 (R u82 Z2583 82) 98),Z3984⟩,⟨Z565,(R u34 Z1800 34),Z3091,Z4115⟩,⟨Z935,(R Z2060 u120 120),Z3591,Z935⟩,⟨(R u56 Z1192 56),(R Z2297 u61 61),Z3854,(R u56 Z1192 56)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1273,Z2344,Z3899⟩,⟨Z406,(R u125 Z1491 125),Z2656,Z4018⟩,⟨Z653,Z1880,Z3317,Z4149⟩,⟨(R u82 Z1007 82),Z2109,Z3682,(R u82 Z1007 82)⟩⟩,⟨⟨(R Z188 u66 66),(R u82 Z1329 82),(R u63 Z2394 63),Z3921⟩,⟨Z455,(R u34 Z1719 34),(R (R u56 (R Z2884 u55 55) 56) u64 64),Z4041⟩,⟨(R (R (R u15 Z749 15) u16 16) u31 31),(R Z1982 u55 55),Z3460,(R (R (R u15 Z749 15) u16 16) u31 31)⟩,⟨(R Z1074 u117 117),(R Z2166 u108 108),Z3762,(R Z1074 u117 117)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1389 u95 95) u123 123),(R (R Z2485 u111 111) u128 128),Z3943⟩,⟨Z541,Z1770,(R u62 Z2972 62),Z4088⟩,⟨(R u18 (R Z900 u2 2) 18),(R u56 Z2025 56),Z3540,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1158,Z2228,Z3826,Z1158⟩⟩,⟨⟨Z323,Z1424,(R (R Z2616 u55 55) u59 59),Z3994⟩,⟨(R Z613 u108 108),(R u34 Z1811 34),(R (R Z3096 u59 59) u64 64),Z4121⟩,⟨Z950,Z2067,Z3613,Z950⟩,⟨(R u56 (R u32 Z1202 32) 56),Z2307,Z3866,(R u56 (R u32 Z1202 32) 56)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1285,Z2357,Z3904⟩,⟨(R u1 Z423 1),Z1532,Z2693,Z4024⟩,⟨(R Z667 u79 79),(R (R Z1903 u97 97) u117 117),Z3323,Z4165⟩,⟨Z1023,(R Z2116 u97 97),Z3703,Z1023⟩⟩,⟨⟨(R u1 Z205 1),Z1337,(R u63 (R u15 Z2401 15) 63),Z3926⟩,⟨Z498,(R u98 Z1737 98),Z2922,Z4047⟩,⟨Z821,Z1991,Z3465,Z821⟩,⟨(R u82 Z1107 82),Z2185,Z3784,(R u82 Z1107 82)⟩⟩,⟨⟨Z277,Z1394,Z2512,Z3951⟩,⟨Z548,Z1789,Z2994,Z4104⟩,⟨(R u82 Z906 82),(R u56 Z2031 56),Z3560,(R u82 Z906 82)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2235,Z3830,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨Z333,Z1436,Z2630,Z3998⟩,⟨Z618,(R u98 Z1829 98),(R (R (R Z3120 u108 108) u123 123) u128 128),Z4126⟩,⟨Z961,Z2080,Z3618,Z961⟩,⟨(R (R Z1234 u96 96) u120 120),(R Z2324 u111 111),Z3875,(R (R Z1234 u96 96) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1256,Z2333,Z3881⟩,⟨(R Z348 u79 79),Z1447,(R (R Z2645 u119 119) u123 123),Z4005⟩,⟨(R u15 Z631 15),(R u53 Z1855 53),(R u127 (R u125 Z3166 125) 127),Z4134⟩,⟨Z967,Z2091,Z3639,Z967⟩⟩,⟨⟨(R u65 Z127 65),(R u18 Z1303 18),(R Z2378 u126 126),Z3910⟩,⟨(R u65 Z441 65),(R (R u32 (R (R (R Z1629 u16 16) u30 30) u31 31) 32) u64 64),(R (R (R (R u53 Z2722 53) u54 54) u55 55) u61 61),Z4031⟩,⟨Z721,(R u98 Z1936 98),Z3335,Z721⟩,⟨(R u53 Z1043 53),(R u34 Z2134 34),Z3733,(R u53 Z1043 53)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z1366 u31 31) u59 59),(R (R Z2458 u16 16) u64 64),Z3932⟩,⟨(R u15 Z518 15),Z1746,(R u125 Z2944 125),Z4056⟩,⟨(R u18 (R u1 Z836 1) 18),Z2011,Z3495,(R u18 (R u1 Z836 1) 18)⟩,⟨Z1132,Z2211,Z3800,Z1132⟩⟩,⟨⟨(R u15 Z305 15),Z1404,(R u34 (R u18 Z2557 18) 34),Z3981⟩,⟨(R Z561 u79 79),(R Z1795 u97 97),Z3071,Z4111⟩,⟨(R u82 Z914 82),Z2046,Z3577,(R u82 Z914 82)⟩,⟨(R u32 Z1187 32),Z2281,Z3837,(R u32 Z1187 32)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1264,(R u62 Z2341 62),Z3885⟩,⟨Z401,(R (R (R Z1471 u30 30) u31 31) u61 61),(R u56 Z2653 56),Z4013⟩,⟨Z643,(R u53 Z1868 53),(R (R u62 (R (R Z3200 u30 30) u61 61) 62) u64 64),Z4142⟩,⟨(R u82 Z997 82),Z2102,Z3661,(R u82 Z997 82)⟩⟩,⟨⟨Z139,(R u82 Z1323 82),(R u63 Z2388 63),Z3916⟩,⟨(R u65 Z449 65),(R u34 (R u1 Z1666 1) 34),(R (R u56 (R (R Z2880 u54 54) u55 55) 56) u64 64),Z4038⟩,⟨(R (R (R u15 Z745 15) u16 16) u31 31),Z1958,Z3385,(R (R (R u15 Z745 15) u16 16) u31 31)⟩,⟨Z1057,(R u98 Z2160 98),Z3749,Z1057⟩⟩,⟨⟨(R u65 Z232 65),Z1375,(R (R (R Z2482 u108 108) u111 111) u128 128),Z3938⟩,⟨(R u15 Z530 15),Z1764,Z2965,Z4062⟩,⟨(R u82 (R u65 Z862 65) 82),(R u56 Z2017 56),Z3524,(R u82 (R u65 Z862 65) 82)⟩,⟨(R (R Z1154 u31 31) u55 55),(R (R (R Z2221 u108 108) u111 111) u123 123),Z3806,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨(R u15 Z317 15),(R u32 Z1412 32),(R u98 (R u82 Z2587 82) 98),Z3985⟩,⟨Z594,(R u34 Z1801 34),(R (R Z3092 u59 59) u64 64),Z4116⟩,⟨Z937,(R Z2063 u120 120),Z3594,Z937⟩,⟨(R u56 (R u32 Z1197 32) 56),(R Z2299 u61 61),Z3858,(R u56 (R u32 Z1197 32) 56)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1274,(R u62 Z2345 62),Z3900⟩,⟨(R u1 Z417 1),(R u125 Z1492 125),Z2671,Z4020⟩,⟨Z663,Z1882,Z3318,Z4150⟩,⟨(R u82 Z1008 82),(R Z2111 u97 97),Z3684,(R u82 Z1008 82)⟩⟩,⟨⟨(R Z190 u66 66),(R u82 Z1331 82),(R u63 Z2396 63),Z3922⟩,⟨Z486,(R u34 (R Z1729 u2 2) 34),Z2912,Z4042⟩,⟨Z814,(R Z1983 u55 55),Z3462,Z814⟩,⟨Z1076,Z2170,Z3763,Z1076⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1390 u95 95) u123 123),(R (R (R Z2486 u108 108) u111 111) u128 128),Z3944⟩,⟨Z542,Z1777,(R u62 Z2977 62),Z4097⟩,⟨(R u82 Z901 82),(R u56 Z2027 56),Z3543,(R u82 Z901 82)⟩,⟨Z1167,Z2229,Z3827,Z1167⟩⟩,⟨⟨Z329,Z1428,(R (R Z2619 u55 55) u59 59),Z3995⟩,⟨(R Z614 u108 108),(R u34 Z1813 34),Z3112,Z4122⟩,⟨Z951,Z2070,Z3614,Z951⟩,⟨Z1211,(R u125 Z2308 125),Z3868,Z1211⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1286,Z2359,Z3906⟩,⟨(R u1 Z424 1),Z1534,(R Z2696 u120 120),Z4025⟩,⟨(R Z668 u79 79),(R u34 Z1906 34),Z3325,(R Z668 u79 79)⟩,⟨(R u53 Z1027 53),Z2117,Z3706,(R u53 Z1027 53)⟩⟩,⟨⟨(R u1 Z206 1),Z1341,(R u63 (R u15 Z2402 15) 63),Z3928⟩,⟨(R Z506 u66 66),(R u98 Z1739 98),(R (R Z2933 u59 59) u61 61),Z4048⟩,⟨(R (R Z824 u79 79) u96 96),(R (R Z2005 u111 111) u119 119),Z3467,(R (R Z824 u79 79) u96 96)⟩,⟨(R u82 Z1113 82),(R Z2191 u59 59),Z3786,(R u82 Z1113 82)⟩⟩,⟨⟨Z281,(R u32 Z1395 32),(R (R Z2537 u97 97) u117 117),Z3952⟩,⟨Z554,Z1790,Z2995,Z4105⟩,⟨(R u82 Z907 82),Z2039,Z3561,(R u82 Z907 82)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2240,Z3831,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨Z336,Z1440,Z2636,Z3999⟩,⟨(R u15 Z621 15),(R u98 Z1837 98),(R (R Z3121 u108 108) u123 123),Z4127⟩,⟨Z962,Z2083,Z3619,Z962⟩,⟨Z1235,Z2329,Z3876,Z1235⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1259,(R u62 Z2335 62),Z3882⟩,⟨Z353,Z1464,(R (R Z2646 u119 119) u123 123),Z4006⟩,⟨(R u15 Z632 15),(R u53 Z1860 53),(R (R u125 (R Z3175 u117 117) 125) u126 126),Z4135⟩,⟨Z969,Z2093,Z3641,Z969⟩⟩,⟨⟨(R u65 Z128 65),(R u82 Z1316 82),(R Z2379 u126 126),Z3911⟩,⟨(R u65 Z443 65),(R (R u32 (R (R (R Z1630 u16 16) u30 30) u31 31) 32) u64 64),(R (R (R (R u53 Z2724 53) u54 54) u55 55) u61 61),Z4032⟩,⟨Z722,(R u98 Z1938 98),Z3337,Z722⟩,⟨Z1044,(R u98 Z2148 98),Z3735,Z1044⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z1367 u31 31) u59 59),(R (R Z2459 u16 16) u64 64),Z3933⟩,⟨(R u15 Z519 15),Z1751,(R u125 Z2955 125),Z4057⟩,⟨(R u18 (R u1 Z838 1) 18),Z2013,Z3496,(R u18 (R u1 Z838 1) 18)⟩,⟨Z1135,(R (R (R Z2217 u108 108) u111 111) u123 123),Z3801,Z1135⟩⟩,⟨⟨(R u15 Z308 15),(R u32 Z1406 32),(R u34 (R u18 Z2561 18) 34),Z3982⟩,⟨(R Z563 u79 79),(R Z1796 u97 97),Z3085,Z4112⟩,⟨(R u82 (R Z916 u66 66) 82),Z2052,Z3579,(R u82 (R Z916 u66 66) 82)⟩,⟨(R u32 Z1190 32),Z2283,Z3848,(R u32 Z1190 32)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1265,Z2342,Z3886⟩,⟨Z402,(R u125 Z1480 125),(R u56 Z2654 56),Z4014⟩,⟨Z650,(R u53 Z1872 53),(R (R u62 (R (R (R Z3201 u30 30) u54 54) u61 61) 62) u64 64),Z4147⟩,⟨(R u82 Z998 82),Z2103,Z3670,(R u82 Z998 82)⟩⟩,⟨⟨Z172,(R u82 Z1325 82),(R u63 Z2390 63),Z3918⟩,⟨(R u65 Z450 65),(R u34 (R u1 Z1668 1) 34),(R (R u56 (R (R Z2881 u54 54) u55 55) 56) u64 64),Z4039⟩,⟨(R (R (R u15 Z747 15) u16 16) u31 31),Z1962,Z3424,(R (R (R u15 Z747 15) u16 16) u31 31)⟩,⟨Z1063,(R u98 Z2161 98),Z3756,Z1063⟩⟩,⟨⟨(R u65 Z233 65),Z1381,(R (R Z2483 u108 108) u111 111),Z3941⟩,⟨(R u15 Z531 15),Z1765,(R u62 Z2966 62),Z4063⟩,⟨(R u82 (R u65 Z864 65) 82),(R u56 Z2019 56),Z3525,(R u82 (R u65 Z864 65) 82)⟩,⟨(R (R Z1155 u31 31) u55 55),(R (R Z2222 u111 111) u123 123),Z3809,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨(R u15 Z318 15),(R u32 Z1413 32),Z2594,Z3986⟩,⟨Z597,(R u34 Z1802 34),(R (R Z3093 u59 59) u64 64),Z4117⟩,⟨Z938,Z2064,Z3595,Z938⟩,⟨(R u32 Z1199 32),(R Z2300 u61 61),Z3860,(R u32 Z1199 32)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1277,Z2351,Z3901⟩,⟨(R u1 Z420 1),(R u125 Z1493 125),Z2681,Z4022⟩,⟨(R Z665 u79 79),Z1893,Z3319,Z4155⟩,⟨(R u82 Z1009 82),(R Z2112 u97 97),Z3686,(R u82 Z1009 82)⟩⟩,⟨⟨(R Z191 u66 66),(R u82 Z1332 82),(R u63 (R u15 Z2398 15) 63),Z3923⟩,⟨Z488,(R u98 Z1735 98),Z2920,Z4043⟩,⟨Z816,(R Z1984 u55 55),Z3463,Z816⟩,⟨(R u18 Z1077 18),Z2174,Z3773,(R u18 Z1077 18)⟩⟩,⟨⟨Z244,(R (R Z1392 u95 95) u123 123),Z2488,Z3945⟩,⟨Z546,Z1778,(R u62 Z2978 62),Z4099⟩,⟨(R u82 Z902 82),(R u56 Z2028 56),Z3553,(R u82 Z902 82)⟩,⟨(R Z1176 u95 95),Z2230,Z3828,(R Z1176 u95 95)⟩⟩,⟨⟨Z330,Z1429,(R (R Z2620 u55 55) u59 59),Z3996⟩,⟨(R Z615 u108 108),(R u98 Z1826 98),(R (R (R Z3118 u108 108) u123 123) u128 128),Z4124⟩,⟨Z952,Z2076,Z3615,Z952⟩,⟨Z1214,(R u125 Z2310 125),Z3873,Z1214⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1288,Z2362,Z3907⟩,⟨(R u1 Z426 1),(R (R Z1548 u96 96) u126 126),(R Z2699 u120 120),Z4026⟩,⟨Z718,(R u34 Z1910 34),Z3327,Z718⟩,⟨(R u53 Z1032 53),(R u34 Z2119 34),Z3718,(R u53 Z1032 53)⟩⟩,⟨⟨(R u1 Z207 1),Z1344,Z2435,Z3929⟩,⟨(R Z509 u66 66),(R u98 Z1740 98),(R (R Z2934 u59 59) u61 61),Z4053⟩,⟨(R (R Z827 u79 79) u96 96),(R (R Z2008 u111 111) u119 119),Z3488,(R (R Z827 u79 79) u96 96)⟩,⟨(R u82 Z1114 82),(R Z2193 u59 59),Z3787,(R u82 Z1114 82)⟩⟩,⟨⟨Z288,(R u32 Z1399 32),(R (R Z2539 u97 97) u117 117),Z3954⟩,⟨Z558,Z1791,Z3001,Z4106⟩,⟨(R u82 Z909 82),Z2041,Z3572,(R u82 Z909 82)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2241,Z3832,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z342,(R Z1441 u96 96),(R (R Z2641 u119 119) u123 123),Z4000⟩,⟨(R u15 Z622 15),(R Z1850 u108 108),(R (R (R Z3122 u108 108) u123 123) u128 128),Z4130⟩,⟨Z963,Z2086,Z3620,Z963⟩,⟨Z1236,Z2330,Z3877,Z1236⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
