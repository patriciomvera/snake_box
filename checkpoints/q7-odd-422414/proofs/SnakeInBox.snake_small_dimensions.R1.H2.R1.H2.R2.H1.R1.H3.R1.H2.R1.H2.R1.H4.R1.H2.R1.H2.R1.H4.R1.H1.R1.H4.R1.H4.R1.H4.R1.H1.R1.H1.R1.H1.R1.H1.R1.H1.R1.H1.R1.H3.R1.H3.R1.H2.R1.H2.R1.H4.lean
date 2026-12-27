import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def s2576581 : Store4 := (node (node (node (node (node (lf 141841429446666) (lf 102816283967642) (lf 108807456308923179341512744) (lf 10939924496)) (node (lf 954862087519248530) (lf 6107521035) (lf 2007157) (lf 15033720928)) (node (lf 1324114368224616482) (lf 6241820755) (lf 3277077) (lf 1876163)) (node (lf 106114751783057) (lf 6510321741) (lf 3359063) (lf 106114751783057))) (node (node (lf 110510650499207) (lf 12953526449) (lf 15906726059) (lf 10470227996)) (node (lf 120407060603027) (lf 7315496973) (lf 66528306077753) (lf 13087653934)) (node (lf 58827831894059) (lf 680007) (lf 3211559) (lf 131956025983066)) (node (lf 133602945163411) (lf 12987084341976316444752) (lf 3539297) (lf 133602945163411))) (node (node (lf 95117487743115) (lf 1745091) (lf 1974503) (lf 16241590386)) (node (lf 8117288054694580748428) (lf 6510223437) (lf 7852630109) (lf 1491045)) (node (lf 7315267629) (lf 136903761928345) (lf 3326259) (lf 16241279077)) (node (lf 1482901) (lf 106994141370980030466244642) (lf 3285391) (lf 1482901))) (node (node (lf 44533509398543) (lf 7047028807) (lf 16175145137) (lf 131951865233436)) (node (lf 811043) (lf 123709085524113) (lf 3162371) (lf 133053390143546)) (node (lf 35737416622125) (lf 120960977617050) (lf 3260741) (lf 35737416622125)) (node (lf 106115288719513) (lf 57731273252903) (lf 3187075) (lf 106115288719513)))) (node (node (node (lf 1597575) (lf 12550840477) (lf 136904835915977) (lf 105562780467216)) (node (lf 972878684850651272) (lf 129207314784459) (lf 7852679253) (lf 15704342563)) (node (lf 1035923583015338118) (lf 7852433429) (lf 3359007) (lf 15705071722)) (node (lf 132504104607889) (lf 6241755165) (lf 3359067) (lf 132504104607889))) (node (node (lf 1138699) (lf 106115221553312) (lf 7584194667) (lf 1491096)) (node (lf 120409073868947) (lf 13758980237) (lf 13872528070710125068344) (lf 15369355310)) (node (lf 90068884478223274941366282) (lf 8120901717) (lf 3162411) (lf 15369764960)) (node (lf 8929043885775664726162) (lf 123709890961617) (lf 3342691) (lf 8929043885775664726162))) (node (node (lf 112711552966797) (lf 1745101) (lf 1892527) (lf 95667980976156)) (node (lf 106113677893785) (lf 7584096337) (lf 208915800096860) (lf 16107618416)) (node (lf 1417357) (lf 1117012018828214424) (lf 3391803) (lf 128658296356966)) (node (lf 101167352135846) (lf 1876069) (lf 3457393) (lf 101167352135846))) (node (node (lf 7674638247921714299016) (lf 99135754527527676485877768) (lf 1990771) (lf 11678277678)) (node (lf 1859747) (lf 1728595) (lf 3260675) (lf 123158187999296)) (node (lf 62125695688745) (lf 1810525) (lf 3162443) (lf 62125695688745)) (node (lf 136901614280857) (lf 1612345298024710182) (lf 3416479) (lf 136901614280857)))) (node (node (node (lf 1335443) (lf 105565599989932) (lf 1925227) (lf 123154966773776)) (node (lf 3959660571) (lf 1679437) (lf 112434528969722038816768052) (lf 16241279011)) (node (lf 2751782921) (lf 14832836821) (lf 3522847) (lf 16241942642)) (node (lf 1378133375302656034) (lf 123709890977949) (lf 3244381) (lf 1378133375302656034))) (node (node (lf 5033287691) (lf 680003) (lf 7584194605) (lf 1597592)) (node (lf 981886983818403986) (lf 8707854109071898132620) (lf 136904835801273) (lf 133052584837166)) (node (lf 102816082649227) (lf 66526963769429) (lf 3408175) (lf 133055940280416)) (node (lf 7852171315) (lf 123709823844512) (lf 3506535) (lf 7852171315))) (node (node (lf 3154255887) (lf 1630279) (lf 62129722499121) (lf 10469531676)) (node (lf 123708011454621) (lf 53331750395921) (lf 1056865) (lf 13087752250)) (node (lf 26941189349391) (lf 51133398278219) (lf 3375425) (lf 131957099724906)) (node (lf 1515577) (lf 958565) (lf 3391859) (lf 1515577))) (node (node (lf 12013756563) (lf 15638143177) (lf 1666395641519685682) (lf 12483584058)) (node (lf 1482915) (lf 7718264915) (lf 3482023) (lf 128655746220096)) (node (lf 62126769446957) (lf 53332555816989) (lf 3408207) (lf 62126769446957)) (node (lf 1531963) (lf 1908841) (lf 3408255) (lf 1531963)))) (node (node (node (lf 11208302727) (lf 175926222979120) (lf 1630362445917274154) (lf 128652524994576)) (node (lf 6107127819) (lf 6241787981) (lf 1103514964915290292) (lf 12215238702)) (node (lf 7046897705) (lf 16443416725) (lf 3260709) (lf 14630559834)) (node (lf 133602945179827) (lf 123709890863261) (lf 3408225) (lf 133602945179827))) (node (node (lf 13624369291) (lf 1859779) (lf 130307900154029) (lf 1876120)) (node (lf 1279072873654468620) (lf 183623811153934) (lf 136904768684216) (lf 1491011)) (node (lf 1417261) (lf 136903762026649) (lf 3211569) (lf 15704342629)) (node (lf 12148170901) (lf 1859683) (lf 3342697) (lf 12148170901))) (node (node (lf 96216999387275) (lf 843847) (lf 13577380161132188794928) (lf 10469810204)) (node (lf 123708011454609) (lf 132506252353741) (lf 8658034753) (lf 15369453626)) (node (lf 1360112928808026126) (lf 1558296054712582170) (lf 3547567) (lf 136355548954736)) (node (lf 1405189058262892584) (lf 2007269) (lf 3252619) (lf 1405189058262892584))) (node (node (lf 151738242203669) (lf 1663051) (lf 134156727894226) (lf 1597603)) (node (lf 125356406571170) (lf 133605361344659) (lf 3178765) (lf 14631329882)) (node (lf 91882494582086001678942224) (lf 51133398229021) (lf 3539279) (lf 91882494582086001678942224)) (node (lf 1414162721943142426) (lf 66527500755017) (lf 3539327) (lf 1414162721943142426))))) (node (node (node (node (lf 1138823) (lf 12953542837) (lf 108807751456828358694338600) (lf 95667175669776)) (node (lf 119307280490633) (lf 7181262859) (lf 8121131123) (lf 1876003)) (node (lf 100617059360903) (lf 6241853525) (lf 3244315) (lf 15435874371)) (node (lf 132504104607919) (lf 53332555702301) (lf 3424599) (lf 132504104607919))) (node (node (lf 110511187435657) (lf 12953526433) (lf 15772442827) (lf 1245219)) (node (lf 102814874558603) (lf 14027432139) (lf 66528305946681) (lf 119858445107246)) (node (lf 58827026554891) (lf 188022394601542) (lf 3260711) (lf 133055537627226)) (node (lf 133603213598867) (lf 1585337444088905816) (lf 3162467) (lf 133603213598867))) (node (node (lf 112711552835723) (lf 1679561) (lf 1974447) (lf 16644243576)) (node (lf 221199) (lf 7583965261) (lf 1711438234930479196) (lf 1876150)) (node (lf 7315234829) (lf 1117015867454554312) (lf 3178809) (lf 16242221170)) (node (lf 2007221) (lf 133606435250403) (lf 3375473) (lf 2007221))) (node (node (lf 10035389090457605750792) (lf 5973352521) (lf 16174948529) (lf 133051376877596)) (node (lf 1368227) (lf 132505178546321) (lf 3187075) (lf 136351925076026)) (node (lf 26941189365777) (lf 120960977551514) (lf 3293509) (lf 26941189365777)) (node (lf 136902151184567) (lf 1612345848116297798) (lf 3219847) (lf 136902151184567)))) (node (node (node (lf 1204363) (lf 12550774941) (lf 136905372803273) (lf 9664225296)) (node (lf 972878685320454280) (lf 120410282221707) (lf 7852679221) (lf 15704809578)) (node (lf 1035927981061849222) (lf 14564368595) (lf 3408159) (lf 16107044931)) (node (lf 1080961229026328720) (lf 105180088500219139439820828) (lf 3391835) (lf 1080961229026328720))) (node (node (lf 1006739467) (lf 1597507) (lf 7315742797) (lf 12483493946)) (node (lf 120409073868939) (lf 14832771277) (lf 13872528070709319761976) (lf 126455514972206)) (node (lf 90068884532266470469812234) (lf 6510288969) (lf 3244331) (lf 126458870415456)) (node (lf 8929061900174174208146) (lf 123709890961569) (lf 3359079) (lf 8929061900174174208146))) (node (node (lf 1171471) (lf 1876173) (lf 131957100691630) (lf 12215091228)) (node (lf 123705863938201) (lf 6510223377) (lf 3129472) (lf 16241836146)) (node (lf 1941677) (lf 1117015867454455960) (lf 3506491) (lf 131956831289446)) (node (lf 12349530290) (lf 827491) (lf 3482023) (lf 12349530290))) (node (node (lf 7674638256168252850316) (lf 14564335817) (lf 64329148555347) (lf 1490979)) (node (lf 434221) (lf 6107603027) (lf 3293443) (lf 12885729344)) (node (lf 35737416622097) (lf 53332555817045) (lf 3244363) (lf 35737416622097)) (node (lf 136902151184537) (lf 15638257831) (lf 3441021) (lf 136902151184537)))) (node (node (node (lf 1597587) (lf 102266662387868) (lf 59930565173291) (lf 9664503824)) (node (lf 6107144219) (lf 5436448843) (lf 136905641320661) (lf 16241680498)) (node (lf 7046766631) (lf 16443449557) (lf 3178789) (lf 16643981379)) (node (lf 1378164161628233762) (lf 121510733455517) (lf 3342685) (lf 1378164161628233762))) (node (node (lf 2885902347) (lf 811075) (lf 110016382146554406048989228) (lf 14630977626)) (node (lf 981886983818403978) (lf 5436432399) (lf 136905574121688) (lf 136351119769646)) (node (lf 129205167055019) (lf 66526963769417) (lf 3457327) (lf 136354475212896)) (node (lf 7852204085) (lf 123709823778976) (lf 3178857) (lf 7852204085))) (node (node (lf 3154239499) (lf 598087) (lf 13577380161132188991568) (lf 13087506460)) (node (lf 106113677861009) (lf 62128917192777) (lf 1056833) (lf 119859250413626)) (node (lf 1360113478899417126) (lf 51133398212635) (lf 3408193) (lf 133056611369066)) (node (lf 66524816023605) (lf 1876195) (lf 3424627) (lf 66524816023605))) (node (node (lf 14161240211) (lf 14564270217) (lf 1666395090623021106) (lf 12885426211)) (node (lf 1482925) (lf 12470512453668838203458) (lf 3514795) (lf 131954281152576)) (node (lf 62125695672337) (lf 6241869909) (lf 3440975) (lf 62125695672337)) (node (lf 172627285393450) (lf 66528037642343) (lf 3441023) (lf 172627285393450)))) (node (node (node (lf 11208351879) (lf 175930450911288) (lf 1630361895557480490) (lf 131951059927056)) (node (lf 6107389979) (lf 7315529805) (lf 1117027413064843444) (lf 102266258800686)) (node (lf 1400875) (lf 5973368903) (lf 3309861) (lf 15369715802)) (node (lf 133603213615283) (lf 995415378645057692) (lf 3440993) (lf 133603213615283))) (node (node (lf 7453250302387237781643) (lf 630857) (lf 132507057627309) (lf 15436284006)) (node (lf 1279072873654419468) (lf 183623811121166) (lf 1121530463204868280) (lf 1597622)) (node (lf 3288703019) (lf 136904298930377) (lf 3162419) (lf 15705350250)) (node (lf 16443154611) (lf 63229100089443) (lf 3391851) (lf 16443154611))) (node (node (lf 96216999387271) (lf 1646665) (lf 13577380161131920359472) (lf 15369207836)) (node (lf 319523) (lf 123709085556881) (lf 8657969249) (lf 126456320278586)) (node (lf 11879702695) (lf 1558295504352788506) (lf 3178821) (lf 136355683172466)) (node (lf 106115288719541) (lf 1892455) (lf 3375481) (lf 106115288719541))) (node (node (lf 86321931657363) (lf 6107537483) (lf 134156727894194) (lf 14630469667)) (node (lf 1368103) (lf 981901281160872082) (lf 3244301) (lf 15033172035)) (node (lf 91882494649641645356941328) (lf 6241869853) (lf 3162451) (lf 91882494649641645356941328)) (node (lf 12550824107) (lf 66527500754985) (lf 10201726992) (lf 12550824107))))) (node (node (node (node (lf 1204359) (lf 12953542829) (lf 108807751488355205353373736) (lf 12214992912)) (node (lf 828750302635262088) (lf 58829979607051) (lf 66528306159701) (lf 15435874339)) (node (lf 127005875364007) (lf 7852466261) (lf 3375389) (lf 15436636262)) (node (lf 106114751766673) (lf 6510321693) (lf 3473751) (lf 106114751766673))) (node (node (lf 109960827576454) (lf 12953460897) (lf 1062978719843958954) (lf 1335448)) (node (lf 120407060603019) (lf 14832738507) (lf 13872528070710125199448) (lf 123156980039726)) (node (lf 58827831861259) (lf 1777753) (lf 3309863) (lf 136354072559706)) (node (lf 6863008549520194945170) (lf 1585337444088905808) (lf 3260771) (lf 6863008549520194945170))) (node (node (lf 95118293082253) (lf 1745097) (lf 1925351) (lf 10469269532)) (node (lf 19193348110) (lf 6510223433) (lf 208915800162412) (lf 15436529766)) (node (lf 1417387) (lf 1008925627771322520) (lf 3211577) (lf 16643981413)) (node (lf 101717107957927) (lf 8634112179769926238370) (lf 3408241) (lf 101717107957927))) (node (node (lf 114909770817679) (lf 7047094345) (lf 132507057856721) (lf 136349911810076)) (node (lf 1400995) (lf 132506252353681) (lf 3195139) (lf 13087801408)) (node (lf 62125695688749) (lf 990912328639266970) (lf 3342661) (lf 62125695688749)) (node (lf 136901614297241) (lf 1612345848116297766) (lf 3375485) (lf 136901614297241)))) (node (node (node (lf 1335435) (lf 12953493661) (lf 1080992019110461640) (lf 13087408144)) (node (lf 1269787) (lf 129207314768011) (lf 8121131093) (lf 16107044899)) (node (lf 3288670247) (lf 14832804051) (lf 3473695) (lf 16107724912)) (node (lf 1466419) (lf 123709890978005) (lf 3490139) (lf 1466419))) (node (node (lf 1812062219) (lf 581699) (lf 7315742765) (lf 12886147136)) (node (lf 837755303000948874) (lf 15906513101) (lf 136905641238745) (lf 128654538260526)) (node (lf 102816082665643) (lf 8120967257) (lf 3309867) (lf 128657893703776)) (node (lf 1482805) (lf 123709823844560) (lf 3424615) (lf 1482805))) (node (node (lf 3154255887) (lf 1876181) (lf 1974385) (lf 102265050841116)) (node (lf 106113677893777) (lf 7583965201) (lf 1056889) (lf 16644489336)) (node (lf 15906218125) (lf 9150593986187708924056) (lf 3522875) (lf 133056342933606)) (node (lf 12349530278) (lf 860261) (lf 3506545) (lf 12349530278))) (node (node (lf 7674638256168252833928) (lf 15638077641) (lf 1666395641519816786) (lf 1491107)) (node (lf 10773348927599370633250) (lf 7718215763) (lf 3326211) (lf 15369502784)) (node (lf 62126769446959) (lf 53332555817037) (lf 3342667) (lf 62126769446959)) (node (lf 864792845495992472) (lf 15504007335) (lf 3359103) (lf 864792845495992472)))) (node (node (node (lf 873787397950750854) (lf 105565197271196) (lf 1630362445917470794) (lf 15369109520)) (node (lf 50031738724379) (lf 6241755211) (lf 136905641320629) (lf 16643981347)) (node (lf 3825606697) (lf 16443482325) (lf 3195173) (lf 16644595832)) (node (lf 102816619602099) (lf 121510733389981) (lf 3318163) (lf 102816619602099))) (node (node (lf 5033385995) (lf 1663171) (lf 132507057873101) (lf 15033630816)) (node (lf 1286173) (lf 5033746447) (lf 136905574121656) (lf 12483739706)) (node (lf 129205167022219) (lf 136904298930389) (lf 3522863) (lf 15435874405)) (node (lf 12416622771) (lf 123709555343520) (lf 3260777) (lf 12416622771))) (node (node (lf 122891) (lf 6912811079) (lf 13577380161132188991536) (lf 119857237147676)) (node (lf 123705863905425) (lf 53331750363153) (lf 8658034801) (lf 123157785346106)) (node (lf 1360113478899417102) (lf 1558296054712647754) (lf 3473729) (lf 136355146301546)) (node (lf 66524816023593) (lf 1908965) (lf 3506547) (lf 66524816023593))) (node (node (lf 14161436819) (lf 15638012041) (lf 134706483716275) (lf 12886237248)) (node (lf 1876141) (lf 133605361361107) (lf 3547567) (lf 133053792796736)) (node (lf 62126769446953) (lf 51133398294557) (lf 3457359) (lf 62126769446953)) (node (lf 172627285393434) (lf 62129454243913) (lf 3473791) (lf 172627285393434)))) (node (node (node (lf 1122313) (lf 175930450911280) (lf 15906726115) (lf 133050571571216)) (node (lf 10404369013426366930954) (lf 5436448781) (lf 2039929) (lf 105564793733166)) (node (lf 58827026571307) (lf 729171) (lf 3326245) (lf 126458467762266)) (node (lf 102816619585683) (lf 1843297) (lf 3490145) (lf 102816619585683))) (node (node (lf 9887797121270329483274) (lf 11953940565911115726914) (lf 1080994217999302828) (lf 15704719466)) (node (lf 10805813403) (lf 183623408467982) (lf 8658002029) (lf 14631223386)) (node (lf 7315234859) (lf 123709622395033) (lf 3277107) (lf 16107044965)) (node (lf 1515701) (lf 106993846205060452603936802) (lf 3457387) (lf 1515701))) (node (node (lf 1187857) (lf 5436416071) (lf 16175177961) (lf 126454307012636)) (node (lf 352291) (lf 132505178579089) (lf 8657969217) (lf 128655343566906)) (node (lf 792729753094504590) (lf 120960977617098) (lf 3195205) (lf 792729753094504590)) (node (lf 101717107974297) (lf 57731273482311) (lf 3424633) (lf 101717107974297))) (node (node (lf 99516339658901) (lf 7181279307) (lf 134156727763122) (lf 14631067738)) (node (lf 56628003282983) (lf 1089987672217763986) (lf 3457297) (lf 15033983072)) (node (lf 106114751783085) (lf 6510321749) (lf 3277139) (lf 106114751783085)) (node (lf 12550824091) (lf 66528037642313) (lf 85771570872336) (lf 12550824091))))) (node (node (node (node (lf 1335431) (lf 12953542813) (lf 136905372803303) (lf 102264245534736)) (node (lf 972878685320454292) (lf 99740291233316286277107722) (lf 66528306159669) (lf 15436374118)) (node (lf 127005875298439) (lf 7852499029) (lf 3490077) (lf 15704342595)) (node (lf 132504104607917) (lf 6241820701) (lf 3490135) (lf 132504104607917))) (node (node (lf 109961364447366) (lf 106115288670369) (lf 1941613) (lf 11678187566)) (node (lf 120409073885339) (lf 15906480331) (lf 13872528070710125199416) (lf 11677769774)) (node (lf 90067113590792198824411146) (lf 6510288981) (lf 3326247) (lf 15033213024)) (node (lf 8929061901273753084066) (lf 1585337444088873040) (lf 3309923) (lf 8929061901273753084066))) (node (node (lf 112710479126669) (lf 1876169) (lf 1925295) (lf 10940022812)) (node (lf 88521223381137) (lf 7583965257) (lf 208915800162396) (lf 15704965226)) (node (lf 1450157) (lf 1117015867454554264) (lf 3359035) (lf 16644874360)) (node (lf 101167352135846) (lf 8929278099347788546210) (lf 3441009) (lf 101167352135846))) (node (node (lf 114910844559497) (lf 7047159881) (lf 1085497268139327664) (lf 11677319203)) (node (lf 1466531) (lf 1080978823225868432) (lf 3227907) (lf 119859653066816)) (node (lf 35737416622121) (lf 120410617757850) (lf 3424585) (lf 35737416622121)) (node (lf 136902151184565) (lf 1612345848116068390) (lf 3391869) (lf 136902151184565)))) (node (node (node (lf 1597579) (lf 12953428125) (lf 1117020816129425608) (lf 119856431841296)) (node (lf 1946378251) (lf 1053954476615417994) (lf 8121131061) (lf 16107462768)) (node (lf 3825541159) (lf 16443416787) (lf 3490079) (lf 16241279043)) (node (lf 63225878454323) (lf 123709890977997) (lf 3539291) (lf 63225878454323))) (node (node (lf 2885804043) (lf 614467) (lf 7584194637) (lf 1245251)) (node (lf 981870491076804746) (lf 15906611405) (lf 136905641107641) (lf 131953073193006)) (node (lf 129205167038635) (lf 8120901705) (lf 3359023) (lf 131956428636256)) (node (lf 3825639475) (lf 1013430876934635680) (lf 3457383) (lf 3825639475))) (node (node (lf 139279) (lf 1026937276964864194) (lf 62129722695729) (lf 105563585773596)) (node (lf 123705863938193) (lf 62128917192781) (lf 1056881) (lf 105565599039546)) (node (lf 1433647) (lf 1794139) (lf 3350935) (lf 136354877866086)) (node (lf 12282380454) (lf 893029) (lf 3539313) (lf 12282380454))) (node (node (lf 12013707411) (lf 14027399305) (lf 1666395641519816754) (lf 12482723875)) (node (lf 1417379) (lf 63228026200147) (lf 3350935) (lf 126456722931776)) (node (lf 62125695688721) (lf 6510321755) (lf 3359055) (lf 62125695688721)) (node (lf 1116994424628740248) (lf 1044962122311188646) (lf 3383707) (lf 1116994424628740248)))) (node (node (node (lf 9597689991) (lf 1581121) (lf 1630362445917470762) (lf 126453501706256)) (node (lf 3959644171) (lf 7315497035) (lf 134706483601589) (lf 16644333688)) (node (lf 7046832169) (lf 14832803989) (lf 3227941) (lf 123159932829786)) (node (lf 100617462112403) (lf 123709890928797) (lf 3375457) (lf 100617462112403))) (node (node (lf 13624270987) (lf 1728707) (lf 132507057873069) (lf 1245285)) (node (lf 1279072873654468628) (lf 183623811153990) (lf 136905573990584) (lf 12886392896)) (node (lf 8633859947400709554314) (lf 123709622493337) (lf 3178801) (lf 15436914790)) (node (lf 1482931) (lf 1013430876934635680) (lf 3309929) (lf 1482931))) (node (node (lf 385039) (lf 6912811079) (lf 13577312604388730732592) (lf 123155772080156)) (node (lf 123708011454617) (lf 62128917192721) (lf 8658034785) (lf 12483076154)) (node (lf 1360113478899384334) (lf 1558296054712647706) (lf 3522881) (lf 133057014022256)) (node (lf 1405158271937314856) (lf 1941733) (lf 3342709) (lf 1405158271937314856))) (node (node (lf 46732801187861) (lf 8560262142083443769480) (lf 134706483585203) (lf 1335363)) (node (lf 1876149) (lf 120410819158163) (lf 3383707) (lf 136352327729216)) (node (lf 62126769446929) (lf 6241869901) (lf 3490127) (lf 62126769446929)) (node (lf 172627285327898) (lf 62129454243881) (lf 3506559) (lf 172627285327898)))) (node (node (node (lf 84122371432583) (lf 1441222253865271344) (lf 15906726091) (lf 136349106503696)) (node (lf 102814874558611) (lf 7315628109) (lf 66528306077785) (lf 11677491246)) (node (lf 58827831877675) (lf 729159) (lf 3162407) (lf 128657491050586)) (node (lf 133603213631667) (lf 53332555800657) (lf 3514795) (lf 133603213631667))) (node (node (lf 86321394720907) (lf 1646787) (lf 1974507) (lf 16107372656)) (node (lf 14832345237) (lf 1712209) (lf 8657936477) (lf 15033876576)) (node (lf 3288702989) (lf 136904298930329) (lf 3309875) (lf 16108003440)) (node (lf 16443187381) (lf 106994141352965631956762658) (lf 3244397) (lf 16443187381))) (node (node (lf 26939175854093) (lf 5973286983) (lf 16175145169) (lf 128653330300956)) (node (lf 417827) (lf 132506252353737) (lf 8657838145) (lf 131953878499386)) (node (lf 1450033) (lf 990912328639266970) (lf 3227973) (lf 1450033)) (node (lf 136901614297269) (lf 57731273482279) (lf 3449251) (lf 136901614297269))) (node (node (lf 117108525703317) (lf 7181393995) (lf 133605831098546) (lf 15033172003)) (node (lf 1324083581899038754) (lf 1744981) (lf 3227925) (lf 1876035)) (node (lf 97318524526737) (lf 53332555767837) (lf 3342675) (lf 97318524526737)) (node (lf 12550758555) (lf 66528037642281) (lf 9663963152) (lf 12550758555))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d76308816f0d49 0x1d7e0b781770d39 0x1d7c301816d0c11 0x1d8616482b68ebf) (w 0x1d8e116823307c5 0x1d9606d80e107c9 0x116a3b3c26b049d 0x17bc28447698ebe)) (q (w 0x1cca3b5c5510a13 0x18ea3b6c72b07e6 0x17bc2a8476f87e6 0x155e27a85568ee3) (w 0x171a3b9c5df0bb9 0x1dd62ee85c78bbe 0x14ba3bbc09b0da9 0x177c2cd47798bde))) (q (q (w 0xfcc252459b8bba 0x1c7404d86da8bbb 0x13dc2f684ca8ef7 0x1df62f785da89ef) (w 0x165c3bfc5ef0bd9 0x1e0e1d387818996 0x185a2a3c5ef0a8d 0x16ba3c2c74b05ae)) (q (w 0x1e261f4878789e2 0x132c3bfc77f0bb5 0x14be3b8852e8f17 0x1d9a3c6c1d10395) (w 0x17bc2e147678546 0x132c22d85ed0f1f 0x144627a85108f23 0x132a3bcc7790b85)))) (q (q (q (w 0x143c27987938bee 0x1e5e07d81ce8f2b 0x1da23ccc09b0189 0x4840aa476987e6) (w 0x1b8c19687828f37 0x68c00a479d8daa 0x178429d479f81ce 0x3b40c985130a77)) (q (w 0x1e8e0df849a8f43 0x1e96266848f0989 0x1e9e0b483ff08a9 0x11522d5c78f0b55) (w 0x10a41f984ab0eea 0x154410d4775899a 0x1eae0da81a48f53 0x1eb606480cb0dd1))) (q (q (w 0x13ee27d85d909fd 0xec41d9830b0ecd 0x157a27fc36306c2 0xe2c11e85910bb2) (w 0x164619f84b88abf 0x1ebe2f385e90b31 0x15d23d8c59f0b39 0xaec2fa87b38b96)) (q (w 0xcfc25d47b58996 0xf541ec874703d6 0x1ede16f83b48977 0x154a2bbc59f0aed) (w 0x8743dcc5e70bd2 0x1ef6279854a8f77 0x142c3dfc5e90a91 0x1ef63de858c8f83))))) (q (q (q (q (w 0x19f637c867d0029 0x19d637286750029 0x1a0634086fd0029 0x19c636886710029) (w 0x1f0e11481470425 0x8f43e2c4ef0ac9 0x17cc26547c78a3a 0x1f2e27885328f93)) (q (w 0x2c6059800b0161 0x2ce00780130159 0x1f3611a823706b9 0x160a3e7c18d03e9) (w 0x17bc2c047d18bbe 0x1aec33680148fa7 0x14cc2e585f48cdb 0x14d2299c1570996))) (q (q (w 0x1f442b9453589ea 0x1afc19686cc8ae7 0x1f5e3e985968fab 0x143a3ecc5e90bcd) (w 0x178c28a44f389e6 0x3e23edc0ed0a8a 0x156c11e47dd82fa 0x3b4277851c8fbf)) (q (w 0x147624a80f889df 0xf4c3f0c3d908f5 0x1f962f4858a8fc7 0x1f9e26984cd0ded) (w 0x1fa626884cd0e65 0x1fae26a84db0e65 0x51c25b81c301f1 0x1fbe267863e8fdb)))) (q (q (q (w 0x1fc607180e70391 0x127419f84bb0fda 0x12ee0f080d70452 0x70418b80bf0101) (w 0x56c0db81c8862f 0x17b23eec7f10fba 0x1dc6265821d0ee2 0x1fb637382f10de9)) (q (w 0x7623f8c3f307cd 0x520ecc7450fb6 0x1cb23edc6690d42 0x6e404047f38776) (w 0xf4c1ec84788103 0x1fd607181088373 0x143c3fbc59f0bed 0x1cbc26b87588a1f))) (q (q (w 0xf6425a47eb8fd6 0x13c42e447f987aa 0x1ff619686b28ff7 0x1ffe32b837b0e2d) (w 0x7ba400c12103ed 0x177c2e941ef81e6 0x1ee63dc821a8ba7 0x1382401c1bd0425)) (q (w 0x428988058bc2 0x474091880781da 0x121624284a89013 0x5622e8c5e90ba1) (w 0x9cc012480b8242 0x554297821c901b 0x138c27080008a5f 0x138e3ec85c489c3)))))) (q (q (q (q (q (w 0x14c22e2c48308e1 0x1aca298c5490bd2 0x1532407c6e30242 0x151c2f244f589ea) (w 0x204e1c284c29023 0x15ba40ac3f30955 0x13c42aa478f8f1e 0x2a41b044f18b92)) (q (w 0x16f62e585bc902f 0x7ca2ddc5e90b75 0x1de40aa481989ea 0x8d411b83668ef3) (w 0x15ee2f0857a9037 0x17842b4481d8ab6 0x207e139806c8ad3 0x2086357816b0c35))) (q (q (w 0x2082411c14f02da 0x10a426448218ebe 0x1f4e3e985c2904b 0x16b2413c42908b1) (w 0xe3c12748298bbe 0x20b6188824e9057 0x93a3bec77d0add 0x484367482f8676)) (q (w 0x12e40df84989063 0xe3441541bf8966 0x1bbc1dd86f09067 0x20de20684b2906b) (w 0x55241cc3df08a9 0x1fd40e7483b8f96 0x18c43128014907b 0x20fe0de82288c4b)))) (q (q (q (w 0x8f400088050ab5 0x112422383c4900b 0x210e0e1849a9083 0x6fa422c2df049d) (w 0x73a423c4b307b2 0xaac1d84849833e 0x9241a482ab876a 0x67c100484b8486)) (q (w 0x1f1e3e380ec909b 0xec2427c1470451 0xf12428c3b304d6 0xb5c1d343c587a6) (w 0x17362cf85cc90a7 0xd8442ac31508f1 0x134302485785ea 0x1f1a42dc69910b3))) (q (q (w 0x75418482a10286 0x2e426384c903a6 0x14142f2821b016e 0xa941b041438aa2) (w 0x67c23f42a186ce 0x21762f4850a854b 0xeca3e0c7c10189 0x12a242fc0d905b6)) (q (w 0x120c254c4cb0efe 0x21863c083a28eff 0xd54431c7e50be1 0xa0440248658996) (w 0x24c0a1486784f6 0xe4147414389b2 0x86a01cc36106ba 0x33c173486989a6))))) (q (q (q (q (w 0x92412283ad0762 0x21b6214841490d7 0x162a3ebc7d7074d 0xbac402485d90ba) (w 0x3fa438c32310df 0xfde1f483e307ee 0x172c439c5f50995 0xfdc2d7c5af10eb)) (q (w 0x427585950a4a 0x93a43bc28104b2 0x20ba43cc33d066e 0xb64422482f866a) (w 0x9fc0498358908b 0x1ac00b802690f7 0xdbc1ac401780da 0x132c28780c490fb))) (q (q (w 0x175243fc0570a1f 0x17562c6846d0b3e 0x1672440c75f043d 0x67c23d45cd8b9a) (w 0xfd416984529107 0x221e1648458910b 0x126a444c2c90749 0x222e23c847f0376)) (q (w 0xaf4446c8750ae9 0x10de21b80f8911f 0x224625b8837036a 0x2132449c2c908a5) (w 0xb141d34135826a 0x169c1e083e2912b 0x13ac2ca8524912f 0x2266000811301fe)))) (q (q (q (w 0x132a44dc4d10d49 0x227e2f4889d8be2 0x228e26288a18bce 0x1fdc2c348a5899a) (w 0x16641d147f78996 0x22a61c28860914f 0x22ae2f385e90be1 0x8f2456c8a10985)) (q (w 0x17a445345658aca 0xdbc26188a78bce 0xdbc1d148af8902 0x177421b86ae9163) (w 0x132c2f685ef0bb6 0x1aa43348481092e 0x125e23c84930d66 0xfcc2d7c5af07c5))) (q (q (w 0x10dc41b48b38d5e 0x12da45ac19b086f 0x119425948b78f56 0x22e620e847888cb) (w 0x224635283351121 0xf8a45dc4931171 0x161a2d5c4530b56 0x22ac26448bd8b3e)) (q (w 0x22bc45c48ab8996 0x5245fc7fd084e 0x2c40a680650076 0x21ac21e82e70342) (w 0xec41d6847f054a 0x92420e843f0842 0x1aa433483150626 0x1a9434c88b90d42))))))) (q (q (q (q (q (q (w 0xee35188bb117e 0xeb41d880d505cd 0x92418a8065887e 0x53606a83b48163) (w 0xc9431380b11171 0x7d440884c88163 0x1c400a80ab0d36 0x19a4350808d031a)) (q (w 0xd741b4831508fa 0x107c213803b06ce 0x1aac23a84968077 0x108620e847e883f) (w 0x22da20fc8b9083e 0x124c3548669116a 0x10f40f284b6887b 0x1ff4249862708fa))) (q (q (w 0xee192803b000a 0x107c01d80b10d49 0x114c2e683a08077 0xee222803a8163) (w 0x20dc26d882f0d49 0x107e35086a90d5e 0x11f41e184d11121 0x1334359849308f2)) (q (w 0xee35486690076 0x133c23c84811159 0x12d40da80f8887b 0x20dc19280b107e2) (w 0x2c635786a90cd2 0x114c24bc8750b91 0x2c435983f310eb 0x133c21e84750592)))) (q (q (q (w 0x109c1b786ab0d5e 0xec12784350872 0x222221ec6a90d42 0x130c2f385e90b32) (w 0xdbc21e847d0902 0x10d435784cf084e 0x1aa4350803b049e 0x11d619f8626887b)) (q (w 0x6ec24d8599875a 0x10f435288b90d52 0x1a8412782af055a 0x177221ec03b0d52) (w 0x10f421045e78f16 0x10841ae86a28843 0xec12782af054e 0x3e2210c6a90d42))) (q (q (w 0xf0c23c847f0376 0xec12784390842 0xee35086a90cd2 0x1abc26d84770161) (w 0x1aa4334851c8163 0x1074058847a8787 0xec21382c90786 0x2c621c836f0d5e)) (q (w 0xc2c1e1c30f106d 0x1a8435480b1049e 0xb2443a40b18076 0x1acc1f9842709b6) (w 0x1aac35786a50162 0x114c3e983228163 0x107626d82c904b2 0x12dc21b81e90c4d))))) (q (q (q (q (w 0x22c20f4c6a90cd2 0xc8c2c085ef0b2e 0xc3c0f487fd04b2 0x10d412784d10616) (w 0xba435086a90162 0x2c635286ab0076 0x1acc3fe83f30839 0x107612c832283d3)) (q (w 0x108616487d70645 0x1084192851d106d 0xba4354866904b2 0x10e435786ab0076) (w 0xbd4127843509a2 0x2c435186a90d42 0x1abc0f486a50076 0x1a8c17a824f086a))) (q (q (w 0x1a8435486a50162 0x1aac01d82e9084e 0x17dc26784ca8163 0xc9419185870b3e) (w 0xba415782ad075a 0x93c41783c283d3 0xf0c12c81e88787 0x1a8401d80b10d5e)) (q (w 0xeb20f4c6ab0d52 0x20bc187830d08ca 0x1aa40f48435049e 0x7a6058803b0d42) (w 0x115a210c78b0955 0x1d7c2c182cd0b8e 0x35c06a83230c06 0xeb4192834904b2)))) (q (q (q (w 0xec17484270766 0xabc12486b307e6 0x35431342ad855a 0x168c2f0855a886b) (w 0xab40584437847a 0xab635581e90d5e 0xeb2032c0650c4d 0x1a84127830b061a)) (q (w 0xec05882ad0d52 0xf0419784368163 0xadc2d5832304f6 0x17bc2c2856f04b2) (w 0x114c2e485c30b96 0xbd435180b1057e 0xfcc156824f05fe 0x1a9c333869f0d5e))) (q (q (w 0x104423486a10d52 0x133401d82e9084e 0x10fc35581e90d66 0x2c61f983e28077) (w 0xc8a0f4c0d50c05 0x30c1ad42ad8fee 0x10e64338437857a 0x10f624a819908f5)) (q (w 0x7dc22bc89f0a91 0xee222803a88cb 0x73228ec30f0965 0x1e041d0454983c6) (w 0x7e604d81f88ab7 0x17b42f785970749 0x16ae1b785878996 0x20dc2e3c481098d)))))) (q (q (q (q (q (w 0xe3c1ae45c9864a 0x1e2e35185f78512 0x169c29283c107ed 0xc9c11e85630b2a) (w 0x165c2d683a10656 0x17b42f985ef0bbe 0x96435386670d3e 0x165444b43f78592)) (q (w 0x443784eb07ea 0x16043b083230502 0x167c2f785b10ade 0x9641d0859d0b2e) (w 0x103425c45818592 0xfde1fb84ca8b3b 0x133c148841108d2 0x1f4e1b786ab0d5e))) (q (q (w 0xa241ae836907ed 0x104423487d30d46 0x1aa4350824f0522 0xfde35586af099e) (w 0x21c4433809906b1 0x17a42c5832305d6 0x17cc2ef85830be2 0x199c34f82c70b92)) (q (w 0x1abc14886a90d4e 0x17bc2f286ab04b2 0x46c0fc45c98bda 0xa94212818d0d36) (w 0x9e443b83b908fe 0x199c34f85c9056e 0x17e42ac854d04b2 0x132c2fa85cb0aea)))) (q (q (q (w 0xec35784cf0d56 0x7e606786028077 0x153615f82cd0766 0xb6c2acc04f0c05) (w 0xd441918325075a 0x19242a682bb056e 0x15d401d836906f6 0x17d42ef85cb0b06)) (q (w 0x1abc26784cb0be6 0x1a6412786ab04b2 0x1aa435083f70d4a 0x93c1fb86a50f16) (w 0xeda01dc6a90d42 0x7e615f82cd03f2 0x11e21a8c5630479 0x17741f184810772))) (q (q (w 0x17bc2ef85db0b5a 0xfcc26a85ed0be6 0x149a1fbc4d50996 0x12922c1c23d0f8a) (w 0xf042d7459b8b36 0x8f42b185950b4e 0x9641fb832f0652 0x11a435386670d3e)) (q (w 0xfcc26a82910822 0xec35586af0d66 0xee35486a1049e 0xf8c1f481130809) (w 0xfde26888608227 0x10fc01d456386de 0x172c28680c48077 0x13c15d850d8aea))))) (q (q (q (q (w 0x16b640e823c8aeb 0x9ec2f7856f0ec1 0xdbc1d085810b2e 0x20dc12c82c9064a) (w 0x1a7c21f86af083e 0x11a435486a70cce 0x124c12486ab0822 0x107e2cf858c84f7)) (q (w 0x20da13dc27b0d49 0x1aa413d882f087e 0xec24982490d42 0x20dc188835c84f7) (w 0x9ec351843f0846 0xec24984790d52 0x108e2f386ae84f7 0x15be1b7842f0b01))) (q (q (w 0x15bc2c0c43f0d5d 0x199c34f87fd115e 0x9ec20884690d4e 0x108c355456f8d56) (w 0x1d843be85dc8847 0x9e43fe82590b02 0x1acc2b786a306ba 0xc5424086ab04f6)) (q (w 0x170c3b4456f8076 0x17b431385ef01ae 0x160635786ab0996 0x9242c6c43505cd) (w 0x1a922d7c3b1075a 0xc4c124856f00ca 0x22ca01dc03b062a 0x1acc2b7c6ab04b2)))) (q (q (q (w 0x9ec21f84790772 0x115c0fa403b8076 0xb340f483ae8b93 0x13c3da41e9857e) (w 0x1acc266803a875f 0xb242d5403b84f6 0x218c1ab427b8d5e 0x17ce04a85ed8996)) (q (w 0x17d61d983110769 0x1d823bec259056d 0x111401d476184b2 0x162c04983568077) (w 0x162e26585f10bd2 0xab22f4c1cb0d31 0x1922f8c32504b2 0xec124830b061a))) (q (q (w 0x1a6408481ce80cb 0x19417d800500ea 0x19601d86a10cd2 0x16242f785e5098d) (w 0x1626049810986ae 0x13c06245ef8c92 0x1aac12c83ae8cd3 0xeb416d8603057e)) (q (w 0xc9415643af871e 0xbd41278259075e 0xba435086a900ca 0x1abc26786ab0076) (w 0x78c25b4065887e 0x2060378080855b 0x6aa1d7c0e90789 0x8dc17d41ab81ce)))))))) (q (q (q (q (q (q (q (w 0xf161ec849885f7 0x6a21e3c0e9078d 0x39409b41a981ce 0xbf611b82fc826f) (w 0x69a085c0e30215 0x39c0d241a781ce 0x12661ec87a2834b 0xa3a24dc3d90935)) (q (w 0x8d43b3428f846a 0x1e2e1ea840c8ecf 0x1eaa207c3d5081d 0x85c41047a381ce) (w 0x1f1607488408f57 0x4a23e9c3151085 0x13542ee412981ba 0x10061e684008bbb))) (q (q (w 0xa1a3ebc4df074d 0x3740954287845e 0x100e1e684028257 0x1242202c3cd0809) (w 0x37c0c9449187a2 0x64606f81908327 0x10ca07fc0db01fd 0x8c41794433879e)) (q (w 0x49e06e812685e7 0xefa080c0db0201 0x3841de43bf81c2 0xf0607083c0877b) (w 0x214a3d3c4d50f4d 0x37c3d0481d89b6 0x76634a81d88f43 0x2022410c39710d5)))) (q (q (q (w 0x8bc433480981ba 0x2106118886e906f 0x2421c4d30ee1 0x13b400044eb89d6) (w 0x1396272800089db 0x2273c4e70001 0x144c076400189d2 0x144e28a80ec89d3)) (q (w 0x3b228ac51701d9 0x146c07645178a32 0x14662ae823c81db 0x9a211ec5610479) (w 0x17e426542698ace 0x9a62ef82688997 0x141a27ec5cb09f9 0x17842d145078b3e))) (q (q (w 0x147e2f0851e8a37 0x1392294c5e10a51 0x178c28944e58bc6 0x14662f185188a27) (w 0x1452273c5d909cd 0x17042d245158bb2 0x148e2e085228abb 0x22b0c5c10b69)) (q (w 0x170428b40018b82 0x8f62e0823c8a2f 0xd42275c59509d5 0x153c29343518b2a) (w 0x15062a785408a4f 0x52276c54f09d9 0x3c400a40e381c6 0x3a6074801481e3))))) (q (q (q (q (w 0x52072c0e50029 0x3bc00a40e781ce 0x153e33b801481df 0x522b3c6870029) (w 0x1a3c00a45958d26 0x168e32380148b3f 0x522d2c6970029 0x180400a45b58d16)) (q (w 0x1e00380f8802b 0x3e2006c00d01f1 0x19e407c40118022 0xefe11983be81f3) (w 0xf021dec2330779 0xf2c1df43c18466 0xef61e583bc877f 0xeba1e0c3cb0781))) (q (q (w 0xf4c1e345c18472 0x172e1e987c4878f 0x3a22ecc3d90fa5 0x8ac2a740e98472) (w 0x3e638080f88457 0x16522a7c7050acd 0x1c342cf45678e22 0x167e32985a28b2b)) (q (w 0x16d22d1c7150b49 0x183400a45a58e12 0x16d611087dc802b 0x16aa2efc4d50ed1) (w 0xca41a845ab89a2 0x1ecc21b45e1865e 0x10de44e88730fca 0x1922f1c07505f5)))) (q (q (q (w 0x9fc3be4065888a 0x180643987b30bf3 0x1aac15f86ad0d46 0xc541d686b3099a) (w 0xebc23c83130926 0x1ab2323c0650d42 0x19de35580650c02 0xf0c33cc45f0965)) (q (w 0xafc33b84cd0d66 0xc34185830f075a 0x1a84354824f0c8e 0x1f942b843c38d46) (w 0x19de15f85f88c8f 0x11e2343c09503e9 0x1a2e03286a1075e 0xf0c17a838d0071))) (q (q (w 0x19435086a9049e 0x3400380e68787 0x1a4e06586268d1f 0x26c34bc27f06b5) (w 0x178e2f1847a8e03 0x92403286a1075e 0x1c02345c68b0786 0x22723b4c793083e)) (q (w 0x9fc432477d8fca 0x924354888a8f8b 0x1941e186a1075e 0x1f7616c844a8fa7) (w 0x214e1fc83fb0f8d 0xda4431c8a1098d 0x219e345848110cb 0x219c1d682bf0c01)))))) (q (q (q (q (q (w 0x19435686a30d56 0x131a3e9c7d308ea 0x51409b486786d2 0x2c03981378402) (w 0x21be27b855090d7 0x8723eec7dd0759 0x125c22c48718aae 0x13c6278845890ef)) (q (w 0x11dc124886b05f5 0xf0c032868b0fa6 0x1a6c17487689123 0x19435686a31122) (w 0x133435947698fa6 0xebc15286988fa7 0x189a448c0650d42 0x227e155889781ae))) (q (q (w 0x227c25783ab0f85 0x1f0e269869d0732 0x1f0c456c8970765 0x1abc34e82d91122) (w 0x1f4c24a84cf09a6 0x217406247c38786 0xbec42780109123 0x1aa444f84af0756)) (q (w 0x1a7416c88ad0492 0x125426784d30d5e 0x1a2c3b487c30fa6 0x2f4056468b8786) (w 0xecc23f807103fa 0xa841ae828b0546 0x2b61c786a1075e 0xba42f8838f0fb9)))) (q (q (q (w 0x1a2c03286ab015a 0x35c1a440ad8786 0xb641d983ad017b 0x136426a869d0d5e) (w 0x1a2c1c782490d66 0x1aba2f8c0ad0786 0x17c42cc82d9099e 0xf0c345838f015a)) (q (w 0xf0e33b86ac815b 0x21522b9c5730579 0xc3c23f45f1861a 0x143415e467788f6) (w 0x1e4c20f887a8a1b 0x1da622086ae8d17 0x9fc43985bd10da 0x1ab43e1c6a30772))) (q (q (w 0x16ba3e9c38d0be2 0x16be18980ad0882 0x1f4c35680390f85 0x2b435086a9049e) (w 0x16f443947c380ca 0x1f7635686af10da 0x1f0c23c87d30b5d 0x1a84354824f015a)) (q (w 0xa7c40245af80ca 0x106c1aa802f04a6 0x107c15c82b7082a 0x21cc3c987b30b7a) (w 0x9fc333869f0d4e 0x169c01684ea8f87 0x107c1df82b906b6 0x21cc3c987c30f66))))) (q (q (q (q (w 0x11a413f86670d3e 0xafc17f83db0d5a 0xc2c35187d3075a 0x93c2d782e905ea) (w 0x19405686a10d52 0x1f0e3af821c8b5f 0xae23e9c2531009 0x215615f82e50ab2)) (q (w 0x189a44fc37b10f5 0x7e432448ad866e 0x1a2e1bd868a915f 0x169c15c805509d5) (w 0x15dc1df83990a9a 0x1a2c3c987dd0c92 0x1abc23486670d3e 0xeca2a6c6ad04fe))) (q (q (w 0x1a2e1cc82db019e 0x1312278c4f10439 0xf6c2a644e389c6 0x153603285af015a) (w 0x2102459c86f043d 0x7da45ac055058e 0x1c3ed47c18f82 0x126a3edc00d0022)) (q (w 0x11042a648b78386 0x1eac3b8454d815a 0x22e606a869d0882 0x1abc45dc4291155) (w 0x6343c648bf8d5a 0x159424684c48f1b 0x5cc08b83fd09de 0x10a43d2845908a6)))) (q (q (q (w 0x13dc2e1889d0fb2 0x1ab4333869f0d4e 0x180c2d7829100ca 0x21de21488769183) (w 0xb6c16c88c10d5d 0x230635985af057e 0xeb41d982490179 0x22e41a440bd871e)) (q (w 0xeb41d98249015a 0x1a8c46080bd071e 0xaaa05ec5af0a9a 0x13c245cc89708ea) (w 0xb6435787ab0852 0x166435682bf05b6 0x2f41c788b90d3a 0x16bc032854d0d46))) (q (q (w 0x2b4267876880cb 0x120c432406580ca 0x2f63ec84c6815b 0xf0a278c83706b1) (w 0x162a1e1c6ab087e 0xe5c324836905e2 0x1aa4127838d0d46 0x153603286b10d42)) (q (w 0xf8c1aa841f0b61 0x21a22c5c27f04b2 0x79c3ed459990de 0x25408445af8d52) (w 0x16c60c684708213 0x1ac43b4c48310c5 0x1a4c1d8486f80ca 0x1534437837b0c92))))))) (q (q (q (q (q (q (w 0xbc42f6486f8d66 0x20dc19783228bdb 0x22f427980c5056a 0x22743f2835b0f26) (w 0xdec3dd84c6856b 0x10d43af47bb8906 0xec23ddc69d0f76 0x1f941ad48b98a9a)) (q (w 0x230e0c681ca9183 0x1a8435488ad049d 0xd442db486f90de 0x17462e8846c915b) (w 0x1612287c0930a1d 0xeec19184150b7a 0x1616178827f04b2 0x15341d8858d0759))) (q (q (w 0x231e3ca8668918b 0x15dc42a48c9811a 0x23241b182790f26 0x15341d682e50c06) (w 0x215643786a3118a 0x108e24184450845 0xc94462c6a10072 0x1a8421f80389193)) (q (w 0x215418588c91197 0x1aa4127886f0d46 0x1ac4359854d0d42 0x1eec324485580ca) (w 0x21be04886688f77 0x36406886030c92 0x5e4437838a919b 0x144c27785390b26)))) (q (q (q (w 0x5040e984290856 0x86c26384c5022a 0x1444466869d043a 0x13dc26585510bca) (w 0x120c1ce86670d4e 0x4261bd810882f3 0xe2e218842f0f8d 0x1284114815f08b5)) (q (w 0x51c0c5453983a2 0x14e4255418b8452 0x176c25285c30bb6 0x164e12c87b48a73) (w 0x22e2467c42908a5 0x1aa41278855066a 0x10fc17348b98d42 0xbc42e848d1875a))) (q (q (w 0xeec24083c30ae2 0x110422f86ab0966 0x19435883ad05ce 0x1a84354824f066a) (w 0xe422f851c8787 0xcd41d688d105ce 0x22e421f858c8ae3 0x93c19a854d075a)) (q (w 0x163642a86a10d52 0x21a22e8c4f50d0d 0x120425b868783a2 0x107c44f864891a3) (w 0x15341e18793019e 0x163435688b910aa 0x21a434e43c38d46 0x7442a6857101b2))))) (q (q (q (q (w 0x93c42a8335096e 0x13dc2a886a10d52 0x22e42c68039061e 0x1aa4127854d0786) (w 0xdec1ab430f8d42 0xaac18743c38126 0x120c1bd85ee8a9b 0xdd41ab45718c92)) (q (w 0x24c44e82b50fca 0x1a9c17886930c92 0x19435886b30cce 0xd5215ac6a30a9a) (w 0x10a426243558baa 0x108c2a6c6ad06eb 0xb64357889d0fb2 0x2b424183250766))) (q (q (w 0x1acc03286b1061e 0x1aa43ed42b5856a 0x156e164855a8847 0x12a425281190801) (w 0x163610d869c8803 0x129a2eac8610d49 0x17be1ff845b022a 0x131a3edc2f108d9)) (q (w 0x16fc21948b98906 0xdbc3fe88608867 0xf9c08880fe8b7f 0x8f416283f904d2) (w 0x20a434f86a70a46 0xa6414a82b68223 0xadc01884ec84d3 0x3fc1f445238576)))) (q (q (q (w 0x96421f86ad0776 0x4641fc85190a42 0xbcc241877f094a 0xc0413481110afa) (w 0x20a43b985770646 0x9643e487930fa2 0x16fc359869f0d4e 0xbcc19141118ffa)) (q (w 0x16fe22086aa8a33 0x148c2bf41118222 0x94c179c32305e6 0x16b428c457f858a) (w 0xec12d823c8b5b 0xc8c28c82e90afa 0x15f6358869f0d4e 0x1abc469c2c90f05))) (q (q (w 0x17a2088c7fd0222 0x17a60e88471031a 0xa1a46ac1890451 0x235e15d82b70062) (w 0x236614f82950829 0x4463fe811110c1 0x20123fec2790571 0x6dc0d448db80aa)) (q (w 0x1cc17e48dd8402 0xa242fb88df86c6 0x2312144c249071e 0x13122fbc6b31196) (w 0xef42d385e1085e 0xadc12c831b08da 0x1a9c192862703d2 0x17dc0f4c4830d3e)))))) (q (q (q (q (q (w 0x1e4c2e987d90aee 0x232c35787c9113a 0x1044359835d04f2 0x1aca18dc1110d4a) (w 0xcf431340ad815a 0x2114462c3ad0bef 0x44435286a90d42 0x17a425448cb848a)) (q (w 0x174c3ec857703d2 0x1abc3e4889d0f26 0x1cc1b182791196 0x2b418d82e905fa) (w 0x1a941448855048a 0x1acc35884830222 0x1a4c15a40ad8822 0xeca0f4c1110d4a))) (q (q (w 0x21440f4431b908a 0x192408886a50d26 0x1a8c17884830212 0x120c05688650d66) (w 0x1212056c6b30d62 0x5e419282ed0bd2 0x92416c831b075a 0x1acc24186a90d42)) (q (w 0xd3c3e487730ba6 0x21520bcc1110d4a 0x1ab435881791196 0x1aba0bcc1110d4a) (w 0x1ac4241817906ea 0x1ab444e87d90d66 0x1acc358848310ce 0x1c020bcc89d0fb2)))) (q (q (q (w 0x5e435181e985e2 0x2b4356889d0fca 0x1eaa056c69b0d62 0x233434e821d086a) (w 0x1f3a0bcc1110d4a 0x12161b0847d011a 0x1444465817910a1 0x1a9403284cb0aae)) (q (w 0x104c0f941798222 0xfec23d83e3031a 0x110435583af04b2 0x123c246856509de) (w 0x131c216842b0902 0x13d441487d90992 0x1ab426587c9113a 0x1a7c35386a1087e))) (q (q (w 0x19412d86b30cce 0x1a94056817906d2 0x15ba1fdc69b0222 0xd442d383c1088a) (w 0x1324263842f091a 0x22fc208889d0fb2 0x5e41b483fb0d5e 0x1a6c359869f0d4e)) (q (w 0x2b4032825b08d2 0x119a056c1110d4a 0x210c0af84c5084e 0x129406b83f10d3a) (w 0xc6c1d683250692 0x1acc24186a90d42 0x1dcc18782d90492 0x5e644e87d90f92))))) (q (q (q (q (w 0xe3c35182f10f89 0x10fc356817906d2 0x1ac408886a5061e 0xfee16f88c482f3) (w 0x1ac424188671195 0x22743ec81790d66 0x1acc349857082f3 0x104e17881110d4a)) (q (w 0x1f2435587d10839 0x10fc01c844105d2 0x90c35083ad064a 0xc8a2b8c06505be) (w 0xebc12c888b05d2 0x1a8419284410d56 0x131a380c2450d52 0x1a7443484a38946))) (q (q (w 0xba4191862701ae 0x1aac1d782591116 0x1f6438083b50882 0x1f2444e85570fa2) (w 0x15c41b4843f0996 0x91435986a90d42 0x1a940bc806505be 0xfec03243af8222)) (q (w 0xed21fdc1110d4a 0xfec1cd87010d26 0xebc21f87c90fa2 0x19416f82450486) (w 0x5e608886a502f2 0x15320a1c37b0285 0x1acc35884830512 0x104c15a43af861e)))) (q (q (q (w 0x44435283af0d46 0x5e4357889d0fb2 0xba446442b58d62 0xeb4192877f0bd2) (w 0x90c24187c90ba6 0x120c44e87d910ce 0xfee03a886a875f 0x111401c841385fa)) (q (w 0x90c35088510b02 0xafc1708867048a 0x120c44e87d9075e 0x1a4c3dd43af8d62) (w 0x44435286b3112e 0x153443388508a9b 0x1a9415a83af0d46 0x22743ec80ad0222))) (q (q (w 0x1ac424181790d5e 0x1d7c42142b58d66 0x1a921d7c69d01aa 0x1a722a6c1110bee) (w 0xb8444b85718f86 0x155c428854d075a 0x1940bc86af0996 0x153608886a5056a)) (q (w 0x9642be82c305e5 0x123445f84450d56 0x1a7c1da832510c6 0x1f243e886b30cce) (w 0x5e435787930aee 0xd3c1b482b508d2 0x15f608886a50a9a 0x14e42d382970bc1))))))))) (q (q (q (q (q (q (q (q (w 0xfcc1e082b708a6 0x1114355856f04b2 0xb842b888bf0822 0x1a7c353857d057e) (w 0x132c2ab84f70d66 0x21cc3fd87930aee 0x19423481790d5e 0x1a942a68369056a)) (q (w 0x10d42b845398222 0x4443528539112e 0x5e435784cb0aae 0x1a942fb8064886b) (w 0x10a435645398222 0x1d7c3558459088a 0xed415f82e10bbe 0x21cc3fd86b30a72))) (q (q (w 0x44435280650d5e 0x15be22286aa8a73 0x5e405682070a71 0x90c122854d0736) (w 0x44435282b500ca 0x10d41cd8693086a 0x19412282430a9a 0x2b608886a5056a)) (q (w 0x9fc12c856f0d59 0x180c02782b90576 0x114a088c2bf05c2 0xad61618179885e) (w 0xeb416f82d9061d 0x14e613c8362886b 0x1d7a1aec8df06b9 0x21cc3fd8459112e)))) (q (q (q (w 0x15c614783628a9b 0xe417e800b00e6 0x44608880648afb 0xe4e1ca8393049d) (w 0x4a628a852b0251 0x14ae46b85690fbd 0x1d841958259052a 0x100a2b4c3030592)) (q (w 0xdf41c08403915a 0xe941d3811704ce 0x1fec3d8845308b2 0x13222c0c8730f26) (w 0x177e1c283a50f5e 0x73c0e681b50355 0x74419284b68bd3 0x87a2fbc21b10c2))) (q (q (w 0xb0446d421f83a2 0xadc15e82ed058a 0xe82380c2590646 0x87a1d0c37d064e) (w 0xce4127421f8aae 0x7ac11447ab8682 0xaf419388da8f5f 0xb0416282590e02)) (q (w 0x13b42b682868e03 0x1c0415980c5006a 0x199c34f86a70582 0xe041d247bb8822) (w 0x154273856b11ae 0x199c34f87bb0576 0x13cc3d882590822 0x21cc3c987d10f66))))) (q (q (q (q (w 0x1ac422286ab0f92 0x102c0df47bb8d4a 0x10240df47c3848a 0x1a7c35385808f9f) (w 0x100a2c0c3db093a 0x2841b04403822e 0xb24214858090ab 0x1ab405684410d5e)) (q (w 0x44e12c81128b03 0x22f42bb8701056d 0x7ac2c6470184b2 0x3fc27585248b1b) (w 0xfa4141889881ff 0x1a9c12c870107c6 0x20a41dd86670d3e 0x160435587930f92))) (q (q (w 0x1eec292c6ad0d62 0x114c35745818d4a 0x6fa380c3f10816 0xd723ddc24504da) (w 0xc3c15b824504f2 0x1e4c2bb828904b2 0xeb415f84450d56 0x19a2432c5810d46)) (q (w 0x23422985cf0a22 0x6fc301836307e2 0xc3c12482db0546 0xeb415f86a90f76) (w 0x21943568429015a 0x160435184350d5e 0x210c22884c88b9f 0xb3430180d90d3a)))) (q (q (q (w 0x15b2432c4f70bca 0xaec46b805509da 0xad4432856d84b2 0x1f0c1da83f10d5e) (w 0x199c34f87bb037e 0x15dc27b85c306d2 0xc3c3e786ab0f26 0x1a8c2e7838d071e)) (q (w 0x104435480ad0b02 0x219421487008f9f 0x6fc3e183b50d5e 0x170c1b486ad0f76) (w 0xe341c7830f09ee 0x2b42c086a30b9e 0x11b22e7c7cf0d52 0x173a380c7c90ba6))) (q (q (w 0x16062c080ad08ea 0x1604352843f04f5 0x173e0ce81ce84f7 0x1aba3ddc1c30789) (w 0x92418747cf9112 0x94c291430f848a 0x21962d385a906a2 0xadc086828101fd)) (q (w 0x21941de825907ce 0x116c22984c108da 0xdcc1bd864903f2 0x199c34f86a706d2) (w 0x189a07fc2b505e2 0xafc1da8897075e 0x7e406182ba83f3 0xd5c22286ab04b2)))))) (q (q (q (q (q (w 0x107c41485d301fe 0x1e4c3e485c30aee 0x6fc35783f109ee 0x2b420886a9087e) (w 0x1ac4178827b061e 0x220434e40ff8b02 0x3fc29286a483f3 0xda41bd88ae84f7)) (q (w 0x1f1423584c28503 0x170c2f284530502 0x9fc35884f70fba 0x1abc214827b0b02) (w 0xfc420380ff0d5a 0xc3c05686a9037e 0xfc442341bf84f6 0x1f24414825907c6))) (q (q (w 0x1ac40df86ab0776 0xc3c05680ff0d5a 0xc942b140ff84f6 0x6fe352858101fe) (w 0x1e4c45e82f10839 0xc942b186a484f7 0x2b423a81be8503 0x174c3e440ff81fe)) (q (w 0xebe3dc84c6837f 0x233a1f3c2f908fd 0xdf4179446b8592 0x1e4c2ad8577117a) (w 0x189a260c2c904b2 0xc8c174803b0682 0x1aac12c87f7064a 0xee07f80ad088a)))) (q (q (q (w 0x11641c0857f0805 0x11ac260855b0742 0x170c2cb82c90852 0x1e4c45e857709ee) (w 0xbce1d082f28807 0xb042ea837d0b59 0x16fc12c82f3058a 0x15dc45e84030d5e)) (q (w 0x1ab427b87930b2e 0x1a7c35382810076 0x3fc234849d0cce 0xee19286a5015a) (w 0x170c23584450d59 0xfc420384f70d5e 0x2012140c6a5015a 0xbac16282c1005a))) (q (q (w 0x1f142fc887d057a 0x107c2bb836f04fe 0x1f3a016c2590f26 0x165c01686ad087e) (w 0x1a9c14084f70d56 0x1a941b786670d3e 0xec25980ac805b 0x13dc2f2802d0b8e)) (q (w 0x189a016c6a506de 0x12dc0e882818b1a 0x171c179c03b015a 0xe8627b85e50aa2) (w 0x1302201c2590add 0x1ab422286ab0ad2 0x199c34f86a708d6 0x13dc2e186a508d2))))) (q (q (q (q (w 0xb41d087930aee 0x1562235c3f101fe 0xaec13c82b105ba 0xe143248049056e) (w 0x1254211843b0d4a 0x9641798493049e 0xe841b484070d56 0x13dc2a887930aee)) (q (w 0x11ac357840b01fe 0x12635086a9015a 0x124162839f0b59 0x1abc20386ab04b2) (w 0x11a434f86a708d6 0xe041be8793117a 0xb405683a10d4a 0x1544140402d81fe))) (q (q (w 0xb425c81d109ee 0x11e2016c0ad0076 0x4bc34d403b8bc6 0x23342d786ad084a) (w 0x109c21482790772 0x114c15b83e30d3a 0x13cc2bb882910d2 0x1e4c3e485510b86)) (q (w 0xfc41da825909ee 0x74420486ab04da 0xb4032833b096e 0x1a72024c0ad01fe) (w 0x180c1da80d90b32 0x12dc0e88049059a 0xb4032826d0676 0x218a024c0ad01fe)))) (q (q (q (w 0x12602482818902 0x12ca179c19f0395 0x19419d80490502 0x126056802d01fe) (w 0x119a0fcc0d103f1 0x1a742138281844e 0x15442f288690986 0x12040e887b709ee)) (q (w 0x211420584b30972 0x1aa435080490d5e 0x3fc032833b061e 0x7e2024c0ad005a) (w 0x7e61d683b105c2 0x1a4c1db888d0221 0x19241b480ad0676 0x3fc016806506f6))) (q (q (w 0x10d2088c0490d46 0x1922187c0650676 0xa7c0fc852b070e 0x1e4c2a685510aee) (w 0x96c34f86a709ee 0xb8415f83b1069e 0x100c20884b903a2 0x1abc08883ad04da)) (q (w 0xcec0248369061e 0x2b401680ff00ca 0x1ab4214854c8223 0xec415f82e10222) (w 0xda418786af075a 0x3fc032833b0092 0x12ca016c0ad005a 0x23c276404984da))))))) (q (q (q (q (q (q (w 0xd8a07fc0c5015b 0x5d427741118726 0x6bc3d041f982e2 0xe4e2498478861f) (w 0xe9a1d0c53d0321 0xbe442a4403865a 0x10262cd83a6880f 0x7da212c2f10645)) (q (w 0x6340e444358f7a 0x9543f284f088d7 0x24c33485750a16 0x1a9c068864906f6) (w 0xb4269869d0cce 0x12f425f835484ab 0x1ac417885850776 0x1acc192833b00ca))) (q (q (w 0x227a1aac27f099a 0x13c25ec0931122 0x36406886030c92 0x1aac3568355076a) (w 0x1abc34e8441087e 0xd5601684cf09a6 0x12fe049889110f5 0xb444d83550d45)) (q (w 0xc5412a83b086ab 0xbfc19a86030966 0x2114172845f0d56 0x133435786b30882) (w 0xb435486a1099e 0xb444d8355057e 0x134401642558d46 0x133423a86b286ab)))) (q (q (q (w 0xd5601683550d4a 0xed426988970d39 0xd5401684d10d4a 0xe3444b83b088eb) (w 0x1a94357869d108a 0x1a8426884cf09a6 0xd5412a802d0d52 0xc543dd402d88ea)) (q (w 0xf121aac4b704ab 0x9e43b044758626 0x123c246838a8983 0x13c613f83588987) (w 0xe2a292c2cb0749 0x13b22a6c3fd07fe 0x74c10d4559812e 0x86c0d984c68ab7))) (q (q (w 0x5840b384e88ad3 0x15fe04c84ea8adf 0x16061cc8397049d 0x16160b0816701d9) (w 0x19b22c6c1b70401 0x166e3618011001a 0x166a2d6c2cb0c09 0xc2c23c459b800e)) (q (w 0xc4441545af8626 0x16fe13f841a8623 0xd1e1a382450695 0x8341a5c6c30b35) (w 0x9d400b459b841e 0x1dcc2ee45d580da 0x66c24a847a8bc7 0x814101834a8337))))) (q (q (q (q (w 0x180e04980c48bf3 0x189e40088111049 0x14d4324c0fb02ad 0x209c09087788ccf) (w 0x51c0db82148cdb 0x1a6e21684c48d27 0x732350c13111b9 0x14c40f946a3820a)) (q (w 0x1a9607e88068a63 0x54a353c7f90e8d 0x1440ab46a98a6a 0x14c629881588d57) (w 0x54c0f980fb08d5 0xbf2235c53509ea 0xc5425b46ad861a 0x1abe1dd846e862b))) (q (q (w 0xaea2bac2cd0ae9 0xb3422d46b384b2 0x1de6138878a8ee7 0x19823dcc2cd0c21) (w 0xae23ddc6df0122 0x96415e47bd8592 0x136c44947cf8e96 0x1fde40c84ca8fbb)) (q (w 0x14b609384eb0a59 0x1d0c00680070acd 0x20660be80069023 0x1b6400680070ce1) (w 0x574224810a8ce3 0x191e32382b88217 0x19d2338c0110ce1 0x1bb4003800d0022)))) (q (q (q (w 0x215608181ce9057 0x126623d86770931 0x1bba431c3850a49 0xbc4084486584b2) (w 0xd9c150828e8213 0x21ae2e5847a90cf 0xefe27785a9077d 0xae22d4c27f056d)) (q (w 0x79c003487b84fe 0xdbc1c2865490fb 0x2246241861c9103 0x224e21f84410b81) (w 0xe6a44bc3bb0d89 0x1ffa44cc243048a 0x226442847ff9102 0xda419283b09103))) (q (q (w 0x22b602d815c9137 0xb6e16d82e1049d 0x12d425b82710819 0xc4c122859c881b) (w 0x1312189c40d078a 0xfcc22a459d899e 0x22fe0d78190915f 0x23162338441081d)) (q (w 0xeb2464c4df10c1 0xb8c12748cb908a 0x2336053836085c7 0x21d6267842910e9) (w 0x1ba2467c121082d 0x72246bc4d109a6 0x1e2443948db83c6 0x78c25c47898776)))))) (q (q (q (q (q (w 0x237e196863491bb 0x110c3c548e18c86 0xafc1d648e384da 0x90c43c87b691cb) (w 0x23a60c3834a91cf 0x192a475c2c90d91 0x6141a548ed8122 0x13fe1c884fe91df)) (q (w 0x172a1e3c239078d 0x134c10e45cb8472 0x209e267882691e3 0x22e2347c0110d1d) (w 0x133c41248b9899a 0x1f0e12387c291e7 0x22222adc4cd0ab5 0x1f3401c488989b6))) (q (q (w 0x6e60dc888a91eb 0x14b2313c4cf0c4d 0x1fe4206452d81ba 0x179e26a85e6881b) (w 0x17ba3bfc4cd0efd 0x134c1d745ef89aa 0xe2e1e7838a875f 0x15a22a6c3cd0a99)) (q (w 0xf3c261456989a6 0x1a9606d86a48987 0x1022429c3cd10a5 0x1f342be440989ae) (w 0x1e763f5879c8afb 0x2212347c0f90d1d 0x133c15a47eb89b6 0x1a8600586a0856b)))) (q (q (q (w 0x1fda2efc4d10bbd 0x133c336488589a6 0xb2c02882ba8cdb 0x1b64338488b84b2) (w 0x19dc24d847a8ce3 0x23de1dd83e48937 0x23e61c287b10745 0x72a47dc2cb0bf9)) (q (w 0x143fa48fd836e 0x41420641ab8356 0x2406039847e91ff 0x240e00680f901c5) (w 0x144e289854503ad 0x14622a2c2590fe1 0x1fc63ef857b04b2 0x24163a683f30eb5))) (q (q (w 0x206400680110a9d 0x442d1481982fa 0x241e3a38007001a 0x130e26384c30991) (w 0x1262484c275004d 0xb642334499833e 0x24361f987729217 0x243e3a384830e85)) (q (w 0x442d184831021 0x24464878007001a 0x1c006801101d1 0x654347491387a6) (w 0x245e2418756922b 0x2466332837b0e49 0x1b32147c2a3051d 0xfcc253491b8906))))) (q (q (q (q (w 0x247e0538362923b 0x2486100820b1229 0x2372491c03d0175 0x24540e54925864a) (w 0x9b413584b8924f 0x67c0ca83c49253 0x162e178858a878b 0xfa23b4c4cd0ed1)) (q (w 0x11d425c492b84b2 0xcbc252492d896a 0x24be266838b0a9a 0x18e400680110c49) (w 0x24c631c8625800e 0x4400680070b49 0x1e543cc49338e76 0x39249ac04f0f2b))) (q (q (w 0x3e449bc011000e 0x126a49cc1cb037a 0x195249dc1e31226 0x3143cc893d8122) (w 0x484048865e927f 0x142c3df81f303ea 0xeec38e4941927e 0x251613f87169287)) (q (w 0xb249ec09b1279 0x48436349478886 0x1c34049498d6a 0x1e0a4a5c00d0022) (w 0x3400a494d89ae 0x252e394894a802b 0x3400880070a9d 0x44408454f8e6e)))) (q (q (q (w 0x1aa635484ca9023 0xaf24a7c4cf10e5 0x254e12c895180ae 0x55a4aac16d0439) (w 0x14c275495780ae 0xf641ea84b280a7 0x208c3af86f292b3 0x256e3cd86c69047)) (q (w 0x21e2467c429119d 0x6e24aec65b0ca6 0x90611c82370482 0x16261bd84d30b11) (w 0x257e26782cd10ed 0xd4221ac43506b1 0xb3c0bc496186fa 0x175e0fc85d682f3))) (q (q (w 0x258e1c0837d0ac9 0x12460d985d70921 0x25822ebc3331129 0x4040a948958702) (w 0x2596163823c92c3 0x72a40bc2f9102d 0x16f420b49678342 0xcc4199838a92d3)) (q (w 0x1794251886092d7 0x128e27b87a909ee 0x12da3d4c09709c1 0x134c2cc496d867e) (w 0x10ce28a843292df 0x14562148969129d 0xed41d8839705b5 0x1dca1cbc68b10f2)))))))) (q (q (q (q (q (q (q (w 0x19dc17d497182ee 0x225407642fb88fe 0x25ce1c285868cef 0x25d624a81e7096d) (w 0xac18482631009 0xe8c1d284c7053a 0x179405c80b7018a 0x151c28384f30f62)) (q (w 0x2441c281f50a96 0x7442cc426389a2 0x21400c880c853b 0x660de81c1010e) (w 0x16620e0c4df0ee1 0x2384254430989be 0xc6c19a83b08a8f 0xecc19b82da92ef))) (q (q (w 0x135448e49798762 0x25ee04888c6923b 0x17da4bec16d1085 0x10122fbc4cb0aae) (w 0xfa61f283e904c2 0x126a2eac5d508cd 0xdbc263497f8386 0x1fde09087f69303)) (q (w 0x20ba4c1c82f0f6d 0xe661d983b50732 0xed24c2c51b0779 0x121c237498785ca) (w 0x121e2d380ed077a 0x25b20dfc1bf08dd 0xf1c1f7498983d6 0xb7417143c7888a)))) (q (q (q (w 0xb8e32481cc85bb 0x72a1f7c12103e5 0xc3c0f946498332 0x137c2e385f69317) (w 0x17de26f829c8b8f 0x171a4c6c3bb0a29 0x6ec18945c78bca 0x230c0fa41bb881a)) (q (w 0x26461f98790931f 0x264e44e85bb0835 0x26560db81bd0391 0x265e3b4889b0bcd) (w 0x16123ccc0570f31 0x13cc3cc499980a6 0x48404d81f70a96 0x267641783b09337))) (q (q (w 0x71a4bcc0d512f1 0x72a00cc1b70032 0x120c33141c783c6 0x26860bb8770933f) (w 0x268e104820b0695 0x8524d2c16b0ee1 0x2724d3c201028a 0x31204ec4e70a06)) (q (w 0x120405e45038ed6 0x1dae0f281ca817b 0x14941d1832d0c3d 0x199447d84028a4b) (w 0x100e3c08525070a 0x149616582c90c35 0x1e063fc82051229 0xf0a47dc31f0575))))) (q (q (q (q (w 0x70c23a49a985e2 0x814101894a88eb 0x26b610289269357 0x1cba4d7c0570059) (w 0x15c0aa49b1899e 0x3e400689369367 0x107c18e8356926f 0x4400680ae936b)) (q (w 0x26de026861e815f 0x1e4a4dcc16b10e1 0x20124dac861136a 0x1d0c40849bb859e) (w 0x221e0b688869023 0x344dec0e30391 0xb2437949bf800e 0x221c2e688889383))) (q (q (w 0x221e02b82ba8b9b 0x1c82040c3190101 0x80218cc6610126 0x1592057c937015e) (w 0x7321bfc38306fe 0x26c4da43838cce 0x270e0b588428ccf 0x17221c1c3830995)) (q (w 0x15c1c149c5831a 0x27260908464938f 0x272e1e883cd0949 0xc9c19589bb0b0d) (w 0x1f9414983589377 0x27361b6889d0b0e 0x52057c68f015d 0x1ad200ac0070022)))) (q (q (q (w 0x1f404249cf8136 0x26fe34789be93a3 0x1d524dec0e71379 0x36c0ac480f901e) (w 0x6bc0ec49d381ba 0x87e10f838293ab 0xe0e2b7851f0201 0x8624ebc54d08b5)) (q (w 0x12da10cc1d102be 0x96405843c5878a 0x276e01784ea93b3 0x3400380110b3d) (w 0xcac162878293bb 0x1c008859493bf 0x1c2c3e349e1801a 0x3023e3c68d0e7a))) (q (q (w 0xd92108c2110292 0x21824f1c27906d2 0x125425a49bb9376 0xd96174836493cb) (w 0x193a4f3c2ed1009 0xcb44a649e986e2 0x27b64bf888293d7 0xa1604c828506b5)) (q (w 0x1afa4f7c1d10efd 0x24406249f189a2 0x1a3c00882fa93e7 0x1f0604887c093eb) (w 0x19944fbc0911001 0x4843a849f98dc6 0xe1447949fb8dbe 0x1f0602b87c093fb)))))) (q (q (q (q (q (w 0x27fe090846b0995 0x26fe07c8011137d 0x84a500c0d311a9 0x4842984a0391fa) (w 0x23b647686b48a63 0x5bc30380910bf9 0x133c2c94a058f76 0x281e397872b0f72)) (q (w 0x4400680070cf9 0x282616b87828cfb 0x27822d8c5b10395 0x9643a549e18e7e) (w 0x19f638d867c9417 0x218200ac6150029 0xe143324a0d8ffe 0x28461c28660941f))) (q (q (w 0x284e0c2818913c1 0x2856062804d0bf5 0x285e31080910c55 0x286610182051261) (w 0x13c250dc20f1261 0x1a3a50ec0c510ba 0x8344084a1f8d4e 0x83c4994a21841e)) (q (w 0x83c106867c9447 0xbcc4498498944b 0xb5c0b7866c944f 0x524034466d809a) (w 0x83c10689029453 0xd36124834c9207 0x189a49dc1db1275 0x1d52313c3850122)))) (q (q (q (w 0xb243ab49f993f2 0xe9c1648a109457 0x1d141318664945b 0x28be37187130d2a) (w 0xe8a518c77f0ead 0x76c47e4a2d945a 0x1d5433687589467 0x1972336c6e30c3e)) (q (w 0x26b24cfc99f0bba 0x1d624d6c1e30ff2 0x22442ee4a319462 0x28d630f87850c36) (w 0x108251bc0570a61 0x23e42a54a3987e6 0x28ee106893091f3 0x28fe3108a3d841e))) (q (q (w 0x18ac31e863f0c4e 0x83410789e09483 0x198447c88009487 0x1b7c3a88a430f76) (w 0x288e1068a2291f3 0x236e00880e311b5 0x3407c868f000e 0x19c2522c20d041e)) (q (w 0x234c47c4a478fee 0x199247cc4450882 0x189e3ac87550c4e 0x292632680930da5) (w 0x2912525ca0f10c1 0x275c22c4a4d8ff2 0x115e22b89f893af 0xc9446e83eb0399))))) (q (q (q (q (w 0xcb433649f991f2 0x11042228a408cdb 0x24cc4ff86709483 0x34c106822902be) (w 0x189c37149ff841e 0x19b452089ff065a 0x27e4222844111f2 0x5bc24b87728c4f)) (q (w 0x282419288dd07e2 0x125e2fd843f0c7e 0x31407d8a0512ad 0x168429a8511039a) (w 0x15c526866d874e 0x9d404447738a4a 0x12dc0e5878b0102 0x1dcc19288dd149a))) (q (q (w 0x2063138497087e 0x28fa044c7f90625 0x18ac0e5818d04c6 0xc4e31b86230c5e) (w 0x1ebc0c28a451405 0x1fe4040831301a6 0xb5c0b7845a8103 0x10fc31f449787e6)) (q (w 0x18ec27b85c3092e 0x62a24bc6430bf6 0x125c064843f029e 0x19b224bc6270102) (w 0x125c21f80570a4a 0x6341968a2e8cdb 0x19b424b80810396 0xb244c88736892f)))) (q (q (q (w 0x284c0e589070d1e 0x83c106822902be 0x1924109466d81a6 0x204313866d109e) (w 0x20624b831301a6 0x6ae0e581ab0399 0x20424bc1cb036e 0x291a040c627029e)) (q (w 0x6640c68a23041e 0x1fdc30c46498396 0x291c499466d8c0e 0x1dce0e5818d0332) (w 0x1972324c0810c91 0x1a14381873504c6 0x222c33642638db6 0x98c04087930aee))) (q (q (w 0x189c32481cb031a 0x8a40a3877284c7 0xc4c040826301a6 0x1d4448b86ae8103) (w 0x120c1ba42638eae 0xc4e3a5874d0e92 0x204313814f092d 0x7840ed8a1a8103)) (q (w 0x238443046278102 0x78c3138621070a 0x2061ce808103c2 0x189e27b85971459) (w 0x2222324ca0f11e5 0x2864040466d941e 0x18542cb88628d5f 0x280434784f70cb6))))))) (q (q (q (q (q (q (w 0x25ca30ac207040a 0x2784347865b0592 0x65430a8207040a 0x20435781e10396) (w 0x185632d89dc8103 0x1e0c51a82d71421 0xcb427b85db10c2 0x8144ee46af893a)) (q (w 0x1dce103865b0406 0x22a42fe82d70cc1 0x120c2f348638f06 0x208e0a788229117) (w 0x25c240cc7371031 0x8fc47348f989ba 0x5e6267817891cf 0x22ba409c4d11025))) (q (q (w 0x6f447e48af89aa 0x24e60a2893892e3 0x62219c3cf0865 0x31c1cb4019837a) (w 0x44640d8110872f 0x275a0ddc7f90375 0x91c4734991899a 0x135e26b85d6848f)) (q (w 0x21da2ebc4d11301 0x13742e64877899e 0xb2e16586b28b9b 0x244430a84291025) (w 0x1d2a409c93313c2 0x15c2131c75904c6 0x219c17e830d0492 0xb5c2148618861b)))) (q (q (q (w 0x112a16bc45b08aa 0x94413b4455829e 0x185c4ef87f084ef 0x21843c182990c16) (w 0x1aca14cc793117a 0xb8a2b8c45b0f1e 0x53c308875d009a 0x1f2c31a81e101a6)) (q (w 0x11ba171c08110e6 0x7443e485d31186 0xeec220872a8f1f 0x12a404087310f1e) (w 0x20439884830e5a 0xc742d847f1887e 0x23840f087c90ba6 0x1cbc39984830fe2))) (q (q (w 0xb8e040873105c6 0x24431a87ad0cad 0x18fc1ba863c8b63 0xdd627b85e50906) (w 0x18fc2f384450c75 0x190c32083750906 0x634100862a86eb 0x11c408d808d0122)) (q (w 0x174c18e8155142a 0x132c3e487cb0a22 0x120c026816f10e6 0x1884320863f0bf6) (w 0x18ea0aac64306ea 0x10fc31e83bb0882 0x55424184a90f1e 0xe243b443758c82))))) (q (q (q (q (w 0x1e4c27980ff0aca 0x18dc317832f0652 0x11c62fd804d0c46 0x1902084c1090c65) (w 0xdd61ba862108e2 0x34406c80d70c86 0x20431a42e385c6 0x67c04886d488e3)) (q (w 0x1e4c27981cb018a 0x184432b804d0f1f 0x11c40f080d30f5a 0x1fc61718081042e) (w 0x18ac0cf82230395 0x18842798a150122 0x34406c80d70f26 0x2852171c2e30fe2))) (q (q (w 0x1fc63c984f3142e 0x1e4c27985b10189 0x16c44d686d48b63 0x20410b8611009a) (w 0x230c06986349187 0x2392461c08105c6 0x26b417148e586d2 0x12ec06c80d10fe2)) (q (w 0x11e2171c8c305c6 0x17d41a448c3846e 0x212c17388e7876a 0x1da444d877e9097) (w 0x18ac08486209137 0xdec32641098906 0xbc42f949818da6 0x199439289190dc6)))) (q (q (q (w 0x119c13888e68be7 0x1ffc3b448e7876a 0x62a3ffc7330e62 0x27760a789d783c2) (w 0x1dcc33e89a91021 0x80c102889d0fca 0x26a615f89908ee7 0x4220aaca3d02a9)) (q (w 0x74444d41099476 0x4240c2889b8452 0x83410789068213 0x190408485f3030b) (w 0x18d43b982e302aa 0x8344a541098102 0xb8c4ee41558ffe 0x217c4ae47ff8212))) (q (q (w 0x1da41b4837b0762 0x1da41b4897892bb 0x84c07b895d0df2 0x63c4d483b292bb) (w 0xda41b986830dfe 0x26c3b483970b92 0x834512867101f2 0x13dc2e1895d1486)) (q (w 0x1c541cb85f292bb 0x57c3ff895d0e8e 0x784114814702aa 0x2043b9810905c6) (w 0x64c4b2853c8be7 0x1324175842f1322 0x198c1b481ad0786 0x275c1cb89791022)))))) (q (q (q (q (q (w 0x1d5c391809b0b92 0x1a443a0875b0dc2 0x17cc38787430e22 0x8a40af814702aa) (w 0x1dcc1718081029e 0x17942e1810903c2 0x42644e87e509ee 0x241a0aac0811355)) (q (w 0x23322f9c2050406 0x80c408477385d2 0x1d9c1ae47ff840a 0x111439b495d8766) (w 0xc9439d85e712cb 0x13141d889790852 0x13dc3b485e506d2 0x241c4f0891101f2))) (q (q (w 0x78410182050316 0x286410282031022 0x556171814f02aa 0x2d41fe822b0abd) (w 0x2784003800d0022 0x188c2a640b58426 0x2d40d6863f0c5e 0xd24252824d05fe)) (q (w 0xa7c1d88851064a 0x1da42628369079e 0x13dc2f285db0906 0xd3c040889b028e) (w 0xb8c0aa84710212 0x62e1068906816b 0x2d632080b50c85 0x1534253810f12ad)))) (q (q (q (w 0x83432b8387125e 0x22e4262894b035a 0x1bec33f872f0906 0x13dc2f285db0102) (w 0x51c0af88730f96 0x2594499422b8452 0x3e421485dd072e 0xe1e0a38a130426)) (q (w 0x1d9c11b80b306bd 0xe1c07b820d12f2 0xecc1d88325066e 0x120c45c84c506d2) (w 0xed21c3c5e50bb6 0xe341c782db10f2 0xe1c4eb447192f2 0x13dc084814f0456))) (q (q (w 0x2d40f0822902aa 0x11c44eb415585c6 0x55439987470e2a 0x4241718081029e) (w 0x277405a4155816a 0x1cc4388847105c6 0x20405a81550e86 0x24c205ac10905c6)) (q (w 0x6241ba410983b6 0x8a41038203120e 0xb8c05a82050212 0x8ae23183b282ab) (w 0x6240a38a3b06e9 0x1fc21bac643016a 0x83c0a588e705ca 0x5541ba883f1262))))) (q (q (q (w 0x2d417180810c6a 0x280400c894a82ab 0xdd60f08229028e 0x15c19b87fd06b9) (w 0xecc1d8867d057e 0x21cc1b4837b0f66 0x185440889070ed2 0xc6a1c3c2070406)) (q (w 0x84a19bc3b1066e 0xe1c50084638032 0x2041ba8229028e 0xb8c05a815503c2) (w 0x1da41b4822a870f 0xdd41c3820d1022 0x78411481470102 0x8ae17180b502aa))) (q (q (w 0x8ac00cc019120d 0x7845008229028e 0x2d605a82e302aa 0x287c003800d11b5) (w 0x1fe424e820301f2 0x240a0aac14703c6 0x84c0e680070022 0x5540a387f911fa)) (w 0xb8c0aac1e30452 0x8cc2c140b5816a 0x233c20c89610526 0x8ae2148121104e))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220456510832650),(3,125356406571143),(6,125356406571147),(8,125356406571155),(10,98967590404112),(11,62871522110311706454532236),(12,74960153099145093634457720),(22,1425454),(28,8634067138824709439682),(29,1099011914909565140),(36,1121530462131069129),(41,1823994136123162639),(50,1094498417932353582),(64,869295341987176495),(68,9187568551774012244148),(78,27203266172774358056132618),(86,1842008533760188443),(87,8412697185146740506780),(88,13208413754460270772294),(89,107214867234971),(90,1089977224977711151),(94,229264617111644),(113,873790146729820294),(114,873792345753075846),(115,873796743799586950),(116,124804368777350),(118,14905419600110310195234),(119,873793445264703622),(120,873797843311214726),(124,13087703212),(127,15090724718074006839310),(128,161635054714919),(132,869296445190406296),(133,6715407572583371096198),(136,8412701696994047139994),(137,891425031574052344718624047176),(147,10994520702001000833034),(148,2150183021712667094620374800023562),(149,10994736881380184383498),(154,8966176068551893532811),(155,8633918497494601515146),(161,8356652368420498398775399040696349),(166,1013428677374058641),(170,136902151168160),(188,1657386792259428429),(194,136352395141240),(197,1116998822003974264),(200,168229171789875),(201,168232929886259),(205,1121529913046163637),(210,837769598330101906),(211,1089973376620331187),(212,1089971177462849682),(213,73148498426729669506531502),(220,1117026313418997970),(221,9187568551774012244147),(223,576524531696156722),(224,6510092336),(227,136902151168178),(236,9150125523854793474088),(244,1558308700170182715),(247,1116994424628682904),(252,123616834470152191827386402),(264,544751652587908354480348020884),(268,175934277034049),(271,130872972058111075510771726),(277,33618574504571577917877892502930971457981356826664),(286,14794739153262386675778),(288,16644989123),(291,1085491218744606873),(298,16443654365),(305,916150591401302634678472015922),(308,183624683593798),(315,8560262142083443261511),(317,576523981134979160),(320,72846488539933674397180065),(322,1558304301049856011),(323,12175328519691929477130),(324,1090000317541212365),(327,128656887865482),(332,38218225862746365319227582082594799632),(334,12416188481),(336,120410617782426),(338,1094498968359362743),(341,123709555318944),(342,1121530462130938039),(346,202317723664461),(357,1504258906900275214),(363,911194596387726154242517114928),(365,8412728724089973784721),(366,8892357580805304238225),(369,869295344202022959),(377,133603213639863),(381,1094498968896159890),(382,133055135768722),(388,6510092344),(390,8929278094395086880906),(391,4206308040108019122216),(392,68917073748282960992862402),(393,940907578724466818134221725798),(394,1121517817747382456),(395,14832279698),(396,1080983767806246939),(397,72846193360509895997669536),(411,72846193360509894789431449),(419,136354476007576),(421,12215287980),(422,9150593986187239162008),(424,14942313105852063088706),(426,1121529362955043000),(430,1089992070801293514),(434,990912328102002771),(447,123314123386407213708361757),(449,2069053387227290710121212287442978),(453,279807395206457740615961870370),(457,1121529913046376658),(459,8412728714190879137937),(460,75264044999732556069077149),(464,219906218295347),(471,63777848959032),(478,194620672491619),(479,282281160255261575416230772770),(480,194621209395299),(481,190221619183645),(482,75263602219316446341030067),(483,1089998668676251814),(499,1094498968963268755),(500,891425031574052344718489354278),(503,1414189110826254383),(507,6510313560),(509,1053958323832209555),(512,7627077366491404415415201427030088),(513,1116978479159574625),(514,13282196226605859799080),(515,1094495670428213395),(516,4464634540575601393744),(518,1121530463741853880),(519,136355080093896),(521,8929278090550621724846),(526,188023401283666),(527,3514715),(528,576527279736946744),(529,98967724851246),(530,1540294300586934342),(537,277331515939561726010775109666),(538,3394610777814538207258),(539,576510785586020422),(540,57495885390120745179905880672369655842),(542,1121529913046130869),(554,131957100691503),(555,74962034730088806090735663),(561,56221802895118341627912336),(562,70372703944730),(565,130873009199293903900368938),(570,16443654361),(578,94909679945352030904270907),(579,549957784193497929607120731413282958934050),(584,19940793260981850140194676532354359330),(587,8929260061856649109678),(588,9150679559526753444023),(589,1117026313418735794),(593,576527279267217473),(596,576527280542253112),(605,1121520015226888345),(606,58829979230222),(607,481935743770664974),(608,1504313883556110433),(609,7707632598611867240324273124212770),(613,3539072),(619,193522167455817),(624,213859441065994),(625,202868486209644),(626,216058464321546),(627,218257487577098),(628,14315123789751604543522),(629,222655534088202),(630,224854557343754),(631,15089887040847405711394),(632,1558304301117038618),(633,3514655),(634,3547451),(635,3383424),(637,2269453),(638,3481873),(639,68917073739262014017216666),(641,21542158350),(643,3514653),(644,3383583),(646,40686628061198),(647,70374851321870),(648,3547423),(649,30225506930340933205819426),(650,62129588420650),(651,14794739135668052885538),(652,103375628089504463544025158),(653,3187043),(654,1121523865061335251),(655,3186983),(657,15090940898555118239778),(658,131951059804241),(659,3350823),(660,3186987),(661,55497419007053436558229601451265015874),(662,2435231451799768883210),(663,4722659243236857823246),(664,3947868971642804027406),(665,576487143736918030),(666,3547439),(668,120960977158219),(669,3186995),(672,3350835),(674,1612355194636263462),(675,74961665642069550936522808),(676,136902151168166),(678,299615645683329272013247643682),(679,126455918198886),(683,3547457),(684,1842008535437951003),(685,175929981149237),(686,3285347),(687,2028478672963555933725056765018140),(688,3285353),(689,6510305368),(690,15052993570294320398402),(691,1089951383434608754),(692,1711543786435780661),(694,826975986577288458441941598242),(695,117269494144196338226946082),(696,38689795660259783413727246),(697,188571210792974),(698,62127104802833),(699,3514703),(701,3187027),(702,8929278094949205311692),(703,1824007881293578267),(704,8412728729037172129949),(706,122105197422654854925770786),(707,70375254491216),(708,522467590057500701),(709,34760565385583355289632859),(710,102816485294234),(712,1121523865665077401),(713,70375657046030),(714,1080944184179867760),(716,8590467128),(717,12953501853),(718,208914994831468),(719,702641815480746012),(721,1116972981198831736),(722,1053922586415644778),(724,1504261105521393734),(725,6510305360),(726,100065222598737),(727,133605831155925),(728,67705786326524501416173582),(730,1026926830194925743),(733,3416427),(734,3481963),(735,1630361895557619754),(736,15705358563),(738,1666398390298755122),(739,1855619942184616001),(740,70372704010266),(741,1859759),(742,4169450602750603173935),(743,102816619479187),(744,1950108670390321181),(745,3449203),(746,596758433233548811791408177292),(747,208914994700379),(748,16645005533),(750,13872496542763753201752),(751,59380138115101),(752,14942407690241203339330),(753,15532703509397612847192),(755,544999334170386520),(756,1089973376687325330),(758,576523980396781594),(759,113652604392412726822567977),(760,133605831188693),(761,136352395387000),(762,123709354016928),(763,12415934529),(764,12953542838),(768,576519583088468048),(769,157236269916174),(786,125356406571160),(787,1080949681066614872),(803,190770636734478),(804,114857103151077851686330465),(819,576514084792131643),(820,19193348113),(822,12987624806369073176673),(824,102266662387770),(826,864771402066083904),(827,2028481148842970340620963707944994),(828,1121530463808848081),(830,119858848432218),(832,1008886590141939808),(835,21476352065),(837,123708816728209),(839,125356406628524),(841,105565130203292),(843,1558304301049856026),(845,1711438234930470957),(848,8929066404873044705419),(849,127005942538415),(850,255045873673483133110347685898),(851,15369437304),(852,576487143736950822),(853,1360113478899384337),(854,133055739748498),(855,599235523049505845423350161505),(857,183625354706958),(896,576524531696156754),(942,8264925050529462878257),(943,864786795631353905),(944,1504264404861722698),(945,196819561537603),(946,196819561537571),(948,8121114716),(949,136901480038553),(950,9150621011627119288416),(951,1035911485300023401),(952,8590467120),(953,990912327095394387),(954,36574175489444981777039408),(955,1008908577555570715),(956,131957033582809),(957,1035947773545725979),(958,2842752),(959,66528171720760),(960,9187347846252125937843),(961,70375254458448),(962,8855473062466563088465),(963,3481959),(964,4722884455657577693222),(965,131957033582792),(966,12281389107),(967,601706565727819281066868580366),(968,576522881690370096),(969,3506304),(970,70374851567630),(971,12282380327),(972,157236270161967),(973,11142315338119512449038),(974,9150666047628291735610),(975,8965991420966902775942),(976,4206308037359240052776),(977,837771247731761298),(978,208915330334773),(979,13577348635934796931113),(980,1751936542890541083),(981,9187505488733100589209),(982,725165861937872960),(983,1121502421899804825),(984,3514721),(985,3481935),(986,70374113460238),(987,1085491219751575712),(988,1008885488952279121),(989,1080966175620202523),(990,1504264404458881038),(991,3416379),(992,32438747480093),(993,1121529364297220297),(994,576519582350270546),(995,594245071879327059109264850984),(996,3440768),(997,3481903),(998,14765744323),(999,12323506031599903391758),(1000,3449175),(1001,30226244885682721344733194),(1002,136354475720793),(1003,1585320401054597185),(1004,3416445),(1005,1666395641519816795),(1006,1657386792527921249),(1007,14315123807345938333762),(1008,133606032556210),(1009,16309330098),(1010,3416411),(1011,16644571265),(1012,16644833409),(1013,13577312604388663763017),(1014,1089990969476669504),(1015,16107372673),(1016,6862891440534371434543),(1017,8634085096041432768608),(1018,126455515504774),(1019,576519580135342127),(1020,16711983288),(1021,3481969),(1023,133053860503666),(1024,1414189110826229786),(1025,102266997932188),(1026,30226244885683271100547082),(1027,30225580694794831592177674),(1028,32342455320772238196957224),(1029,11142315338119445266446),(1030,119306676412550),(1031,9150639005139001606187),(1032,133052987965554),(1033,7707929740795987887498031503999073),(1034,113643749955255696299327544),(1035,1094495670428459155),(1036,8486371567602402451558),(1037,14698438810),(1038,1585329197751664657),(1039,65591900464948588764602508),(1040,1080987620124303517),(1041,1080969473349263407),(1042,1711438234729144412),(1044,3449191),(1045,105565197271104),(1046,8412710712439907877058),(1047,9187505493132019597506),(1048,7084387452663326171179),(1049,8412728729038447247554),(1050,8634112159971199967296),(1051,3689758688492523159586),(1052,911162558709718156508953706535),(1053,1914056233065988110),(1054,1035928531555958918),(1055,106115020226720),(1056,30226503171627699851771914),(1057,532528),(1058,8892357587952331268290),(1059,1121529363693240532),(1060,133603213631654),(1061,74962256266682267476361360),(1062,1094477526070542490),(1063,106115221528736),(1064,123709823721632),(1065,2454431560583041301546289728946210),(1066,100617260753031),(1067,1094498968963555482),(1068,100065222189071),(1069,100067236249615),(1070,2842911),(1071,1013430876196315281),(1072,70375254491224),(1073,8855139796095882502232),(1074,126456722677824),(1075,1053962723422060682),(1076,21475369016),(1077,1099011912761753775),(1078,1630365194696540234),(1079,157234122432529),(1080,238052857880624),(1081,3473536),(1082,62129588469840),(1083,62129588273200),(1084,8412728726838417309849),(1085,1504261105521393678),(1086,9187505475537685807239),(1087,8590319642),(1088,1013429776415981724),(1089,1099011914909311159),(1090,35738087735338),(1091,183623811121199),(1092,193521630584924),(1093,544998784414572632),(1094,2744448),(1095,70373710807054),(1096,1089950282781990928),(1097,1974499),(1098,14942313113000029519938),(1099,1035927977571737699),(1100,121510666248348),(1102,3408000),(1103,190222692999197),(1104,3121280),(1105,8590884972),(1106,8121122924),(1107,1715941833282650200),(1108,70375254458397),(1109,8590819420),(1110,6494042137350181625991),(1111,13577348635934797389872),(1112,1585337444088897624),(1113,70373106712624),(1114,279804675381667572576101351439),(1115,16645005524),(1116,208915330392156),(1117,70376328355932),(1118,3514711),(1119,168229171830835),(1120,1878051077896093722),(1121,134156727894211),(1122,9150670557826466250928),(1123,8590147601),(1124,53332488683585),(1125,72846193360509896266252482),(1126,990912328639144093),(1127,13355951674954057474095),(1128,1441288784452689985),(1129,70376328274008),(1130,1085473625417711761),(1131,15033958529),(1132,1630361895557636173),(1134,1121523865061171383),(1135,123155503849561),(1136,136354475475033),(1137,128108541386927),(1138,123709554401361),(1139,614091105974057024825830146200),(1140,1085473625283657905),(1141,131953609941073),(1142,102266796474395),(1143,869294795721678993),(1144,21475369008),(1145,208914793455708),(1146,1053963273782313164),(1147,13208386729564038815782),(1148,1657386792259166225),(1149,183624415182862),(1151,75264635363083714307678375),(1152,1094498966211616915),(1153,8412584584159396249734),(1154,9150675058121249792105),(1155,136351522848888),(1156,128103306305670),(1157,8892393620598513311920),(1158,111225898316026437949587473),(1159,136355684065397),(1160,1117025760575848565),(1161,15235186860),(1162,1026923531660058796),(1163,1090003059340124272),(1164,1117012564825276509),(1165,136351656616051),(1166,13872496542763753201720),(1167,990912328102273181),(1168,8412557571358597554330),(1169,5760867891106229318638368031113226),(1170,1121523863517585497),(1171,1026923531727200428),(1172,136903225057464),(1173,196819494387750),(1174,1121529363692978356),(1175,62476170260689333168981113226119151650),(1176,12081004696),(1177,128654941454442),(1178,70374851567633),(1179,125356406571179),(1180,1026921332301193354),(1181,8965986916268032540844),(1182,119857236893723),(1183,1288149350664855566),(1184,70730203930465924903460878),(1185,8486484121854260568154),(1186,1008926170479853643),(1187,1974318),(1188,1053944579600277547),(1189,123157383315552),(1190,66526963761232),(1191,3473521),(1192,183623408468015),(1193,183625354657839),(1194,1441222257086570543),(1196,16711983320),(1197,91282533276818569756532750),(1198,599231896087867832412541714592),(1199,62129588011025),(1201,15052993577442286829634),(1203,133603012305043),(1204,1914089222441812010),(1205,2454451369437538270945343481118754),(1206,1121530462734844057),(1207,532536),(1208,1499317),(1209,70375254392861),(1210,1121529912375124149),(1211,75264524628598618993475744),(1212,8412728728487013326993),(1213,70372703838225),(1214,7583834159),(1215,1117027414071591090),(1216,981886983817895994),(1217,616566985757479877998930313376),(1218,213862125977699),(1219,1085491219751239825),(1220,1121530462734917785),(1221,777460802746692388027088846888),(1222,517976086736068650),(1223,1414231450345496602),(1225,576519582752784426),(1226,12282405030),(1227,68007980856425812438425703),(1228,247607957531410640065261748239),(1229,58829979476015),(1230,75264044999739153810210976),(1231,931004058040897553765512183836),(1232,70376328011793),(1233,12550848669),(1234,70373106638865),(1235,7084391996402779259034),(1238,136902151200951),(1239,1425423),(1240,131956428775520),(1241,166029477404714),(1242,576514084792131610),(1243,1116971880478531599),(1244,1950129011758063633),(1245,316946805901247178136090853386),(1246,7158165463545855164550),(1247,1026921882392625324),(1248,1080969470195408960),(1249,4362461201),(1250,98414881103898),(1251,828762945340440623),(1252,576519580135317530),(1253,1693423836756484184),(1254,576514084724908058),(1255,102266795941915),(1256,6789217058629136621704),(1257,166029410197518),(1258,9150125523854726365224),(1260,1612355194636263522),(1261,1823994135854727183),(1263,8590729289),(1264,131953476337776),(1265,986403777450582091),(1266,1121529913448792245),(1267,284756435243629658350480015370),(1268,7084252339178893434944),(1269,8120967248),(1270,9150679559526753427634),(1271,101712946683992),(1272,15033876609),(1273,157234122432526),(1274,8966144564797327704236),(1275,1414189110826229789),(1277,8855491099955487432747),(1278,1711429987989200925),(1283,8855473106449846763534),(1285,131956831289415),(1286,8265123215511143587928),(1287,1116978477548707933),(1292,12953542808),(1294,481935743770640398),(1295,828761299496566904),(1296,133053860257906),(1299,1117026314425426103),(1300,7674638263315078430856),(1301,1090003058870198353),(1304,9150675063618673508408),(1305,12953510069),(1307,481917599077490726),(1308,4722911480553876947000),(1309,106114416091288),(1313,131954348630128),(1316,981886983817609243),(1317,9150287692478605434968)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576581,get4 s2576581 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576581 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8aa084c1e10211 0xffc1f983fd091a 0x170c21084a91396 0x22742dd84f70bb6) (w 0x21da115c8730f96 0x8ac19283b5057e 0x10a441c88ce8457 0x484354822b0e9e)) (q (w 0x22742dd84f70b86 0x10a4457422b8c7a 0x1e941e583be86eb 0xe1e21488cf0f4e) (w 0x170c2fd890d0c75 0xb3435943bf89ee 0x187c3a789b70833 0xefe43987b3077e))) (q (q (w 0x11c639687f70da9 0x96c42883690985 0x57c11089c68987 0x67c102893a8b07) (w 0x18540f0862a8c2b 0x2d417185830452 0x1cb446f87748df7 0x8ae115872b0e66)) (q (w 0x18f43fb80df070d 0x16ec27b85e50b86 0x115c11583db113a 0x4e40e884690102) (w 0x185437d8109041e 0x160c11481e1016a 0x1eec0fb422b85c6 0x424107822b13f6)))) (q (q (q (w 0x185437d889d0f7e 0x2d417185830452 0x1e941e587a08457 0x18f421487f7119e) (w 0x22742dd84f70bca 0x241c1078456870f 0x5a40b283870c2a 0x8a40f0883f08d2)) (q (w 0x8ac31f80b505c6 0x160c11481e10df6 0x1db4210422b85c6 0x1dbc22d438791be) (w 0xed440f801688af 0x5c15f8456802f 0x115e4a787fb070e 0x10bc1fa88370a55))) (q (q (w 0x116417f845b056e 0xafc16d87fb0f66 0x1d3c00b894f04b2 0x1ccc38986950e8a) (w 0x3d40a483bf08ae 0x7840e880810212 0x104417185830452 0x2d411584450482)) (q (w 0x17fc261884a8213 0x78449843bf8c16 0x3b41c48350885f 0x1a1432e87a50992) (w 0xfcc1fe844f0e06 0x188c1c54457879a 0x114c197848f0c5e 0xbfc22b84ab094e))))) (q (q (q (q (w 0x52400b82bf05b6 0x20fc21780f5041e 0x1fec11481e103a2 0x13dc2f285db129e) (w 0x13dc1c385e5077e 0x90411481e103a2 0x5c15f8886877f 0x253c0a482590f66)) (q (w 0x1ccc483874f0c3e 0x5bc0b48165077e 0x78441f80810212 0x111417185830452) (w 0x78431f80b50456 0x5e17185830452 0x17042d785f10761 0x265407d86aa8213))) (q (q (w 0x11ac09089330c32 0x57c43984cb0f96 0x6241718229028e 0x5c171843f0452) (w 0x1e5c35441658df6 0x1cb42388121031a 0x1fdc0c6893a82d3 0x2112115c1db1266)) (q (w 0x52c47381090482 0x2d421f822b01ea 0x78437d801705c6 0x1e82084c1650442) (w 0x4e42108117091e 0x237c23881690a8e 0x42439987271296 0x10fc51384690102)))) (q (q (q (w 0x74437d80b5002e 0x11040b281e103b6 0x11240164017802e 0x4260ce80e6816b) (w 0x1cc4397888b0e55 0x5a619686d482cb 0x100c3c180c911bd 0x41d042218a4a)) (q (w 0xb8e1ba88188457 0xe86210877f1209 0x18fc31e83750c75 0x19021dfc4f70b86) (w 0x111c01644039172 0x115e45486348843 0x18fc27b85db133e 0x13c308445991c2))) (q (q (w 0x11640698221140e 0x83c110894a88b3 0x88622c80cd041a 0x13dc2cb866d0eb1) (w 0x884399818508b3 0x61600b802d0892 0x22440d981730a25 0xe842f389cb022a)) (q (w 0xfcc3b284f70bb6 0x2c20b9c7c91052 0x18f432083bb063e 0x18fc3e4882902e6) (w 0xefc27b85e50626 0x108a0b9c643042e 0x8861018205088e 0x18ac2fd897b0c41)))))) (q (q (q (q (q (w 0xb20b9c1730442 0x3640b982218d46 0x88c0c280d101ae 0x292c3994185802e) (w 0xefe00b89468627 0xcb42f14185830a 0x241c48888190bd6 0x111c4f0894b1026)) (q (w 0x78411482050406 0x1124103802d1432 0x108e00b802d030a 0x1cca0b2c6af02c9) (w 0x23840c0816508b2 0x6040be844908c6 0x1d54507882482cb 0x28c42f283a10e66))) (q (q (w 0x1124470844709ee 0x59411481d103c2 0x116619685e682cb 0x252c48389111032) (w 0x5f4224820d1486 0x83c217445b82ca 0x59422d883f0452 0x61400b802d0846)) (q (w 0x108e00b802c82cb 0x24cc21484e3115d 0x27840af8819088e 0x244422481470406) (w 0x51c10184230be6 0x8a40f08a188847 0x5ca211c1850846 0x5c01684490302)))) (q (q (q (w 0x5c016817d1476 0x5f40c0846282e7 0x24444cb8810885f 0x10bc1068a431032) (w 0xb4224817d02ca 0x6140b980170846 0x6040be81730032 0x6600b802d030a)) (q (w 0x100a0b9c3a11461 0xc941d883691142 0x7440b2864302e6 0x61400c822903c2) (w 0x251c00b802d0892 0x80c24d4019802e 0x5960cf802d0b96 0x5f40c088631295))) (q (q (w 0x56c0e44185805a 0xb40c2815b8332 0x61600b801911c2 0x19720adc15b1261) (w 0x1e0c4548785019a 0x283c066861e8743 0x23ca201c861103a 0x18f4192887511ca)) (q (w 0x195a211ca3907e6 0xa62217c4570c4e 0x13dc2cb8563103a 0x123421780cd0c6a) (w 0x13dc2ed89cb0bce 0xe84395429991c2 0xa6420187328743 0x11a4470863f0742))))) (q (q (q (q (w 0x22ba14cc4f70b2e 0x21d4062806180c2 0x188431e80910852 0x13dc2e1862b0bf6) (w 0x190c1f9879309e6 0x34406c863b0c7e 0x59401684470532 0x18214cc019002e)) (q (w 0x1cb443a878f0852 0x218c1f986110cae 0xe8627b85c30742 0x16c4214806110e9) (w 0x85c19686110e5a 0x13dc2e180d701a6 0xcb4395406187e6 0x34c1d0816900c2))) (q (q (w 0x218a030c0d70192 0x34c030872f065a 0x1d52030c0d70192 0x18439987590c92) (w 0x32406b84f70bca 0xb422382230532 0x112400c801702ca 0x8a2030c017005a)) (q (w 0x1972064c061030a 0x74451c83871152 0x238418988e10192 0x20641f982d68193) (w 0x6040be820d1296 0x3b20c2c22902be 0x218444a86250272 0xff434287030e6e)))) (q (q (q (w 0x28e41c3848f07fe 0x7440ed85470956 0x176c2e189cb030a 0x1cca0c2c8e109ee) (w 0x111c064818511a6 0x23840308017005a 0x83c31240c98c7e 0x56a14cc737030b)) (q (w 0xb4030822902fa 0xd220adc019002e 0xec442884850616 0x13141b489190902) (w 0x1b8c3aa84290992 0x744211863a85af 0x18422382d702b6 0x22743df84f70bca))) (q (q (w 0x6400b8165005a 0xb8c499415b8192 0x8a40af817d041a 0xa660ed829885af) (w 0x18f41da82bf10e9 0xa641f98a39064a 0x5c01682d703a2 0x62a14cc4f70b86)) (q (w 0x6120c5c22902fa 0xa643a3818b03b6 0x5c016844702b6 0x32631f80c900c2) (w 0x78411480f70b69 0x253c3fd82d682b7 0x56c4f089070426 0x3240f0822902fa))))))) (q (q (q (q (q (q (w 0xb422380610892 0xefc00c801702ca 0x66048898e802f 0x13fa030c38b0b39) (w 0x2440fa40c9811a 0x596048857482b7 0x198c37089f70ea5 0x61620f84f082fb)) (q (w 0x2762021c0430561 0xcb4397418b8776 0x5a437141db8eb2 0x1bcc44586f482d3) (w 0x25fc43541e18dde 0x84e120819f0b96 0x67c09a85c113d9 0xa663fa8848826b))) (q (q (w 0x18fa16bc28d0895 0x156c0fc42e391a6 0x15440bc85651086 0x18b44a784f70ff6) (w 0x1dbc31b86230c5e 0xb8c19883330c7e 0x1fd42e74179802e 0x28c16b836285c7)) (q (w 0x2184330872106d2 0x234c2ca88a90ac6 0x16143b842d785c6 0x1c02189c861112a) (w 0xda433087210ee6 0x218445485630776 0x1d5c223874b0ea2 0xcb416b88d3122e)))) (q (q (q (w 0x3a424c89bc85af 0x2ac50643878482 0xe1c09a839d0146 0xb5c10982e3065a) (w 0x120c22884c4826b 0x1dc2109c74d1086 0x179c183856503f2 0x84c1f987630eca)) (q (w 0x74c16782d31396 0x21842ed85e51052 0x13dc3e48173129a 0x1dc2109c01703c2) (w 0x129426288530282 0x17940e9838106fa 0x13dc0b987690bb6 0x245c3a5870b0d1a))) (q (q (w 0x5ce00b81e10eae 0x7861b788a70bad 0x5ce196821302e5 0x27ec14680a50221) (w 0xc4c4c5859504b6 0x1c840b38161080e 0x156c10d83690cc2 0x218445485631086)) (q (w 0x1cf4385868d08d2 0x13d427b85510e7e 0x29601686df0996 0x31c02c803f00d5) (w 0x57c20385950a4a 0xda415f86610e42 0x253445485631086 0x234c37980a510c2))))) (q (q (q (q (w 0x5cc09a8179002e 0x25f401640a5865a 0x5ce4f486e6826b 0x5e637886970dcd) (w 0x84e043880d0109 0x1d6212dc9db01d9 0x20dc3b0428d92fa 0xdac3c9857713be)) (q (w 0x1c9427b85971112 0x1d643a787450d2a 0x13041b142cf814a 0x15dc167888906d2) (w 0x1d3c27b87930b2e 0xf9a167c0a50eb2 0x1a544dd42d38342 0x1c941b887450e26))) (q (q (w 0x1d6405180ab0cca 0xb5e1678029014a 0xb8e0b8817513a9 0x1b8c184878d0b91) (w 0x29416b80170dee 0x26d216bc2cf011a 0x2a4332872506e2 0xb5c2d1808d013e)) (q (w 0x172216bc2cf014a 0x1b8c0e0830905c6 0x29437b875905ae 0x296167808d002e) (w 0x70606f80e108e5 0x193a167c12503ed 0x4ec3d042d7870a 0xc4e038890085c7)))) (q (q (q (w 0x1d521b8c3bb0b7d 0x12641794387887e 0xe7609882008717 0xa2e14580ab06c5) (w 0x12cc0e88481075d 0x7b43fc43a18972 0x200435a43af81ee 0x23e436443bf8d8e)) (q (w 0x7bc40143e78c0a 0x133c3ac41ef8452 0x26c1ab43ff899a 0x25421a435790ba) (w 0x133c45d440384fe 0xd5e1ab8798880f 0x1bca211c2e10769 0x210a217c4cf09a6))) (q (q (w 0xb24390443582ee 0x116e13f886c88af 0x13a20a6c2e10299 0x61c233446383a6) (w 0x108e06c842288d7 0x1b9a238c8d1098d 0x2f42a9448589a6 0x28c04f80e8817b)) (q (w 0x123e21485cc8147 0x101a253c13101c9 0xfcc1f344ab86d2 0x130626889b087cf) (w 0x1bc2261c4d10101 0x72a271c64f097e 0xcfc32044ff837a 0x151e0f186ca8a57)))))) (q (q (q (q (q (w 0x8a22a9c4d30de9 0x13cc33445478a8e 0x1b840be80910a96 0xd541d8417d8cc6) (w 0x152e06b81eb067e 0x151c0be81890c39 0x110c358843f1442 0x5f430e41898ffe)) (q (w 0x1ffc0c480d901a2 0x5f622186b1087e 0x154a0c4c2550969 0x8e4461417d82fa) (w 0x151e269862c84ab 0x224c23c4553867e 0x160e31c88448aeb 0xa061eb8281075d))) (q (q (w 0x89c43e843b08cd 0x20bc14580e703da 0x1e8c2c183b30502 0x6d619f84b1036a) (w 0x6920f6c4d30d6d 0x6960db8a1f040a 0x7b2113c4d30ddd 0x69624e81b5034a)) (q (w 0x1d220dac5730645 0x73407d853104b2 0xac413c81b50c56 0x117434780570292) (w 0x1fe425a8845105e 0x220c0cc854703c6 0x10fc2218065034a 0xec0c680750882)))) (q (q (q (w 0x15d4174889308f6 0xcec19f832504aa 0x6960cc8a1e80cb 0x1b920dac4d30dd9) (w 0x10ec235428189a6 0xa2c24a89308517 0x18c4422882f0a8e 0x19425683d9067e)) (q (w 0xec24a89f480cb 0xec406b86308517 0xebe03289591196 0x1944ac82811089) (w 0x19603283ad075e 0x7b60f681e50a8d 0x124c4c482ad0c51 0x12dc0f68065066a))) (q (q (w 0x5f40328493066a 0x15c26984e280cb 0xda421f8443005a 0xa040da8581090a) (w 0x32c2a342ad80ca 0x1941da82ad1132 0x124c33c42ad8aa6 0x5f415683a9108a)) (q (w 0xab60da828100ca 0x51c1d7c14b08cd 0x12cc24a84d31056 0x20cc19d82df0816) (w 0x5f414081b5055a 0x88c3db42ad80ca 0xb7e156840b0972 0x206c07c82050165))))) (q (q (q (q (w 0x25d44ac83911066 0x1b7425f864c88bb 0x48438f446b8da6 0x1efc17481f706ae) (w 0x24fc0c6850b08fe 0x15c2358941127a 0x1174145820f040a 0x224c22185f1005a)) (q (w 0xda44ac82df087e 0xa2e0be8065055a 0x1254257884f13e9 0xab4449803b07b2) (w 0xa2c1d5833502fa 0x213c34742df80ca 0x95423f8495095e 0xeac19d8311046e))) (q (q (w 0xcfc16f88930c72 0x5f403282ad0516 0x213c25883ae80cb 0x11840c4417d830e) (w 0x5f407c81e7107e 0xeac1d486390622 0x194234854b0676 0x1f0c318883281f3)) (q (w 0x11a42a580f912b2 0x147447a40f980ca 0x232c1d6824908be 0x5f63e6843f12b2) (w 0x125a0c4c22508cd 0x12c42348629135a 0x92c16c895d0312 0xcd41ae857d054e)))) (q (q (q (w 0x110c2a580f902fa 0x194234843f0882 0x3e406b863281f3 0x6342e8858e81f3) (w 0x78c31081cb0786 0x3e417886290c56 0x3e603280d701a2 0x3e607c89ad0bf1)) (q (w 0x10620c4c0fb07d1 0x7441104225809e 0x872110c9550436 0x10ec02142558a06) (w 0xb041b683a48087 0xa9e1b488f28517 0x201216cc0a71241 0x20c03642df8602))) (q (q (w 0x11e02380838182 0x1662013c273004d 0x1a4c085431189b2 0xd5e4a9802c8217) (w 0xd760a3814900d9 0x7b425c84750969 0x10bc3f382ad08d2 0x49442041ed91ae)) (q (w 0x1efc3f281f706b6 0x2874285825306f2 0x24c02786690a1a 0xeec3aa437984fe) (w 0x235c2a987e68753 0xebe26986f08757 0x12121f4c1570059 0xeb41b488330b16)))))))) (q (q (q (q (q (q (q (w 0xeec0f683f108be 0x10fc3e18227075e 0x11a40da82810882 0x235c3f3842f055a) (w 0x6f449b41b58756 0x89e4ad86b483db 0xa062bb83210579 0xddc1b982851009)) (q (w 0x22743e282530fca 0x1c02129c27f086e 0x106a142c3d10796 0x94a156c0dd01c2) (w 0xbc421b8285045a 0x9fc44e85bb055a 0xa1606b862084a7 0xab61238581066d))) (q (q (w 0x13cc1bbc1b50f25 0x30603d80c08757 0x228a1d7c1e713c9 0x1204217c429099e) (w 0x117e164887688bb 0x53203ac0750351 0x32c156414d867a 0xab60da85988353)) (q (w 0xe20bcc7ed02f1 0xe612788330616 0x344302886f0c95 0x12c062433d81b2) (w 0x11d605886ee88c3 0x7dc017811f100d 0x1efc3c984f3018a 0xcac2b2402f913a)))) (q (q (q (w 0x2054362447b864e 0x1592242c6cd09aa 0x25ca24ac2c70586 0xb543ef449789a2) (w 0x13fc4f042d185a2 0x72a16ac73f122a 0x1bcc0da81fd053a 0x98a256c2d5040a)) (q (w 0x7440e5818d0376 0x132c2e985570436 0x12b442684470f92 0x8140a281b50de6) (w 0x734131c10505aa 0x12b61ff801685ab 0x1bca131c2630a92 0x74413182ad855a))) (q (q (w 0x6d444e426385aa 0x12be1bd865e85ab 0x1b7a258c4250d79 0x54a25ac7210136) (w 0xfec433415382da 0x20b21fdc00b0152 0x12de042808704e6 0x12e648488e300d1)) (q (w 0x1e2c12282710789 0x9160ca819f125a 0x26ca0dfc3bb037d 0x1fcc39542719046) (w 0x1a2c067899c878b 0x1ee439744bf8b02 0x1a9c4df44d98a4a 0x72a271c49d03c6))))) (q (q (q (q (w 0xdbc33344ff938a 0x143616682ba8a07 0x164228ec04f0c09 0x604114453183ca) (w 0x984229454781b2 0x1de41d7445384ba 0x133448343af92ea 0x154e4f986208a97)) (q (w 0x21222b9c7e9002d 0x244c3f0401b8036 0x67c426814503da 0x8dc1524145837a) (w 0x72a072c0e501d2 0xa620a2c19f028a 0x51418985cb07da 0x7b60cf8005039e))) (q (q (w 0x1bc437781bf0de9 0xcb41d141bf836a 0x3e607c81b48533 0x22c21f6c4dd12a9) (w 0x13440f0457589a2 0x100e1bd840283c3 0x22a2094c0dd0251 0x1374110458189a2)) (q (w 0xb7e11882de8443 0x279a023c0c7008d 0x137c25142318462 0x134e26988aa8947) (w 0x95226dc4db11a5 0xe72026c04d02d6 0x133400b42558156 0x1f0226ec5f3073b)))) (q (q (q (w 0x199426e86e3101e 0x15cc1c8802d073a 0x10fc00b83ff0886 0x190a1cec01707fe) (w 0xe226ec57301ae 0x92442883b1087e 0x5c1ff84dd0636 0x15cc38a8747073a)) (q (w 0xa1201cc017099a 0x17ec463809301a2 0x36406b80390c66 0x133432142498ae6) (w 0x9242b9831b81ae 0xe76519854a8493 0xffa26ec4cd0e49 0x5c02b802d0886))) (q (q (w 0x5240a585d487ff 0x83c44088c48293 0x1b8a0c3c1870296 0x191c1ac44df899a) (w 0x25426686648b07 0x10fc257409589ba 0x15e427a81f70242 0xafc1ff82b90b06)) (q (w 0xb42b984dd030e 0x81426f80950886 0xe4124820f002e 0x9fc2668386812b) (w 0xe400b84dd012a 0x18f200bc017073a 0x12b201cc483085e 0x70c2064017802e)))))) (q (q (q (q (q (w 0x61e2718016812b 0x26540e188ff135d 0x130425d863e83ef 0x61a124c017099e) (w 0x78c114814703ee 0x23fc0168533002e 0x61c4ca80fb0386 0x78c114815f028e)) (q (w 0xa120fbc249002e 0x5c0f184ff0122 0x18ac0fb824901a2 0x61a0fbc0170976) (w 0x7dc142c203040a 0x18443ae86aa83ef 0x72c0d281ba870f 0x69600b81e3093a))) (q (q (w 0xe1c066815b0cad 0x253c44e87cb0f7e 0x91436a80cd909e 0x3ec0e581a5031a) (w 0x204397801703c6 0x73412481f7005a 0x5a0d2c01703c6 0x33400842458a92)) (q (w 0x6340ce81970daa 0x204397849d0d4e 0x3ec0fb8249005a 0x1a040e5801703c6) (w 0x2040d28245020e 0x92400b81e3005a 0x78c4b3401183ee 0x10a42ef40cd802e)))) (q (q (q (w 0x16942cf82c9020f 0x83c06686810b2a 0x40c00b83af030e 0x440fb8449048a) (w 0x33404a8088819b 0x5c0f180110892 0x1062008c011088e 0x1cac02780cd911a)) (q (w 0x7dc124872f0c22 0x78c1068088834b 0xebc0c34387802e 0x41c32e820f070e) (w 0x69429280cd002e 0x1d22083c04f0492 0x13c1248107019a 0x694040802d088e))) (q (q (w 0x164c3a540cd8492 0x694292804f019a 0xfc449240cd8492 0x186400b88750f06) (w 0x186c12481a50a4a 0x694040802d088e 0xd12066c0cd0492 0x2374013806904d6)) (q (w 0x61c24980410972 0x7dc20681c30112 0x34c00880590006 0x5c0f181810452) (w 0x1fd41224027819a 0x9e0088003004e 0x27cc28587bf0031 0x240c32b86d500ae))))) (q (q (q (q (w 0x1a9c008800b0006 0x20400b81e3093a 0x9c1228105005a 0x46142824903ee) (w 0x71c00b4019887e 0x1cb451b86d4804f 0x3ec2618027031a 0x251c1228019050a)) (q (w 0x110c00840198022 0x10606c88d4804f 0xb2034c155002d 0x10425d80270fe2) (w 0x1a406880f903c6 0x4600b80110032 0x4400b81e30f01 0x4600b81e30396))) (q (q (w 0x31200bc16b0bf5 0x136a00cc93f1492 0x24d43674027864a 0x1060da86e70c12) (w 0x1a61b186ad06cd 0x1b12040c2c90dbd 0x258a044c32304b2 0x3361d183a7058a)) (q (w 0x13242b4814109d1 0x34610e821b022a 0x7cc019813b0251 0x4fc05d410583ea) (w 0x159428084ef00f2 0xa7c2af40bb847a 0xe6417084be820f 0x53441983b2827f)))) (q (q (q (w 0x6060f2896c82ab 0x9da0c3c3f30ae1 0x18c28683f1003a 0x1fec27e87b311f2) (w 0x292200ec177059a 0x1df40bc4063927a 0x27643924179836a 0x19a430241a58e3a)) (q (w 0x1af20e1c79309e6 0x208c43841c7939e 0x1c7a0f1c6f3036a 0x1b220d2c1a51286) (w 0xa0446041f387da 0x15c13f82d506ee 0x1c84129875083ef 0xa4c14d84148437))) (q (q (w 0x46408783e4847b 0x1b741dd86da821f 0x92644b86c6848b 0x20ca135c5b90809) (w 0xcc4024277829a 0x8f412e82ef0b7e 0x1f141dd84f1057a 0x16f43d9827f10f6)) (q (w 0x8f63c9841f10e6 0x18ea140c2c50b0d 0x155400e861701aa 0x20bc02b83b507da) (w 0x12ca00ec7370e0a 0x7413683ed017a 0x20bc10b81b506d2 0x1cdc3828833071e))))))) (q (q (q (q (q (q (w 0x1d2c20583a0803b 0xe3c419882f003a 0x761b487370e0a 0x2f6178809b06b5) (w 0x1cbc39683c510d9 0x1c643ed8740850b 0x1d4a14dc3d10796 0xb863a6875b06ea)) (q (w 0x512177c1dd13a1 0x67c15282fb00e6 0x16e02d802c80e7 0x210c2c3845109a5) (w 0xdd61a88486868b 0x1860e981d500c1 0x10c42a681af090d 0xff444a84c50852))) (q (q (w 0x19642f384a50232 0xdf424186510c8a 0x174c27b85e50bb6 0x192a1c3c4d50f92) (w 0x1841ccc64f0022 0x13dc2f283870666 0x120c26a86510c8a 0x1dfc332406186fa)) (q (w 0x195c3328061065a 0xcce3b4866480c3 0x2684327406180c2 0x135406a80d70bfa) (w 0x19541b9854c870f 0x1dfc252828903a6 0x197c1d8832510f2 0x194c32d842f098a)))) (q (q (q (w 0xda423486510c8a 0x135427b85e50bb6 0x120c0308333070e 0x18631083990cca) (w 0xcce30c81770de1 0x37407085bf0d11 0x11444b58408870f 0xbac3e24399889e)) (q (w 0x217c417437386e6 0x20cc19b439d8762 0x443654247848e 0xe3c4c18832866f) (w 0x87437a438f92ee 0xcdc0da84cb0aae 0x1bd44be86b0843b 0xabc1cd43a1866e))) (q (q (w 0x5344bc85f5118a 0xb940d480d502aa 0x5b40b587570c3a 0x1ac4388874302be) (w 0x21c432083370dea 0xcdc0da84cb0dea 0x187406a8986829b 0x8740b6816b0eae)) (q (w 0xcfc19b86f50d62 0x20420a6c641029a 0x1b41778045808a 0x55632080c7003e) (w 0x159a041c0c70105 0x556320807b02aa 0x8c1a882ff049d 0x7440e980850b0a))))) (q (q (q (q (w 0x20c01f81550612 0x11c3d5875b0d96 0x21c40af87110e86 0x1d0434884cb0e1e) (w 0x1ac402b80c5011a 0xafc32080c709e6 0xda43c182c50582 0x1e4c3d887310746)) (q (w 0xcdc37a814d036a 0x20e14e8086808f 0x31c00f804500d9 0x204421d82b0803f) (w 0x1b401b8023049e 0x7c2b3803f00d6 0x20c03d807f00fa 0xe8c15f8369008e))) (q (q (w 0x1cc438887430f06 0x57c3d883a10eae 0x1bd40a684cb10e2 0x31c19b81b50f26) (w 0x2fc02140458c82 0xdc011824f1022 0x159c01f806b00da 0x1fc03e82dd003e)) (q (w 0x31c388874300f6 0x31c02283250106 0x57c1d087570c82 0x6d437a84cb10e2) (w 0x1dc491401f866e 0x15941bf858509f2 0xb0405684eb09c2 0x15c4a882b904ba)))) (q (q (q (w 0x2ea011c08f02c2 0xb042b484c7060a 0xda443085870502 0x1c8c011827906c6) (w 0x23400f86630126 0x15c43880c502ce 0x13cc2bb87d90aa2 0x227427b84cb0a0e)) (q (w 0x1d0438786910f26 0x1bd439881b50d62 0x7e02e814d066e 0x1bd40da89a50d61) (w 0x7e00f861d066e 0x112400f4023888e 0x10e1648496807f 0x11626d82c911f5))) (q (q (w 0x7e421781b30b31 0xc9422e84b2808f 0x1d4c43a878307e2 0x127c217406b89a2) (w 0x1d4c43a806b0eb6 0x1ae01184d10f06 0x1d5c036c443003d 0x110c515406b80d6)) (q (w 0x1902035c06b003e 0xb840bb861d12f2 0x1ac39887110e86 0x1d5c27b85c30dea) (w 0x1b2c00881b5007e 0x1ac39880230a56 0x111c3a9402380da 0x1d5c27b85e511e6)))))) (q (q (q (q (q (w 0x7c011836900da 0x8e3658011036a 0xec203bc2a70759 0x1dc398407d8722) (w 0x13dc2f2802300d6 0x440368757036a 0x7c22387530d96 0x15941c488f280ef)) (q (w 0xbfc41083f50cc6 0x1dc15f82db10ea 0x111c30e8753008e 0x13dc2f2821d02ee) (w 0x1bd4011806d0eae 0x1d343658011036a 0x7c0358731007e 0x1c3c3a087430e22))) (q (q (w 0x12842cc401f8d22 0x1a72011c217036a 0xd8a01fc0110892 0x1ae4368279054e) (w 0x257a036c3691171 0x120c217407782de 0x20e44685a880ff 0x1f7a047c3bb08b5)) (q (w 0xd52056c36b06da 0x6d40f5806508d2 0xec4268872d067e 0x134439680f9067e) (w 0x2ee008862880cb 0x1963a88065036a 0x6d400881e70695 0x53600885f8817f)))) (q (q (q (w 0x133c3644155836a 0x25220d9c1b50022 0x5560da801102aa 0x79e116822f12a1) (w 0x8760da831b0fd1 0x27c2116c4cd0d99 0x872127c1b50022 0x4411640f981f2)) (q (w 0x100c35e421d836a 0x1aec2cd838f0c96 0x4410e80650d86 0x88c127844d02aa) (w 0x1442354065836a 0xe3c338820f1302 0x137c36886d90c0e 0x6d411181bd00ca))) (q (q (w 0x3e40da8229049e 0x1460da814d049e 0x3642a580bf0451 0x20fa032c24f036a) (w 0x103a05fc1b501b2 0x119c13a84410f5e 0x1940a5814906ba 0x2fc17281b501b2)) (q (w 0x192a028c24f00a2 0x80c10686b50806 0x1b1c474838f0d7a 0x14407c86c30d76) (w 0x6d4008824f02aa 0x19623f801e80a3 0x1460d980510439 0x146028843f0fdd))))) (q (q (q (q (w 0x21a05fc18f03e9 0x9bc0128005062e 0xec41da808b00ce 0x7ac19f80d70f5e) (w 0x93c0da8051043a 0x494141841a804b 0x19e24d801e80a3 0x960d98025128d)) (q (w 0x21e16382c31081 0x1d62045c84d0d99 0x16f404780f98886 0x1d52092c02510e6) (w 0x7c3928125088e 0x21b2092c08b0e9e 0xba407c88f313c6 0x174c2f285bd08e6))) (q (q (w 0xeec3e484f710e6 0x63409284470eaa 0x94045801f0e9e 0x94463408b8402) (w 0x1bc403f86f281f3 0x943b886f2824b 0x52e15f85ee8293 0x17c03c84fb0079)) (q (w 0x15a417581410056 0x1dc405c80b70992 0x14142a8837b0786 0x22743f284f70bca) (w 0x24c3c984f30c06 0xf6148802b804a 0xb202fc02510fd 0x940e1405980b2)))) (q (q (q (w 0x2de012879080f3 0x86a05cc0250f25 0x504219414d804a 0x6ce21a860482ab) (w 0x6d601281c70385 0x19820dec0250f69 0x4436341c380c2 0x83e23a86f283eb)) (q (w 0x2c636f80b10db5 0x7a0ccc199003d 0x11f400f421b88f2 0x88e3cf801e843b) (w 0x1292116c0250745 0xbd400f424f804a 0x9d623482fc84df 0x7a140c2f9003d))) (q (q (w 0x94262429d88ee 0xabe01283a4854f 0x7a158c025098d 0x11a40d3419f833e) (w 0xb1e249801e834f 0x7a0d1c1a3003d 0x11a442341a18342 0xa96152801e85bb)) (q (w 0x7a170c857003d 0x9421b41b98372 0xbbe01284f685d7 0x100217ac0250951) (w 0x9426542f9804a 0xbfe01287c885fb 0x21ca182c0251139 0x11a42be4317804a))))))))) (q (q (q (q (q (q (q (q (w 0xee01d801e8637 0xa22179c2f3003d 0x9413d428988d2 0xcde012852e84f7) (w 0x1e0a1a8c4690bd1 0x66c00f4355804a 0xd7623486a08337 0x1c021b6c0250f11)) (q (w 0x21ac00f437f804a 0xe8624c801e8713 0x243a1d1c0250b0d 0x11a448b43a588d2) (w 0xebe441801e874f 0x1722120c241003d 0x9444743b3804a 0xf9601287f68787))) (q (q (w 0x7a1ffc43d003d 0x11a40dd42fb85f6 0x100640b801e8377 0x199a201c0250d51) (w 0x944e54405804a 0x102e01289cc8813 0x6aa206c02508c9 0x9405241ab88d2)) (q (w 0xb4e169801e814b 0x7a1c5c38b003d 0x11a420943138626 0xa2e012828a881f) (w 0x17b2209c02510e1 0x11a41e34419804a 0x106e426801e878f 0x22ca186c4690619)))) (q (q (q (w 0x9410f4437804a 0xbe012802e843f 0x143a129c02504a5 0x944c9443b804a) (w 0x11460128600887b 0x140a14cc0250531 0x11a4496445b804a 0x119601284fe88bb)) (q (w 0x114a0dfc469037d 0x39400f4453804a 0x5160a2801e81cb 0x1320f6c1ed003d) (w 0x6c00f404d804a 0x11ae3f1801e8037 0x7a23ac0250d35 0x11a403443938726))) (q (q (w 0x5e6234817880d3 0x1e520c3c025030d 0x940664477804a 0x34601280d0819b) (w 0x8f223cc0251391 0x941a2423d804a 0xa6e234829a868b 0x1d223ec0251371)) (q (w 0x1cc00f407588d2 0x1ce0128372803f 0x20a023c025008d 0x942384083804a) (w 0xdce3af83e8804b 0x1b9a13bc27712f1 0x17921b8c6ef06e2 0xfa624082b105de))))) (q (q (q (q (w 0x6161bd81850171 0x11a618b83bb12d1 0x11c636484db0d7d 0xfda013c0270d7d) (w 0xc942c0447f864a 0x90c1a644878c96 0x124e19f8628869b 0x192c19285810d7d)) (q (w 0x242c36444978926 0xa9c0af844f084e 0x1b2224cc3f11086 0xa2412386c700fe) (w 0x1b0c45c837b0d7a 0x126435b80d70d76 0x1aec361862910f2 0x176c12785e50c96))) (q (q (w 0x125c366891b05de 0x121e24386bf064a 0x1b24302851d0a19 0x1b0c25882470d16) (w 0x32c45e85770d76 0x150c23a8984892f 0xdfc0c781d70a26 0x125c19082590b8a)) (q (w 0x1b0410b82070d6a 0x174c2f280b90cd6 0x176c127811905fe 0xc943bf848305de) (w 0x1aec3618879090e 0x1ea416783bc83af 0xbe2103c51b09c2 0x81c2d984e90862)))) (q (q (q (w 0x1fc17c4207854e 0x14f42ae8561077a 0xdfc1ee82070322 0x1b0419082610b8a) (w 0x174c2f286b90cd6 0x46417e84f505fe 0x120c17785db049e 0x81e192877f03a6)) (q (w 0x6a4363842f0d91 0x1aec36184b10512 0x21e40eb86b7040e 0x22f424386bb0d86) (w 0x75e19284830172 0x120c45c8107054d 0x75e0eb8628820f 0x75e0eb84930d99))) (q (q (w 0x1ec13989ef0109 0x233418582750686 0x1afc19283f706d2 0x18a4366848703ae) (w 0x9d415480c080f7 0xce415083950222 0x18a403d87ab0682 0x121c35d86c3014e)) (q (w 0x1ec2b186bc80f7 0x1ee0eb86bf064a 0x2160eb847f0d7d 0xdd2060c8e90451) (w 0x1fc1fe8431031e 0x304364854d0bce 0x19ac360820d054e 0x93c0e881190d72)))))) (q (q (q (q (q (w 0x246c3bf838106fa 0x121c19286b7010a 0x176c36681d70d7e 0xbfc2e982ef0bca) (w 0xc940eb8470810b 0x1b34241824e8183 0x44617783250bb6 0x1ae433586c10ced)) (q (w 0x251a08cc1d70d7e 0x30408c88f102c2 0x8c17a81d303aa 0x1f5c1fb811104ca) (w 0xbbc2a88597010a 0x75c35f83250d9a 0xbf2011c07b0d6a 0xba410d407b8a22))) (q (q (w 0x3060e88436810b 0x18a2088c5bb0609 0x46636186bb072e 0x14e2103c0cb0c51) (w 0x3240da420d8722 0x181435d86c301f2 0x268c064c2070232 0x6d63c383168233)) (q (w 0x1bba049c09300bd 0xdcc28683e1078e 0x2dc29a857707e2 0x113441182fd0172) (w 0x2de30482cd0d3a 0x9dc32581650c09 0x59636186bb0232 0x59435f82c90379)))) (q (q (q (w 0x1a6412c80570c52 0x10fc22386c50d92 0x1b220b2c6b5088a 0x1eac31441bd8882) (w 0xdfa103c6bb0d86 0x8a10dc2ed060e 0x31c2d64229840e 0xd5424383470452)) (q (w 0x81c0eb86bf064a 0x8a62ab83ec840f 0xd3424380c70045 0xd542d6820703ae) (w 0x8e0eb86bf064a 0x922013c1d7004d 0x9c364843f037a 0x6f408986c4840f))) (q (q (w 0xbfc4148023093a 0xb1444a85b7040e 0xfdc3608355004e 0x1ae40eb86bf064a) (w 0x9e128850c8047 0x1bda089c1b7034d 0xb9400a4125824a 0x3dc0af816b08ce)) (q (w 0x1cfc1eb83d501ea 0x20ac4a3801582da 0x11920d3c0f501ee 0x5442141b783a2) (w 0x3ec2a286a6802b 0x20a40d381cd0e7e 0x25bc17f884303a2 0x20ac36184490a9e))))) (q (q (q (q (w 0xb20d3c0f701ea 0x3dc41581a7002a 0xc94127401581ea 0xf4c1d786c2834f) (w 0x7444b741bd87b2 0x3dc41581d78396 0xc94464420781ea 0xe9447a82dd06d2)) (q (w 0x634239846f05d2 0xbfc2e986c3040e 0x110439d854f0776 0xf54126824b087e) (w 0x6f400a87291056 0x8f20dec0f701ea 0x1bfc34183c900ae 0x1ca40de871b06de))) (q (q (w 0x81e221802d002a 0x81e103843f0e75 0xec10384410e6d 0x9341ec83d3037a) (w 0x20ac06081aa8077 0x2212060c0f701ea 0x3040d5c46b031a 0x3d407b882b0d86)) (q (w 0x30601686d90242 0x3d407b81ab1055 0x16120d5c6d90242 0x10f40c7803509d6) (w 0x6ac1dd83e508f2 0x1cec2a781210182 0x110c016843f0882 0x1a0c1e4803b0db2)))) (q (q (q (w 0x3d407b882b0dfe 0x11c3f589628077 0x1bfc34183c90852 0x3dc41580150e52) (w 0x30601d873f01ea 0xb406084470e75 0x20ac1a2897d11e2 0xec39f80150e52)) (q (w 0x15442e180f701ea 0x3dc07a854f05de 0xec09a873e802b 0x112407a80f71056) (w 0xdbc2474015802a 0x5400886c28077 0x2cc1c887cc802b 0x1f6067807c8167))) (q (q (w 0x30637489eb0ded 0x21e207ac015105d 0x5400640f7802a 0x1e00a8006801b) (w 0xb6a09ac0150d1d 0x5448a41ab802a 0x81e00a8920837b 0x24e211ec015124d)) (q (w 0x544bc424b802a 0x94600a8936849b 0x2ba132c0151065 0x5416c40af802a) (w 0x6a600a81a884e7 0x4fa13ac015096d 0x54123413f802a 0xa2600a838e848f))))))) (q (q (q (q (q (q (w 0x9da154c0150739 0xc1c2484015802a 0x10bc203896f1086 0x3cc0ef823c84ef) (w 0x8bc088886c81e7 0x15dc0f341118466 0x176410e41e78172 0x79e0f3869e845f)) (q (w 0x110c38581110e0d 0x312088c1e7088e 0xbea04cc0550132 0x67c053809f0146) (w 0x28e104820b000e 0x185a0bfc17f1159 0x98c36f41e78cd2 0x8ce1c883b68413))) (q (q (w 0x7ce177855103e5 0xfe41f1825f049d 0x3ce0798006847b 0xbc419783290871) (w 0x24ac34242cf8222 0x25ba16cc0db01c2 0xb6e04881b7836e 0xe7c056825f0105)) (q (w 0x4443e940838222 0x13cc0a889f285bb 0x1b7c05c8149081a 0x53c41e41518cc2) (w 0xb4038800505db 0x27ca038c2d30b96 0x63c09d811504b6 0x1034156814909e6)))) (q (q (q (w 0x1cf434680b90766 0x1c408886610dbe 0x284054808d0022 0x15c05a40718d92) (w 0x1b7c05c84f313e6 0x1c405086610152 0x21a408a898a80e3 0x2862ab84f511e2)) (q (w 0x87209bc263026d 0xda414081a107d2 0xa04364807106c2 0x1b7c3dd83b28293) (w 0x1cbc22480a48343 0xe5413a839103ca 0x4c03780c70422 0x1c40cb8011000a))) (q (q (w 0x84c06584d8843b 0x25bc2bb81d10d66 0x1bc224874b0172 0x13c00886f3000a) (w 0x6340d0821d0c36 0x1da40f287588343 0x8441b4839504ea 0x78c0ad8661018e)) (q (w 0xb418282fd0f7e 0x1bc0c680710342 0x65c0a486df0026 0x44c0a4406f8022) (w 0x4da037c63f00de 0x100a063c00b033a 0xc5c3e5880b1332 0x25c436441138222))))) (q (q (q (q (w 0x27840978200826f 0x1b2209bc071026e 0x1c60388137018e 0x1403881090d91) (w 0x1be037800b0026 0x7440f283110eb1 0x1bc00881cb0de6 0x11da037c6c90c7e)) (q (w 0x1bca027c61b009e 0x1bc25a8011036e 0x92c10040718dbe 0x2c038809f033a) (w 0x1c62a886868017 0x1d62005c00b0d91 0x12041d3863f0302 0x198439082f10b12))) (q (q (w 0x1b2400886f300de 0xde43a8409f8016 0x1b7c026802d088e 0x1c8439e868d03da) (w 0x1bc00583190cc2 0x1b22063c09f0de6 0x31c36441378022 0x4c126861b026e)) (q (w 0x1c8401e80f6818f 0x8ec0a1403d8cc2 0x1a343ac802b05de 0x198403787210e7a) (w 0x3de088800b0de6 0xa440e883150735 0x1984390802b12de 0x31c37980f7007a)))) (q (q (q (w 0x2e009806f0016 0x24a416381ab05cd 0x7ac4c483b50556 0x2a015c0d7067e) (w 0x2022005c63f026e 0x4442f0403d8222 0x31e08884e680df 0x13aa000c1110001)) (q (w 0x44427640f78222 0x50e08887de826f 0x13820a4c1110ac9 0x44427241818222) (w 0x6860888522832f 0x157a0f5c1110ad9 0x4442bf41ed8222 0x84e08885588423))) (q (q (w 0x1a9210ec1110a59 0x444429423b8222 0x96e088892e8497 0x14a13ac11112c5) (w 0x4443d440538222 0x276088809c8523 0xba07fc11101fd 0x44423d402f8222)) (q (w 0xab608884948557 0x332163c11105a1 0x4441cc40cd8222 0x8ae088822a85a3) (w 0x41a056c1110159 0x28c20d41078222 0x44600888ee8147 0x7ba17ac0110679)))))) (q (q (q (q (q (w 0x1ec4f941ef8022 0x17f203dc6cf0c9e 0x24420642f99386 0xc1e3b4875485f7) (w 0x16fc20a813d0439 0x6d447b413d84fe 0x876046805e836b 0xc2e0d082690555)) (q (w 0x1822187c13b061d 0xc4637786f3044a 0xc5617785510441 0x732190c09b00bd) (w 0x542038c2ef00e2 0x120404241518f76 0x1482042c5dd083a 0x20c43784197832e))) (q (q (w 0xcbe0c084e88653 0x3461b4818101a1 0xf0a059c0b31035 0xa541d1433984b2) (w 0x2e42bb82c10572 0x1b9c04d86ce852b 0x2b60c080ac8573 0x2641a982b704be)) (q (w 0xcf604d81b684bf 0x12743b4837b00c1 0x3a4073806680c3 0x39e0ae802c80cf) (w 0x522074c483054d 0x3c4033415d89de 0x31c2b5828680cf 0xcc01a843c818f)))) (q (q (q (w 0x846108858481e3 0xb2143c31f0341 0xe7c143412d825a 0xae420c86e6863f) (w 0xd0e13783928683 0xb1428c857b0285 0x1f443d9826906fa 0xbfc18b83f706aa)) (q (w 0xd3601a8338868f 0x10741188055018a 0x1f443d98269058a 0xc5c1fb83550a22) (w 0x8c612c82fd05fe 0x1c5a185c30b1111 0x9a40f543538eee 0xdce44482c904b2))) (q (q (w 0x76e19681db0e9e 0x2e42bb82d909b6 0x8c21bac2ff1052 0xdd40ed874b0e7a) (w 0x20a405c857705b2 0x147416541db85fe 0x23da165c6c50c0a 0xda41b2437587e2)) (q (w 0x1b04335823086cb 0xdee26d874a86f3 0xbfc41482d90461 0x6041e68142871f) (w 0x9a414183bb07c6 0x222412c876106e6 0xde41bd426985b2 0x1c8402782088507))))) (q (q (q (q (w 0x182401380b6809f 0x2e42bb81e30826 0xb4411815701f6 0x1bc2013c2fd0a6a) (w 0x1af205bc6e704a6 0x11c2104c6c704a6 0x9dc39643938faa 0x3064e080c0872b)) (q (w 0x19ac36382770d91 0xaaa1cbc6b70d82 0xd542bb8399850e 0x442cd439b852a) (w 0x21403785a6873b 0x21615a83b90782 0x1d1215ac7990dcd 0xacc1ac43a58812))) (q (q (w 0x5a42ba42b38746 0x116c35f41698daa 0xe9e02f80b486b3 0xc5622083150dbd) (w 0xebe0c980f70a7d 0xabe1608381055d 0x118a160c18f03b1 0xe944e983090522)) (q (w 0x59c0b085db0a6a 0x17c42182ef05fa 0x15ba184c32d00ae 0x210c4b7829103a6) (w 0x1544f943a580be 0x65c08041298252 0xaac066410d821a 0xcda1dcc137032f)))) (q (q (q (w 0x1d64407805702da 0xf3c3ee43bd805a 0x43440543c1879a 0xe9c02b80970f36) (w 0x14d433983db007e 0xcc4066410d85fa 0x33615784d70292 0x74c42183830225)) (q (w 0xef2089c12103aa 0xcc622284410892 0x110436f82c90f39 0xc2401643838daa) (w 0xc261c183310892 0x1cbc198c97d0169 0x282184c4410612 0x54c34640a18242))) (q (q (w 0x110406040db81b6 0x251a060c3090dd2 0x25f436f415380ae 0x1d4408988688613) (w 0x23c44e9816d0e7a 0xb4146830900ae 0x154429a84410892 0x11141ed82ef05fa)) (q (w 0x1b3c08686f08227 0x1ad4086c4450226 0x19ac0d7802e8227 0x454048815b0d82) (w 0x13d44b788430c96 0x44c08c815b85fa 0x43406084450d8e 0x13a2060c10d0d6e)))))))) (q (q (q (q (q (q (q (w 0x43604d82910e32 0xdca089c0550189 0x165c3ac874f0d2a 0xa3605c857705de) (w 0x304177859703b5 0xdce22d86bc83b7 0xa320aac155054d 0xa363ac834506de)) (q (w 0x78438e85e70e41 0x3041468483065a 0x7841a781da83c3 0x96a0edc411087e) (w 0x176c0ba830303a6 0xbbc421876912de 0x1cbc24185e7114a 0x76c33f87330e56))) (q (q (w 0x3320edc0c1087e 0x156c23781910a82 0xbfc2ab87b10ba6 0x91417e84830172) (w 0x11ba0f0c6d70dc6 0x105a146c4750582 0x762160c11f085a 0xbfc2e9828d0916)) (q (w 0xb04421896f022a 0xeec16a85e50b76 0x7843a7875505de 0x552146c0c103b6) (w 0x17941c081d303aa 0xbbc42184a312de 0x37c19741558d12 0xb423c83e5012e)))) (q (q (q (w 0xf3c0a081550886 0x17940e981d5054e 0x1134177884312de 0x76c0f0828d0906) (w 0x1fac13a40df8182 0x1d6447980470852 0x1d1434a874f0eaa 0x55617785e50b86)) (q (w 0x7863a8868905a1 0x1d2c3e383bb0479 0xdf40a081e100fe 0x156c25182a70702) (w 0x21a408a81550906 0x176c2f288291086 0x37c17782ff0aa2 0x57206fc1db0182))) (q (q (w 0x11d408a88d90602 0x25bc3b4855b047a 0x176c2f288290b76 0xb54421837f0aa2) (w 0x1cac24182ef05fe 0x1cb433f87270e66 0x3040ed80df078a 0x47c0a0841681bf)) (q (w 0x5564be8420823f 0x1c1432e81a90c75 0x13cc09482fa82bb 0x2fc0ec41298172) (w 0x190c0d486650122 0x45427a85bb023e 0xeec17e82d512de 0x1d3c37187551086))))) (q (q (q (q (w 0x10fc06f80c10e2a 0xa9c2168516817f 0x1b5c0ea81910a7a 0x156c237896f0cde) (w 0xbfc2a885e50ba6 0x120c36e824505de 0xeb41f881a6823f 0x1acc0ae41a788ce)) (q (w 0x13cc060815313e6 0x69c15f80b90aee 0x57c1b482a7084e 0x210c3b485db0bca) (w 0x2fc08f848305de 0x2fe06080df087e 0xf8a06fc1550eb1 0x12240a483f508a6))) (q (q (w 0x101c217804711b2 0x37c3aa84290776 0x210c3fd87870b7a 0x1a543a78759129e) (w 0x1bc12740478e8a 0x1d2c342844f01da 0x10ca037c141079e 0xc0c12d40df8d1a)) (q (w 0x37c1f985dd0eca 0xbfc41485db00de 0xa7c4b781d3022a 0x179415381410ed2) (w 0x210c023848305de 0x8f418087c680df 0x10a43a583bb06fe 0xa9c14f814100de)))) (q (q (q (w 0x1794414811503a6 0x210c4b787690bb6 0x11c24182ef05fe 0xba023c0c1017e) (w 0x83a017c3b3031e 0x332037c83510ca 0x19cc04b80bf826e 0x3a206fc6cf0dd6)) (q (w 0x4da076c2ef0bca 0x33606280cd00aa 0x30437784590de5 0x47e02386f70906) (w 0x1eb4289814b076d 0xba42e2862d031e 0x193c07483610862 0x23415c809100da))) (q (q (w 0x120c36786eb0ce6 0xbbc2f285db0b86 0x1ba419282ff0ba6 0x31402b842080db) (w 0x179c48e811f00da 0x120c377843f0de6 0x13cc17785db0dee 0x1b606080470172)) (q (w 0x8b4127837d0495 0x19cc076842b065a 0x11d42ed85970dde 0x63c17785e50906) (w 0xc0408340e98d9e 0x3b604d80910ed2 0x3a407681530189 0x20a42ed823d0de2)))))) (q (q (q (q (q (w 0x20d41bf86ef05fe 0x1794241806d037e 0x1bac36786f705de 0x30402380b909e6) (w 0x11e023806d024a 0x9e4036c0c30671 0x3b602f842081d3 0xecc4b78115061d)) (q (w 0x1c9404d8843081a 0x41e02387450dc6 0x18aa08fc3090841 0x2120a0c0630352) (w 0x50425a80b107e6 0x1b6c369816904b2 0x176c2e185970dae 0x90405c88bd05de))) (q (q (w 0x412042c2ff1052 0x1c640ea83a5075e 0x26c04b884310d2 0x11c20882d9010a) (w 0xbf427a82ff1052 0x30417785510ab6 0x1b7a042c0ed020e 0x1b2058c2ad0352)) (q (w 0x2c2082c6d304fe 0x264039864d026e 0x1b5c3688451030a 0x5a4082862b0cde) (w 0x165c36d86d30dba 0x1ce05c84f305de 0x4340d481710969 0x4542cb80bf06a6)))) (q (q (q (w 0x1be404b80631086 0x18cc2ad87190cf6 0x26c177855110d2 0x1cc0db809b0e4a) (w 0xd62039c0850182 0x1ad40ad86bd0232 0x1ce04280730d8e 0x9e401a80d106c5)) (q (w 0xbbc2f2855100da 0x1b5c0398085811a 0x2c606086db0cde 0x156c02985851085) (w 0xab2029c2ef0aa2 0x22bc43a848d03f2 0x1b7c21483f3114a 0x1b74029802d0886))) (q (q (w 0x156c05880c501da 0x2e42a885c309e6 0x1b8c33786d705de 0x31a029c0c10db6) (w 0x1acc15e8293006a 0x15dc12c80c30163 0x10443a786950172 0x4dc15540bf869e)) (q (w 0xbbc2cb82af083a 0x1a543a280b9117a 0x6e417487330e9e 0x23405f85c105c2) (w 0x3a41b140bf812e 0x1d3c33280bf0722 0xa9a05fc091011a 0x4d2063c3d1079e))))) (q (q (q (q (w 0xa440cc84e90272 0x210c08a82d90396 0x74c0e882ff1052 0xbbc2f280c712de) (w 0x1cc02380c1017e 0x31c3d040bf80a6 0x4542f281af0276 0xbbc4b783b3081a)) (q (w 0x11c02980bf1086 0xc8a068c6cd017f 0x4dc174827504ba 0xa644f5836906c2) (w 0x19ac08c86bf0faa 0x24404b864b01a2 0x2e445e8597011a 0x14c17785e5018e))) (q (q (w 0xb8a039c073017e 0x1b341d9840d03a6 0x4542f280c700e6 0x14c42182ef12de) (w 0x3b2023c047017e 0xaca029c0470572 0x1ce23b80b9083e 0x1cc02a84d70159)) (q (w 0x1b9c23b86eb0ce6 0xae437b82ef0b2e 0x18b2039c0470d9e 0x13c4056c369049a) (w 0x1bc415c86e50082 0x10605c841f0dce 0x11c02980730dd2 0xbbc2cb80de80a7)))) (q (q (q (w 0x1bdc3758673019a 0x2e427982ef0b2e 0x8343274073808e 0x1b6046809100da) (w 0x1b433480150c11 0x1bbc36786e50c5a 0x1cc37480b909e6 0x11e060804700a6)) (q (w 0x15dc13d8259059d 0xce2029c0b9083e 0x22d415b406d84fe 0x1ce12c835b0672) (w 0xe9c2a882210969 0x16ac36940bf85de 0x2fc35f88eb06e6 0x116c35a40bf8882))) (q (q (w 0x9fc1ab40c18d7a 0x15dc21f86dd0886 0x2fc19e86db0172 0x3361cf8024818f) (w 0x10441c781eb064a 0x17942a887190cf6 0x165c15780b90aee 0x8ea068c71d05de)) (q (w 0x15c1f7880b031e 0xeec160802d00a2 0x16ec068871f0886 0xbf416a853509ea) (w 0x2fc38e86d3008e 0x8ea028c0c70e32 0xc7c0a440d1812e 0xcac19382af004a))))))) (q (q (q (w 0x165c2f28577064a 0xbbc05c83470aa2 0x19ec38c805104b2 0x11c05f80c70e3a) (w 0x47c1908420804b 0x20c04c818080a3 0x2e41aa83a309e6 0x1b5c33780810dba)) (q (w 0x4dc1558424818f 0x102c1b5803105ba 0x26c20280bd08ee 0x2e420f88bd023e) (w 0xbc417f85d30382 0xdec12b842481bf 0xc409b81490556 0x2f423b840b06d6))) (w 0x37c063809b080a 0x107c2e9829b0382 0xbc405c82ff117a 0x18c025017e)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,26910933002),(3,12081004679),(5,131956496031856),(6,12081004683),(8,1581239),(10,1013430325701976209),(11,684626312559992879),(12,1288149352678916110),(13,842273745229897842),(14,616563661100777467167625453615),(15,1017933375104016498),(17,14564114547),(18,596754806825096921267844161601),(19,8855301942176216145934),(21,75264487721582628449755250),(22,1425454),(23,34760565367544763631550490),(24,4543799551110404955283620883030081),(28,1053925883809521777),(29,4169446099150908694575),(30,3948053620327037886504),(31,127005874454574),(32,8634089656271882371136),(33,7584096285),(34,183626025934862),(35,16644571322),(36,1121530462131069129),(38,35737282232337),(39,8855419040716410716272),(40,1080993115668176961),(41,4464630036426419560482),(44,79724190720046),(45,79724190687278),(47,385050),(48,702628070041722971),(49,119859250954267),(50,124258908258418),(51,9150458839161258426482),(52,986399379404505203),(53,114861309292472125686112354),(54,58830785044494),(55,886437612311621314549858066496),(56,12282282049),(57,57495885422310813569120956661914419226),(58,950359589014364275),(59,62129588002833),(60,12214992922),(61,864793393506025486),(62,1013430327178403985),(63,66528171925611),(64,1080966171660525626),(65,117269752556264099083411545),(66,8080137830026346512411),(67,34155844162801217355137034),(68,1540357528612438098),(69,74961887160650264221007992),(71,13355960685452451438683),(73,6107291677),(74,1121528264047132853),(76,19193880587),(78,3320675160739683721226),(79,1080987615492989040),(80,1072090532355051962468789510188),(81,842273747042017394),(82,9150666050926625734753),(86,8301908637059855917120),(87,981887535184969884),(88,826975986577288452941564567566),(89,123709756563642),(90,1892398),(91,1053962172457967680),(92,428),(93,1581208),(95,1040454673856151617),(96,119859251167329),(99,8855491099954481160250),(100,123707541864605),(102,940931153109909558816466935873),(104,255045873415228716078413963291),(109,11142914320168420458531),(113,873790146729820294),(114,56524034345510701504708722),(115,792727004046802990),(118,1925146),(119,873793445264703622),(120,58830448975883),(121,1121499123834781831),(122,1121520016837673154),(123,27179368458),(124,213009),(127,1842129480039243790),(128,161635054714919),(132,7158178974346951868550),(133,475423987815101092980480655494),(135,1612345298024603689),(136,106114953126033),(137,19193348107),(140,15100985501),(146,9150666053126252814400),(147,10994520702001000833034),(148,262473513650940997178052902941),(149,10994736881380184383498),(150,102815948431406),(154,12081062060),(155,27447803914),(158,109411734719758509309018122),(159,9187491965286881665169),(161,1747451636638908488),(162,102816619380850),(164,1837523629186318408),(166,1080992568060043376),(168,8855301948774091194415),(170,15771508801),(178,129207314628790),(185,8043645193034236928064),(188,8634058116775671234586),(190,9187564039927376863448),(191,6457139642003507781767),(192,26105626634),(194,58829979230234),(195,4464621029225822289934),(196,891425033308082321392344514600),(197,13208413755560453562471),(200,168229171789875),(201,168232929886259),(203,1837662168725332044),(205,1121520564580032626),(207,102816619585650),(208,1842155871405654050),(209,102816350888050),(210,886440030163260558101455970394),(212,1085491218274820249),(213,1013426478418247825),(217,100065222729793),(218,517972787999858726),(219,100609676501018),(221,9187559539074112315507),(222,102816619585708),(223,70730646814484620961644594),(225,1117024659453141020),(227,119859251167259),(235,12282380353),(236,9150125523854793474088),(241,15975961337305821478959),(243,1288155946929668122),(244,1558308700170182715),(246,247617025508246573941046968348),(247,74960522097085759171559576),(249,131953609678895),(250,15705055338),(251,864749958434512922),(259,842273747042017434),(260,128657491673203),(264,247615513317783231497603661851),(265,224854087581723),(268,175934277034049),(269,63228496027733),(270,1269807),(271,15975704562301630013454),(272,1441278886633414721),(273,7158178972145177116786),(274,183626025984017),(275,91282533294900588231122958),(276,238051851247663),(277,261237369112641546),(279,1117014217717071986),(280,4243215062696907702306),(281,8302021240248908120221),(285,31133529438104465258635274),(286,113652235457531251960594505),(291,8892344073853705912473),(292,1053968768856645731),(295,1693419988130267224),(296,12081004715),(297,7718395995),(298,986391134678147211),(303,55501069840784209811181177627587395611),(305,1080966727188471920),(306,1013431426891710658),(308,487342842237492710776476143883121045700680),(309,15053083657681976754216),(311,120410819158130),(312,11142914389993918423082),(313,986391135013650589),(314,1837523630058872904),(315,36271980955053269495324706),(320,120410684416114),(321,8855473083358156431448),(322,896341132625904374340834295882),(323,1842155872009715746),(324,9187564039927309549728),(325,193520556793933),(327,128656887865482),(328,213858971303963),(330,6510190606),(333,203424281813093),(334,134704335839346),(336,120410617782426),(338,1017928977057505394),(339,25502318700),(340,75263934296742419026411665),(341,1837523630058840140),(343,23623114829),(344,25502318684),(346,10552519500438042009647),(355,14315123814493300858897),(357,1504328731593932897),(361,1017933924591100018),(362,3408064),(363,864776896872423488),(364,24026857507),(365,100609676501021),(367,30226576958603994689978378),(373,50033282596934),(374,1035928531555631151),(375,413),(377,102816686727282),(378,1288153201439416379),(380,702640711069458460),(381,3959767069),(382,432),(383,420),(386,416),(387,1117021358166720604),(388,1080966169512853551),(389,7140235158587474813079178655088674),(390,8634062599486658658419),(392,12323506031605272674368),(393,124255217016946),(394,1040433780785422394),(395,424),(396,1080983767806246939),(397,8634067138824843657331),(404,8633941019883402027051),(407,3689583026114474033162),(408,15503073345),(409,8633940996796946661425),(411,292760367212609550),(412,6912819214),(416,8043645209528119296064),(417,1121520566727778418),(419,4206308062100869283910),(421,12215287980),(422,56626660884491),(424,837770147146121331),(425,1008926175781453851),(426,6510280784),(430,6899902034917157068915),(434,986399379404070995),(438,517972787932479526),(440,896338109720888330699430953002),(442,13208918158718316372006),(443,3506368),(444,819718361013035096),(447,63779392733266),(451,199027308847139),(452,1098984973653106802),(453,1117016964952678514),(457,136355549806774),(458,4746638480664071684616232544772130),(459,8855491103258720534642),(460,100948995723534375489994786),(461,15827756828537215270926),(462,1581213),(464,9150602976892477169778),(465,6510313552),(467,1892378),(468,9150638968851158327395),(469,2351296),(473,3959832602),(476,12986958241185675886602),(479,11585609222869198692378),(480,202317723639905),(482,8634112177563386011744),(498,58827831918639),(499,911196411178480187780893564993),(507,6510313560),(509,1053962721878720659),(511,1121520564311597170),(512,990912327095312498),(519,8634031105628100214899),(521,29058670640),(525,842273747041992818),(526,188023401283666),(527,3514715),(528,1925166),(529,1013428676904624273),(538,7583834129),(541,6107144206),(542,58830449360938),(552,58830785044560),(554,131957100691503),(555,1080983763846643793),(557,6510305339),(558,1121523862913581171),(559,62129588412464),(560,19194306586),(564,517973337956999210),(568,131956429209688),(572,58827831894042),(574,238048629874705),(578,113648177664763679797346360),(595,7158178969948368552070),(597,14831984747),(606,58829979230222),(621,7584096344),(633,3514655),(644,3383583),(648,3547423),(650,62129588420650),(654,12214992911),(655,3186983),(659,3350823),(660,3186987),(664,1121523865665069209),(666,3547439),(668,120960977158219),(669,3186995),(675,1013416031379906705),(679,126455918198886),(681,1288115265535959054),(683,3547457),(685,175929981149237),(695,117269494144196338226946082),(699,3514703),(706,122105197422654854925770786),(710,102816485294234),(714,1080944184179867760),(725,6510305360),(733,3416427),(734,3481963),(736,15705358563),(738,1666398390298755122),(739,1855619942184616001),(741,1859759),(745,3449203),(763,12415934529),(820,19193348113),(826,864771402066083904),(830,119858848432218),(832,1008886590141939808),(841,105565130203292),(857,183625354706958),(948,8121114716),(949,136901480038553),(957,1035947773545725979),(963,3481959),(965,131957033582792),(983,1121502421899804825),(984,3514721),(985,3481935),(989,1080966175620202523),(990,1504264404458881038),(991,3416379),(997,3481903),(998,14765744323),(999,12323506031599903391758),(1010,3416411),(1013,13577312604388663763017),(1029,11142315338119445266446),(1041,1080969473349263407),(1044,3449191),(1050,8634112159971199967296),(1053,1914056233065988110),(1057,532528),(1066,100617260753031),(1068,100065222189071),(1069,100067236249615),(1074,126456722677824),(1075,1053962723422060682),(1076,21475369016),(1078,1630365194696540234),(1082,62129588469840),(1092,193521630584924),(1103,190222692999197),(1115,16645005524),(1118,3514711),(1119,168229171830835),(1141,131953609941073),(1142,102266796474395),(1145,208914793455708),(1161,15235186860),(1165,136351656616051),(1167,990912328102273181),(1177,128654941454442),(1182,119857236893723),(1183,1288149350664855566),(1186,1008926170479853643),(1187,1974318),(1199,62129588011025),(1207,532536),(1214,7583834159),(1222,517976086736068650),(1229,58829979476015),(1235,7084391996402779259034),(1246,7158165463545855164550),(1248,1080969470195408960),(1257,166029410197518),(1264,131953476337776),(1273,157234122432526),(1278,1711429987989200925),(1285,131956831289415),(1300,7674638263315078430856)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576581 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x15dc414832b04d1 0x2e417f85970606 0x1c8417783550746 0x2fc018871d08ae) (w 0x940284031804a 0x14422d80c680a3 0x5543904051804a 0x2f413b871e817b)) (q (w 0x14433d87190e42 0x11c24e80250062 0x941a980ec804b 0x1c5c0fb89468063) (w 0x21a028c72d06a6 0xce422882eb00aa 0x2514028872f04b2 0x1c9c38b80310e5a))) (q (q (w 0x2fc012872b0cfe 0x9435f80c1004b 0xabc1098196804b 0x884018c68d0e7a) (w 0xe9c17785970aa2 0x171a028c441062a 0x1cd40cb408785de 0x2fe06181b6817b)) (q (w 0xce2060c2ab0461 0x21c05e83690a72 0x2e42bb8044810f 0x16e40c481cc808b) (w 0x31e17f8829026e 0x20412c830b09b5 0x165c36b86db0dbe 0xb6405c857705de)))) (q (q (q (w 0x312040c2ff1052 0xbbc2cb80450062 0x20405f80b909e6 0x17a018c44300a2) (w 0x19bc36d8081810a 0x84c04340858dae 0x165c414808d05b2 0xbbc17f805f052a)) (q (w 0xc40168057010a 0xc60128051008e 0x11143968121066d 0x1124016805702da) (w 0x14622086d50e5e 0x25c06340858062 0x127421f81b7078a 0x454226872b0cfe))) (q (q (w 0x1544421886903a2 0x7b2043c6d505de 0xf8c13e821b07ea 0x1cb41e2828511e6) (w 0xb40db8091088e 0x964043872f12fa 0xbfc16a88290b76 0x21439582ef0bca)) (q (w 0x1b540238025069e 0x2c2042c0310e4e 0x17c2bb81610142 0x96405c82fd1086) (w 0xd3c221802d00ae 0x1cac393867f0daa 0xc4012808500a2 0xb4223839480a3))))) (q (q (q (q (w 0x214028872f12fa 0x1274018867f0e4e 0x44c09b4051808e 0xde415782ab0426) (w 0x165c16c86c50d82 0x20a405c84f305de 0x14422086b505fe 0x38428a8688810b)) (q (w 0xabc1cc408781ba 0x1b04335847111d6 0x2e42bb82ef0b2e 0x21604280510143) (w 0x31e02884410141 0xaac19280cd050d 0x1b041a782af068e 0x17942cb85510cd6))) (q (q (w 0x96405c857705de 0x266c05a40cd8d8a 0x111435e86b50d8e 0xec4211826481bf) (w 0x4406f40d981b2 0x2440b283be81bf 0x15c4f9850b0f7e 0xb406486b50c96)) (q (w 0x32606f80110892 0x37e008844111d5 0xb402b839b0171 0x1b0433580df0892) (w 0x32600880c90d7e 0x99206bc0d7048d 0x37e06c82a90676 0x28600880a10d7d)))) (q (q (q (w 0x84c06040e18886 0x11a414b866b0d82 0x32400881210d8a 0x484124843d00be) (w 0x3a600880c9005a 0xe0416382ab06a9 0xf940d882b106fa 0x4dc0b180d10522)) (q (w 0x181442d82271016 0x19ac36086c5005a 0x14d417785e5012e 0x64c1f240d185fa) (w 0x14dc29f817b01d6 0x202c14880f701fa 0x1b1410b80c3044e 0xbf429a80970cd6))) (q (q (w 0x34402e80110192 0xb4064844d0022 0x384016847901d2 0x28421f80a103ea) (w 0x28618083f680bb 0x1afa061c1370181 0x1ad202ec01100ba 0x1ef202ec05d0022)) (q (w 0x15602a80c5006a 0x440b281c701d9 0x4408c805c81a3 0xc940e8848481c3) (w 0x147406c80df0a8e 0x1b2432582f513e6 0x2e427980e10d6a 0x4402e82ef0bb6)))))) (q (q (q (q (q (w 0x32606480d10896 0x31206fc18303dd 0x37c016805711da 0x13cc06480d70512) (w 0x38402e80110172 0x32417a86b48193 0x17400880b909e6 0x1af40c2864a80bb)) (q (w 0x18c06880110d8e 0x1e202ec05d01c2 0xe441af40c98022 0x26c04886f90ca6) (w 0x26e11a8237011a 0x17600886bb00b9 0xb2068c5ab0d79 0x40c01640df8266))) (q (q (w 0x3a6098802c81c3 0xb2075c5cb0059 0x215401640ed86ba 0x40e1c4802c81fb) (w 0xb2082c14f081d 0x98c01641078216 0x4360a783fa8217 0xb2089c2550059)) (q (w 0x129c016408b8116 0x4860bf802c823f 0xb2013c14f004d 0x174023402d809e) (w 0xf441e5846e809f 0x4ce067813e8263 0xd9205ec2af0179 0x21b4444847304f2)))) (q (q (q (w 0x1ba437986f1106a 0xbfc2e982ef0b2e 0x1bc20a0c3050b76 0x1bbc37986e7011e) (w 0x53e19f83b48297 0x197c330865904ed 0xbe087802e82a7 0x4a2087c3331085)) (q (w 0x25bc09d8175035e 0x24417d88430766 0x55602e83288253 0x17435b80850d7d) (w 0x9406380cc82b7 0x17435b86bf008e 0x11602b8044818f 0x1740aec6f30dd2))) (q (q (w 0x1740b1c0510842 0x58c063416582b6 0x9a20b1c05d02ca 0xc0c21485ab0fd6) (w 0xbfc1d185771052 0x2e41aa85970b86 0x1bcc01f86ef05de 0x11402e89c10de2)) (q (w 0x56c02e86f30dd2 0x1740ad805102c6 0x99c1438274807f 0x136c1d188750aee) (w 0x1bcc37586730172 0x14437489c10de2 0xfc063805d02c6 0x1e1c1dd802e807f))))) (q (q (q (q (w 0x1544094809110d2 0x1b14177864b062e 0x1ad433586c10232 0x197a017c05d0d6e) (w 0x18b2022c7390252 0x1b9418880c7802a 0x54315415b80ba 0x58e36884350c0e)) (q (w 0x1f409f833f0c61 0x3ec038407d819e 0x11412c807186da 0x116017842100fa) (w 0x96411280710c31 0x1ecc0ad8163008a 0x13c0178421062e 0x5431d4045807e))) (q (q (w 0x10d430b40718e0a 0x17402286ef00e2 0x6ec3b54045807e 0xd02038c62b03ca) (w 0x1f602e86e5015a 0x8fc3c585310c61 0x4cc49e81b6815b 0x1f4056c03f015a)) (q (w 0x114027803f005e 0x183c0f4861880fb 0xc5c3d98421044a 0x1c403e80b9083e) (w 0x114027803f005e 0x1dec05681e680e3 0x11403886ef0db6 0x17401782fd0a22)))) (q (q (q (w 0xd42017c04f007e 0x1d44505836d01f6 0x1d2c01f800b0842 0x18a2005c02f0d92) (w 0x11603c802f802a 0x1ad408c864b0122 0xb6c0a940718166 0x4cc00a82d90c56)) (q (w 0x1e1c24e80710166 0xfc18b87b302b6 0x184c13b861880e3 0xc5c3d98225093a) (w 0x1e1c0ad807105b2 0x108401f83170f66 0x1bba03cc00b009e 0x127439a868504ee))) (q (q (w 0x72203ec05d008e 0x1f43a4409181c2 0x1e600580790842 0x1eec19f80cb0465) (w 0xaec334863f057e 0x1c43d985110c36 0x282c05f831705fa 0x1bcc36f80470842)) (q (w 0xfc02e80790d92 0x61409440718016 0x46435e81c70c96 0x1adc35a86c10d92) (w 0x1e6038803f00ba 0x1ca020c05d0081 0x9fc22880630586 0x1b4436986dd0266))))))) (q (q (q (q (q (q (w 0xc5c3d9866f0dae 0x2b2031c0b9083e 0x18c039c07900e2 0x1c402784210082) (w 0x184c13b4063807e 0x18c0878087086a 0x1274038805d0082 0x2c01f804f0842)) (q (w 0x1b7c039802c8083 0x17402780410de6 0x1d22016c07900e2 0x11c24e842104ee) (w 0x1d2c37786850e6a 0x2e005805d005a 0x193a016c97d0d6d 0x174367805713e6))) (q (q (w 0x18e0ad803e8083 0x4cc038c8231085 0x1ce005803f00ba 0x18c039897d02a1) (w 0x17402783170f66 0xad436740638016 0x174038407380ba 0x24f402f40718016)) (q (w 0xc2401f80710266 0x13c05c84f300e6 0x1c32031c00b00c6 0x17403186e512fa) (w 0x18e05a800b8016 0x4cc138844502a9 0x13cc005803f0082 0xc5c3e5805d06ee)))) (q (q (q (w 0x18c4be8063009e 0x54409981e28083 0x13c02082fd00ba 0x154a01fc03f00c6) (w 0xcc4386404180ae 0x174005803f0dca 0x2a01fc4410017 0x2140664063928e)) (q (w 0x17402880250d7e 0x524050841c804b 0x1acc09b82c50556 0xa543d988bd012e) (w 0x1bbc18b80b900be 0x19cc37586e900ae 0x14602e80250d9e 0x1c602e805700f5))) (q (q (w 0x15c30380150031 0xbe200cc00b0352 0x15c4f9893f002a 0x210c288816b0032) (w 0x1440d4807105fa 0x66005804f00c6 0x13c02e80250c59 0x17431640258032)) (q (w 0x210c099801680a3 0x18ac1bb84f30082 0x64027805d00a2 0x5e01f802500c6) (w 0x17437280310d75 0x53a00cc0170dfa 0x18c4172802581aa 0xbf428886690c1a))))) (q (q (q (q (w 0x1b4402e80470136 0x2e00b80190016 0x1d4433401783e2 0x2c2c6820101da) (w 0x1b24021864a8033 0x6540054031873a 0x106101800a807f 0x2a023c12f0015)) (q (w 0x88c005404f81be 0x176055800a80a3 0x2a031c0a90015 0x7f40054071814e) (w 0x1d6100800a80e7 0x64203cc0170255 0x5c093407b802e 0x2160cf800a80fb))) (q (q (w 0x2a043c12d0015 0x814005409781d2 0x2860d1800a8137 0x2a053c19d0015) (w 0x82c00540a983f6 0x2b60ff800a8157 0x2a059c2a50015 0x66c00540bf85e6)) (q (w 0x336076800a8197 0x2a067c017117d 0x6f400540d58742 0x3a6103800a81bf) (w 0x272076c4010015 0xe2c005409d802e 0x49e4d3800a821f 0x2a082c1050015)))) (q (q (q (w 0x106c0054129923e 0x2be057800a8257 0x2a096c2730015 0x434005410b8216) (w 0x44e089800a821b 0x2a072c0e50015 0x6c005412f828a 0x4fe00b822a8037)) (q (w 0x2a00fc01f0015 0x1634005408b8116 0x47e08f800a828b 0x2a084c1090015) (w 0x28c00540f381e6 0x5e00b813c8017 0x28e35b81b30d91 0x1b14195832704d1))) (q (q (w 0x1ecc17785970506 0x1b241a783170f0e 0x10c32f413d8d7e 0x14414080648293) (w 0xc41cb4065823e 0x10841c986bf093a 0x25c1864031827a 0x2b605680a5000a)) (q (w 0x294056808501f9 0x1cb40c5872a815b 0x53e18b8787027b 0x21416980fd01c9) (w 0x17040568733029e 0x25c018810b0842 0x70c4fe8148815b 0x1794085807500e2)))))) (q (q (q (q (q (w 0x144423040e585de 0x1cc186414985fa 0x294001800501ca 0x39409e873281cb) (w 0x39608583170f0e 0x1a02052c0fd0149 0xb4c08980a501fa 0x170405680e5010a)) (q (w 0x252052c4210062 0x256043825103be 0x26f2056c031014a 0x3f400886750bee) (w 0x2b403a811300c6 0x7440dd40e58062 0x440a080fd92de 0x3942108073031a))) (q (q (w 0x482072c031014a 0x1844079813d81c2 0x23403180f90d02 0x18420a0c0750226) (w 0x17407c8109027a 0x50406f806b011a 0xbbc18b85e50b7a 0x42c072872d078a)) (q (w 0xc405280ad0842 0x38400d80e680d7 0x85400dc0ef028e 0x21416983ff0226) (w 0x294056812d00d6 0xc400884210b82 0x92448d846c8063 0x2961d4874e80d7)))) (q (q (q (w 0x1b12018c9470061 0x22dc08140ad931a 0x23ac06840a98152 0x3960b9888881a3) (w 0x97a077c1a50e41 0xb2426d8889070e 0xbbc2cb82fd0a22 0xc5c2de80b90aee)) (q (w 0x3e617785c30782 0x4ec0a1852900f9 0x10a422f837d0fd6 0xabc4448055131a) (w 0x1c64390871d0e3e 0x170c2cb82fd0a22 0x1f605c857705de 0x251c35f803101a1))) (q (q (w 0x9640d080c081a3 0x1d2438f82c90516 0x2e42bb85970d12 0x30617785c30782) (w 0x222404183870301 0x16f41e084db0132 0x1f428885970b86 0xbf417783170182)) (q (w 0x34421080310216 0x5e1dd801680fb 0x20e04c80c30e91 0x5a03ec94700f9) (w 0xc5c27985bd0132 0x1cac38b872d0172 0x5e018842100fa 0xc421085c1003d))))) (q (q (q (q (w 0x1aa00bc0d1002e 0x219c17f82e90ba6 0x62018c0cd009e 0x1a018c0310842) (w 0x9bc1b0404f8082 0x25c032407d871a 0xc9445e808880cb 0xa3c1d640898172)) (q (w 0xf9c35b40c186c6 0xbbc2e186c90d8a 0x1f405440cd8d9a 0x4d2018c031002e) (w 0x1f603a81450136 0x1f44a3802f0199 0x1bc2017c0170062 0x263438f403186e2))) (q (q (w 0x10412840a98e3a 0x2a439040cd810e 0x1b1c44f864a8153 0x5c068c6bd0232) (w 0x1084081c0b9083e 0x1b22017c02f0277 0x112056c6c7015a 0x5c017813d811a)) (q (w 0x2e420f80d0805f 0x5c210802f0283 0x1f6066807c805f 0x1f40468045002d) (w 0x2b2022c4210206 0x251c21080190236 0x34200cc017027a 0x6409d407d8fca)))) (q (q (q (w 0xb9c14e80488033 0xd8c06082a30226 0x126210894706c2 0xc04b8037020d) (w 0x12cc14e836710ce 0xe44132812704da 0x32c21081ab0092 0x942001c0eb0686)) (q (w 0x845144049810e 0x12408382150d26 0x16c0284021824e 0x28c093802100b2) (w 0xc1d6839104ca 0x3ac0658947008a 0xe00b802f0032 0x3d415082e90111))) (q (q (w 0x4f400b802f0006 0x10840a04003802e 0x2782001c0170006 0x19f42a78933011e) (w 0x860e281ba8033 0x540ec807f0c31 0x9941a480c0805f 0xda44798306808b)) (q (w 0xbc02282430636 0x5c40bb8251035a 0x5c4b78843022a 0x21c17785e50216) (w 0x25c433811f05ee 0x1940018011024a 0x43a022c4210b82 0x25c0228005061a)))))))) (q (q (q (q (q (q (q (w 0x1621085c10006 0x5c40bb802f0071 0x25bc42181d503a6 0x14095808b024a) (w 0x42c2108011002e 0x6b419740058006 0x210c08a81710032 0x21c085809912de)) (q (w 0x4401880b909e6 0x2a418b85bd070e 0xbfc2e9829b0236 0x5e00185c1003e) (w 0x5a00cc0e101c5 0x18200bc421000a 0x1e1c077812b01d2 0x5c095808b062e))) (q (q (w 0xc0858421000a 0x5e04a8002800b 0xc3401b802101cd 0x29c06f814700d2) (w 0x1d2010c12b00ea 0xc5c2de814b01fa 0x1400b812b0042 0x251c21080030022)) (q (w 0x8603786f6800b 0x21a40e880911379 0xbf42ab80110042 0x108400183170f0e) (w 0x86002805d00c6 0x84017c1d70295 0x4421083170b7a 0x86407340218006)))) (q (q (q (w 0x12c17e8557039a 0xc605c84f3018a 0x43c01080730009 0x251c21085c10006) (w 0x73a00bc0170043 0xbc031805d0032 0xc5c2de80050022 0x7a00cc4210006)) (q (w 0xc4c10a801b0226 0x4400c80cb0016 0x8400284210b82 0x1822005c0170006) (w 0xc40af86f112be 0x424090814901ce 0x42c046801100ba 0x71400280170842))) (q (q (w 0x8404280df0376 0x5e200cc00b0006 0x6ec0e280190062 0x4400b800b010a) (w 0x84002808d0842 0xe05a89470006 0x16140822f01d9 0xc22a804704a1)) (q (w 0x26c09a80748017 0x7cc35b400b8016 0x2e00580178006 0xcc03c4019887e) (w 0xa7c16f401b82b2 0x3140788769054e 0x8f42f280b909e6 0xbbc2ed83170f0e))))) (q (q (q (q (w 0x246c3638057003f 0x1b1403582490d9a 0xbfc2e9866b0d82 0x1ada00cc0030032) (w 0x11bc06788690136 0x1b0409c823b0916 0xbfc2e982ef0aa2 0x633580010a7a)) (q (w 0x98408b813704d5 0x861b681b502ae 0x3c401080010695 0x19ac24e844d018a) (w 0xc5c3e580b909e6 0x15c36382490d8a 0x2c0018019087e 0x1b24020802c8003))) (q (q (w 0xc5a005c0030002 0x104c35b40199076 0x8ea016c2fd0082 0x1b143608003069a) (w 0x13cc20880c50036 0xc18b87cb0172 0x15bc0b0852900ae 0x6b401680410d6e)) (q (w 0xc360866b0002 0x48c08e823a8037 0xc5c3e5801902ae 0x1adc0b0823a8033) (w 0x6b424e80410042 0xb6360866b089a 0x1b34035891b003d 0x31400c80f1005a)))) (q (q (q (w 0x2e427981ad00ae 0xbfc2e983170f96 0x92436286c10cd6 0xc005801b0d8e) (w 0x17c00140018002 0x19ca000c001011a 0x272005c0dd01b6 0x13cc02180f900aa)) (q (w 0x56200cc0b90aee 0x4a4325401b807a 0x22241c2827906d2 0xb62d085790f7a) (w 0xb428880190189 0x1812017c6c90cd6 0x25f435b80d900ee 0x8c01786bf0006))) (q (q (w 0x111410486c70d92 0x400180570882 0x15c10f82fc8003 0x842017c16d0047) (w 0x25f43ac87210ab6 0x2c2ab8023074e 0xc600882fd0a6a 0xa5406280350185)) (q (w 0x15c397874b0f9e 0x2c0ae802f0e7a 0xbf427985770a6a 0x400180110172) (w 0xafc0124035888a 0x15c01386b30c5a 0x4405c85770dde 0x2340348318804b)))))) (q (q (q (q (q (w 0x1f3c062813304f2 0xbc02b809f03c6 0xbf42798577004a 0xc00080110172) (w 0x2c2012c035088a 0x1bdc432805f00a6 0x15dc37780570dd6 0x282c05840358172)) (q (w 0x1cf43ac874b00a6 0x15dc02b805f12fa 0x14d400580350172 0x4008802505fa) (w 0x2e22284110006 0x44be801102b9 0x4040ac40258006 0xee201ac12d0236))) (q (q (w 0x434046830d0052 0x53414a805f0b2e 0x15c346873d05de 0x2c00180250e5e) (w 0x9c06380b6804b 0x400580250022 0x4017800300ae 0xfc22e40258006)) (q (w 0x7440e681cb07d6 0x1bcc17e855710d2 0xa407b40278022 0x1714174803110ce) (w 0x16142b7853b00f6 0x155c2e9808d0ab6 0xbf417f884300be 0x1cf400180270eb2)))) (q (q (q (w 0x9e00886f30d1a 0x115200fc01f06fd 0xc0008025004e 0x96220800b8016) (w 0x17c14a80f10185 0x1bc437486ef106a 0x4402b86730dd6 0x96404180b0804f)) (q (w 0x13cc3968749052a 0xbb2014c0b90aee 0x1972018c0f301be 0x149c07f871d006a) (w 0x1d2439580bd04a6 0x59c05c87b109e6 0xbf429a89d30046 0x8201ac057087e))) (q (q (w 0x74407881cd01f6 0x18f401bc96f0776 0x14d44e9805f093a 0xa201cc05705fa) (w 0x3ec098845d06ea 0x1dac0e6818d007e 0x274c01a803903ca 0x17c29a88290ba6)) (q (w 0x10fc22682fd05fe 0x40400d402980ae 0x6e0b3856f0a3e 0x9e21f8029004d) (w 0x73c245818d037d 0x3c401080fb0476 0x4e417e805f0a6a 0x1bc437788350062))))) (q (q (q (q (w 0x127400886730dd6 0xcd4082402980ae 0x1c7400e817d06c2 0x185c099865d097a) (w 0xc02b843f0e92 0x2c421d865e803b 0x15dc30c82590266 0x14d44e9805f0172)) (q (w 0xdc001805705fa 0x2340b589d3003a 0xbf402f80230a6a 0x10fc0148057093a) (w 0x940138003089a 0x7600580010006 0x6a011c07902b1 0x15c17e853513a6))) (q (q (w 0x1bc441a801e8037 0x1bbc37b8483087e 0x4402b86730dd6 0x94001800b0002) (w 0x9640584001803a 0x8ec2948022804f 0x274c20981610ade 0xf7c12740238a6a)) (q (w 0x1ec2e2846f063a 0x15bc019853b02b2 0x13cc06284130046 0xbbc2ed85350172) (w 0x155c2ad82ff0ba6 0x33c4b7402385fa 0x3dc245853f08de 0x3c40b080210476)))) (q (q (q (w 0x1d543a780a50826 0x274c17f85d30e8a 0x17c17e853500ae 0x1d2400d84128043) (w 0x7a00dc2fd0e6a 0x14d44e980230776 0x4fa00fc48305fa 0xf2c39c813101e2)) (q (w 0x842ad801b003e 0x155c02b805f13a6 0xbfc2e982fd0a6a 0x740128001087e) (w 0x6005844d0006 0x2e37980e50dd1 0x4ba00dc1f30005 0x15c00080c5011a))) (q (q (w 0x7e284801d8006 0x46432580930d79 0x8e1d5801c8043 0x18a2012c001017d) (w 0xb2014c0bb0046 0x1afc36480570452 0x1daa016c0030d6e 0xc60008029010a)) (q (w 0x2222016c43f0059 0x21a437486f305ae 0x1c400f85510b2e 0x10fc05f81d1025e) (w 0x2a00fc001005a 0x35448980ab10d2 0x165c01281d103ba 0xa400e85090aa2))))))) (q (q (q (q (q (w 0x7c00b80010062 0x9c026400b887e 0x181442c847d0af2 0xc35b866b0d8a) (w 0x541a784450822 0xa00bc00b0052 0x8c00580170042 0x1adc220801a8017)) (q (w 0x5c04086c4802f 0xc33586c10d6e 0x1adc01d86c8802f 0xc00586c70d7a) (w 0x15c036401b8882 0x1b1c36280030d7a 0x2c00b86bf0036 0x1f416a401b8046))) (q (q (w 0x8c00b801b0016 0x10408887ae8017 0x5e014800b01a6 0x3600580410019) (w 0x26c006804f00cd 0x3200dc00b0002 0x2c00080670136 0x43400b801a801b)) (q (w 0x2a00dc003088a 0x64364401d8192 0x4400e866b0d7e 0x2c220801b088a) (w 0x405080048033 0x26c0208007001a 0x1afa002c0170016 0x4405c85770596)))) (q (q (q (w 0x160058019000a 0x2c020809b015d 0x16005839d000a 0x1b14166816f030d) (w 0xc30286c90d9a 0x1400a80d70056 0x2c00880290002 0x257c22286c68003)) (q (w 0x1814364800102de 0x35c00880150006 0x15c00580050052 0x4400180210006) (w 0x8e4000c00b000a 0x1600480008007 0x2003c2370001 0x4c0004009801e))) (q (q (w 0x3611a80008017 0x34003821d06cd 0x4401786e4801b 0x2c00085950d76) (w 0x2d4007c0050012 0x1c2425587cc8023 0x2ca009c0010842 0x4c37c86bb011e)) (q (w 0x108438483050b76 0x443828595001e 0x1c001800b0002 0x251c001c0050012) (w 0x1c142208002800b 0x3437c827f0672 0xc21f870900ae 0x50002))))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1.H4 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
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
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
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
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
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
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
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
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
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
  intro h11 h15 h16 h31 h39 h43 h55 h59 h61 h62 h79 h84 h94 h95 h107 h119 h123 h125 h126 h128
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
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
  have u30 := (R u94 Z1500 94)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u43 (R u39 Z2399 39) 43) 63)
  have good : Claims4 f s2576581 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),(R (R Z1499 u95 95) u125 125),Z2670,Z3899⟩,⟨(R Z510 u66 66),(R u39 Z1867 39),Z2965,Z4000⟩,⟨(R (R Z941 u3 3) u27 27),(R u34 Z2122 34),Z3417,Z4090⟩,⟨Z1216,(R u62 Z2343 62),Z3716,Z1216⟩⟩,⟨⟨Z174,(R u94 Z1643 94),(R u119 Z2730 119),(R Z3918 u12 12)⟩,⟨Z651,(R u34 Z1924 34),Z3086,Z4021⟩,⟨Z1038,(R u43 (R u11 Z2185 11) 43),Z3500,Z4129⟩,⟨Z1277,(R Z2456 u47 47),Z3764,Z1277⟩⟩,⟨⟨Z276,(R u98 Z1732 98),(R u127 (R u119 Z2837 119) 127),(R Z3937 u12 12)⟩,⟨Z719,(R u39 Z2013 39),(R u62 Z3194 62),(R Z4042 u27 27)⟩,⟨(R u18 Z1089 18),Z2269,Z3561,Z4147⟩,⟨(R u94 (R u82 Z1331 82) 94),Z2513,Z3823,(R u94 (R u82 Z1331 82) 94)⟩⟩,⟨⟨Z363,(R u34 Z1802 34),(R u119 Z2892 119),Z3957⟩,⟨(R u18 (R u1 Z840 1) 18),Z2055,Z3317,Z4062⟩,⟨Z1184,(R (R Z2325 u111 111) u125 125),Z3637,Z1184⟩,⟨Z1426,Z2604,Z3866,Z1426⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u94 Z1532 94),Z2681,Z3903⟩,⟨(R Z615 u75 75),Z1886,(R u62 Z2971 62),Z4007⟩,⟨(R Z966 u84 84),(R u34 Z2137 34),Z3460,Z4094⟩,⟨Z1228,(R u62 Z2349 62),Z3733,Z1228⟩⟩,⟨⟨Z194,(R (R Z1657 u95 95) u128 128),(R u62 Z2755 62),(R (R Z3923 u12 12) u27 27)⟩,⟨Z663,(R u98 Z1938 98),(R Z3094 u59 59),Z4027⟩,⟨Z1046,(R u43 Z2226 43),Z3517,Z4134⟩,⟨Z1285,Z2472,Z3774,Z1285⟩⟩,⟨⟨Z293,(R u98 Z1739 98),(R u127 (R u119 Z2850 119) 127),Z3943⟩,⟨Z815,(R u39 Z2019 39),(R u62 (R (R Z3201 u30 30) u61 61) 62),(R Z4046 u27 27)⟩,⟨(R u94 (R u82 Z1119 82) 94),(R Z2273 u107 107),Z3591,Z4153⟩,⟨(R (R Z1389 u95 95) u123 123),Z2541,Z3829,(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨Z402,Z1824,Z2912,Z3982⟩,⟨(R u82 (R u65 Z866 65) 82),Z2064,Z3323,Z4070⟩,⟨Z1189,Z2329,Z3661,Z1189⟩,⟨Z1436,(R (R Z2620 u55 55) u59 59),Z3875,Z1436⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R u94 Z1548 94) u126 126),Z2700,Z3909⟩,⟨(R u15 Z621 15),Z1905,Z2989,Z4011⟩,⟨(R u18 Z973 18),(R u98 Z2154 98),Z3467,Z4098⟩,⟨(R (R Z1256 u9 9) u27 27),Z2359,Z3745,(R (R Z1256 u9 9) u27 27)⟩⟩,⟨⟨(R u1 Z207 1),(R u34 (R u1 Z1668 1) 34),(R u62 Z2768 62),(R Z3927 u12 12)⟩,⟨(R Z667 u79 79),Z1955,Z3117,Z4031⟩,⟨Z1063,Z2235,Z3538,Z4138⟩,⟨(R u18 Z1297 18),(R (R Z2484 u111 111) u128 128),Z3791,(R u18 Z1297 18)⟩⟩,⟨⟨(R u39 Z310 39),Z1746,Z2875,Z3947⟩,⟨Z819,Z2026,(R u63 (R u62 Z3267 62) 63),Z4052⟩,⟨Z1132,Z2281,Z3614,Z4158⟩,⟨Z1394,(R u34 (R u18 Z2561 18) 34),Z3835,Z1394⟩⟩,⟨⟨(R u65 Z449 65),(R u98 Z1839 98),(R (R Z2935 u59 59) u61 61),Z3986⟩,⟨(R u82 Z903 82),(R u43 Z2076 43),Z3335,Z4074⟩,⟨Z1197,Z2333,Z3682,Z1197⟩,⟨Z1447,Z2647,Z3882,Z1447⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z1627 u16 16) u30 30) u31 31),(R (R Z2724 u55 55) u61 61),Z3913⟩,⟨(R u15 Z633 15),(R u34 Z1916 34),(R Z3016 u126 126),(R Z4017 u27 27)⟩,⟨(R u18 Z985 18),(R u98 Z2163 98),Z3493,Z4125⟩,⟨Z1265,Z2370,Z3759,Z1265⟩⟩,⟨⟨(R u65 Z238 65),(R u98 (R u65 Z1695 65) 98),Z2789,(R Z3933 u12 12)⟩,⟨(R (R Z695 u16 16) u30 30),(R (R (R u39 Z1982 39) u47 47) u55 55),(R (R Z3122 u123 123) u128 128),(R Z4036 u27 27)⟩,⟨Z1076,Z2265,Z3546,Z4143⟩,⟨(R u82 Z1322 82),Z2488,Z3800,(R u82 Z1322 82)⟩⟩,⟨⟨Z329,(R u43 (R u39 Z1763 39) 43),(R Z2883 u55 55),Z3953⟩,⟨Z823,Z2051,(R u63 Z3271 63),Z4058⟩,⟨(R (R Z1155 u31 31) u55 55),(R (R Z2300 u47 47) u61 61),Z3620,Z4163⟩,⟨(R (R Z1418 u12 12) u27 27),(R u98 (R u82 Z2587 82) 98),Z3854,(R (R Z1418 u12 12) u27 27)⟩⟩,⟨⟨(R (R (R Z483 u2 2) u9 9) u12 12),Z1852,(R (R Z2959 u123 123) u125 125),Z3992⟩,⟨(R (R u82 (R Z916 u66 66) 82) u84 84),Z2109,Z3372,Z4084⟩,⟨Z1205,Z2338,Z3688,Z1205⟩,⟨(R (R Z1473 u31 31) u61 61),Z2655,Z3886,(R (R Z1473 u31 31) u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u94 Z1527 94),Z2671,Z3900⟩,⟨Z606,(R u39 Z1868 39),(R u62 Z2966 62),Z4002⟩,⟨Z960,(R u34 Z2128 34),Z3445,Z4091⟩,⟨Z1217,Z2344,Z3719,Z1217⟩⟩,⟨⟨Z185,(R u94 Z1644 94),(R u119 Z2738 119),(R Z3920 u12 12)⟩,⟨Z652,(R u98 Z1932 98),Z3087,Z4024⟩,⟨Z1039,(R (R (R u43 Z2191 43) u47 47) u59 59),Z3503,Z4130⟩,⟨Z1280,(R (R Z2458 u16 16) u47 47),Z3765,Z1280⟩⟩,⟨⟨Z283,(R u98 Z1735 98),(R u127 (R u119 Z2841 119) 127),(R Z3938 u12 12)⟩,⟨(R u15 (R u11 Z735 11) 15),(R u39 Z2014 39),(R u62 (R Z3198 u61 61) 62),(R Z4043 u27 27)⟩,⟨(R u18 Z1095 18),(R Z2270 u107 107),Z3581,Z4148⟩,⟨(R u94 (R u82 Z1332 82) 94),Z2525,Z3826,(R u94 (R u82 Z1332 82) 94)⟩⟩,⟨⟨(R Z378 u16 16),(R u34 Z1810 34),(R u119 Z2895 119),Z3958⟩,⟨(R u82 (R u65 Z859 65) 82),Z2056,Z3318,Z4063⟩,⟨Z1185,(R (R Z2326 u111 111) u125 125),Z3639,Z1185⟩,⟨Z1427,(R (R Z2615 u55 55) u59 59),Z3868,Z1427⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u94 Z1534 94),Z2690,Z3904⟩,⟨(R Z616 u75 75),Z1887,(R u62 Z2972 62),Z4008⟩,⟨(R Z967 u84 84),(R u98 Z2145 98),Z3462,Z4095⟩,⟨(R Z1231 u84 84),Z2351,Z3735,(R Z1231 u84 84)⟩⟩,⟨⟨(R u1 Z195 1),Z1659,(R u62 Z2761 62),(R Z3924 u12 12)⟩,⟨Z664,(R u98 Z1942 98),(R Z3096 u59 59),Z4028⟩,⟨Z1048,(R u43 Z2228 43),Z3521,Z4135⟩,⟨Z1286,Z2474,Z3784,Z1286⟩⟩,⟨⟨Z300,(R u98 Z1740 98),(R u119 (R Z2855 u103 103) 119),(R Z3944 u27 27)⟩,⟨Z816,(R u39 Z2020 39),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),(R Z4047 u27 27)⟩,⟨(R u94 (R u82 Z1120 82) 94),(R Z2274 u107 107),Z3595,Z4154⟩,⟨(R (R (R Z1390 u75 75) u95 95) u123 123),(R u34 (R u18 Z2551 18) 34),Z3830,(R (R (R Z1390 u75 75) u95 95) u123 123)⟩⟩,⟨⟨Z403,(R u98 Z1836 98),Z2920,(R Z3983 u27 27)⟩,⟨(R u18 Z894 18),(R u43 Z2065 43),Z3325,Z4071⟩,⟨Z1190,Z2330,Z3665,Z1190⟩,⟨Z1439,(R u119 Z2627 119),Z3876,Z1439⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R u94 Z1551 94) u126 126),Z2707,Z3910⟩,⟨(R u15 Z622 15),(R u34 Z1906 34),Z2994,Z4012⟩,⟨(R u18 Z974 18),(R u98 Z2157 98),Z3488,Z4099⟩,⟨(R (R Z1259 u9 9) u27 27),Z2362,Z3749,(R (R Z1259 u9 9) u27 27)⟩⟩,⟨⟨(R u1 Z211 1),(R u34 (R u1 Z1669 1) 34),Z2776,(R Z3930 u12 12)⟩,⟨(R Z668 u79 79),(R u39 Z1962 39),(R (R Z3118 u123 123) u128 128),Z4032⟩,⟨Z1064,Z2240,Z3540,Z4139⟩,⟨(R u18 Z1303 18),(R (R Z2485 u111 111) u128 128),Z3793,(R u18 Z1303 18)⟩⟩,⟨⟨(R u15 Z314 15),(R u43 (R u39 Z1751 39) 43),(R Z2880 u55 55),Z3948⟩,⟨Z820,Z2028,(R u63 (R u62 Z3268 62) 63),Z4055⟩,⟨(R (R Z1151 u31 31) u55 55),Z2285,Z3615,Z4159⟩,⟨Z1407,(R u98 (R u82 Z2577 82) 98),Z3837,Z1407⟩⟩,⟨⟨(R u65 Z450 65),(R u98 Z1840 98),(R (R Z2938 u59 59) u61 61),Z3987⟩,⟨(R u82 Z910 82),(R Z2089 u9 9),Z3337,Z4075⟩,⟨Z1198,(R u62 Z2335 62),Z3683,Z1198⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),Z2652,Z3883,(R (R (R Z1469 u30 30) u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z1629 u16 16) u30 30) u31 31),(R (R Z2726 u55 55) u61 61),Z3914⟩,⟨(R u15 Z634 15),(R u34 Z1917 34),(R Z3017 u126 126),Z4018⟩,⟨Z1023,(R u43 Z2172 43),Z3495,Z4126⟩,⟨Z1268,(R Z2380 u126 126),Z3760,Z1268⟩⟩,⟨⟨Z244,(R u34 Z1719 34),Z2795,(R Z3934 u12 12)⟩,⟨(R (R Z697 u16 16) u30 30),(R (R (R u39 Z1983 39) u47 47) u55 55),(R Z3123 u128 128),(R Z4037 u27 27)⟩,⟨(R u18 Z1077 18),Z2266,Z3553,Z4144⟩,⟨(R u82 Z1323 82),Z2499,Z3803,(R u82 Z1323 82)⟩⟩,⟨⟨Z332,Z1799,(R Z2884 u55 55),Z3954⟩,⟨(R u18 (R u1 Z833 1) 18),Z2052,(R u63 Z3272 63),Z4059⟩,⟨(R u119 Z1162 119),(R (R Z2302 u47 47) u61 61),Z3632,Z4165⟩,⟨Z1421,Z2594,Z3858,Z1421⟩⟩,⟨⟨Z486,(R u39 Z1854 39),(R (R Z2960 u123 123) u125 125),Z3997⟩,⟨Z917,(R Z2112 u107 107),Z3375,Z4085⟩,⟨Z1208,(R u62 Z2339 62),Z3697,Z1208⟩,⟨(R u94 Z1478 94),Z2656,(R Z3895 u12 12),(R u94 Z1478 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u94 Z1528 94),Z2673,(R Z3901 u27 27)⟩,⟨(R Z612 u75 75),Z1872,Z2968,Z4005⟩,⟨Z961,(R u34 Z2131 34),Z3451,Z4092⟩,⟨Z1222,(R u62 Z2345 62),Z3721,Z1222⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),(R u94 Z1646 94),(R Z2751 u125 125),(R Z3921 u12 12)⟩,⟨Z653,(R u98 Z1936 98),(R Z3092 u59 59),Z4025⟩,⟨Z1043,Z2223,Z3505,Z4131⟩,⟨Z1282,(R (R Z2459 u16 16) u47 47),Z3771,Z1282⟩⟩,⟨⟨Z287,(R u98 Z1736 98),(R u127 (R u119 Z2843 119) 127),Z3941⟩,⟨(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),(R u39 Z2016 39),(R u62 (R (R Z3199 u30 30) u61 61) 62),(R Z4044 u27 27)⟩,⟨(R u94 (R u82 Z1107 82) 94),(R Z2271 u107 107),Z3582,Z4149⟩,⟨Z1369,Z2537,Z3827,Z1369⟩⟩,⟨⟨Z388,(R u34 Z1811 34),Z2897,Z3959⟩,⟨(R u82 (R u65 Z862 65) 82),Z2057,Z3319,Z4066⟩,⟨Z1186,(R Z2327 u125 125),Z3641,Z1186⟩,⟨Z1430,(R (R Z2616 u55 55) u59 59),Z3873,Z1430⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u94 Z1538 94),(R Z2696 u84 84),Z3905⟩,⟨Z618,Z1898,(R u62 Z2977 62),Z4009⟩,⟨(R u18 Z971 18),(R u98 Z2148 98),Z3464,Z4096⟩,⟨Z1235,Z2356,Z3739,Z1235⟩⟩,⟨⟨(R u1 Z205 1),(R u34 (R u1 Z1663 1) 34),(R u62 Z2762 62),(R Z3925 u12 12)⟩,⟨(R Z665 u79 79),(R u98 Z1943 98),Z3111,Z4029⟩,⟨Z1051,(R u43 Z2229 43),Z3524,Z4136⟩,⟨Z1288,(R (R Z2482 u111 111) u128 128),Z3787,Z1288⟩⟩,⟨⟨(R u15 Z308 15),(R u98 Z1742 98),Z2859,Z3945⟩,⟨Z817,(R u39 Z2021 39),(R u63 (R u62 Z3265 62) 63),(R Z4048 u27 27)⟩,⟨(R u82 Z1121 82),Z2275,Z3596,Z4155⟩,⟨(R (R (R Z1392 u75 75) u95 95) u123 123),(R u34 (R u18 Z2557 18) 34),Z3831,(R (R (R Z1392 u75 75) u95 95) u123 123)⟩⟩,⟨⟨Z405,(R u98 Z1837 98),(R (R Z2933 u59 59) u61 61),(R Z3984 u27 27)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u43 Z2067 43),Z3327,Z4072⟩,⟨Z1191,Z2331,Z3670,Z1191⟩,⟨(R Z1441 u84 84),(R u119 Z2633 119),Z3880,(R Z1441 u84 84)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R (R u94 Z1552 94) u126 126),(R (R Z2721 u55 55) u61 61),Z3911⟩,⟨Z628,(R u34 Z1910 34),Z2995,Z4013⟩,⟨(R u18 Z981 18),(R u98 Z2160 98),Z3489,Z4100⟩,⟨Z1262,Z2364,Z3756,Z1262⟩⟩,⟨⟨(R u1 Z212 1),(R u98 (R u65 Z1692 65) 98),Z2782,(R Z3931 u12 12)⟩,⟨Z671,(R u39 Z1971 39),(R (R Z3119 u123 123) u128 128),(R Z4034 u27 27)⟩,⟨Z1069,Z2261,Z3543,Z4141⟩,⟨(R u82 Z1316 82),(R (R Z2486 u111 111) u128 128),Z3797,(R u82 Z1316 82)⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),(R u39 Z1752 39),(R Z2881 u55 55),Z3951⟩,⟨Z821,Z2029,(R u63 Z3269 63),Z4056⟩,⟨(R (R Z1153 u31 31) u55 55),(R (R Z2297 u47 47) u61 61),Z3617,Z4160⟩,⟨Z1412,(R u98 (R u82 Z2583 82) 98),Z3840,Z1412⟩⟩,⟨⟨(R u65 Z452 65),(R u98 Z1841 98),Z2947,Z3988⟩,⟨(R u82 Z912 82),Z2096,Z3339,Z4076⟩,⟨Z1200,Z2336,Z3684,Z1200⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),Z2653,Z3884,(R (R (R Z1470 u30 30) u31 31) u61 61)⟩⟩⟩,⟨⟨⟨Z141,(R (R (R Z1630 u16 16) u30 30) u31 31),(R u119 Z2727 119),Z3915⟩,⟨(R Z643 u9 9),(R u34 Z1918 34),Z3071,Z4019⟩,⟨Z1027,(R u43 (R u11 Z2174 11) 43),Z3496,Z4127⟩,⟨Z1273,Z2435,Z3762,Z1273⟩⟩,⟨⟨(R Z270 u2 2),(R u34 (R Z1729 u2 2) 34),(R Z2805 u126 126),(R Z3935 u12 12)⟩,⟨(R u94 Z700 94),(R (R (R u39 Z1984 39) u47 47) u55 55),(R u62 Z3188 62),(R Z4040 u27 27)⟩,⟨(R u18 Z1083 18),Z2267,Z3559,Z4145⟩,⟨(R u94 (R u82 Z1325 82) 94),Z2511,Z3806,(R u94 (R u82 Z1325 82) 94)⟩⟩,⟨⟨Z353,(R u34 Z1800 34),(R u119 Z2886 119),Z3955⟩,⟨(R u18 (R u1 Z836 1) 18),Z2053,(R u63 Z3273 63),Z4060⟩,⟨(R Z1176 u95 95),(R (R Z2323 u111 111) u125 125),Z3633,(R Z1176 u95 95)⟩,⟨Z1423,Z2597,Z3860,Z1423⟩⟩,⟨⟨Z497,(R u39 Z1855 39),(R (R Z2961 u123 123) u125 125),Z3998⟩,⟨Z924,(R Z2114 u107 107),Z3395,Z4086⟩,⟨Z1210,(R u62 Z2341 62),Z3703,Z1210⟩,⟨(R u94 Z1479 94),Z2664,Z3896,(R u94 Z1479 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u94 Z1529 94),Z2678,Z3902⟩,⟨(R Z614 u75 75),Z1877,Z2969,Z4006⟩,⟨Z963,(R u34 Z2134 34),Z3456,Z4093⟩,⟨Z1223,(R u62 Z2348 62),Z3722,Z1223⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),Z1649,Z2753,(R Z3922 u12 12)⟩,⟨Z654,(R u98 Z1937 98),(R Z3093 u59 59),Z4026⟩,⟨Z1044,(R u43 Z2224 43),Z3506,Z4133⟩,⟨Z1283,(R (R Z2460 u16 16) u47 47),Z3773,Z1283⟩⟩,⟨⟨Z288,(R u98 Z1737 98),(R u127 (R u119 Z2847 119) 127),Z3942⟩,⟨Z814,(R u39 Z2017 39),(R u62 (R (R Z3200 u30 30) u61 61) 62),(R Z4045 u27 27)⟩,⟨(R u94 (R u82 Z1113 82) 94),(R Z2272 u107 107),Z3589,Z4150⟩,⟨(R (R Z1388 u75 75) u95 95),Z2539,Z3828,(R (R Z1388 u75 75) u95 95)⟩⟩,⟨⟨Z398,(R u34 Z1813 34),(R Z2911 u128 128),Z3981⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z2060 u103 103),Z3321,Z4069⟩,⟨Z1187,(R (R Z2328 u111 111) u125 125),Z3654,Z1187⟩,⟨Z1433,(R (R Z2619 u55 55) u59 59),Z3874,Z1433⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u94 Z1540 94),(R Z2697 u84 84),Z3908⟩,⟨(R u15 Z620 15),(R Z1901 u103 103),(R u62 Z2978 62),Z4010⟩,⟨(R u18 Z972 18),(R u98 Z2151 98),Z3465,Z4097⟩,⟨Z1242,Z2357,Z3741,Z1242⟩⟩,⟨⟨(R u1 Z206 1),(R u34 (R u1 Z1666 1) 34),(R u62 Z2767 62),(R Z3926 u12 12)⟩,⟨(R Z666 u79 79),(R u98 Z1948 98),Z3113,Z4030⟩,⟨Z1058,(R u43 Z2231 43),Z3536,Z4137⟩,⟨(R u18 Z1290 18),(R Z2483 u111 111),Z3789,(R u18 Z1290 18)⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),(R u98 (R Z1745 u66 66) 98),Z2872,Z3946⟩,⟨Z818,Z2025,(R u63 (R u62 Z3266 62) 63),Z4050⟩,⟨Z1129,Z2276,Z3613,Z4156⟩,⟨(R (R (R Z1393 u75 75) u95 95) u123 123),(R u34 (R u18 Z2560 18) 34),Z3832,(R (R (R Z1393 u75 75) u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z440 65),(R u98 Z1838 98),(R (R Z2934 u59 59) u61 61),Z3985⟩,⟨(R u82 Z902 82),Z2070,Z3328,Z4073⟩,⟨Z1192,(R u62 Z2332 62),Z3680,Z1192⟩,⟨(R Z1444 u84 84),(R Z2644 u123 123),Z3881,(R Z1444 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1606,(R (R Z2722 u55 55) u61 61),Z3912⟩,⟨(R u15 Z632 15),(R u34 Z1911 34),Z3001,Z4014⟩,⟨(R u18 Z983 18),(R u98 Z2161 98),Z3491,Z4124⟩,⟨Z1264,Z2368,Z3758,Z1264⟩⟩,⟨⟨(R u65 Z233 65),(R u98 (R u65 Z1694 65) 98),Z2783,(R Z3932 u12 12)⟩,⟨(R (R Z694 u16 16) u30 30),(R (R (R u39 Z1979 39) u47 47) u55 55),(R (R Z3120 u123 123) u128 128),(R Z4035 u27 27)⟩,⟨Z1072,Z2262,Z3545,Z4142⟩,⟨(R u94 (R u82 Z1319 82) 94),(R Z2487 u128 128),Z3799,(R u94 (R u82 Z1319 82) 94)⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),(R u43 Z1754 43),(R Z2882 u55 55),Z3952⟩,⟨Z822,Z2031,(R u63 Z3270 63),Z4057⟩,⟨(R (R Z1154 u31 31) u55 55),(R (R Z2299 u47 47) u61 61),Z3619,Z4162⟩,⟨(R (R Z1415 u12 12) u27 27),(R u98 (R u82 Z2586 82) 98),Z3849,(R (R Z1415 u12 12) u27 27)⟩⟩,⟨⟨Z478,Z1850,Z2948,Z3991⟩,⟨(R u82 Z914 82),Z2097,Z3341,Z4077⟩,⟨Z1202,(R u62 Z2337 62),Z3686,Z1202⟩,⟨(R (R (R Z1471 u30 30) u31 31) u61 61),Z2654,Z3885,(R (R (R Z1471 u30 30) u31 31) u61 61)⟩⟩⟩,⟨⟨⟨Z172,(R (R Z1631 u16 16) u31 31),(R u119 Z2729 119),Z3916⟩,⟨Z650,(R u34 Z1922 34),Z3085,Z4020⟩,⟨Z1032,(R u43 (R u11 Z2179 11) 43),Z3498,Z4128⟩,⟨Z1274,Z2446,Z3763,Z1274⟩⟩,⟨⟨Z275,(R u98 Z1730 98),(R u127 (R u119 Z2834 119) 127),(R Z3936 u12 12)⟩,⟨(R u94 Z716 94),Z2011,(R u62 Z3191 62),(R Z4041 u27 27)⟩,⟨(R u18 Z1088 18),Z2268,Z3560,Z4146⟩,⟨(R u82 Z1329 82),Z2512,Z3813,(R u82 Z1329 82)⟩⟩,⟨⟨Z356,(R u34 Z1801 34),(R u119 Z2891 119),Z3956⟩,⟨(R u18 (R u1 Z838 1) 18),Z2054,(R u63 Z3274 63),Z4061⟩,⟨Z1182,(R Z2324 u111 111),Z3635,Z1182⟩,⟨Z1424,Z2598,Z3861,Z1424⟩⟩,⟨⟨Z498,(R u39 Z1866 39),(R (R Z2964 u123 123) u125 125),Z3999⟩,⟨(R (R Z938 u3 3) u27 27),Z2117,Z3415,Z4088⟩,⟨Z1211,Z2342,Z3706,Z1211⟩,⟨(R u94 Z1481 94),Z2665,Z3898,(R u94 Z1481 94)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
