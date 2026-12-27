import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1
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
private def s2541302 : Store4 := (node (node (node (node (node (lf 155655) (lf 1450033) (lf 16711885015) (lf 3408175)) (node (lf 10035244958226898321416) (lf 828762948696850582) (lf 108807456308923179341512744) (lf 3539303)) (node (lf 3959644171) (lf 56630687899719) (lf 16175145169) (lf 548888)) (node (lf 100616656707719) (lf 16174948557) (lf 14020102025498824900700) (lf 133053121708086))) (node (node (lf 79187223900077411688054791) (lf 132503030800529) (lf 68725718605909) (lf 3440955)) (node (lf 12013707411) (lf 12416639157) (lf 1630362445917274154) (lf 3441009)) (node (lf 10478164980977407000588) (lf 5973352521) (lf 134156727894194) (lf 126454307012636)) (node (lf 15637749927) (lf 102158438002440724053245970) (lf 3187075) (lf 15704342595))) (node (node (lf 5033517067) (lf 133602945179827) (lf 106994141352965631956762658) (lf 3342667)) (node (lf 5838675991) (lf 102816351084699) (lf 110016824881924623227781164) (lf 3391869)) (node (lf 10805813393) (lf 7181262859) (lf 134706483601589) (lf 15435874339)) (node (lf 102815948431499) (lf 5973385299) (lf 3457297) (lf 131956025983066))) (node (node (lf 25839664226311) (lf 12148170901) (lf 1612345848116297766) (lf 3539287)) (node (lf 31337759301641) (lf 1507504) (lf 1974447) (lf 100065222246416)) (node (lf 1482915) (lf 14027432077) (lf 136905641238745) (lf 119858445107246)) (node (lf 11879686285) (lf 1540278906820018198) (lf 3490079) (lf 133056611369066)))) (node (node (node (lf 1335431) (lf 62125695688745) (lf 1117012018962530504) (lf 3522863)) (node (lf 6493974569610265067656) (lf 101167352037526) (lf 136904835915945) (lf 3342697)) (node (lf 102814874558611) (lf 56630687883271) (lf 1085497268139327664) (lf 15435874328)) (node (lf 127005875298439) (lf 16174948497) (lf 14020088509751603462204) (lf 117660227125306))) (node (node (lf 13355901063) (lf 32439284441139) (lf 68725718556701) (lf 3277117)) (node (lf 12013756563) (lf 136901614297257) (lf 15906726059) (lf 3391859)) (node (lf 720662262378037388) (lf 14564270279) (lf 2007157) (lf 136349911810076)) (node (lf 15637881001) (lf 133605361361107) (lf 3293443) (lf 16912449603))) (node (node (lf 10403045515) (lf 133603213631667) (lf 133056343859362) (lf 3457359)) (node (lf 47832446984211) (lf 12550750362) (lf 139104127639757) (lf 3408255)) (node (lf 319523) (lf 120410282221707) (lf 1135043461982863540) (lf 16107044899)) (node (lf 129205167022219) (lf 6241820693) (lf 3424531) (lf 15435874405))) (node (node (lf 3154255887) (lf 1499191) (lf 15638257831) (lf 3490139)) (node (lf 10330573011789929414664) (lf 581699) (lf 131957100691630) (lf 126453501706256)) (node (lf 98967590600866) (lf 183623811153990) (lf 136905574121688) (lf 131953073193006)) (node (lf 26941189316623) (lf 118761685827734) (lf 3227941) (lf 136355548954736)))) (node (node (node (lf 89070240874630) (lf 11879702697) (lf 1558296054712647754) (lf 3359031)) (node (lf 5570207763) (lf 66524279136309) (lf 1080992019110232232) (lf 3506539)) (node (lf 120409073868939) (lf 127008023044231) (lf 1666395641519816754) (lf 16643981336)) (node (lf 3288670247) (lf 63227757764691) (lf 2072812) (lf 128655343566906))) (node (node (lf 22541666230281) (lf 32439284424723) (lf 1769680) (lf 3195205)) (node (lf 29139004497941) (lf 1531963) (lf 1941613) (lf 3252619)) (node (lf 87971467526284) (lf 15638077641) (lf 68727597867093) (lf 12214255651)) (node (lf 32438747488267) (lf 133605092909203) (lf 3482023) (lf 128657222615126))) (node (node (lf 7453250302387237781643) (lf 8929061901273753084066) (lf 893029) (lf 3277139)) (node (lf 118209782145171) (lf 33539064438813) (lf 132507057627309) (lf 3539327)) (node (lf 1368227) (lf 5436448843) (lf 2039929) (lf 16643981347)) (node (lf 3288703019) (lf 16443449557) (lf 3490073) (lf 16643981413))) (node (node (lf 122887) (lf 30239992635415) (lf 1908841) (lf 3318163)) (node (lf 1269787) (lf 11953940565911115726914) (lf 70926084153393) (lf 136349106503696)) (node (lf 56628540153895) (lf 1712209) (lf 2072701) (lf 102266795671606)) (node (lf 1360113478899384334) (lf 48934106603545) (lf 3162407) (lf 138555109113976)))) (node (node (node (lf 2617368583) (lf 16174686381) (lf 14698561738) (lf 3506487)) (node (lf 5570256915) (lf 66524279119897) (lf 59930564976683) (lf 3309933)) (node (lf 981886983818403978) (lf 5436416071) (lf 134706483716275) (lf 100066027552796)) (node (lf 7046832169) (lf 50033618214931) (lf 8658067569) (lf 138550948364346))) (node (node (lf 2885804043) (lf 92484965266054652776169490) (lf 14497218720) (lf 3342661)) (node (lf 1237015) (lf 1414163272303001642) (lf 68726792478765) (lf 3539321)) (node (lf 19193348118) (lf 7181279307) (lf 136905641320661) (lf 14362001443)) (node (lf 90067113590792198824411146) (lf 1089988771796639890) (lf 3522823) (lf 138552827412566))) (node (node (lf 918828891648401546) (lf 3825639475) (lf 57731273482279) (lf 3408215)) (node (lf 117659959222418) (lf 68723570745373) (lf 1135037413930401964) (lf 9663873040)) (node (lf 368681) (lf 7315628109) (lf 13872528070710125199416) (lf 100067235512366)) (node (lf 4094042157) (lf 48934106488855) (lf 3359007) (lf 133056342933606))) (node (node (lf 95667109314694) (lf 1396146124410372118) (lf 66527500755017) (lf 3309923)) (node (lf 6107144219) (lf 14228750536) (lf 13577380161132188794928) (lf 1335320)) (node (lf 56628540137479) (lf 5436416017) (lf 70926889492541) (lf 12214640694)) (node (lf 11879702695) (lf 66526426767385) (lf 3326247) (lf 11879702695))))) (node (node (node (node (lf 9518817198302440800262) (lf 26941189365777) (lf 136903762043081) (lf 3440943)) (node (lf 10035389090457605750796) (lf 101167352135846) (lf 108807751488355205353373736) (lf 3178857)) (node (lf 6107127819) (lf 6912925767) (lf 16175145137) (lf 14362001432)) (node (lf 127005875314855) (lf 14027432081) (lf 14020102025498824900668) (lf 136351656640566))) (node (node (lf 10134610055) (lf 16174686353) (lf 51133398294557) (lf 3473723)) (node (lf 10403111059) (lf 136901614297269) (lf 1630361895557480490) (lf 3457393)) (node (lf 10478164998020038606868) (lf 7047094345) (lf 134156727763122) (lf 128653330300956)) (node (lf 12416589993) (lf 102158438020455122562727954) (lf 3195139) (lf 16107044931))) (node (node (lf 80396297311661228071944203) (lf 102816485367955) (lf 106994141370980030466244642) (lf 3359055)) (node (lf 47832447000599) (lf 102816283967642) (lf 139104396091627) (lf 3416479)) (node (lf 10805813393) (lf 58829979607051) (lf 139104933028053) (lf 15436374118)) (node (lf 129205167038635) (lf 6241820755) (lf 3490065) (lf 133055537627226))) (node (node (lf 1140973575) (lf 16443154611) (lf 1612345848116068390) (lf 3359067)) (node (lf 48929945346057) (lf 1507488) (lf 1925351) (lf 102264245534736)) (node (lf 1417385) (lf 1062963875027697804) (lf 136905641238713) (lf 11677769774)) (node (lf 15906250925) (lf 119311441748119) (lf 3522847) (lf 136355146301546)))) (node (node (node (lf 1204363) (lf 62125695688721) (lf 1794139) (lf 3162419)) (node (lf 7674638247921714299016) (lf 100617260679318) (lf 136905372803273) (lf 3359083)) (node (lf 102814874558603) (lf 98531217821732469624815622) (lf 1990771) (lf 15704342552)) (node (lf 6715398561535624495238) (lf 1080978823225868432) (lf 16980541676) (lf 119859250413626))) (node (node (lf 13356032135) (lf 63225610018867) (lf 68725718491165) (lf 3350935)) (node (lf 14161240211) (lf 16711622837) (lf 130307900137643) (lf 3424627)) (node (lf 87971467575444) (lf 15638012103) (lf 68727597867123) (lf 138548935098396)) (node (lf 1400875) (lf 120410819158163) (lf 3326211) (lf 119861129461846))) (node (node (lf 11476885643) (lf 133602945163411) (lf 133056612294818) (lf 3490127)) (node (lf 3691175943) (lf 102816283967642) (lf 139104127639725) (lf 3441023)) (node (lf 352291) (lf 129207314768011) (lf 1117027414004367540) (lf 16107462768)) (node (lf 8633859947400709554314) (lf 102762974726248130400632852) (lf 3178773) (lf 15704342629))) (node (node (lf 3154239499) (lf 31339772796967) (lf 15504007367) (lf 3539291)) (node (lf 10330573028832560988180) (lf 614467) (lf 1974385) (lf 128652524994576)) (node (lf 1368103) (lf 183623811153934) (lf 136905574121656) (lf 133052584837166)) (node (lf 25841409253391) (lf 118211594469526) (lf 3260709) (lf 138554572243056)))) (node (node (node (lf 1105927) (lf 11879702673) (lf 1558296054712647706) (lf 3408183)) (node (lf 1812127763) (lf 31339772715033) (lf 1117020816129196200) (lf 3539307)) (node (lf 837755303000948874) (lf 126458200129735) (lf 1666395641519685682) (lf 16912449560)) (node (lf 3825541159) (lf 47834460741651) (lf 16980541676) (lf 131953878499386))) (node (node (lf 40133852274697) (lf 63225878470707) (lf 1769632) (lf 3227973)) (node (lf 46731190542357) (lf 33539064487979) (lf 68727060930667) (lf 3375481)) (node (lf 1812127759) (lf 15638143177) (lf 68727597867061) (lf 12215148598)) (node (lf 58827831894059) (lf 133605361344659) (lf 3514795) (lf 131955757547606))) (node (node (lf 15944059559947) (lf 8929043885775664726162) (lf 958565) (lf 3342675)) (node (lf 118209782145159) (lf 68723570860077) (lf 139104127393965) (lf 3277185)) (node (lf 1400995) (lf 6241755211) (lf 70926621024345) (lf 16644333688)) (node (lf 4094009387) (lf 14564368533) (lf 3375389) (lf 16912449637))) (node (node (lf 385039) (lf 1396146674501828646) (lf 66528037642343) (lf 3514795)) (node (lf 1946378259) (lf 1679561) (lf 13577380161132188991568) (lf 138548129792016)) (node (lf 30239724199943) (lf 7583965261) (lf 70926889558125) (lf 12214362166)) (node (lf 1360112928808026126) (lf 66526426882121) (lf 3211559) (lf 1360112928808026126)))) (node (node (node (lf 2617434119) (lf 132503030833297) (lf 120410617757850) (lf 3522871)) (node (lf 5570453523) (lf 66524279021593) (lf 58830516477995) (lf 3342701)) (node (lf 1286173) (lf 5973286983) (lf 134706483585203) (lf 102265050841116)) (node (lf 7046897705) (lf 63227757748243) (lf 8658034801) (lf 14362001475))) (node (node (lf 5033287691) (lf 92487031301390908245950482) (lf 1859683) (lf 3211591)) (node (lf 1677910035) (lf 1414163272303001626) (lf 68727060930637) (lf 3187075)) (node (lf 19193348110) (lf 58829040082955) (lf 136905641320629) (lf 14362632278)) (node (lf 90068884532266470469812234) (lf 1089990970819895442) (lf 3391755) (lf 14630559834))) (node (node (lf 918828892453707914) (lf 4094074931) (lf 57731273252903) (lf 3424599)) (node (lf 117659959222406) (lf 11658900734477227950124) (lf 1135039063399170220) (lf 85771570872336)) (node (lf 10773348927599370633250) (lf 14027432139) (lf 13872528070710125068344) (lf 102266258800686)) (node (lf 7315365933) (lf 1540279456911474758) (lf 3408159) (lf 136354877866086))) (node (node (lf 44533509398543) (lf 101717107957927) (lf 66527500754985) (lf 3342691)) (node (lf 50031738724379) (lf 1630279) (lf 13577380161131920359472) (lf 11677319192)) (node (lf 88858040197222780681601030) (lf 7583965201) (lf 70926889361469) (lf 126456051843126)) (node (lf 11745452199) (lf 14564384981) (lf 3244331) (lf 11745452199))))) (node (node (node (node (lf 1138823) (lf 62125695688749) (lf 16711885013) (lf 3457327)) (node (lf 10035389090457605750792) (lf 101167352135830) (lf 136905372803303) (lf 3228009)) (node (lf 6107389979) (lf 5839052807) (lf 132507057856721) (lf 14630469656)) (node (lf 100617059360903) (lf 16174948553) (lf 14020102025498824769596) (lf 138550679928886))) (node (node (lf 13355835527) (lf 8855234388183685070992) (lf 51133398229021) (lf 3506491)) (node (lf 12013723795) (lf 12416639145) (lf 15906726115) (lf 3482023)) (node (lf 10478164998020038606860) (lf 7047159881) (lf 1099011914909499570) (lf 131951865233436)) (node (lf 15637815465) (lf 120410953392339) (lf 3227907) (lf 16241279043))) (node (node (lf 10403029131) (lf 133603213615283) (lf 133606435250403) (lf 3408207)) (node (lf 3691175955) (lf 12550815914) (lf 132507057873101) (lf 3359103)) (node (lf 1319069) (lf 99740291233316286277107722) (lf 139104933028021) (lf 15704342563)) (node (lf 102816082649227) (lf 7852433491) (lf 3522833) (lf 136354072559706))) (node (node (lf 3154255887) (lf 12416622741) (lf 1612345298024710182) (lf 3391835)) (node (lf 31337759285257) (lf 1441952) (lf 1925295) (lf 117657408552976)) (node (lf 1482921) (lf 5436432455) (lf 136905641107641) (lf 126455514972206)) (node (lf 15906218125) (lf 118761685926086) (lf 3178789) (lf 138554169589866)))) (node (node (node (lf 1335435) (lf 62125695672337) (lf 51133398278219) (lf 3277107)) (node (lf 7674638256168252850312) (lf 1515577) (lf 136905372803241) (lf 3391851)) (node (lf 120409073885339) (lf 127008023060679) (lf 64329148555347) (lf 16107044888)) (node (lf 8486285992611741450374) (lf 1728595) (lf 16980541676) (lf 12483076154))) (node (node (lf 7305658333200028598407) (lf 32439150206995) (lf 12839492372788973043788) (lf 3547567)) (node (lf 14161436819) (lf 16711622825) (lf 15772442795) (lf 3506547)) (node (lf 87971467575436) (lf 13490512009) (lf 66528306159669) (lf 11677319203)) (node (lf 32438747504683) (lf 133605361377491) (lf 3350935) (lf 14362124374))) (node (node (lf 13624369291) (lf 133603213598867) (lf 827491) (lf 3539279)) (node (lf 5838659591) (lf 33539064504349) (lf 139104396091597) (lf 3473791)) (node (lf 417827) (lf 128656552321162) (lf 1135041812513849524) (lf 16241279011)) (node (lf 8633913990596238000266) (lf 14564368595) (lf 3375385) (lf 16107044965))) (node (node (lf 122891) (lf 31339772796951) (lf 15504007335) (lf 3244381)) (node (lf 10330573028832560988168) (lf 680003) (lf 62129722695761) (lf 131951059927056)) (node (lf 30239724216359) (lf 183623811121166) (lf 136905573990584) (lf 136351119769646)) (node (lf 1360113478899417126) (lf 1777753) (lf 3309861) (lf 136355683172466)))) (node (node (node (lf 4764803079) (lf 16174686383) (lf 1558296054712582170) (lf 3424567)) (node (lf 3422740499) (lf 66524279136297) (lf 1117024664621220008) (lf 3178861)) (node (lf 981870491076804746) (lf 126457260597382) (lf 1666395090623021106) (lf 10940022812)) (node (lf 7046766631) (lf 63228026200147) (lf 3129472) (lf 133053390143546))) (node (node (lf 1138699) (lf 63225610002451) (lf 1704096) (lf 3260741)) (node (lf 10182981059645284720658) (lf 33539064487963) (lf 62129722712109) (lf 3424633)) (node (lf 157231907782670) (lf 1663051) (lf 112434676557187076642734132) (lf 12482723875)) (node (lf 58827026554891) (lf 1089990970954121427) (lf 3547567) (lf 133055269191766))) (node (node (lf 24740957921293) (lf 8929061900174174208146) (lf 1892455) (lf 3375445)) (node (lf 100065692762246) (lf 68723570860061) (lf 1135039063399415980) (lf 3309953)) (node (lf 1466531) (lf 7315497035) (lf 70926621024313) (lf 16912449571)) (node (lf 3020251149) (lf 1761367) (lf 3391773) (lf 128658296356966))) (node (node (lf 96216999387271) (lf 1396146674501828630) (lf 62129454243913) (lf 3162467)) (node (lf 1946378251) (lf 1745097) (lf 13577380161132188991536) (lf 10469212184)) (node (lf 56628540203047) (lf 5436448785) (lf 70926889558077) (lf 117659958689846)) (node (lf 97318524510375) (lf 66526426882073) (lf 3227943) (lf 97318524510375)))) (node (node (node (lf 4764917767) (lf 11879653521) (lf 14698561690) (lf 3211577)) (node (lf 82814444134824463330082835) (lf 11511308765289750364200) (lf 1630362445917470794) (lf 3285391)) (node (lf 51131384569883) (lf 7047028807) (lf 133605898215603) (lf 117658213859356)) (node (lf 11879653543) (lf 63228026183699) (lf 1729453183732744304) (lf 14630469699))) (node (node (lf 2885902347) (lf 102816619602099) (lf 63229100089443) (lf 3342663)) (node (lf 1677910023) (lf 1414163272302936090) (lf 68727060930605) (lf 3219847)) (node (lf 19193315342) (lf 7181393995) (lf 139104664576213) (lf 14630469667)) (node (lf 102816082665643) (lf 1089990970954113170) (lf 3457291) (lf 126458467762266))) (node (node (lf 1171471) (lf 4094107701) (lf 56631493189671) (lf 3473751)) (node (lf 31337759301653) (lf 12416589985) (lf 1974507) (lf 10939924496)) (node (lf 1384611) (lf 15906480331) (lf 13872496542763149099064) (lf 11677491246)) (node (lf 11879686315) (lf 1540279456911474710) (lf 3440927) (lf 138553901154406))) (node (node (lf 44531361882121) (lf 101717107957911) (lf 66528037642313) (lf 3424615)) (node (lf 3959644179) (lf 5839069255) (lf 16175177937) (lf 12214255640)) (node (lf 88859811120682653817520134) (lf 62127843418129) (lf 68727329366109) (lf 128655075131446)) (node (lf 11745452175) (lf 136903762043093) (lf 3309867) (lf 11745452175))))) (node (node (node (node (lf 1204359) (lf 26941189333009) (lf 16711885001) (lf 3506479)) (node (lf 114909770817679) (lf 828762948696850582) (lf 136904835915977) (lf 3309929)) (node (lf 50031738707987) (lf 6912794631) (lf 132507057660081) (lf 827416)) (node (lf 127005875364007) (lf 14027399313) (lf 14020102025498287898684) (lf 12482797626))) (node (node (lf 11208417415) (lf 1466419) (lf 68725718605853) (lf 3522875)) (node (lf 14161207443) (lf 16711622839) (lf 15906726091) (lf 3539313)) (node (lf 10478164998020038557708) (lf 14027399367) (lf 133605831098546) (lf 133051376877596)) (node (lf 12416524425) (lf 133605092925651) (lf 3260675) (lf 16643981379))) (node (node (lf 11476770955) (lf 102816619585683) (lf 128658297348258) (lf 3440975)) (node (lf 5838659603) (lf 12550815898) (lf 132507057873069) (lf 3383707)) (node (lf 1319057) (lf 129207314784459) (lf 139104664330421) (lf 15704809578)) (node (lf 129205167055019) (lf 7852499029) (lf 3391763) (lf 138553095848026))) (node (node (lf 139279) (lf 16443187381) (lf 128108608643271) (lf 3473755)) (node (lf 48932092846089) (lf 12349472928) (lf 1892527) (lf 119856431841296)) (node (lf 1482925) (lf 5033746447) (lf 136904835801273) (lf 128654538260526)) (node (lf 1433647) (lf 118761685926038) (lf 3195173) (lf 133057014022256)))) (node (node (node (lf 1335443) (lf 11879702701) (lf 50033349713947) (lf 3309875)) (node (lf 1204243) (lf 31339772813337) (lf 136904835670185) (lf 3457387)) (node (lf 120409073868947) (lf 118210990497927) (lf 1666395641519816786) (lf 16241279000)) (node (lf 1384489) (lf 50033618231379) (lf 2072820) (lf 126456320278586))) (node (node (lf 13745036271623) (lf 63225878454323) (lf 14564335777) (lf 3178821)) (node (lf 15944596496403) (lf 1116994424628740264) (lf 1062978719843958954) (lf 3342709)) (node (lf 86321998758028) (lf 14564335817) (lf 68727329415221) (lf 11678277678)) (node (lf 58827026571307) (lf 120410953375891) (lf 3449251) (lf 126458199326806))) (node (node (lf 13624500363) (lf 6863008549520194945170) (lf 860261) (lf 3162451)) (node (lf 5838921751) (lf 68723570860085) (lf 139104396091565) (lf 3506559)) (node (lf 811043) (lf 1679437) (lf 1135043461982617780) (lf 16241680498)) (node (lf 1417261) (lf 16443416787) (lf 3424537) (lf 16241279077))) (node (node (lf 3154239495) (lf 31339772698647) (lf 1044962122311188646) (lf 3293533)) (node (lf 10330573028832560971784) (lf 811075) (lf 62129722695729) (lf 133050571571216)) (node (lf 56628003282983) (lf 183623408467982) (lf 136904768684216) (lf 138550143057966)) (node (lf 1360113478899417102) (lf 66526426882133) (lf 3326245) (lf 138554706460786)))) (node (node (node (lf 1543626759) (lf 11879686289) (lf 1558295504352788506) (lf 3473719)) (node (lf 5570224147) (lf 66524279136281) (lf 1925227) (lf 3244397)) (node (lf 981886983818403986) (lf 1646665) (lf 134706483716307) (lf 95667980976156)) (node (lf 3825606697) (lf 63228026216531) (lf 8658067577) (lf 136351925076026))) (node (node (lf 1812062219) (lf 63225878437907) (lf 14497218720) (lf 3293509)) (node (lf 116560313360530) (lf 32439015923739) (lf 68726792478797) (lf 3449251)) (node (lf 157231907782670) (lf 6107537483) (lf 139104933028083) (lf 12483584058)) (node (lf 58827831861259) (lf 981902380739747986) (lf 3383707) (lf 136353804124246))) (node (node (lf 42333143965709) (lf 1482805) (lf 57731273482311) (lf 3359063)) (node (lf 117657878806662) (lf 68723570810909) (lf 1080994218401956012) (lf 3342721)) (node (lf 1859747) (lf 7315529805) (lf 13872528070710125199448) (lf 16912769148)) (node (lf 7315234859) (lf 48934106587159) (lf 3522845) (lf 131956831289446))) (node (node (lf 79174434898054) (lf 1396146674501730326) (lf 62129454243881) (lf 3228003)) (node (lf 3959660571) (lf 1745101) (lf 13577312604388730732592) (lf 286744)) (node (lf 56628003266567) (lf 7583965257) (lf 70926889492573) (lf 119858981978166)) (node (lf 11879702699) (lf 66526426865689) (lf 3309863) (lf 11879702699)))) (node (node (node (lf 4765048839) (lf 16174686377) (lf 14698496154) (lf 3391803)) (node (lf 10403094675) (lf 11511308765289616048152) (lf 1630362445917470762) (lf 3375473)) (node (lf 10478020865789331144716) (lf 4899528713) (lf 134156727894226) (lf 119857237147676)) (node (lf 12416524455) (lf 102157552558725185994768402) (lf 3162371) (lf 15435874371))) (node (node (lf 5033385995) (lf 100617462112403) (lf 106993846205060452603936802) (lf 3244363)) (node (lf 3691192343) (lf 1414162721943142426) (lf 110016824868412175078228012) (lf 3375485)) (node (lf 157231907782670) (lf 6107521035) (lf 139104664576181) (lf 14631067738)) (node (lf 129204361732267) (lf 1744981) (lf 3375377) (lf 128657491050586))) (node (node (lf 1140973579) (lf 12416622771) (lf 1612345848116297798) (lf 3490135)) (node (lf 48929945346069) (lf 12349472928) (lf 1974503) (lf 95667175669776)) (node (lf 1417379) (lf 15906513101) (lf 13872528070709319761976) (lf 117659421818926)) (node (lf 15906218155) (lf 1540279456911376406) (lf 3473695) (lf 131957099724906))) (node (node (lf 44533509398537) (lf 101717107859607) (lf 66528037642281) (lf 3457383)) (node (lf 6107127827) (lf 6912811079) (lf 16175177905) (lf 12482723864)) (node (lf 100617059377319) (lf 62127843385361) (lf 68727329366077) (lf 131953610063926)) (node (lf 792729753094504590) (lf 14564384969) (lf 3359023) (lf 792729753094504590))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x12fa3f9c3ad07c9 0xbbc22f44bf88a2 0x53c23047f585d2 0xcbc17c47f78292) (w 0x1fee03281ee8ff3 0x180a3fec6c70bb1 0x41409c47ff8d6e 0x200e07882c69003)) (q (w 0x1a82402c6b70d69 0x17fa35ac6b50d6e 0x11cc2ab45ff8d8e 0x1ef4082878e900f) (w 0x16dc36285949013 0x203636386b29017 0x19fa407c6c70d89 0x204e23288118b62))) (q (q (w 0x1654407c80f0d65 0x184240bc807102b 0xd6c3fc480d901a 0x2066363869e8ff3) (w 0x206e2ca84fb0d8a 0x4ec40ec5b50bc5 0x207e2ca86d1020a 0x7b22e1c6730b85)) (q (w 0x6ac164482182ea 0x20962ff869e9047 0x1652413c2490589 0x17842d988298d9e) (w 0x181435285de9057 0x20be082813a905b 0x42418c1b303dd 0x182a419c155049a)))) (q (q (q (w 0x56c11d85e50d76 0x182e133854e8477 0x165c29982cf0b05 0x82423f84f4906b) (w 0xc9c19783e8906f 0x20ee19383149073 0x4f241ec82d0275 0x97c127483f817e)) (q (w 0x10d41e687f89083 0x210e20f841d0866 0x1922422c73b0021 0xdb436688478d4a) (w 0x87c17348498b2a 0x21361c284369097 0x181c325c6730c95 0x16be2d78614909f))) (q (q (w 0x1b1c331485184ee 0x214e361861e8cc7 0x1cfc00848558bb6 0x198e33186be8e7f) (w 0x4242bc7570021 0x16b431c47378e6e 0x216e2f782f110b3 0xb9242ec6cb0b29)) (q (w 0x181242fc59103c6 0x218e0f888618b62 0x45e08c800b022d 0x9da08cc6c70c21) (w 0x89c15d4611901a 0x219e2d9861890cb 0x196a434c5e104ee 0x21b62ee886b8d6e))))) (q (q (q (q (w 0x1b1c32b486f87be 0x21c61ef86b30caf 0x17722ecc8190bb1 0x16d435348738b5e) (w 0x219c13c487589f6 0x1982433c2330bc2 0x1ccc00848778b6a 0x181435286cc8e67)) (q (w 0x21ee0f888798b2a 0x191a43ec5b50c11 0x83c172487f90d6 0x220e36186c09103) (w 0x5a2442c5b30bc1 0x1af42f348878342 0x5a2444c15b0c3a 0x222e3ab876f041e))) (q (q (w 0x181a446c86f026d 0x16ce2f081f10b66 0x222e44582110edd 0xbc239dc73b02d1) (w 0x1d5c0b4488f8c5e 0x56c2d685ee8eaf 0x17be29b856c8b5b 0x224617081dd0589)) (q (w 0x15b42b7853b110d 0x12c162488782a2 0xa2a44ac2c71127 0xb8244bc15102aa) (w 0x214c3094899842a 0x226e29b85208c27 0x199244ec6c70c85 0x21cc09a489f8d86)))) (q (q (q (w 0x1dbc10a87ea9143 0x229642385de9147 0x21dc1ef48a786da 0x16cc09a48778c36) (w 0x18563ff86148b67 0x1c323ffc21905c9 0x15ba454c7130b32 0x229c09e48ab8802)) (q (w 0x16c42ef813c915b 0x21bc09e46058c0a 0x118a458c75f115f 0x19241b648b388e6) (w 0x1cbc00848b58b62 0x225e44b8010916f 0x63245cc60503e1 0x3dc39048bb82a2))) (q (q (w 0x19cc36748bd8f1e 0x4f22f0c5e1117f 0x8f416248c19056 0x16c62d886a29187) (w 0xaf2462c6c70d15 0xaba463c2d50366 0x1aaa464c16302ce 0x188631086ab8d6e)) (q (w 0x232e24f88190d15 0x6ac466c2270589 0x2346359855e919f 0x167a469c25f058d) (w 0xc2f288d58d76 0x6bc0da88d782b6 0x1aa636186a891b3 0x167e2d0859f0005)))))) (q (q (q (q (q (w 0x16862db868b093d 0x157a2dbc29710a1 0x1802345c277101a 0x214630f880d8d86) (w 0x1db246dc21f05c1 0x189a46ec7970366 0x14ac2c245b58b6a 0x23860ba846491bf)) (q (w 0x2342224c1570891 0x11cc2af48d188e6 0x190e40c864291c7 0x163a40cc5290b15) (w 0xa5c38148e58a52 0x23a61e8854a91cf 0xa5c05f88a104e9 0x206625888189143))) (q (q (w 0x1a3a475c10f0839 0x8cc15d468f8d4a 0x23be0d984a091db 0xee2478c6c30d19) (w 0xa9417048f3879e 0x141e28384d691eb 0x7ba47bc4b10b21 0x20343464825904a)) (q (w 0x193e35d864e8d1b 0x43c1dc480d8c5e 0xc5247cc41f0832 0xfac1f388fb8652) (w 0x23fe25984f891fb 0x1562480c6b70cf9 0x184614b84730c22 0xbe2481c0a307cd)))) (q (q (q (w 0xbe2482c3fb07fe 0x10c41f4835b064e 0x185630a81ec920f 0xa2a484c40705f1) (w 0x138c224490b844e 0x99c2a6490d895e 0x156a487c5690ade 0x6a4248491187ea)) (q (w 0x1282489c5690ada 0x116427a49158d1e 0x182643a8608922f 0x21d6142819f1175) (w 0x1be400849198516 0xc46a862e8df3 0xcc017862f85e2 0x3ac07680b3015e))) (q (q (w 0x246e42082e291ab 0x247627384e5088d 0x247e114823111ad 0xaba0aec15d0021) (w 0xb9417189218346 0x24961c282f89247 0xbcc17b84090865 0x24a615282e2924f)) (q (w 0x10ca42dc85b02b5 0x162a495c435065e 0xe0427e82f907a2 0x24be29b858a925b) (w 0xf9a498c2490515 0x6a42b64933875a 0xca41f349358ad2 0x194370493787d6))))) (q (q (q (q (w 0x30409c49398eb2 0x24f612485269277 0x10d249fc6c30bb5 0x156a4a0c1470706) (w 0x14ac407c595101e 0x104444f86c89287 0x3b24a3c595128b 0x18ba4a4c0310536)) (q (w 0xaf24a5c337067e 0x1341a6494d90aa 0x4f24a7c41d0832 0x152a4a8c27510e6) (w 0xe2a4a9c2630a36 0xbd421884330286 0x12cc24e495585ee 0x24fe49f866492af))) (q (q (w 0x31c4acc38f0c5d 0x25624adc3df07b6 0x11dc0bd49598732 0x16524aec46508be) (w 0x2586352895f8d9a 0x17dc4ae89638cfe 0x33400185a90ce2 0xf84063833f0606)) (q (w 0xdb400c847512b2 0x19f4324846508be 0x1b3435b86a50cb6 0xcdc19f83030d96) (w 0x24262028908818f 0x1052492c3811249 0xb124aec33d01f2 0x3dc09c496584c6)))) (q (q (q (w 0x16542f0813a92cf 0x1ab24b4c0730bc3 0x1ab6334850f0ce6 0x4e4439c87304e9) (w 0x25b6261876e92d7 0x244c12f84c702d1 0x1da249ac56d126a 0x25b62cd859712da)) (q (w 0x25be1ee886d0279 0x4e24b8c82b0271 0x1b242ca486f90de 0x1b044bac6c312e7) (w 0x25c24bbc5830d83 0x1744604979820a 0x165445f865e92f7 0xc0c4bec3df117f))) (q (q (w 0x260606086fa92ff 0xbc24c1c6c10b01 0x6040b446398c72 0x1da405c8289098e) (w 0x156c40383df051a 0x1b1c35b86b30cb6 0x15042ca86c50d96 0xb9a263c72f0a52)) (q (w 0x26041ef4541834e 0x165436586b70cb6 0x26161fa86fa9303 0x147c29c84c70ed9) (w 0x261e4b1845e898f 0x10c24c4c76908e6 0x14142b4498b86e2 0x1d6414b86fa931b))))))) (q (q (q (q (q (q (w 0x2646252851e931f 0x26561f2899387a2 0x264249ac4051269 0x19cc32f49978a72) (w 0x25f6067897c9333 0x266e3b287590606 0x79404380510021 0x136c1c5824b022e)) (q (w 0x10c4293893d12aa 0x129426e84a90866 0x1cbc29e83d105ee 0x26543af899b1322) (w 0x265c3b68985062a 0x14618a89950ebe 0x1b42043c37106d1 0x45e2ca82bf0b6a))) (q (q (w 0x146253841900a1 0x1b440f2c62d0c35 0xf9a26dc59504ea 0x264c014c3e50052) (w 0x14428c84c68c37 0x149a263c7650606 0x26442638993894a 0x266c028861b0ebe)) (q (w 0x131e028861b0ebe 0x264429c89850ed9 0x14430d875f098e 0x131e16a82ba80a3) (w 0x13cc30dc9610d45 0x265610f82e48d47 0x196c35b85dd0271 0x1462718050932f)))) (q (q (q (w 0x147c29184451269 0x1444b6876d0a72 0xc541f240518e5e 0xaa42b749358052) (w 0x267620089129337 0x26024cfc4010861 0x10c43af83ed0606 0x1664131854f133e)) (q (w 0x1d943b489910ede 0xbe426484c506be 0x9c45d405180a2 0x264a4c0c283050a) (w 0x1024218405180a2 0x14627180509323 0x4e24c9c3cf1225 0xd7c21849a1819e))) (q (q (w 0x10044d2c2f91347 0x16642ca49a7874e 0xf6c32f86730d9e 0xd7c3b7843107da) (w 0x197e3af838d0992 0x1b3e17c89091325 0x1b3c3af83030cbd 0x1d9402889a70ed2)) (q (w 0xf3c4c684308cbf 0x197c26282f91212 0x20542af44c580a2 0x1b7a4c6c2970cbf) (w 0x1a7c279837b1282 0x11cc2ca86c50d8e 0x25b425889938eda 0x1d9426287690eda))))) (q (q (q (q (w 0x3e44cb83da92db 0x1c5c18183f50182 0x265e17c89550df6 0xe9c1e687610ebe) (w 0xe344b682f90752 0x1d94262876d00a2 0x13164c283da80a3 0x117a028c4dd00a1)) (q (w 0x21ac1ee496d88e6 0x26a61528282934f 0xa124d5c8bf07b5 0x18cc17849ad814e) (w 0x187e4ba861e8c67 0x138c0284975857a 0x26be242856880a3 0xa224d8c3cf0ad1))) (q (q (w 0x100449a49b3854e 0x26de08282be936b 0x16644dcc92f0edd 0x26f60a384369377) (w 0xc0c4be89bf87da 0xdec36f83710eca 0x103c09c497d8ed2 0xc0c1b480cf07c2)) (q (w 0x196c368862d0bc6 0x1a9432486cb0d6e 0x25f43b285950d9a 0x26d43ac875f081f) (w 0x25f602887691376 0x1d844e0c3470831 0x25f617c897d1387 0x10524e2c1a10921)))) (q (q (q (w 0x3344ad894b0206 0xf6c1ef8399071e 0x196c36486c30cca 0x1b7c4df86cb0d6e) (w 0x1d741b8837b06ee 0x1da41a787630e5a 0x26da066c7650606 0x12bc113875b0356)) (q (w 0x31c21d8527127a 0x1d740668369066a 0xc0c13487630e5a 0x1924368862d0c4e) (w 0x1d942ca86cd0d4a 0x31e02887691376 0x10d4066c1430dbd 0x1b7a364c37106f6))) (q (q (w 0xfb4218838300ce 0xdb41b4840d07b6 0x31c21387170d92 0x1adc352865b0c92) (w 0x26ec2ca86cb0d9a 0x1d9418180510ed2 0x26d43af897d05f2 0x1444dc82f91386)) (q (w 0xdec0668438818f 0x18dc17840cd86e2 0x14a421d851e881b 0x1acc33e880708be) (w 0x1b1436586c70d6e 0x153a21cc4730b36 0x196e28f852704c6 0x166c21cc4390b29)))))) (q (q (q (q (q (w 0x1d943b4895b8eda 0xbc442c85f892fb 0x14c414d817b0bf3 0x19f4403855f08c2) (w 0x1b2c36386b70d66 0x1d744c685950d8a 0x11cc2cd87630e5a 0x15c432d843b0eda)) (q (w 0x1da44be82ff060e 0x24d41f686fb0eca 0x216606382f9069e 0x11cc2cd8303130d) (w 0x10ec3b287690eda 0x1d7c06385710cb6 0x20542ab485990b2 0x162c294893507da))) (q (q (w 0x1db4239859b00a2 0x1dbc3b28769018e 0x26144ad481590b2 0x1d7c181875f0eda) (w 0x1da40638765102a 0x11940ca8482818f 0x1374063419588be 0x1a942ef813a818f)) (q (w 0x19c1b688158c92 0x203640682f090b3 0x244a334c6730cd1 0x14e417b890909ba) (w 0x33c13a495b818e 0x261e40b876892fb 0x1d924c6c9890ec9 0x21c42ab4987930e)))) (q (q (q (w 0xc0c23983f50182 0x21c626e87690df6 0xe2a4dcc985130d 0x10c417b89bf828e) (w 0x21c43af49c38866 0x1d944ad876d126a 0x21c606383d10a52 0x10e24e3c3fb018d)) (q (w 0x1d9426e87690606 0x1db44e3875f07da 0xc0c4c4443992b6 0x1db44c4c7650ebe) (w 0x24d426e851f0876 0x10e621c887112b6 0x1da230fc61f0575 0x162a438c76512da))) (q (q (w 0x271e2cb876f0a7a 0x19224e4c0cf0eb1 0x19c424496192c2 0x1db44e384389093) (w 0x31e02880c712b6 0xda221cc3031319 0x138c063495b8606 0xe9c21c875e818f)) (q (w 0x1dbc2cc843b0eca 0x14406385170b16 0x262221cc4dd0ed2 0x178c400498989ba) (w 0x1b441f4862d0172 0x1d6c4c6859505f6 0x1d843b48599058a 0xa5c2fb817a9397))))) (q (q (q (q (w 0x157c23086710536 0xbc4359867d0c6e 0x1b2c29886c70d6e 0x16544c382ff0d8a) (w 0x272c1f686fb131a 0x1cb43ae80110026 0x1d9423987630e5e 0x26241d882f9069e)) (q (w 0x162c3b785990872 0x13743b480510a2e 0x31c21d851d095a 0x19f603388c08c6f) (w 0xfa41c180b90dbe 0x1d62365c5990862 0xa3414b898d850a 0x1b1436386b30abe))) (q (q (w 0xfb41f186fb0b2a 0x18dc00283150d96 0x166428e843b1312 0x31c28b858b0ede) (w 0x13743b4847300a2 0x10e621c82f90eca 0x19fc352865d0989 0xeb43af830310e2)) (q (w 0x10ec3b2838d0872 0x26aa21cc4dd018e 0x26741f6875f0606 0x166421c876d1226) (w 0x14428b858b0ede 0x1da43b280c7071a 0xfb44c3443989ba 0x1b3c4cb876c8a2f)))) (q (q (q (w 0x31c1c682f7079a 0x63231bc76509ba 0x636142828b033e 0x6343ac84dd081d) (w 0xedc00380a7015a 0x1d84063872f0c6e 0x15f44a2418d8ebe 0xe344c989870b2a)) (q (w 0x1d943b4876d07da 0x162c2948986881f 0x1db41f6840f0ede 0xcd41ad899f0862) (w 0x10e426e8051095e 0x6341d382f90ec2 0x51c36f440f818e 0x176c31bc13b00ce))) (q (q (w 0x3e420986650d86 0x19c09d46658e2e 0x1c5c365c0f90cff 0x1b4431685e3028a) (w 0xe0c2f1c5950dbe 0x13ca397c4310866 0x1d6c1bd82b90afe 0x1d644a082490dbe)) (q (w 0x1acc313855f052e 0x1b44363862d0d3e 0x1bec2ca89870d8a 0x1db4239872f07da) (w 0x146c2c5899d0ede 0x1d843b48765044e 0x15fe0d583a705f2 0xfa432482fb06d9)))))))) (q (q (q (q (q (q (q (w 0x230436680b90d4a 0x1b7c313c0670b2a 0x10c41b886498706 0x10044c3876c8d8b) (w 0x148429486c507da 0xe9c17c840f0afe 0x13740638051031a 0xc0c424418d8872)) (q (w 0xe0c36f83710eca 0xfb44d5440f8862 0x1d7c17c8303081e 0xe340c683ad0752) (w 0x1db2063c765018e 0x31c0c6c9bb0b36 0x14602884dd0ed2 0x111a063c2a70ad9))) (q (q (w 0x55412a440f82ae 0x62e0a8818a84ab 0x94a21cc1570895 0x54c0e6425382aa) (w 0x72e0a981ca839b 0x93a128c15504a1 0x554420424f82aa 0x112e0ab891c888f)) (q (w 0x12022bfc59b100d 0xba41854481889e 0xd1617583448617 0x120a0ddc14b0375) (w 0x114c29a4483889e 0x8e60a682388a6b 0x13020bdc14902f5 0xbb41d144c188a2)))) (q (q (q (w 0xe7e176839e8747 0x6e21d0c2ed0741 0x5240be41b98296 0x11060a7844082fb) (w 0x110a21fc14f087d 0x166c41b4443829e 0x1b1e0aa891a8d8b 0x236211dc14d0475)) (q (w 0xbac4a546cd8296 0x20de1768958900f 0xa2d4c5a90005 0x168c00145ab8b56) (w 0x16962d280028b47 0x82001c5a70005 0x16f402140218b72 0x10e2dd80428b4f))) (q (q (w 0x2722dcc5c70139 0x17940ad409d8b92 0x16f62f3815a8b77 0x56a2e3c5e902b5) (w 0x17b40ad45c98bd6 0x179631882f082b7 0xf2a178c63505e1 0x1b442ca43cb8caa)) (q (w 0x179e369859c8b2b 0x16722f4c6d50b39 0x1b0c2ea459d8dae 0x10e36180428bab) (w 0x173a2dcc6c30b71 0x1adc04e45cf8d6e 0x170635285c0813b 0x17422d3c6a50b4d))))) (q (q (q (q (w 0x18b42e245d18ce6 0x175e31685d68b8b 0x19d2010c62d0041 0x1aec2f845eb8d76) (w 0x168e35e85a28bdb 0x17922dec6bd0b79 0x1ac433b45e58d7a 0x17d635885f48be3)) (q (w 0x1692316c6b10d09 0x1ac42e345a58d62 0x18c635886328b8f 0x1722001c69d0005) (w 0x1a7417845c98d3a 0x18ce338866e85e3 0x10322d4c6710b51 0x18ac2d5440d8ce2))) (q (q (w 0x5460a880108b57 0x420b0c1610021 0x54c008415782ae 0x5560aa801082a7) (w 0x420afc15f0021 0x1d3c008462b8e86 0x19563a580108c6b 0x42337c7150021)) (q (w 0x1d1c00846718ea6 0x4636e80108ce7 0x5a2004c00902d1 0x3c0b4400d801a) (w 0x5a61778440801f 0x110a21fc2ef087d 0x11340b4444185de 0x10fe226843e82d3)))) (q (q (q (w 0x254a220c44d0881 0xd7c2834443879e 0x19d61c2892c8a0f 0xfbe1f983ef0819) (w 0x2da143c2870eb1 0x138c028426184c2 0xfce19e895a80a3 0x1d7c33bc95f108e)) (q (w 0xdc43b387610d0b 0x1db449a85970eca 0x14f429c84310ede 0x144207851f07a2) (w 0x14433b87668d3b 0x1d9417c83a70ebe 0x166c27e87688cef 0x14042b446a5938e))) (q (q (w 0x1a943b686cf0d63 0xf3c21883710cee 0x1d8417c869d079a 0x1a7642982ba8cef) (w 0x1d62352c37107e5 0x3ec26346b7854e 0x144207851e898f 0x1af61d4894e8d77)) (q (w 0x19de02882f90cee 0x552361c0ad0a41 0xeda368c00d0012 0x1b4e28f86c38d86) (w 0x1b5637d81051275 0x1d6414b80bf09b5 0x41419e84168daf 0x19a436b82490eb6)))))) (q (q (q (q (q (w 0x148437d82271052 0x1d840288767081e 0x1b5e3b686bb071a 0x1b5641488850da9) (w 0x10c236ec33d128d 0x1c5633b89130702 0xf7406189190eb1 0x29c05688291332)) (q (w 0x1d7c1db86fb000e 0xe3438a83ed0802 0x19dc17b86d70d76 0x1da4266858a8d77) (w 0x1b5e2cb859b0ede 0x1d6405f806712a1 0x51c15386df0df6 0x15b41468433044e))) (q (q (w 0x103c29086d70eda 0x1c5633b86bb00a2 0x1db438a84010d85 0x103c35d851f0dae) (w 0x1aee028867705ee 0x13a2361c72f0ced 0x13342c846d78702 0x103c32d85170e2b)) (q (w 0x14a4028867705ee 0x1d8435d86c30eda 0x11e423d885a8a2f 0xdc449a86848d87) (w 0x1d9c3b087650862 0x12e424e468580a2 0x103441b815b0686 0xa3c0bc845d0602)))) (q (q (q (w 0x9e41ef838f0326 0x1d6406183dd09b6 0x23c44cc81e50492 0x25cc41485950eb6) (w 0x10043af86fb0daa 0x149c113868507da 0x103c396875d0ec6 0x1d8433b834f0eca)) (q (w 0x14dc3b780510ece 0x72a180c6bb0a2e 0x29c48c43438096 0x454163438f800e) (w 0x12e605582c688bb 0x14428bc6d70861 0x186c27c46858cee 0x1b5e1f182848dab))) (q (q (w 0x156c204828d131e 0x1db41f6880b0d66 0x146c294867705ee 0x156e34286bb0602) (w 0xf74061838f0eb1 0xedc37d88291332 0xfb42ad84010ebe 0xc041c6851b0d0a)) (q (w 0xc0635d867705ee 0x166c3b787150ed1 0x19dc2adc76d0b2e 0x2fc03388b08d0b) (w 0x10c436f83ed0df6 0x26d43af83031282 0x103c3b2893d0eb2 0x1cbe33b838100a2))))) (q (q (q (q (w 0xaf420a84990b11 0x1626429889f1106 0x24ec21382d50bb6 0x51437d8717020a) (w 0x1d6c4cf84350ebe 0x16643b483810e5e 0x1d9c34285370ede 0x1cbe294867700a2)) (q (w 0xeda3a1c93f0275 0xe0417b84b9133e 0x162432c83dc8e8f 0x414060842705aa) (w 0x5141f686fb0e2e 0x267c21a84310ebe 0x1da41c087470eb6 0x156c29b876f0b32))) (q (q (w 0xc04397838d0a36 0x1443b386bb0a52 0x196a180c7610cee 0x221449d455b8b22) (w 0x196637d85899052 0xd6c2ad899f0ebe 0x107420c80f106ba 0xf722adc2f7081e)) (q (w 0x1cbe45f86bb8182 0x1d2e1f687478df6 0xe341d6875f0a2e 0x19dc18080510ab6) (w 0x1da22adc6850a2f 0x1a161af8381031a 0x142410c821f0011 0xd740aa818d0ed2)))) (q (q (q (w 0x2a429d85610692 0x107428f85270832 0x1d3e033813c831b 0x25043a9c6df0182) (w 0xe3435d8661103a 0xfb43af86fb031a 0x156c3428431133e 0xc04028840f0a2e)) (q (w 0x1a742ed418d8cee 0x145e43f836e8603 0x156e29083cf0a4d 0x3e433bc81506dd) (w 0x51436f871700ce 0x137c3b44685828e 0x6e2420c9570d3b 0x21043b74107820e))) (q (q (w 0x1a3c24e84b10b16 0x210619e843b12be 0xf440c684df1385 0x253c3b088411093) (w 0x1440c682f90ece 0x255c347895e9083 0x147a438c7670ed2 0x210617c88411092)) (q (w 0x223c2fe81070b3d 0xbf40eb8359081a 0x104420b8039060a 0xdac1b4849d0946) (w 0x20a4423868f0cd2 0x1cb43ae876312be 0x3fc2d44107867a 0x105c33c8305006e))))))) (q (q (q (q (q (q (w 0x19a40b4836b06d2 0x257c4148107108e 0x142c19e872d0eba 0x1d7c1df84550ece) (w 0xf343b0843106e2 0x21041c683a9074e 0xde028818d05f2 0x2572083c539135d)) (q (w 0x33438b43a9884e 0xede05383b69083 0x212636f80c10cf9 0xbdc20448bf8df6) (w 0x5a42d5867a91b3 0x1c403680bb1237 0x1a3c09d813912ae 0x25743358667103a))) (q (q (w 0x199e19e842701f2 0x2476033896106d5 0x24b61c181430869 0x1b24496891d0dbd) (w 0x1d7437d86670e2e 0xcf43b4850b0e5a 0xa3417146678ece 0x63422a86668d93)) (q (w 0x22da333c051006e 0x2476006800f0012 0x4f24a2c38d0a45 0x137c3334947903a) (w 0x20541b54667831a 0x203a4a5c067102b 0xd7c2c84953852e 0xdc333876f12b3)))) (q (q (q (w 0x19c1bd88148ccf 0x3e44c3c69d12b7 0x25040a286df0e2e 0x1d9c3338435067a) (w 0x199e01b818d00a2 0x1bec38b80f91275 0x14dc2c74989828a 0x17741fa89a69327)) (q (w 0x2e409b86fb132f 0x22dc03381891262 0x23024d3c0f10222 0x269c3ac8067019e) (w 0x26ae14682e0934f 0x18e41f78531101e 0x66423e85ad02b6 0x13e42798201041a))) (q (q (w 0x25cc44184b3106a 0x1dba106c80b0d3e 0x269c3ad820d0b22 0x1d9c396875d0ec6) (w 0x1d841a7818d00a2 0x14636f80370cce 0x1d7a106c4b30da9 0xe341d683b300a2)) (q (w 0xe0420c841f0ed2 0xdc41c1835b06be 0x1db401b86670ec2 0x3c419a898680a3) (w 0x10241d6841d0832 0xbdc0c689410dbe 0xe341ee43ef8862 0x236646c84308dab))))) (q (q (q (q (w 0xdc33383ef0ec1 0x3c432c405180a2 0x19664a088be87df 0x10624c3c249058d) (w 0x269e4cf83ad06b6 0x1444d386590ebd 0xde01b86670ec2 0x41a028c31107d5)) (q (w 0x166c34e4107880a 0x16644c9876e8cb3 0xdc0c686590eda 0xb9201bc18d0d3a) (w 0xc1c1b6418d8402 0xe74403465980c6 0x1a7620984150ccf 0x1d7c26e86a50ecd))) (q (q (w 0x104a352c765126a 0x3e42c446638cc6 0xab448e49af8df6 0x198c2c249bb8556) (w 0x10ca331c2d501f6 0x21b409b49c3828a 0x10cc4df843090db 0x25ae119896a937f)) (q (w 0xfa24e3c89f082d 0x3044cb49cb8172 0x265e37d83971312 0x1d2a397c3ed0e5d) (w 0xfec3a5c75f072e 0x26fc01b876b05f2 0xfd4060896e937f 0x273e354850e939b)))) (q (q (q (w 0x1dac3af83970e5d 0x271c4b9472f806e 0xfec39786fa938f 0x24d2397c2f90866) (w 0x19c2f049d189be 0x51438b80f913a7 0x275e26f876493ab 0x178e21883890bc5)) (q (w 0xf6c24e868f0cb9 0xe5c19e8303087a 0xfec4cb875e93b3 0xbe44df872f0bc6) (w 0x178e01b876b0eda 0x2232397c3a51269 0x22da446c30300ce 0x1341f380290146))) (q (q (w 0xe9445bc419083a 0x10724dfc2f9132f 0xe343a343ef87de 0x26fc3af898507de) (w 0x1d1e2f187610eda 0x26fe37d80671399 0xfbc3af49db871a 0x1d1c1fd83cd07df)) (q (w 0x178e17c85e30ec2 0x1c5c3a3c0f70cfd 0x27760a381450dbe 0x216a331c4270cc5) (w 0x10ca4efc4bd0976 0xbe42f189e1880a 0x10c426e838a93c7 0x19141cb89ce93cb)))))) (q (q (q (q (q (w 0xf3c4da86a50ebe 0x1d942b4843d0a52 0x10c41c584df0a02 0xbe420280370ed6) (w 0x1a9628089b08c8b 0x27941c589b1929e 0x1d7a4e7c4050862 0x1b3c38b89b5135e)) (q (w 0x279426e84e30286 0x178c17c840513c6 0x26be2da84c68d9f 0x163a367c6cf0ec1) (w 0x30446049e58a86 0x19a41d4871693cf 0x178c32288290286 0x27943b7464593c6))) (q (q (w 0x1d9c17c85e30c8a 0x107a322c7610d9e 0x273a367c33501e2 0x278c17c85e3028e) (w 0x109c20945e38c8a 0x2b41c7464581f2 0x207436586de871f 0x51438b8595028e)) (q (w 0x50c4df86de8d97 0x1c5c2138664939f 0x1d8436584328ccb 0x27a611382c693c7) (w 0x1ab420849eb81e2 0x4b404f80b68d5b 0xfb43648942813f 0x27b63b680370ed6)))) (q (q (q (w 0x16442f1835f0869 0x278c4f6876f13df 0x203640683a093db 0x16024f8c5ad0d35) (w 0x29c1dd49f38966 0xb924fac3e907ca 0xe9c28f49f78446 0x14fc29049f98a7a)) (q (w 0xec00b85aa93f7 0xd324fec36d06d2 0x50417249ff86ba 0x89c136898c9403) (w 0x263614680b90a26 0xd12501c22305cd 0xd161b683690076 0x1272028c0d300a1))) (q (q (w 0x22da1a9c35906a6 0x18b434b48b7875a 0x1a5e4c683dc8c5b 0xdaa4c6c52b13e5) (w 0x146c1634a05866a 0xc441f44a078b1e 0x107c05583b89413 0xbdc1a389c11417)) (q (w 0x261434b880e941b 0xe3442e886b0d56 0x1dac295875f07de 0x27b21f7c76d0ede) (w 0x249421a4697828a 0x273c4958696930b 0x1db43af8761072e 0x1dbc29586630e2e))))) (q (q (q (q (w 0x1db43af8761072e 0x10621f7c76b07de 0xfbc3ad46638772 0x148c078886487df) (w 0x13bc2ac4697883a 0x20744ee892a90cb 0xfbc3ad80370b2a 0x178c1c088d887df)) (q (w 0xfb4146880e91b3 0x1bea507c43705c6 0x1d7c50781470ea6 0xe143b6876b0a56) (w 0x165440e876f11b2 0x1db44e786648ea7 0xf6a332c75f072e 0xe341ed48d98606))) (q (q (w 0x196c1c684c4939f 0x137c3b2840f0606 0x1db426e885d10d6 0x1d4c01b82f50ebe) (w 0x26441ad88f8898b 0x278a3a9c5e305ee 0x178c17b87530812 0x2b425c475387de)) (q (w 0x138c4a783b911f3 0x1dac295875f1372 0x26463b782f505e6 0x26443b086651255) (w 0x1dac26283ef0ea6 0x21221f7c76d0ede 0x1d7c262c6fb028e 0xfbe1f780371256)))) (q (q (q (w 0x199616381dd0685 0xb223a9c4e30ec9 0x12ec27948498386 0xfec219437386e6) (w 0xe042f14991930a 0x27d24dcc431070a 0x144a4f1c2f5064e 0x89c20e8a0f871a)) (q (w 0x263c33f828501e2 0x1aac44280b9051a 0x217441488c11286 0x1db43b7876b0a56) (w 0x27543b0498f80ce 0x26444a086df131e 0xfbc4dc83ed0bc6 0xf9c1138a0e931f))) (q (q (w 0x1d6c07889b9858e 0x221405c89dd0cfe 0x217441488c10d56 0x21340a386df00ce) (w 0x14ac1f7898f07fe 0x263e3b6876f0ed6 0xdaa4eec335083d 0x2214033867f0d9e)) (q (w 0x1da41bd88290c96 0x27544f646cf931e 0x250436f86cf0ec2 0x3e43b0498f8bc6) (w 0x1c5c36f867f0d9e 0x22144958145028e 0x13ea367c98f1052 0xffc219498f831a))))))))) (q (q (q (q (q (q (q (q (w 0x27561f786cf006e 0x27b62ed889f0c89 0x3e41f2867f071a 0x22dc2188761064e) (w 0x1c5c36f803707fe 0x1b3c4ea8145028e 0x27ba1f7c76f07de 0x18da367c3ef1256)) (q (w 0x107c41480f1110a 0x1b3c1f7859106ba 0xfbc365876087df 0x107a1f7c6cf0bc6) (w 0x2c0558637869a 0x1b3a365c94f0772 0x189a262c75f098a 0x10c41c386df06e2))) (q (q (w 0xfbe1f784c507fe 0x1d7a262c2490505 0x10c445b8387117e 0x22fe452836a8d9f) (w 0x9524eac2a705c1 0x27be145828904be 0xff620183fd05f1 0x284617a848b121d)) (q (w 0x1642505ca0b0831 0x38c09e4a138996 0x9fc0c54a15810a 0xfa42378027033e) (w 0x1514151856a8317 0x5ec2d485f684ff 0x285e2a2858e8bef 0xb1416480a904a5)))) (q (q (q (w 0x282a50dc4a91433 0x178c1b482f5066a 0x28763af8a0d0606 0x10c41b886491419) (w 0x28743a946498ec2 0x10c41b888290c96 0xe1c36f86270ec2 0x10c41b886490bc6)) (q (w 0x1b7c3138a0a8c93 0xdc417b838306b6 0x143a506c7610862 0x10f450ec85d0d56) (w 0x15bc294818b0eca 0xc9c1c686cb0ad2 0x178c4a782f50662 0x19243b38439141a))) (q (q (w 0x1d841f7876b0862 0x3c41c6841c8c93 0xfb4060813907ba 0x20a44cc88850df6) (w 0x1924200875f0ec2 0x3c44b8464987de 0xbd417b85e2941b 0xf8404a89fc943f)) (q (w 0x19e433d840d05fa 0x9c419f85f693fb 0xda404a81910036 0x10fc18183e108c6) (w 0x15f4287851313fa 0x1c5c06684fb09e6 0x1d743b18421084e 0x3361b983970e5a))))) (q (q (q (q (w 0xddc31c83f10df5 0xdb21bbc75d0ec6 0x6c2d583770266 0xf6c1f084630126) (w 0xfc27187650606 0xdcc06684130822 0x266433489010d56 0x20a442e869f0c96)) (q (w 0x243c3b484711016 0x125c396875d09ba 0xe5c3b78a1f07de 0x153200dc6490ed6) (w 0x138c4ce849102ca 0x243c4fa832b09ba 0x1924205801b0ebe 0x164200dca1f07de))) (q (q (w 0xdce2f180cd8992 0x15142b682a31391 0x178c247891c86ef 0xa1a208c4c90996) (w 0x158c289822704e2 0x162c0b580b90a52 0x118c1cb83770822 0xaa44e4428788e2)) (q (w 0x1044509891c8823 0xf8414383770ade 0x21744cc89010d56 0x138c3b283031052) (w 0xfbc3b58649072e 0x278c4cf42878036 0x1d7c324840b06e6 0x6e00d83ef050e)))) (q (q (q (w 0x1602143c4271081 0x13cc14386dd0a1a 0x202c438869f0d7e 0x12cc324833d0ed6) (w 0x121400d87670ed2 0x287c1f7890f08e2 0x27d43af42878ede 0x243a1b9c2fb0606)) (q (w 0x24041b9845f08e2 0xa1c3b2843d10ba 0x6c3b3876b0816 0xa1e50f83ef0c92) (w 0xdde2698a171239 0xfbc1bb8591050d 0x122424382870bc6 0x2624219437787de))) (q (q (w 0x10463248829110a 0x62c17d8087133d 0x20a432584110ebe 0x6c3b3833d0872) (w 0xfbc1bb856f0c92 0x65431684c0810f 0xc8c1ab84ed03ae 0xda422f849d0946)) (q (w 0x25cc325890111e2 0x10f41b9882910ba 0xa1c2b880870eca 0x6c3b3833d143e) (w 0x102c1f785510ec6 0x199a00dc76b0c92 0xe5c46c4087872a 0xfbc200874a832b)))))) (q (q (q (q (q (w 0x6e324876b0036 0xa1e12481c30589 0x4e2191c3b30a4d 0xd7420c4377817e) (w 0x10460f08130872b 0x1d4a210c9cf0a3d 0x133c2c6450d8606 0xdec4de86de8afb)) (q (w 0xcc420384308bc7 0x17de1f7801b006e 0x1ada316c2491301 0xb1c3ad82b509b6) (w 0xe3428d841301e2 0x101c1f483e50172 0x1d8414683ef006e 0x1afc2c288290cd2))) (q (q (w 0x192600d85291016 0x15bc3248327133d 0xdc20385f70ad2 0x19263b783ef0036) (w 0x20dc1f081330825 0xda41b6833f00e2 0x1d9c324875f0a1a 0x19a42c084bb0966)) (q (w 0x20a435f864b1332 0x1cb43b187611016 0x15a4294876f062e 0x6c01b84070bee) (w 0x32426d464987de 0x171c0bd85ab04b6 0x117c23284770032 0x17c42fa87650882)))) (q (q (q (w 0xec31f864109c6 0x14341b4836d068a 0x12cc3b388b70ebe 0x16042c284bb097a) (w 0x217435f864b1202 0x1924205880b1052 0x142c396875d0ec6 0xa342b485290ede)) (q (w 0xdc20385f70ade 0x178a064c3ef0036 0xdc20380c906e2 0x1422064c3ef0036) (w 0x1afc2c084b105ba 0x15bc294884d1016 0x1da4492848b0ad2 0xdc2038a1f0192))) (q (q (w 0x3263b783ef0036 0x1c5c1f784071385 0x1d8400d8037084e 0x101c36780c90ede) (w 0x3261f7801b006e 0x5ee22085eb0b75 0x14dc2b483310861 0x6c01b84070192)) (q (w 0x694248401b87de 0xd16078813a8193 0xfbe17a85431225 0xbe2245c4cb0b19) (w 0xcc42b444bb93ca 0x33606682f8897b 0x143623d817108c1 0xb8a2c0c0cf0279))))) (q (q (q (q (w 0x2e436a45e3854e 0x17d630682388be3 0xf722fbc2f709ad 0xe5c4b7460d872e) (w 0x202c468463f8182 0x1926060813c8c83 0xa0a333c4011415 0x15142b646b7844e)) (q (w 0xbfc44f869c8d9f 0x19fc42c85db060e 0x51438b842701f2 0x256a34ec72d0ec6) (w 0x1c5c36f86d581f2 0x1d9236ec145028e 0x19c31f437386e6 0x1d2e05f89508c7f))) (q (q (w 0x162a3a9c53f0b1d 0x141649285430a0a 0x15a22c5c64b0d21 0x141649285430a0a) (w 0x10f42b985770d59 0x1d7c3b5839713b2 0xfb42038401006e 0x15ce19e85970eda)) (q (w 0x3e4348c7430751 0x1c5c3adc0670d5b 0x10dc0a381450dbe 0x13743b287670ae6) (w 0x6c2cc876909be 0x51c31f86de8ae7 0xdc3af86fb0ed6 0xfb421a84070802)))) (q (q (q (w 0x210638a89048c7f 0x10d434283030ebe 0x6c3b6859b0ed2 0x13743b28767067a) (w 0x1db42cd876909be 0x6c2b9876f0c7e 0x1d0c4ae45738ec2 0x10c231fc06701f2)) (q (w 0x1a7421945738ae6 0x101436f80370ed6 0xe241c28765077e 0x1da43b684df124a) (w 0xdc400d85990b2e 0x1db44ac8908877f 0x6c33a87690b36 0x12f233ac3bf0ede))) (q (q (w 0xdca25ec0370a6e 0x21643b384e313ca 0x1c5c19e86df01f2 0x10cc0a286dd028e) (w 0x12f4282876906e2 0x1d841df876f0cea 0x79413b43738ae6 0x1da427e85908ceb)) (q (w 0x1dbc1b9876d0b36 0x1d8400d8573077e 0xbe41e6894e86e7 0x275a1dfc4cd0986) (w 0x19c06088b10606 0x25043af86fb0dbe 0x1da43b689090802 0x15ce1f685990b2e))))))) (q (q (q (q (q (q (w 0xdc505835d0b21 0x101c4848401080a 0x6c1b985730ede 0xefe1df85908d0b) (w 0x13744a789db0ebd 0x1b7c1df82f307fe 0x1db42cd8769028e 0x15cc3b784350d0a)) (q (w 0x282a342c3730036 0x2424200840506b6 0xefc2cd87688d3b 0xcbc01b869d0eda) (w 0x6c2b9876f0d0a 0xefe218832f86e6 0x3042b9c3031159 0x265c3af89d70d0b))) (q (q (w 0xe2436f86fb00ce 0x1dbc2cc8769124a 0xdc419783730036 0xab42b7469d877e) (w 0x1d0e4d185908dbb 0x10cc0a383310716 0x13a417d818a8663 0x132c45684390d96)) (q (w 0x1d642c880bf06be 0x15bc2a182a71376 0xdc425e83310ad2 0x1b7c03386fb077e) (w 0xdcc34e8433028e 0xcbc34e8505065e 0x211c5024331877e 0x19241c685df0832)))) (q (q (q (w 0x19c37d8371137e 0x1da41c486df06e6 0xcc43b683bf0b36 0x265c3af44bd8036) (w 0x166c3b48925097a 0x6c1df83310eda 0x163200dc32f06e6 0x19c342432f83c6)) (q (w 0xdce133858c8663 0x15321dfc20105c1 0x14162b584bd87a2 0x1926299853113bd) (w 0x1bf2342c1c50591 0x161a34ec78307ea 0x11fc4ef476785aa 0xcf43bb476f88fa))) (q (q (w 0x3fc08185a890e3 0xd5e1ab84c09163 0x24007800d0e65 0xf441e6851e916f) (w 0x243e06086fc91a3 0x244e20f80ab0831 0xeda457c0c1115d 0x145c0ca43b7879a)) (q (w 0xf4420445178606 0x256610b82e4923b 0x16424aec24d058d 0x20cc191496f83c6) (w 0x14ec29043238e66 0x941f44989848a 0xb2405482c4932f 0x26ee07c813a933b))))) (q (q (q (q (w 0x26f643e816b03e1 0x7c24dfc26304a5 0x6cc41246098c12 0x2940aa482591fe) (w 0x273e1d788fc9393 0x149a4ebc3ad0a4d 0x27661d6851f04c6 0xeb44ec824f0a4d)) (q (w 0x276e0c38288849f 0x1282428c8510579 0x278e0f7868d8d1a 0xa124fec30d05f1) (w 0x22ec0b2819f04aa 0x5bc46b4a0593de 0x10f42874a1f82ee 0x288e10586e29443))) (q (q (w 0x7b2512c6a90a25 0x98c2c64a2790fa 0xbbc22688d69453 0x28b610c82e09457) (w 0x28be199832b07d1 0xfac1f3802511f5 0xc3618683e891f7 0x7b415c816b0d6d)) (q (w 0x3ba35bc87d0b6a 0x174446a4a318162 0x28ce26985908ba3 0x242a51ac2d70d99) (w 0x12cc2c1490b82d6 0x168c2f9817c946f 0x14c02a88d69473 0x28f621e85109477)))) (q (q (q (w 0x216251fc4c90b19 0x2fc4604a4186f6 0x2916181836c9487 0x7ca523c37b09f5) (w 0x1cc460487990f2 0x21ea525c0bf1493 0xc0c4574a4d82ea 0x29463bd86fd149f)) (q (w 0x1c92529c2ad0011 0x254252ac79301ee 0xc0c1b74a57819e 0x16a42fe4a598fae) (w 0x2431a4a5b8372 0x83c0044635801a 0x83c3684a5d8422 0x2439b4a5f8422))) (q (q (w 0xdaa39bc00f001a 0x156c30546438c86 0x110c2c74a618a42 0x299612f82c494c7) (w 0x14822a4c5910a91 0x28bc2494a678896 0x29a60188a3a945f 0x5a2535c4e711f9)) (q (w 0x29be2d68a6d8cf6 0x4c2538c33d06d5 0xa2a539c43506c2 0xaac5294a75830a) (w 0x29de1ae890494a7 0x29e64698253058d 0x1bba53dc52b0fc1 0x163253ec6f30a56)))))) (q (q (q (q (q (w 0x137c2074a7f89fe 0x14dc1974a8189ba 0x2a0e21e877a865f 0x224046836100b5) (w 0xcfc19b88368113 0x2a160fb8a6486c3 0xb8a543c2670b1d 0x14a44a24a8994ca)) (q (w 0x2a2e15682e6928b 0x352546c3ed0865 0xbe2547c3e70052 0x27121c1c383070e) (w 0x15ac2b683878666 0xbd44e2856e9523 0x2a4e548854d07a2 0x98c4b2804b058d))) (q (q (w 0x2a5e23984f4952b 0x44a224c5190891 0x137c2494519809a 0xab41704a998a12) (w 0x2a7649284309537 0xc5254fc33d0829 0x2a861dd89f5000e 0x1a8e2cc84b30d45)) (q (w 0x159c0d483330929 0x2a8e0d9849e892b 0x216a552c84f03e1 0x16a553c0330062) (w 0x2340458141008e 0xa0a02dc2f3065a 0x204c4af408b854e 0xfd437f408d887a)))) (q (q (q (w 0xfd4338432d8f2e 0xa9c2b748138df2 0x2aae15282e69553 0x2b412a4aad8422) (w 0x2ac6131851b155f 0xe2a559c5b1148d 0x1f9255ac2f505ee 0x98c1414ab7867a)) (q (w 0xf9c55882849573 0x24d255dc2a7018e 0xb8255ec3e50656 0x29412a4abf841e) (w 0x19ca560c2890506 0xaac529800d001e 0xcac2b74ac3855a 0x116c0f84ac587ca))) (q (q (w 0xb240e289c8958f 0x86445b4ac9858e 0x3dc38c4acb843e 0x2b3e4828436959b) (w 0x2b4649283830449 0x141a487c90f0ee9 0xf8c1db450783c6 0xf8e2cc88fe876f)) (q (w 0x237a368c00f0da1 0x34c53a48df8b2e 0x53e0a78a2a91ff 0x2032201c4031589) (w 0x52c52d480d85da 0x296e272894e9457 0x250a40bc59b102d 0x11444ef49438b2e))))) (q (q (q (q (w 0x1dbe227876e93bf 0x287a324c4510c91 0x113c3614a1f8292 0x199e20286668d87) (w 0x36606c800701b5 0x209206dc59b1319 0x77c26b48258b32 0x29d646482e0931b)) (q (w 0x153e2ad854f0a41 0x2b1600280070225 0x2b4e3b880bf0dfd 0x118256ac3930819) (w 0xa841704ad7887a 0x2b6e48480c695b3 0x145a56ec30308c5 0x1c45d4517867a))) (q (q (w 0xc0c3ee48bb84aa 0x2b860c38a9095bf 0x2b8e3ee84730fe1 0xbd417b838b0861) (w 0x2b9e031808495cb 0xa12574c5030ad5 0x1fb2575c56b04c6 0x18aa576c7d908e6)) (q (w 0x83c52e800d001e 0x3c3384aef8422 0xa9c578c009001a 0x2bce0d1820f0542) (w 0x2bd63da852b0f71 0xf9a57bc33d0945 0xcf445f4af9879e 0xb1257ec13715f7)))) (q (q (q (w 0x8644ea4aff84f6 0x2c0e05182c69603 0x230c582c343058d 0x87c47a4b0782ce) (w 0x2c2e1248a609613 0x2c362a78183081d 0x152626785490af9 0x4da2bec473148d)) (q (w 0x51c17145d98bb2 0x277e1bf89de961f 0x1312588c2d902b5 0x18d2589c62d033a) (w 0x3c33888570a56 0x7fa58ac009001a 0x2c5e0248aff95fe 0x24006800f02ad))) (q (q (w 0x2c6e11e86d09633 0x3458ec00f02a1 0x2c861e7854c963f 0x1f9a591c37b0ddd) (w 0x1f12592c7eb0a56 0xb82593c729084e 0x53a594c8c303ea 0x14ac3c14b2b846a)) (q (w 0x2cbe10882e0965b 0x10f44b64b31855a 0x2cd64b2856c9667 0x1df259bc4730ab1) (w 0x28ea59cc4b309ca 0x49409180af0162 0x2cf61d6851e9677 0x16aa59fc3ad0051)))))))) (q (q (q (q (q (q (q (w 0x18e25a0c0f501e6 0x14a459e4b4387e2 0x2d1e2d883e2968b 0x2d2610b821d1635) (w 0xa125a5c1090585 0x2d3612484c5004e 0x9c0c08b1b0509 0x2d3e20080d68303)) (q (w 0x152a5a8c3f50c19 0x17de2c785910bee 0x1536124823d0a99 0xa0a5a9c96f0bed) (w 0x1b0446f4b55830e 0x25142c246c18b2e 0x19a435f88df8826 0x2aa24a2c8291016))) (q (q (w 0x2d662468b578a0a 0x2d6e2b584bd0add 0x1a2a5aec2ad0912 0x1a2e14b83f50186) (w 0x1be25afc23304e9 0x1be6004800d001e 0x3c00680090ce5 0x2d8e0de899c96c3)) (q (w 0x2d96007800902a5 0xa9c1528b190a9d 0x2da607b871e96cf 0x20c25b5c13b105e) (w 0x20c2346c1b30d1a 0x13fc2c84b6d90fa 0x17725b8c2e116df 0x3dc3914b738d56)))) (q (q (q (w 0x214c15c82bb0366 0x15aa15ccb6b0bb6 0x145c3c44b758a6e 0x1e443ca878f0f16) (w 0x2da60828b688a2f 0x2a725bbc5630b1d 0x133448485690a86 0x2dc65b88b770b22)) (q (w 0x1c0a5bbc4e10035 0xafa5bcc0cf017e 0x1df2309c2750c26 0x1625bdc7710366) (w 0x116098812b008a 0x1e2202cc0f90e35 0x243a095c6ff0182 0x2fc384490f96f2))) (q (q (w 0x1df25bfc17516fb 0x20b44174b8194e2 0x340084b8383de 0x3c004862a970b) (w 0xa5c3844b87801a 0x18d600786349713 0x1945c5c1751171 0x1bfc371878f017e)) (q (w 0x7bc427836a971b 0x2e3e03286ea909f 0x2e0a5c8c2271301 0x289c2ca4b8380ca) (w 0x1e0c0ba87da944f 0x2db65b685949727 0x10725cac1b31705 0x16644af4b97875a))))) (q (q (q (q (w 0x2e6e039836e9733 0x33c13b4b9d8606 0x2e8607b8376973f 0x27ea30ac61504e5) (w 0x5d430a4ba3848a 0x2e9603988b88c2b 0x1cc09e4ba78402 0x2eae03585a89753)) (q (w 0xdac181833d0fa9 0x5d43ea4bad86da 0x2ebe0f888310efa 0xb925d8c4b31545) (w 0x2ed60a38bb38426 0xf9a5dbc1c1104d 0xdec1064bb9814a 0x1ff42e64bbb8b32))) (q (q (w 0x1dd4487896a977b 0x2efe032813a92d7 0x27a42894bc1820a 0x7bc00c817c93d3) (w 0x16843594bc383da 0x2f16347849e8b43 0x1eba31ec63d0615 0x2f260ba8bc789be)) (q (w 0x15aa5e5c1010b3d 0x243c4b84bcd890a 0x2f4605c88c0979f 0x2e625e9c0f70e39) (w 0x2f5e2598bd5978a 0x28da5ecc90f0271 0xd9422f4bdb8a52 0x161c24c841497bb)))) (q (q (q (w 0x161e48782768933 0x271a5efc21505c9 0x1ec42cc838d067a 0x112c27287b30a4e) (w 0x237a4e3c10509c2 0x1eaa46fc883113e 0x2f6c3d849c7938e 0x13842728a670f66)) (q (w 0x2f860a2884297b7 0x2f8e07880f70e3a 0x220e4b9888317b5 0x16645edc4e10f65) (w 0x99402248839106 0x9960a282e3124e 0x19fc17282130dc9 0x165440e8be3028a))) (q (q (w 0x1e2427087b30b32 0x220c3c482d50e3a 0x1eca441c789138e 0xb924e3c5991132) (w 0x22145ec4be5828a 0x2f9e15d8bd98c4a 0x25ac4b8828d138d 0x271e3d58105121e)) (q (w 0x271c1198be317cd 0x271e3c487b50eea 0x51417182ab04c9 0x844109820f0e76) (w 0x1c745f282d50e3a 0x271e3c489c705aa 0x271a5f3c14505c5 0x215409f48839106)))))) (q (q (q (q (q (w 0x2f8c3d549c7857a 0x16c45cc4be3820a 0x14ec155856c97d3 0x2fb6065859e97d7) (w 0x4e2500c2131401 0x1cea180cbe30602 0xb8c108820f04be 0x2fbe441814505ca)) (q (w 0x1c7416a890f0601 0x220c113878917de 0x1dd448782748603 0x4a60f081289107) (w 0x156440cc81909e9 0xf161e2853497df 0x261205ac3c90169 0xf4c09843c993c2))) (q (q (w 0x278619a895a8a6b 0x14fc4b5c96b0f69 0x99438e80f70b1e 0x84439d88e70426) (w 0x1e243ba87b7041e 0xb82132c3010f72 0x166c59b4bf1950e 0x163c3d787b30a52)) (q (w 0x177427384e1100a 0x239c18087b906ee 0x3dc38187750f6e 0x99417281450e3a) (w 0x3dc4e942658f12 0x83c50b873a97e7 0x22145d04bf58422 0x264c146896a97ef)))) (q (q (q (w 0x2f9438e80f705c2 0xc043dc826517ea 0x32c09e42658f12 0x25ae26f87b28603) (w 0xc742414bf58f5e 0x9ca5fcc46108ca 0x7b25fdc29502da 0x45a5fec1b3031a)) (q (w 0x2ff25ffc0fd0462 0x6642304bfd82da 0x167c33d85bb0882 0x7cc035806f0b56) (w 0x4fa600c17503da 0x2f2a601c1f304e2 0x2f8c4ba4bcb81fa 0x1ee43db85970f12))) (q (q (w 0x111453082e2980b 0x1e6c24b8c010f5e 0x142c3af87390f5a 0x1c740a282cf05a6) (w 0x1dd45ff8c0505aa 0x2174480859510fa 0x1edc2cb8117044e 0x1e245f182650f72)) (q (w 0x1bc5fe891e97ff 0x2ffc3d88c0300d6 0x165408b888510fa 0x1ce43d6879b1052) (w 0x2f8c132875f0eea 0x51416987b70b2e 0x1ee460282d50e3a 0x165c2f0406b8f12))))) (q (q (q (q (w 0x247c14a858697fb 0x187c5fe806f03d6 0x1dd439c87ad0f36 0x7940d681b117c6) (w 0x2fb25fec5970b2a 0x7ac13c4bed818a 0x2fec2dd8bed027e 0x7945fe82cf0566)) (q (w 0x1e6c4148595110a 0x2f8c3ba87390f5a 0x1ac0d681b10b2e 0x9943dc875f0f6e) (w 0x5d45fa406b8f12 0x1cc5fdc1f3059f 0x214c43089730b32 0x21f460146238c46))) (q (q (w 0x2ff64148595110a 0x22145ffc90f027d 0x2fec601c6071803 0x1cc3ba8bfd0b32) (w 0x2f8c3ba8623057e 0x2fee60088288c47 0x19ec344844117f1 0x7c41038bf50b5a)) (q (w 0x154428587390f5a 0x5cc0b6891e97eb 0x4fa5fec1ad0362 0x1a042dd881d17da) (w 0x1eb43cd8bf5040e 0xb925fac1f10e72 0x2fd43728c05828e 0x16645fe81f10402)))) (q (q (q (w 0x1eb43cd822917f6 0x6c45f187750e72 0x18925fac1b3035a 0x2fee5f182bb1802) (w 0x2f8c5fd8c0317e9 0x9e42cc82ce97eb 0x177444285af1052 0x2fd4159890f027e)) (q (w 0x1ac3118be30eea 0x9943af87890f72 0x1ae132875f00e6 0x1dd448786c916bd) (w 0xaec16a871d028a 0x176c2ee88530b5e 0x8cc3dc8be317fe 0x1d7c3ba80730f6a))) (q (q (w 0x1ae132878900d6 0x1cec167c2ab05c5 0x2fd610486488c47 0xf1628883c50a29) (w 0x16b42f586af087e 0x23dc2504bfb8b76 0x12d44b54bff807e 0x247c33c81691546)) (q (w 0xaf43d88bff0b52 0x1e6c1188bfd09c6 0x1ebc28587390f5a 0x144225ac16d02e6) (w 0x19e40ad843f0a5a 0x1be0378baa92d7 0x1284551803b1235 0x246e0ec81db1062))))))) (q (q (q (q (q (q (w 0x1304418852910c9 0x12c41aa803b0b1a 0x1a6c0b48aa30946 0x247c2dd85ad0bd6) (w 0x9ac27187b11236 0x1e6c11482310566 0x1ebc2b887390f5a 0xee285816d02e6)) (q (w 0x1a6c2ac84ef0981 0xfc2c685ab0a52 0x2a8c25184b106aa 0x246c2d58a6d0ae2) (w 0x9d409980931062 0x239c5ff87390f36 0x1ebc08b84e30f62 0x79443e897311e2))) (q (q (w 0x142c42e88050b2a 0x6cc27187b08567 0x23c43d7803b0566 0x20142ca887d12e6) (w 0x165201dc17310ba 0x2f8c15e42b383ca 0x9da1aac60110a6 0x214c0f282bd0266)) (q (w 0x1eba277c9730b2a 0x161a34dc17509c6 0x1a6c2ca858783ca 0x7ca34dc7b10eea) (w 0x13be0d9835509de 0x25cc42988f10969 0x13bc0ba82330f6a 0x7ca25ac7750d36)))) (q (q (q (w 0xd560d9835500e6 0x9c45f18073138d 0x13743d881b306aa 0x1dd425a859b0f66) (w 0x16542c3877486ab 0x12d40ba803a896b 0x1dd411983550f6a 0x186444283768077)) (q (w 0x1dd4381890f04ee 0xec2cd87b31792 0x1dd43db8355056a 0x4fe415813e8077) (w 0x1dd43c488e70075 0x1edc03582650ebe 0xace15988828077 0x1dd45f1890f0c25))) (q (q (w 0x1ecc26e87b10366 0x1e2447382b30b36 0x1edc132875f0eea 0x166c3d9403b8076) (w 0xad648784da8567 0xd5601d899300d5 0x186444280730269 0x1dd45ec88ec826b)) (q (w 0x20c45fd44b597c6 0x82c16886a910c2 0x1c742ed85df00ca 0x51c0a281390dca) (w 0x5d417187390f5a 0x9e4146825d0526 0x1c0c487813516be 0x15442b88be3096a))))) (q (q (q (q (w 0x1dd41198b710f66 0x12d62b28432826b 0xec1aa81350f69 0x1ac132875f0f12) (w 0x1ae41681ee8077 0x4d6110821b0e75 0x2a4a10dc43d17ad 0x322110ca9104c6)) (q (w 0x3262f78b750666 0x151424883330ad9 0x9044fd426584fe 0xd564f884c084ff) (w 0x128a277c4731035 0x2fe22c3c97311e2 0x1cc41746138d12 0x206e01980848d37))) (q (q (w 0x2b02432c33d11dd 0x5ac560488382fe 0x242421948e783e2 0x246e039883091df) (w 0x21460d988511061 0x27c6393852b0e55 0x7ca536c0670b01 0xf82416c13d105a)) (q (w 0x26825d5c2e905da 0x23824d0c0cf10e6 0x77416448e18606 0x2a540064bc985c2) (w 0x80403981ee952b 0x2f6652b86fc97af 0x2d925f1c0c11751 0x2d0431c4b65801a)))) (q (q (q (w 0x300603286ec97ff 0x1f8a601c0650de1 0x2672603c7e90986 0x3026129800b0396) (w 0x27fa582cb050589 0xa0a255c04f0956 0x27fe004800d02a2 0x302e39280f90f81)) (q (w 0x26ea4dec9bd0511 0x2912606c595103a 0x26f2552c175154a 0x26f646085950172) (w 0x2b0230fc2270c3d 0x113c2ab4c0f8306 0x12142b74c1188a6 0x30560c184c49827))) (q (q (w 0x45260bcb1b1301 0x2e1260cc005000e 0x1b425c2c009001e 0x4143b84c1b84c6) (w 0x27fe36889fe983b 0x19da46ec8dd0fc5 0x13ea60fc2e905d6 0x15342b64c218ede)) (q (w 0x105404384129847 0x309612282c6882b 0x34004800f0cdd 0x309e18187208cdf) (w 0x34004800f0ca9 0x1cf43ce885a9853 0x1e8c42d4c2b8f76 0xa7a616c7490f9a)))))) (q (q (q (q (q (w 0x89c13c429f9112 0x30be29d856a9113 0x18ba444c8890589 0x188415f43918722) (w 0x6cc4db46218a2a 0x30c60ee8b64936f 0x1b42619c17515ad 0x4ea61ac5f7043e)) (q (w 0x2dc43f14c3781ee 0x1b5261cc7e50fbe 0x2f0437546d5867a 0x1cc61b4bc18f22) (w 0x30f60398b6a9877 0x1f543ef8b370fc5 0x310607b88c6987f 0x310e3c981b30fbd))) (q (q (w 0x27fa622c82f0f31 0x59c11249ff801e 0x288c3c94c4782ca 0x2b3656687709447) (w 0x1b6a624c0690dc9 0x82c625c6e301ee 0x2f4c3c44c4d94aa 0x188621e862097a7)) (q (w 0x4525e0cbc10f7d 0x2302627c2c7112a 0x314e3728c5180ca 0x2bc262ac0651379) (w 0xb8c10b821d0542 0x2439f4c5785ca 0x25c239fc00f001a 0x52451c4c5981ee)))) (q (q (q (w 0x82c27d81f108fe 0x1e4c34d87c09473 0x1f14082879698b7 0x317e03989bc98bb) (w 0x318e1708c618402 0x285640e85c51429 0xb12632c2a30d9d 0x31a658d8c6796ca)) (q (w 0x4f2635cbe30e25 0x207409c4c6d80ca 0x31b60608c6c98df 0x4ec49d80650db1) (w 0x31ce5df86e498e3 0x1ee206fc0df0245 0xa944254c6b98d6 0x31d64a186349097))) (q (q (w 0x1ee43db8af50b09 0x4ec49f8a9e8b0b 0x2a7e10b82de927f 0x261a63bc6d11135) (w 0x2d3414280d70146 0x59c2a44c798492 0x18b45408b0a8a93 0x2d244c0462d89be)) (q (w 0xfac01588fc98f7 0x234432d4c7d8512 0x182c1e887f298ff 0xeb4530852308d6) (w 0x182c17b894e8a47 0x311662287c69903 0x2d9a094c2dd0251 0x2562641c2a10da2))))) (q (q (q (q (w 0x2c344d44c858282 0xa845b34b0d82ca 0x2c2c236840e96cf 0x9241428931054e) (w 0x3440698156990f 0x1d5c63a8af09913 0x322e05c8a4898eb 0x2bae1538aeb16ad)) (q (w 0x1f9a43dc07310f5 0x1c82646c7eb1286 0x1f92647c9f10afe 0x1fa2648c7990366) (w 0x1f6c3f188dd0436 0x2812649c7f10fda 0xfa41c789ef0056 0x594607402b87ce))) (q (q (w 0xa9c5808c16940b 0x2c1e11e8b06981f 0xc44504849508dd 0x91c13d81c1112e) (w 0x70607882c70592 0x2d6224acc8d0fd1 0x164244bc2a502ca 0x2448c4a09899e)) (q (w 0x9fc50489198da2 0x2c725acc4df1502 0x164258ec00d0012 0x67417044a5894a) (w 0x32561418981191b 0x152c26983cf129d 0x152a64bc58f0b22 0x54a57cc8e915f2)))) (q (q (q (w 0x2d941c782a5169a 0xa1c256827f127a 0x924163804b09d2 0x2be42c744ad904e) (w 0x31ee10e8c7a95f3 0xa14144819d1635 0xa9448c4c9985c2 0x327608282ba9937)) (q (w 0x214264fc1df0b21 0x1c9437682d500ca 0x1fac3c987df14aa 0x328e0f182249943) (w 0x1e2a652cbd318e5 0x13e2653c71b01f2 0x12145544c219842 0x2436258890c890b))) (q (q (w 0x291a654cc4713a9 0x2b0230dc20b0c36 0x19461b4a939526 0x260445d8ac09957) (w 0x1bb42598a969177 0x28f2656c6f30dd6 0x28f63f387df164a 0x28da53dc4b314f5)) (q (w 0x1f743ec87d50a56 0x200438f4a378fae 0x137c3864caf92ce 0x2c1c236854e9963) (w 0x32ce2718249098a 0x305a65ac83d03dd 0x82c65a4c17945a 0x32e62958816996f)))))))))) (q (q (q (w 0x32ee38f88650e45 0x32f6145846d14c1 0x57e152815f1905 0x18ac33886410ca9) (w 0x19c603486ee8c57 0x2c0a65fcb710a91 0x5945ae4b03814a 0x2a5e2cd8a9696bb)) (q (w 0x16a44bcb71112d 0xf34572405b864e 0x2ff60a68bfc9983 0x247a1aac45106a9) (w 0xa9c5ab491f829a 0x30862cb8c2096af 0x2ca2661c53d0b1d 0x16641064b298542))) (q (q (w 0x230c36882c4841b 0x1fa451e87d6998b 0xee417b8636947b 0x2c944884637883a) (w 0x331e38687e90f66 0x319a664c1df16c9 0x311c56c4c678da2 0x33360ee81ca9997)) (w 0xb8a555c21d1555 0xccf8542 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(13,1425454),(16,130868802688602808906743815),(20,118761685926023),(21,599232500218713710257996415126),(27,133604085973038),(29,117660227911766),(33,126033247002113479417102347),(34,7527046289180872310928),(40,1040449725516931207),(44,837755298705260571),(45,60755865032504556324528270),(53,1292559484488859662),(55,14942159963120948363279),(67,284756435538809090376894529542),(68,435806883542358030672054009992),(69,136901480038566),(70,4722884455657577693222),(78,127242468005662085500534803),(79,7822230223157244108940),(90,10183021592041931055122),(99,136905573990583),(100,76473745663680668939780273),(102,139103993233608),(108,14362787991),(109,114852565094406983399596124),(111,703177750891737809656326856727),(131,1121529914053157077),(139,576493191252230170),(140,3383607),(148,6826092539524871831700),(149,117660226895895),(154,8892294512816187121750),(159,70370489188366),(167,29922832695026112912244742),(168,91819019944070),(169,94018043199622),(170,98416089710726),(171,124804368777350),(173,14905419600110310195234),(174,92918531571846),(175,76171292586608007025082502),(176,99515601338502),(180,194621209362531),(189,282282369181081190045405478946),(190,10847144912192706764806),(192,6899911046515666509959),(197,574474002033400409435051335854),(198,1310769),(202,12618090917005437370455),(220,10994520702001000833034),(221,10994736881380184383498),(224,39881525669779804142693864311362863131),(229,1053937981860438154),(230,1053944578930204810),(242,3547447),(262,563012083009585200),(269,4612203994514123972650),(272,623997044361407791257462661287),(284,11289668611578937106450),(285,282280554095039643588122443794),(295,73450582456316567458594962),(296,1089973376620331187),(297,1089971177462849682),(298,1089973376486105234),(304,116560246251666),(306,626472924366146514227314466984),(319,1139544311555612853),(323,1094503914618151085),(335,297135834677144667480610062360),(345,1080981566971125846),(346,7896026189052372246578),(348,579421830598381365356782805006),(359,16711590048),(376,14794739153262386675778),(384,157233853874183),(389,12027736550504451858438),(390,1040450275608436886),(401,601707171482019217629267410998),(406,1116994968142667834),(407,1139547611231297709),(408,463918595743883281),(417,1053937981860438171),(418,19194404878),(425,1630361895557636173),(426,307042983687456028022492430370),(427,13429788193594314203180),(432,247615514129579596624601300998),(441,139104060121269),(443,157233853972505),(449,14228791441),(451,1080992019110371495),(455,1035943925054292115),(456,156546505898354161178027518096747805097990),(458,130306826453197),(463,12470404365078758055954),(464,12470512451469814947858),(465,12470512453668838203410),(468,1558314197728321565),(475,119861331779735),(479,1507377),(482,921139219441970303187357696050),(484,16712081568),(485,124523639479311455545344020),(497,13577366650333239574576),(503,9335174029561080512725),(505,12322906983029065572432),(510,136903762043084),(513,1121514518809747640),(518,14942313105852063088706),(519,15705358563),(520,797232252539084948),(522,7017998479299053705291418459914246),(528,103372160682657724869828678),(540,16242262243),(543,194620672491619),(544,194621209395299),(545,136355885244595),(547,837771247731761298),(548,134705611301043),(549,1859759),(558,8043622687134687838346),(576,13282160193960348811304),(577,13282196226605859799080),(578,1121528813870317751),(581,139104597401773),(586,76171477310785256679997496),(588,63145347830456800377835441619514777626),(594,16980467939),(597,15906463915),(598,76473524289235485099221166),(602,136905640845472),(604,116011027546259),(605,139104932692168),(606,1135041812513890484),(607,13429788191944845393964),(608,13429788193594314162220),(610,1094477526137757862),(611,11585118278274758623261),(621,576491542320398358),(631,4722911480553876881456),(642,76171514204269013099806900),(643,130307833077937),(646,13208413748962376736809),(651,4908922549543368172693783256186894),(652,914332989407846546),(657,623996742166805837305708224690),(666,977398227866460300),(672,96768365953161),(676,1139547061408899245),(678,9298262511619103187123),(679,9298276039463032750258),(685,133605831123122),(697,463918595743858702),(702,111225898316026437949587473),(703,13872496542763753201752),(704,157236001693710),(706,7707939646129764596837884078243900),(707,576519582752784426),(708,70374582861849),(709,2974031),(714,3539072),(718,1837539574789636208),(719,14351864145614343323654),(720,1697916440328028202),(721,14499438098204019736582),(722,14647012050793696149510),(723,128451098641342737766514699),(724,14942159955973048975366),(725,15089733908562725388294),(726,15089887040847405711394),(727,3449143),(728,3481969),(729,1771099121151069306894),(730,3547451),(731,15532703475857474396182),(732,126033542186047456325828627),(733,14315123789751604543522),(734,14499591230488700059682),(736,3481873),(737,3514641),(738,3547409),(739,14647165183078376472610),(740,14794739135668052885538),(743,3449113),(744,4783645972654636619433760449874160146444328970),(746,3416349),(747,3547421),(748,202861640335374),(752,8590147598),(753,16711606432),(754,14499591248083033849922),(755,1801510777770672240),(756,1819525176280154224),(757,3187043),(758,3186983),(759,1139547611231617208),(760,1540347081171599447),(762,14757656497436332810258),(763,76473708765688922161709228),(764,10884029409635961733186),(767,3383599),(770,20334166030),(772,316946806048744545341571121166),(773,1135043461982617785),(774,12618090910408166268950),(776,2596448045819939073177678917083158),(777,1010267275345448851108805279782),(778,31131906138138427236147242),(781,576522881690099729),(783,806214706070511642),(784,284758551601710761349782781978),(785,9187442413596889579606),(787,972895725602603025),(789,5030631862443092946351995080081464),(790,623996742166850855707648311464),(791,2028448957264014187361744988487686),(792,14647165200672710262850),(793,3318109),(794,1089970077414260850),(795,73148646149317537614151818),(796,15052993570294320398402),(798,15053002578592818323462),(799,481935743770664977),(800,4722911480553876947000),(801,202865264640014),(802,1558314196654506013),(804,2535600817311215543840439949131810),(805,3514703),(807,3187027),(810,1080944184179867760),(811,3383639),(812,1504258905759424519),(813,9298276039463033012434),(815,576527279736946744),(817,8929210537655790026898),(818,8633918497494803005611),(819,1121529362820833482),(820,3514715),(823,810742502202245148),(824,1089950282311655439),(825,1053922586415644778),(826,1950089428668301334),(827,40686628061198),(830,8590114833),(831,19193348113),(834,102816082509963),(837,38690090808156164995727385),(838,32644945066125572801159182),(839,3481963),(840,4612167953617241980942),(843,94909679945351480543248443),(845,157236270161967),(846,1116992769119412278),(849,563012083009781840),(850,9187564034979104710865),(852,3416435),(853,3449203),(854,563008783400542222),(856,1121530463808848081),(858,3088753),(859,1072111691360620170398830813226),(861,1540279456911474713),(862,1094503367010066636),(864,563016481593065532),(865,2454431560583041301546289728946210),(866,13577348635934796931113),(867,837769598262837394),(868,1310777),(869,8929278094399113953484),(870,2170465435547780508135207559380998),(871,1139547609419415733),(872,98968060395688),(873,9003105606939157643476),(874,508965587872096273),(875,8006855317920656318642),(878,136904768684201),(892,98967590600728),(906,16980517069),(919,8486488680986473832648),(921,819735405792378934),(923,837768498281513018),(925,963869287847886934),(927,981883686357368922),(929,16980312269),(931,157234122432529),(933,252231819058159630),(935,19193315345),(937,16980533429),(939,1135006073687965820),(941,563008783400542225),(947,114852675792881974466011165),(951,2535600816102142132265419658395682),(1017,1094495120471548102),(1018,196819561537603),(1019,196819561537571),(1020,119311240405195),(1021,1360113478899417105),(1022,3383583),(1023,16174653600),(1024,157236270161942),(1025,12550815771),(1026,3449209),(1027,247615514018863101733507317766),(1028,1035947773545725979),(1029,3383424),(1030,282280555275775397087943393298),(1031,576527280542253112),(1032,3481959),(1033,9150242661980829327447),(1034,43985431379982),(1035,544999334170386520),(1036,111230510033572262423887920),(1037,82209907541635740163252238),(1038,3547423),(1039,70374851567630),(1040,11142297321521979711530),(1041,12550619179),(1042,309519165923712734181814820878),(1043,133603213631658),(1044,3506304),(1045,2351232),(1046,211692274780913678),(1047,157236270161934),(1048,11142315338119512449038),(1049,1094477525801844870),(1050,14020088512500382261301),(1051,2028466291749516060052333485178886),(1052,118211527385238),(1053,126457864577158),(1054,20334198798),(1055,157233853964302),(1056,139104395927767),(1057,14698152090),(1058,963850593868234838),(1059,3481935),(1060,129205167038618),(1061,132503433453728),(1062,132505648308384),(1063,2951812344557387202574),(1064,32340979549718945017839630),(1065,3416379),(1066,2580767),(1067,1134987379708313724),(1068,43985162944529),(1069,2028448957264014187371642338213922),(1070,3440768),(1071,16979959968),(1072,3481903),(1073,1914056233065955342),(1074,13355929156955450859567),(1075,10588949044705714552854),(1076,1292563883072208918),(1077,3449175),(1078,188567989174286),(1079,396364600662245398),(1080,981884781506158646),(1081,1292563883072307222),(1082,69519986937908557633470598),(1083,1400667868462891030),(1084,576486593645559822),(1085,70371965788198),(1086,3547439),(1087,2810191),(1088,11745468576),(1089,73146875104243433854066857),(1090,3514655),(1091,9187573042176412975271),(1092,11437823592292419944470),(1093,1135006074023149614),(1094,3800425643781877055505),(1095,14315123807345938333762),(1096,102816686686381),(1097,102816283844747),(1098,12550815883),(1099,1121529364296949929),(1100,16174743727),(1101,1139547611231699122),(1102,3383631),(1103,3416411),(1104,4464359791306752598030),(1105,1135004421198839854),(1106,2744607),(1107,157785287868430),(1108,138554572283928),(1109,136904768676024),(1110,43985162911758),(1111,396364600662237198),(1112,14942272563556993163270),(1113,13208413754460270542886),(1114,233651590184974),(1115,819754099772031030),(1116,216198623187353614),(1117,599232499111769452597506064552),(1118,1035930179346415643),(1119,157785287901198),(1120,8590114830),(1121,102816619602090),(1122,3383659),(1123,94905289007684416478355482),(1124,136351858475181),(1125,1661887643309064234),(1126,12550750259),(1127,12549775403),(1128,133605831155925),(1129,102816753819802),(1130,3122240455364105195389349438561857214248787978),(1131,2028404384168011861222355525255174),(1132,1540287703315832914),(1133,16174743721),(1134,9150639005139001606187),(1135,8458366497383761163934009743867930),(1136,13208332681419566800943),(1137,113643749955255696299327544),(1138,2072693),(1139,6125886919503658430242193880244238),(1140,1117027414004408500),(1141,120410617634963),(1142,11585073225236054728730),(1143,16711778464),(1144,3416427),(1145,1103514963975757970),(1146,12282364073),(1147,2072685),(1148,14161502355),(1149,1035946125889290383),(1150,1035946125889290374),(1151,968374537145409671),(1152,3449191),(1153,972895731106144403),(1154,14564384972),(1155,972895731240755350),(1156,16711885004),(1157,100615380688935),(1158,1090000315997306989),(1159,14362787863),(1160,113643749955257344492765209),(1161,14698496147),(1162,1914089222441615402),(1163,911162558709718156508953706535),(1164,69519986946915757223903382),(1165,1360145915297792047),(1166,1117027412326662344),(1167,2028404386284037923462673126735878),(1168,1116994424628740273),(1169,136351657132192),(1170,16174973137),(1171,136353804820640),(1172,12282306720),(1173,1646752),(1174,13758603409),(1175,139104933011692),(1176,1094477526070509718),(1177,1094495120471548054),(1178,1035946675981140168),(1179,118211594494102),(1180,819750799357165583),(1181,157236001456153),(1182,1094498968359362743),(1183,481935743770640398),(1184,1679505),(1185,563016481593032760),(1186,601692661014597148005957599258),(1187,29058318350),(1188,84629271881429188815798289),(1189,43985431379985),(1190,1292566082363932698),(1191,128657559011532),(1192,252231819058135054),(1193,4722911482202137485337),(1194,131955892592797),(1195,13356005721448725102666),(1196,11611144337),(1197,62127373238289),(1198,133603213394067),(1199,3473536),(1200,2744448),(1201,2941056),(1202,134702725243050),(1203,157234122432534),(1204,8590319642),(1205,549957784193497929607120731413282958934050),(1206,13208413754460270772294),(1207,16979992749),(1208,8590147606),(1209,3408000),(1210,576493741612023834),(1211,576529479565672508),(1212,70374851567638),(1213,9597616150),(1214,1396163716999209010),(1215,576517383058546710),(1216,8486331036855090659496),(1217,576529479565672540),(1218,16174973088),(1219,133603213631642),(1220,1121529913046163637),(1221,1769553),(1222,1080994218401956011),(1223,13577524284566937600080),(1224,16174997664),(1225,16980582643),(1226,16174620832),(1227,972895727079514247),(1228,3514711),(1229,1121523865061089449),(1230,12550750355),(1231,16711868624),(1232,391843957598208026),(1233,15906570445),(1234,130306625142984),(1235,1121529912576630989),(1236,100617260703910),(1237,1441849),(1238,950360688727310483),(1239,15975443367817631907869),(1240,616566985978813791883555905740),(1241,136901479940246),(1242,1121522765482574024),(1243,11585037213481465954351),(1244,916140918998382802898674155635),(1245,157236269916174),(1246,6789226048228889583630),(1247,1103514961828012178),(1248,129207314825421),(1249,1769629),(1250,1080992019110232231),(1251,2213875024314650247182),(1252,98416425255046),(1253,118761685827607),(1254,544983389170769934),(1255,8486488680432355401862),(1256,1085486271882215624),(1257,8590147601),(1258,16711606448),(1259,1094498968963571890),(1260,1094498968963571893),(1261,1040432681274695830),(1262,14698102859),(1263,20771479616320842147974504603294384145),(1264,111608013733905),(1265,32644945066119525420056590),(1266,16980582613),(1267,70374582853646),(1268,13651432872345567387730),(1269,12549775387),(1270,1292601818639646749),(1271,8929061901822569136274),(1272,9298248970029465772060),(1273,114852675792886373922201692),(1274,8929206035155875692742),(1275,16174547089),(1276,1139544311555875029),(1277,1139544311555596466),(1278,1040449725651321031),(1279,828762948831117480),(1280,11745337489),(1281,132503500488849),(1282,8929264565456276480169),(1283,1139544310549012634),(1284,16980517037),(1285,1089991520709935306),(1286,10402922518),(1287,1666447868389384242),(1288,9298280542513911234761),(1289,16980467885),(1290,130869503854043088608698382),(1291,16980582581),(1292,1089973926376145066),(1293,8929291613992276902068),(1294,576524531696156754),(1295,2089335797133173826439968242941962),(1296,13651113095330943262802),(1297,8855274904080005603375),(1298,1878064824006098994),(1299,576487143736950822),(1300,139104060088499),(1301,163425616307353245215308726278),(1302,16174743725),(1303,9150634525731381903510),(1304,84628054252211733247762440),(1305,16980222125),(1306,170158963913317241869693041469126936248326),(1307,63143441566239147381290725659529494588),(1308,2256059431077121500592624726825006475894964675693590429702),(1309,16616688715103144019930474951534026758),(1310,7505115550093248009750285254524978),(1311,139104597401805),(1312,62127104802833),(1313,70372435369998),(1314,1504258906229702670),(1315,13577380161131920097297),(1316,8590319638),(1317,70372435550233),(1318,4722830383871055749134),(1319,463919145969459214),(1320,8486321977422925709326),(1321,136901614207111),(1322,1080966175620202523),(1323,391843957598208014),(1324,100954161410866409458188302),(1325,120410617774255),(1326,98967926202503),(1327,810746351097077906),(1328,9298276039463032791218),(1329,139104865640627),(1330,102816753819818),(1331,134156727500975),(1332,136123913954110099019494177768791812939782),(1333,968389380350853254),(1334,157236001693713),(1335,282281160255261575416230772770),(1336,1504261105521393678),(1337,112710680551572),(1338,136351657099437),(1339,130306692276427),(1340,8929066406522781909138),(1341,73148645725928042867335277),(1342,9298248963432396005392),(1343,139104597450929),(1344,1974499),(1345,8486321992267675230262),(1346,842274847292006575),(1347,16980058293),(1348,102816485294240),(1349,136901010202784),(1350,1310809),(1351,972895731106365586),(1352,9187577558973266985127),(1353,5111783787408652625982233968566452),(1354,1103484724587069579),(1355,13577348635934797389872),(1356,74962293209714411527602344),(1357,16711549097),(1358,16175005908),(1359,101166680899729),(1360,599232500292505206097327055048),(1361,13355929156955920621615),(1362,31133049948863736691679246),(1363,16617053857904990317674203731435069449),(1364,136904768684215),(1365,100616656650385),(1366,100617059377312),(1367,1089987120784113843),(1368,134704335896755),(1369,15680308985534808981521),(1370,131955691233424),(1371,1135035757280059467),(1372,1103483076057931942),(1373,9187451444436852465814),(1374,1049465171511795922),(1375,12349464749),(1376,8929061902373466046630),(1377,1121524962492252266),(1378,102265051635847),(1379,91277773661069779199713294),(1380,842269347921715334),(1381,1085467577835462710),(1382,837769596718465051),(1383,118211460300960),(1384,7822360836893427728552),(1385,102266795671575),(1386,1002761658176755697778466242579),(1387,13208386729564038815782),(1388,12282405040),(1389,136905573892279),(1390,1612345848116207654),(1391,1135033558256771143),(1392,75264635363083714307678375),(1393,9298276032309361516649),(1394,131955892592784),(1395,10035389090457605701639),(1396,1121530463808585905),(1397,9298280542513306984598),(1398,9150675058121249792105),(1399,1035926882221416550),(1400,1116991675178483832),(1401,833266548257185912),(1402,9298249001915302977622),(1403,1630361895557619754),(1404,9335169527059957842070),(1405,1292591923034980366),(1406,3948013103322144882702),(1407,56524108186546687029100686),(1408,136905372393645),(1409,12550594707),(1410,1053945129088696492),(1411,1053945129424298158),(1412,16174735529),(1413,76171477315281164759933111),(1414,76171477315285562537951401),(1415,1507473),(1416,1000293334364073782189368819741),(1417,73450729886136926427553966),(1418,76171477310752275358351477),(1419,463045494264190460142392926347),(1420,124806650757288),(1421,842273747646120104),(1422,98967590600871),(1423,810742502202335366),(1424,1135041812513841332),(1425,1089950282312196177),(1426,9298249016208954138736),(1427,9150566931049000927325),(1428,842273747780362407),(1429,2332722233172369314840953806209030),(1430,9150404784419448447030),(1431,12349464745),(1432,16711540905),(1433,108203325485551235583762502),(1434,9187451429043555442858),(1435,113643749955257346237980728),(1436,6715403041492127555638),(1437,3166841946425577600608726120151796729356886022),(1438,1099011914909573335),(1439,1094495120471548039),(1440,15089733908563463725062),(1441,1010189298486272970121208676377),(1442,1094498968963571829),(1443,15680295474736128458800),(1444,842273747646161041),(1445,842270998262947987),(1446,1094477526137757831),(1447,1121515614361501830),(1448,103367622207080622914215958),(1449,76473708765688922161709233),(1450,1040432681274720431),(1451,9298280542513306984628),(1452,76473524293713245330800790),(1453,9298280542513306992820),(1454,1135044011537260713),(1455,11437499272096421175318),(1456,1053941280395296874),(1457,102816082665619),(1458,98967590625448),(1459,9298253489576172994732),(1460,119857236893723),(1461,1288149350664855566),(1462,4722848400468588486670),(1463,16980517041),(1464,16980582641),(1465,3039519),(1466,1139547611231748280),(1467,1974318),(1468,14361747479),(1469,8633913996085943459883),(1470,126450682748951),(1471,1035858154019414039),(1472,100953939833753197487767566),(1473,3357573160184586780689),(1474,810742502202146832),(1475,1035926881885814886),(1476,1035894441594265655),(1477,3800277003555106373646),(1478,69520097465186833368743983),(1479,1053921484755820559),(1480,8486331036854822174771),(1481,9150620988537844391975),(1482,3948013091778749390865),(1483,133605361377434),(1484,28455182449),(1485,183623408468015),(1486,1504258906229653551),(1487,1396163716999208998),(1488,1288061932712206361),(1489,1139544311555645621),(1490,26391433494550),(1491,97309933486102),(1492,19193520150),(1493,188022327369750),(1494,100953940049925980071526414),(1495,747786514375139103323181146126),(1496,109412398870107956040917039),(1497,11745362065),(1498,1433745),(1499,1094477526070567051),(1500,972895731106341011),(1501,563012083009323025),(1502,2351385),(1503,157233317101585),(1504,86446830160559465074343983),(1505,747804643539490373091471999016),(1506,1914089222441812010),(1507,132505513279574),(1508,102816686645402),(1509,14351864159359312551942),(1510,1121530463808970936),(1511,117659959033882),(1512,10134487054),(1513,963872585308356635),(1514,4612194984566090121258),(1515,166038134448170),(1516,6715006686787539238926),(1517,117659489140822),(1518,13208337187768711651403),(1519,16174669984),(1520,14698127514),(1521,157236001628185),(1522,1441949),(1523,1507485),(1524,24764194929),(1525,136905506881717),(1526,14351864157160289263626),(1527,7627097211311223121392341482930224),(1528,16980025520),(1529,70372703838225),(1530,20771641895413477735140884063891873826),(1531,1932076679426187289),(1532,891425031574052344718489354278),(1533,4125806661722910743014263376384913609589063714),(1534,247607957310063223079140941863),(1535,2028448957264014187361745726824454),(1536,1080943082922696719),(1537,1116971880478531599),(1538,1441937),(1539,9335169524304802873450),(1540,599233708074473546525510582444),(1541,1080983767806246939),(1542,70374851321870),(1543,75264524637584925044097192),(1544,1693423836756484184),(1545,1121528813870317752),(1546,8966158054153451397289),(1547,72846266976329611840176296),(1548,119857237680263),(1549,134702188298408),(1550,837769592356388891),(1551,4496506894),(1552,61147023406922231373257586619848196130),(1553,623997043402050974995499638963),(1554,133603213615258),(1555,1035913682041233436),(1556,1080962878159519856),(1557,539769061058762446553242501160),(1558,594245071879327059109264850984),(1559,1121529913448792245),(1560,98967926169768),(1561,108203104088588605979025455),(1562,626472622208496599064076755116),(1563,157234122432526),(1564,1053910490579599466),(1565,157234122579997),(1566,1288149350664855599),(1567,7626800101776696917023053826572344),(1568,11585118287070851620893),(1569,8855491099955487432747),(1570,10552672637127211581454),(1571,1080963428250927248),(1572,963849490866233359),(1573,837755302261776400),(1574,72542412068313880431288347),(1575,981887535050621074),(1576,70371898474513),(1577,7895855052268545368086),(1578,6789226048228889583633),(1579,1116993323640430712),(1580,70372703838230),(1581,10552618593931683037231),(1582,1117012566838542363),(1583,828762945340440623),(1584,828762948629430319),(1585,101167351726127),(1586,1139547609419407541),(1587,102816418201768),(1588,842273747713228968),(1589,1288168046255374383),(1590,1288077325338091537),(1591,29058351126),(1592,1288108664104017946),(1593,10552501459652729757722),(1594,623996742129682639735615062072),(1595,76473745663672969002844328),(1596,1094492369746067639),(1597,69520134538887693547716753),(1598,8486470663287348846742),(1599,9298276039463033053394),(1600,76171477324292764208873657),(1601,9298253489576172945576),(1602,11611119761),(1603,9298253516514476351638),(1604,1022435325195247754),(1605,10134487087),(1606,12349415591),(1607,7626810005901326202649757012918300),(1608,9298212957725321977899),(1609,5111781311528574073260272069755000),(1610,1035929081647349934),(1611,76473708765685622620192941),(1612,842274297670369430),(1613,69520060747406149613355158),(1614,1414180314800414770),(1615,16979959979),(1616,5111761502068101268258599800799279),(1617,8855504605810728960144),(1618,86446092146664835941842991),(1619,981886983817609243),(1620,9187559513235387695248),(1621,1288061932175335441),(1622,61149599567608196705190767746540240912),(1623,1288149350664855574),(1624,15503065112),(1625,623996742166805819711441789102),(1626,216198623455821838),(1627,4169175852932334231566),(1628,4612231017211802476632),(1629,896339318646545811890508259356),(1630,623996742166805818611863011478),(1631,139104463233197),(1632,131955691249808),(1633,16980533461),(1634,842273747176341672),(1635,7626810007715158032282966800859192),(1636,130304208887976),(1637,1080964528030990480),(1638,1053939631262097546),(1639,12282405024)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2541302,get4 s2541302 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2541302 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1522668cc9b1931 0x137c668816316b2 0x31f25acc4dd160e 0x2abe64d8285155e) (w 0xa14514c4ff1451 0x32fc55782a115b2 0xa6c4ef4b5996b2 0x13d427d85330a62)) (q (w 0x20c24efc5570abe 0x1bc09e4c7d80d2 0xa1411c80b90c1e 0x14441cd822704b2) (w 0x165440e8269143a 0x1be146885d0d56 0x1c4a64dc2d70471 0x29f4295806513ce))) (q (q (w 0x1c3463686ec99a3 0x279e03289e699a7 0x160a66ac6db0dea 0x36e25980db023a) (w 0x47637589e70e15 0x335408e80db18d5 0x20746688cd318e2 0x31ae40585950d7e)) (q (w 0x335e37489e70e11 0x2074669881709c6 0x31ae635859519a2 0x336637789e70e1d) (w 0x28ec0404c6b98d6 0x2f405d82990536 0x314c4a185bf01c2 0x1ecc032820b1016)))) (q (q (q (w 0x1e6c38e87b50dca 0x1c0c3dc87390f5a 0x279c3db4c6b98d6 0x31ac4f3c6f10e22) (w 0x89c165832c98d7 0x144c0d580f101ee 0x1aac1eb81ef18e2 0x21744608861103a)) (q (w 0x194105895f0b2a 0x1c4c38686d90a56 0xb2e1fa86f50e1e 0x2f41be8bff18e5) (w 0x16546298a15103a 0xfdc1fc80650416 0x1e6c38e86e50f66 0xb2c38187390f5a))) (q (q (w 0x1ba165c9e718d6 0x287428882ed029a 0x335a037c85d0d56 0x137408e843d09be) (w 0x335463880f700de 0x1654668881d101e 0xcb2037ccd90596 0x89c07880f7058e)) (q (w 0x2214355851318e2 0x2304414885d07ae 0xfd436c80650a56 0xfd437a870f0e26) (w 0x3d446b406f80de 0x28ec0408c730406 0x2ec07085c3110a 0x20a414c829b017a))))) (q (q (q (q (w 0x1eb439c89431182 0x47637280650f36 0x10ac2898c9b0b09 0x194c31c860f073e) (w 0x3d407b8b410b52 0xfdc1fc8c731376 0x2ec44286bf0d56 0x202c42e811d017a)) (q (w 0x1b9403288c11052 0x1e6c57a871d0f6a 0x1c0c3dc87390f5a 0x51c4f3826900de) (w 0x2d9c63c406f828a 0x1944c386e2823b 0xf5e4148885027a 0x3dc1eb89870255))) (q (q (w 0x33544428c7101e2 0x1bc0a281471052 0x924143811c87af 0xa1e1fa8712823b) (w 0x2e4652811d190d 0x19441488c1110a 0x51403783d70dca 0x30d447a406f828e)) (q (w 0xb241638cc903be 0x268c4a7411d8b22 0x43c2c788e911e6 0xf5e583811d0b22) (w 0x20a44428c7118e5 0x79c583811d01e2 0x1b8a289c06f028e 0x161607b812b18a2)))) (q (q (q (w 0x22146528c7119aa 0x51c28985c39052 0x2b942a54513828a 0x332c329c58f11d2) (w 0x1bc28981e709ba 0x16146384513828e 0x16164148cd5110a 0xb1c0258c9f0395)) (q (w 0x23d6124882711af 0x107420c824b0a31 0x23d42e14ae58a4e 0x82c55945c383ce) (w 0x1ebc2ef84731567 0x1edc3728ca50f66 0x137427184ad0b0a 0x144c0a281470b86))) (q (q (w 0x259a037c06f03ce 0x8044ea45138182 0x1bc1538c628b0b 0x170e4238a4480df) (w 0x310c5ffc20b0dd5 0xe2c21a4c358366 0x21844184c51924e 0x1fbc3f387e11732)) (q (w 0x2a344a14c538f2a 0x31c6196878898d7 0x1cec63cc3f5101d 0x326e37c8b1515e2) (w 0x2d2a315c8130c55 0x250c5714813848e 0x14d42194b4b8cbe 0x14d449582f88a6b)))))) (q (q (q (q (q (w 0x79c11281e10596 0xb8c17282a5124e 0x3045a84ca580de 0x18d437c8af10e76) (w 0x21ac65282170e7e 0xa8415282e510ba 0x26ea652c06f05c6 0x1f1c3958cd580ca)) (q (w 0x33543934cd78de6 0xb2a66cc6ef0f86 0x8940ee82c9021a 0x79c17182e5054a) (w 0x1cea165cca500de 0x329663a86f907ea 0xb9414682a1042e 0x315c66dcaab05c6))) (q (q (w 0x282a165c06f0596 0x244266ec4350ff2 0x31ac3dc871319a2 0x202c35982e3051a) (w 0x1caa4f3c06f13ce 0x144c3954c6b92ce 0x33463dc87130f32 0x315c0378cdb13cd)) (q (w 0x1124f3c06f13ce 0xf4c1728cdb0822 0x1c9c219892b0812 0x1e5449380c112ce) (w 0x279c38787b50fda 0xb2c414888500de 0xa846528af0808b 0x1ffc17182cb851a)))) (q (q (q (w 0x11603780451096 0x10460b281a516ad 0x11603785e30089 0x18344f3c3030f79) (w 0xdc45224b5787be 0x20a44428b6a994b 0x132c6648cc499b7 0x163a662c59116a6)) (q (w 0x114667843311d2 0x11603785e300de 0x2d9a66fc06f1251 0x2d9e124882703ba) (w 0x2f0c1a882ef0bf1 0x6cc1f18bb10942 0x320c02245f98966 0x11f41be885a9787))) (q (q (w 0x834299853108fe 0x1b8c3c8891113be 0x1e1c39a8793065a 0x1bfc3cb87990f1a) (w 0x202c359869f0f12 0x11f429885f8865b 0x3044571847f08e6 0x1acc34f865f101e)) (q (w 0x21844b988f11016 0xdc4106473592be 0xfb41fa84370e26 0x245c5d84c118e6a) (w 0x30443f887db0966 0x202c34f81b3144e 0x190248bc97311e2 0x1f8c38587d507ea))))) (q (q (q (q (w 0x12cc54b4917922e 0x1edc3d787b11823 0x202c34f89170f72 0x20d42268a6e922f) (w 0x1b162598bb10d8a 0x1a7c36280650de5 0x25cc478880b0d7e 0x257c430883108aa)) (q (w 0x300c0d98a270292 0x20d64af88611062 0x56c610837d0819 0x14cc298847f08fa) (w 0x1f2c1fa89110cbe 0x1bac3a287a10e16 0x20d43f187e50f62 0x1acc34f8269122e))) (q (q (w 0x334c3d948359016 0x20a4442832d106a 0x1d041bd8c20865b 0x14cc298879f0dd2) (w 0x1a7c32f880f08e6 0x15f438448359016 0x20d457149178db2 0x15f43d748358cbe)) (q (w 0x245c41a83f50dca 0x29122bec80b0d3e 0x1f6c601883586f6 0x15f43db8a6f8de2) (w 0x30b22bec95f108e 0x14cc2988a4506ea 0x197c407884708f6 0x1f5c1fa806912be)))) (q (q (q (w 0x1fac3d9870d0dda 0x314418b857d0fd2 0x73c10b832d09c6 0x2d9c100850b1786) (w 0x1bc17282e3051a 0x209218bc04519be 0x17c4145432d86f6 0x21ac0b586d10a4a)) (q (w 0x203c42e8a270a52 0x1cdc5b083f50366 0x1be45788b190e76 0xa3415082010432) (w 0x137431682e305ca 0x1bc0f38cdf062e 0x2eac3cd4317808a 0x56c215840c88f7))) (q (q (w 0x1cc1b645258ece 0x1ec41fa870a8afb 0x18b60f384e88be3 0x209c17281dd18d1) (w 0x31e437f479b999e 0x14a414687890f2e 0x11466f879b0b1e 0x1e6e037831705c6)) (q (w 0x24006800f0c55 0x218448d462b8e76 0x17c4407482592be 0xa343cd88250fc6) (w 0x163c294820105c6 0x1e6e18b806f05ca 0x1fa2412c9170e19 0x2444412491794de))))))) (q (q (q (q (q (q (w 0x2cdc3d74825922e 0x211c41287b70f66 0x202c4af869f0d66 0x79c112848b0a52) (w 0x2b4421a48258402 0x209410b858f0a7a 0x1bc17182e5051a 0xc5c022879b09c6)) (q (w 0x261218bccdf03ce 0x212c54086d10ab6 0x1bc66783170ffe 0x84400d4045808a) (w 0xa9402282e100df 0x2a5c35a857e862f 0x1ad607c886c8ab7 0x156a3cdc24702a9))) (q (q (w 0x12822adc4b30a56 0x231409b83df06ce 0x1a9c34f881d0cae 0x22343794657952e) (w 0x13e232bc6570966 0x12cc033837b0bb2 0x2e432b87dd0dd2 0x12cc21e85a08bb3)) (q (w 0x1ee43da87af0afe 0x17d22d0c5d915ea 0x223437640038006 0x2e42d087d70f66) (w 0x1bac44687d48b43 0x168605c85a10f62 0x10f425988cb152d 0x1c2438787130bb3)))) (q (q (q (w 0x1ed42ec87ae8beb 0x17662fa83f50f72 0x17d63d983f50e19 0x7d407885a10501) (w 0x2c6c16282c70356 0x304457745a18402 0x17640d588c31116 0x16842f885f50402)) (q (w 0x1a7c022820f05ba 0x2d2c57645a19016 0xfd438445d98cbe 0x14ac38945f58f5e) (w 0x156457a83f50e1e 0x331c2ec85f508e6 0x1684170828d0caf 0x51c18b880b0d66))) (q (q (w 0x4da2d0c0450036 0x127c349881d00ce 0xb1416381ab01e2 0x3042598abf1636) (w 0x2bfa412c7b70e22 0xb2c46081bd00ba 0x10f4060882505ba 0x1f8c3ed87110de2)) (q (w 0x1fb43db87f10fd2 0xc5c022801b0b42 0xfd42ad42cb828e 0x1e643ca87930f1e) (w 0xc5e3c886ff0f12 0x12cc57a85130e25 0x28da2adca97102e 0x1f922d0c7dd05aa))))) (q (q (q (q (w 0x2a5c40b855b14f6 0x1ee22adcc8f0b42 0x17d454b84b3050e 0x24ea143c55b0be2) (w 0x156e3d9870d14aa 0x1acc35f8885050e 0xc5c40588290d3e 0x202c3598656850f)) (q (w 0xa1c10082e1051a 0x1ca40608c58850f 0xc5e3db87110f2e 0xa1e0a282cb050e) (w 0xb2e45e89d30dd1 0x11432bc4e50035 0x139c00d4287850e 0xa1e0228287104b))) (q (q (w 0x259c21e83d912d9 0xf661fa86f50e1e 0x21b636c8bf30de9 0x29542c448c587ea) (w 0x2dda2c4c7b30e1a 0xa1e14388cb808a 0x1c4c56f8067115d 0xfd4488c7b90de6)) (q (w 0x326a48bc7b90e26 0x83c108828d0542 0x24ee022801a9237 0x11400d891b05c5) (w 0x176424a491b850e 0xa1c48d82e4946f 0x246e5ef801a850f 0x13162a78b290989)))) (q (q (q (w 0x92400d844b1616 0x29ee4c586a294df 0x144c3904ad187da 0x2bd63d7878f0e12) (w 0x1c443cb85130e51 0xdfc2064b678f6e 0x2eae03d86a286ff 0x1a8c4ef807b0279)) (q (w 0x1bfc3c886e30256 0x1c8c5d589de9787 0x30428988c10db6 0x221440586b30d3e) (w 0x1ec09d4bab9052 0x1b945e986a313be 0x1acc34f8bab0f62 0x277e41488851016))) (q (q (w 0x1a8c09d807b152d 0x1bd438580f70966 0x1a7c5e189df0db2 0x20a4442880b0d66) (w 0x240423987f70fea 0x2b442f8407b90ba 0x33445b3847300f6 0x5140a38af50ab6)) (q (w 0x6c2728829110a 0x139c143804514de 0x18aa03dc0450036 0xa3415082a51102) (w 0x11400d828785c6 0x11400d84e700f6 0x1384586898080f7 0x137420782491616)))))) (q (q (q (q (q (w 0x1ee465807a8c57 0x12cc465cb8f1379 0x277e405869f09ea 0x1ba2537cc550de1) (w 0x31546564b8f98aa 0x202c34f8a6f171e 0x80416e801b028e 0x2b8c52386f294df)) (q (w 0x2f0e1058bba9757 0x157a610c1470de2 0x201409e808501c2 0x1a8440e85c5142a) (w 0x2bb41bd8a470d4e 0x24622afc70f0dde 0x4f407880b91092 0x1cc41488850276))) (q (q (w 0x13a463182a1054a 0x156407385569093 0x1a842e28805010a 0x1a861bd8a470d4e) (w 0x1ba2424c8490035 0x1a8248cc7d70416 0x3cc51d4aed88e6 0x227409b80830cb2)) (q (w 0x1a7c296881d0b8a 0xdec27d86a10d4e 0x3e457e46a180ce 0x2d846088c28913b) (w 0x2bf6108820115de 0x2e40fa8a0d0585 0x2bf411e82850506 0x304655f880b0d3e)))) (q (q (q (w 0xb824bdc97b03fd 0x7144bd4c119822 0x297c05c80d302aa 0xa0c1448247047a) (w 0x2b8c21e846102d6 0x1fbc3f587e50fba 0x28324bdc85d1202 0xa141618a0d8172)) (q (w 0x6ac17082111636 0x1f8c21e84b3093e 0x30443f687e90fb6 0x212403d8abf12f6) (w 0x2bf2161c97311e2 0x11cc5c3497b841e 0x2bf66148b150ab2 0x12413e899700ed))) (q (q (w 0x51c0de82c9058a 0x1ec4bd82e515fe 0x6f451b83ed0d3e 0xa3415082a515fa) (w 0x212440586b30586 0x265e17d89ca80ef 0x17421e845f027a 0x1fac3f287dd15c6)) (q (w 0x1dc1078aff0fde 0x28dc1f68afd037a 0x165440e884900f6 0x2174480880b0d66) (w 0xb0c15282a1051a 0x24c05e85a480ef 0x1742fd813b027a 0x127c57f80410372))))) (q (q (q (q (w 0x12cc0e781bd12ae 0x1f8c5798af1087a 0x1fc43f487db0e22 0x1dc3f687510f4e) (w 0x23c416182a1054a 0xac42ca8973103a 0x131203bc84903ce 0x103c03b8b0b0492)) (q (w 0xb8a03bc84909ca 0x25ea0dcc2e114de 0x79c4458c2917d2 0x1c82161c20f0422) (w 0x1c8a262c78f0b42 0x2a5c259879112ce 0x165440e8145098a 0x168640586bf0d3e))) (q (q (w 0x202c34f80b91756 0x16964b986a9147a 0x1f943ee8ae315ad 0x7e44f748498fde) (w 0x804113823f0b4a 0x8fe03b82c30426 0x21222d2c67d0dd9 0x2e40b585a50b42)) (q (w 0x84c11f82850506 0x80442e89010372 0x1bc211fc2e300ee 0x1fc43f487e31776) (w 0x6e41008213047e 0x2a3451b41b985c2 0x6e416e823f851a 0x16845798c928b43)))) (q (q (q (w 0x1f822d0c1b900ee 0x28dc1f6852b14f6 0x169640586b30ab2 0x27c41f480b912cd) (w 0x10f44b689c305f6 0x16943f787e50f32 0x207403d84730ab2 0x240440586b30b2a)) (q (w 0x1dc51b83ed10ba 0x13122d2c1b9051a 0xfb440586bf1386 0x12dc2158982898b) (w 0x8bc4e186c30e4a 0x28f43c9855907ee 0x1fac59287df0e1a 0x16943f387490f46))) (q (q (w 0xfb457e81cf098a 0x25cc51b86b30d52 0xa8414680771016 0x216a25bc1b9054a) (w 0x160c1a983c70a5e 0x1ca21a9c2d50ece 0x11dc23a835317ca 0x12cc3e887a70ea2)) (q (w 0x202c35f81cf087a 0x1a8a1a9cb990d1e 0x1a3c24e835317ba 0x2e64259843d1022) (w 0x1f6c3cb87e315e2 0x12dc3f687f10fd2 0x6e415082a50b42 0xefc54b41b980ee)))))))) (q (q (q (q (q (q (q (w 0x2e463543538966 0x5ac1718289028a 0xf1e40e887d03da 0x82c17381470de5) (w 0x1e6464883c70402 0x2ffc0a389de878f 0xf1c1a982e3028e 0x202c34f859508e6)) (q (w 0x11d605c8800878f 0x9044ec82850f8e 0xb843cc840f0586 0x1efa23bc595103a) (w 0x9044ec828508ea 0xb843c8840f0586 0xf1c00d847706a6 0x1654405881d0d3e))) (q (q (w 0xd4e0dc807700f6 0x6cc36282d30d6d 0xa1423a87bc85a7 0x6c577824113b2) (w 0x1d04285820105a6 0x1a3c35f82e1103a 0x2e642ca880b0b62 0xd4c3ee878f0faa)) (q (w 0x6e403b840f00f6 0x160c5a287bc85a7 0xd4e16a8767084e 0x1f021e3c1b30d6d) (w 0x9044ec828508ea 0x11d63c9840f0586 0xb8c23bc1450e49 0x11d400d83c705aa)))) (q (q (q (w 0x20743ef87eb0402 0xb4c17087930b2a 0xb4e0dc807700f6 0x13ec1f68371086d) (w 0x202c34f84730c82 0xfdc0ac85f8878f 0x1c2439a86c507f2 0x1f243ee878f0faa)) (q (w 0x1afc47883c70e82 0x202c4b9887d0d3e 0x9a4161801b0b2a 0xa340dc850b00ee) (w 0xb4c16e82010542 0xb0e1be837e82b3 0xb4c1468ad10c81 0x109c06f437d88e6))) (q (q (w 0x1c8c0828caf05aa 0x2cf417287bf028a 0x175c35985590a52 0x16544058641103a) (w 0x1ec1be87910e16 0xa340dc8077081e 0x37e239815905a6 0x31141bec0670de5)) (q (w 0x14a459e82e5028e 0x202c40e86b30ab2 0x1ec23980df0b2a 0xa340dc8077081e) (w 0x1c8206fc15905a6 0x202c35f835317ca 0x1f743c787d50966 0x1dc207807b01be))))) (q (q (q (q (w 0x320206fc1590372 0x25d20accb3d075a 0x1f0421380fb0932 0x1f7c3f582d502b2) (w 0x25cc44f880b0d7e 0x83c63e801a82b3 0x1bb40a282e50402 0x21f40ac8725190a)) (q (w 0x1f7c3c98c290b2a 0xb4c15082a501be 0x6e403b840f00f6 0x160c5a28b2681bf) (w 0x56639482d50ece 0x23745d88459144d 0x80410784f50036 0xa94578814505ca))) (q (q (w 0x1afc0ac8be70542 0x2e6440585b10d1e 0x1f8c259879700f6 0x37c3ed87f10fd2) (w 0x37e03b840f0372 0x51c52a867f0dd9 0x6e62ca881d02b3 0x1cc4de8c4d0275)) (q (w 0xb4e0a38595103a 0x1dc272801b05c6 0x2acc2ef435381be 0x3dc0a3813b0de6) (w 0x1942af437f80e6 0xf1e2958a7d0416 0x11cc45e8bbf0dd1 0x20740a383c70ab2)))) (q (q (q (w 0x195c40586b30b2a 0xd4c03b828d01be 0x13ca0dcc0770372 0x1fdc2ac84fb17ea) (w 0x1b021e3c4730fea 0x6e411f43f785aa 0x1d1c37941b986a6 0xdc44c7423f828e)) (q (w 0xfb440e823f086e 0x202c5a585950d3e 0x2b8c3cc872b0fde 0xa3403b81b90fd6) (w 0x186c37141b986a6 0x8fe3c78473028e 0x11d61d680f10839 0x20740398b6b0276))) (q (q (w 0xf1a11fc23f0b2a 0x1acc480843706e2 0x21741f683f90d3e 0x1e3c37f86411016) (w 0x2a3432043c7851a 0x14cc324852487f3 0x203c23f847d0a62 0x2a3440586bf0cbe)) (q (w 0x1f243908b87039e 0x12661fc87410f3e 0xeb44e089051269 0x8fc24c83c6896f) (w 0xd4c15282a1051a 0x6e4272801b00f6 0x131a11fc07701be 0x109c07d8945044e)))))) (q (q (q (q (q (w 0x56449584b70f82 0xb542ca881d0b6a 0x1ec11f87930e4a 0x6e603b80df0372) (w 0x1e64395837f07f1 0x6e43f587dd15c6 0xd4c14684e50036 0x220a0dcc0df00ee)) (q (w 0x2f9c0dc423f82ca 0x51454685d886a7 0xd4e1a9828d0372 0x19421b83711429) (w 0x80451b859507da 0x51444082e50036 0x30a43868c850dda 0x2f9c14682a1054a))) (q (q (w 0x29ca1a9c1b906a6 0x14d42198905013e 0xfe45c382e503c2 0x1ec15282a1051a) (w 0x11d433f409f828a 0x1654376881d18b6 0xa9404f8c29190a 0x1ec0dc8be70542)) (q (w 0x37c1a984e50036 0x30ec00d409f80ee 0x207406f872909ca 0x27c03b87970b2a) (w 0x1f14078884281bf 0x6c032882f0276 0x2bc464288810de2 0x51417182a1054a)))) (q (q (q (w 0x1e5c2ca881d01be 0x1b6a03bc09f00ee 0x1bbc3758a7d01b6 0x82c41181ee813f) (w 0x1afc09d80f1013e 0x1654405887d103a 0x37e0a380db80e6 0x2ec05e80f51471)) (q (w 0x274c1bd887d0d3e 0x1bcc2ca880b1182 0x1cac389814700e6 0x9a400d80df0f52) (w 0x37e03b84e308aa 0x302c20e838d13d1 0x2074354867f01e2 0x51c376859512e6))) (q (q (w 0x139c06f87e7164a 0xb4c00d40df80ee 0x1c2a169c0df0373 0x2eec4a1808501c6) (w 0x313404f8c5306f6 0x20742e286bf0276 0x27e03985951016 0x2922071c20b0659)) (q (w 0x2fcc379409f813e 0x27e04f87990e56 0xb4c146814709c6 0xb4e06f80770036) (w 0xb4a196c2a51409 0x1782169c07709ce 0x51c52a86ed00ca 0x37c16984e70036))))) (q (q (q (q (w 0x2edc0af40df80ee 0x34c068854f1632 0x321c5868b071966 0x57e271824909ce) (w 0x237a169c3ad0831 0x231c11387bf084e 0x214c16a80f70572 0x32ea15ccb6b0bb6)) (q (w 0x23c415c87230966 0xaea15ccb6b0bb6 0x6e21a9c2d501ee 0x1ec03b80df02be) (w 0x1bb44428bbe8373 0x295446381470c4a 0xdfe3c987250fbe 0x82c1e3c0651969))) (q (q (w 0x324407b81470de6 0xfe63f587990e56 0x288c2718bbb0f21 0xfaa23ac01b0dc6) (w 0x320413e851f08d6 0xae424cc3ad0a46 0x51c23a84e300e6 0x37c0af801b0372)) (q (w 0x138c1bf807b00ee 0x1dc06f815f0036 0x138c00d83f900f6 0x1ec03b80df02be) (w 0x6a06fc07709ce 0x37c173820118be 0xdfe54684948373 0x19f44e980b90381)))) (q (q (q (w 0xdfc06d87570de6 0x6c15282a1051a 0x37c27184390372 0x31d206dc07b00ee) (w 0x36c4ac81c1951a 0xa94150828d01be 0x27c1bf40db8372 0x3dc0398850813f)) (q (w 0x19bc5b0873705aa 0xa841728201042e 0x1d5a1fcc01b054a 0x27c1fcc3f912b2) (w 0xa94150828d01be 0x138c06d801b0372 0x2eec371409f80ee 0x328415c80db8f22))) (q (q (w 0x1f1a0dcc18d00e6 0x1f9439586f30daa 0x12620dcc1b90fd6 0xfe40dc42b989c6) (w 0xb8c15082a50572 0x27c271815f0036 0x139c06f807700f6 0x2eec32a409f80ee)) (q (w 0xeec02880110ce6 0x274c37940518a6a 0x3c4086810b00a2 0x7840ee8813025a) (w 0xb9410082a5044a 0x146271814505c6 0xa940288c850381 0x514171828d0542))))))) (q (q (q (q (q (q (w 0x27c03b807b02be 0x11fc2d4896a80a3 0x15640d881ad056e 0x2ec41881ef0276) (w 0x1acc354828d017a 0x26f4460887d103a 0x14ac2ca880b12e6 0x4b60a2809e81bf)) (q (w 0x1f2c3f080df0e15 0x36c5b687450f42 0x36e00d818d00e6 0x1e64379820b16d9) (w 0x1cc1bf80db0fca 0xb8c146801b08aa 0x138c03b8051025a 0xa840e040db80ee))) (q (q (w 0x4b419682e3051a 0x36c642805100ee 0xc3417c40db813e 0x9f405b8a73120a) (w 0x182c28f8a610762 0x34405b813081bf 0x147465e415f8a6a 0x37c235815f07d6)) (q (w 0xa8411281e10a6a 0x1ec17182e5054a 0x8045ca40df80ee 0x634346415f85ca) (w 0x1cfc2598073067a 0x1cdc614875716c2 0x321417182a10572 0x36c27180df1556)))) (q (q (q (w 0x1ec028801b025a 0x1dc273809f00ee 0x19fc07882c880a3 0x1a9c172881d03ba) (w 0xa8415283e315e2 0x1bc4171820b06f6 0x1fa427187e31842 0x1f8c6108c570eda)) (q (w 0x27e3b687e909c6 0x19465a84e311b9 0x1ca437880f70416 0x1e5c3f48145028e) (w 0x1dc3f8876d013e 0x315c37840db80a2 0x1fa43f1807301c6 0x1fc404f87970eda))) (q (q (w 0x14403b80db09c6 0x27e03280e280a3 0x14603b84e700a1 0x26e203bcc630035) (w 0x36e295894307da 0xe9466489250a11 0x36c66c841d0592 0x4ec05c80f1145e)) (q (w 0xa9416e80731182 0x221403b828d0542 0x6c4b986a91052 0x8e206dc05100f6) (w 0xe3428a8a1d0a5a 0x3d42d4841d0c1e 0x4ec04980bd01e2 0x335c21e80651182))))) (q (q (q (q (w 0x1cac3f787130de6 0x1d543d487e50fba 0x25cc44286a901b6 0xac4134801b1052) (w 0x51c0a2805109ba 0x21341c689348127 0x2e1c1f6843d143a 0x31d45b08635162a)) (q (w 0x36e171828d0542 0x1374049884b0ffe 0x232a049c05100f6 0x1aa42958511087a) (w 0xd4c3ca40df92e6 0x8045c780df0e4e 0x236c4c0822705c2 0x37e00d85950b6a))) (q (q (w 0xfb45d480b90055 0x6c41488851286 0x1e5462087e08057 0xa3401580e38e4e) (w 0x6c2ca85b501be 0x1bca015c147028a 0xac3cc872b1956 0x20a44428145028e)) (q (w 0x14403d84dd0036 0x36c03d402b8126 0x137402887ff1096 0x8e2015c0510056) (w 0x10f428a8a1d0a5e 0x183c20e87e3071a 0x3d43e285a909ba 0x2ec05e80f101ee)))) (q (q (q (w 0x1aa4460813b1376 0x20a44b98065110a 0x51c39487110de2 0x1d440288269028a) (w 0x2bc2049c7f10f4e 0x24c42587ff199e 0xac3ed876d0fda 0x30dc395402b80a2)) (q (w 0x137c01540938f32 0x3354371402b80a2 0x221461e878b0e36 0x2b9206dc1471052) (w 0x36e06d80df875a 0x6c03d84dd081e 0x51401580510c56 0x6c6113854e825b))) (q (q (w 0x6e62ca85b5136e 0x6e439f86d113ad 0x1ffc667873716c2 0x103c00d812d1096) (w 0x1ec01584dd0c56 0x40be402b80a2 0x5342de823b0be6 0x11342288aa280f7)) (q (w 0x76412d819100f6 0x20c44db82bd03e6 0x23c4430812d8366 0x4142ed85df10a6) (w 0x14426f802a8323 0x8fa015c05109c2 0x9f457c4051854a 0x58c1708cc9058a)))))) (q (q (q (q (q (w 0x2c1c2fb859116a6 0x1b7c23986a08373 0x1d943b586fb0e2e 0x1db43b1872d0eba) (w 0x5140c78a490ed2 0x326405c8c7b044a 0x6e4509820105ba 0x31a20e0c02b1276)) (q (w 0x7041708ad9054a 0xac49d81b91426 0xb8c1528cc48383 0xac0e082e5199e) (w 0x305a0e0c02b095a 0x2c242a48c690542 0x8e426e88f48473 0xa020e0c02b0382))) (q (q (w 0xb1c16e8b29141a 0x8441078b1b16a6 0x45211cc02b0382 0x2bfc0248145192e) (w 0x31a408e8cc916c6 0xb8456c82a50b22 0x4760e0802b0472 0x4741728ccf16a5)) (q (w 0x47601581c109ca 0x7ec0de89a918d1 0x924413840f13f6 0x704270811d09ca) (w 0xb7462f411d8056 0x2aba0e0c01b0402 0x284c0e08ad91916 0x47400d804509d2)))) (q (q (q (w 0x1acc5f741c18056 0x2bc440584730d3e 0xa341528c29170e 0xb9466782e30402) (w 0xac2748a130382 0x1e5c57687928383 0x2c6436885208473 0x8e4371423b8916)) (q (w 0x37a11cc6ff1446 0x336c11c423f894a 0x14a411f80730596 0xa940a281470476) (w 0x11427480770542 0xac0e0811d0036 0x1dc63082e680ef 0xe0c65142398036))) (q (q (w 0x8ec29e8591086a 0xa942748ccf05ca 0xac0e080770472 0x70655c858e80ef) (w 0x217440288e50afd 0x22140a28af50ab6 0x291c37242399052 0x8e463885f107b2)) (q (w 0x2bd423982e10402 0x5140a3855b16ce 0x240441488850056 0x4744af85b110ba) (w 0x2d9c3208af48473 0x2f4c4e9423b8ab6 0x17c41ec823f8dca 0x2d9c57a823b18e2))))) (q (q (q (q (w 0xa340a281470ab6 0x217444289010472 0x1dc272811d1052 0x8ee35a8b508473) (w 0x205c18185290841 0x22144cc831715ea 0x103c2c4823f1052 0x8e42728147028a)) (q (w 0xc5a11cc11d00ee 0x8e411f8c71118a 0x8e608e8145028e 0xa1a11fc6c90c81) (w 0x119211cc0770472 0xe3417d85151216 0x1bc2143c3e707d2 0x5ac56b42b780ce))) (q (q (w 0xae65608b610c6a 0x80454b84b10b25 0x14a455f82b915b2 0x205c48085b1051a) (w 0x11cc42e895f0c82 0xb2c01584e500a2 0x47403b8147028a 0x1ca45f986f08573)) (q (w 0x51408e82b90f2e 0x1b543c542b9828e 0xc363c8871b0dc6 0x1ef218bc8e5102d) (w 0x1f5439086e90daa 0x1bc436a87c486ff 0xc5c1ecc7e30e52 0x47415c80df06fe)))) (q (q (q (w 0x1dc11c84e5081e 0xae60a381450056 0x10c41b888f709e5 0xfb4239895f0b62) (w 0xa1a1f1c02b0572 0x25c435489010172 0x10f407b897310ba 0x1fb43f187970e52)) (q (w 0x139408e82cb07c6 0x51c0a280770472 0xa2a143c2b907da 0xbec459816b14c6) (w 0x32bc05c83e707d2 0x20a442e88851202 0xac27283ed061a 0xa1c06f837f07b2))) (q (q (w 0x4740a281470572 0x1dc11c84e5081e 0x2bc4546823e8473 0x333c4408aad170e) (w 0x56211cc0770472 0x22046144159828a 0x1460288159199e 0x5644408aad1851)) (q (w 0x20a4442805104fe 0x1dc272840f0472 0x6a028c11d0056 0x259c39040779752) (w 0x2e444280768473 0x6c0228b591052 0x1374207814501b6 0x6c028802b008a))))))))) (q (q (q (q (q (q (q (q (w 0x6344184077823a 0x1cdc2ca887d00e6 0x212c66787ff16c2 0x47400d84dd00ee) (w 0x14602884e100a2 0x1de03981910d35 0x1d8406080670475 0x1dac38b86fb0dbe)) (q (w 0x1143af83d70eda 0x14427188f50372 0x36e0a381450056 0x1cdc36a8c970f15) (w 0x1e4c3c8871b0dc6 0x4ec62681ee823b 0x20a42ca888510fa 0x64600d80730366))) (q (q (w 0x6443918bf30dd5 0x144271832d023a 0xac0a38ccb028a 0x3c44f0411d81b6) (w 0x1e2c1d6841d0832 0x1e4438d86e30daa 0x32dc37341918f26 0x32241f541b996d2)) (q (w 0x107420c846b009a 0x1f0206fc3ad01be 0x5140d980770372 0x6e60a380730a16) (w 0x11fc0be85ed0d29 0x13e40f8801f097e 0x21640d68337148e 0x2e0c4ad85b110c2)))) (q (q (q (w 0x4142ef820b06f6 0x2f043ef87e30dd6 0x64406f81b90f7e 0x6c022811d00e6) (w 0x9a40a2814701b6 0x14427184550ae2 0xd7c48240db8056 0x10cc21a80df8b22)) (q (w 0xac06d801b008a 0xb9428385908057 0x139c0154045886a 0xae02884df00a2) (w 0x2b22028c0bd1681 0xb1206dc0d70146 0x2d9208ec28303ea 0x2c6c08e4191837a))) (q (q (w 0x24c20dcc211023b 0x54a0fac24910ea 0x8fe16482c7048e 0x18341ef83030fb1) (w 0xae61c788fc850f 0x26b211fc685047d 0x98c2c7430d815a 0x2a4055852686ff)) (q (w 0xe3e21e8af68157 0x1121c8c39b0721 0xfb44c54045828a 0xf5e1a484188737) (w 0x282a1f1c38d1441 0x273a1fcc2f706ba 0x44420f442181a2 0xebc47544518692))))) (q (q (q (q (w 0xf5e1eb894e88eb 0x218a23fc0bf0e15 0xfec066448b8416 0x126617b86bc892b) (w 0x2a9a252c9fd0fe5 0x12fe07580ed0162 0x1df438c88c70ee1 0x13ce1d389d0898b)) (q (w 0x1faa27ac32707c9 0xfa227dc59b0b2e 0xfa2011c0250046 0xe34547402581aa) (w 0x148e039801a8a3b 0x14962cb85990fd1 0x25e446080670dcd 0x14c605f89788a5b))) (q (q (w 0x2a2a299c067107d 0x5d443c4535843e 0x15a4233851e8a93 0x156e05f871888cf) (w 0x2a2a27dc4fb0fe1 0x1a4526455f8422 0x162619e89568aff 0xafa2d0c8690271)) (q (w 0x166c3ef45a590aa 0x166c3e045c58fc6 0x2fc41645d78f8a 0x17b610c85088bb3) (w 0x17e63ed859b0fad 0x154e2aa855311a9 0x15562cd837b0de1 0x17b2305c0bf0b41)))) (q (q (q (w 0x156c37a460f899e 0x13ee29284fa8ab7 0x4f230dc0f906ed 0x1b54371455b8ab6) (w 0x18ae3c8871b0f26 0x19263ef8c0b0d21 0x197e37481750dc1 0x19ce12281bd0da1)) (q (w 0xb1a342cbb9151d 0x24c2339c2c90ce6 0x2ea2348c18901a6 0x1dfc3868695817e) (w 0x1ad60e281528d43 0x1dfa35bc28d17cd 0x1d2a35ec7d702ea 0x19c37146c3851a))) (q (q (w 0x1c5e4348ba88d8b 0x1cb61bd80690c11 0x1c5a39ac0bf0e2d 0x11fe3ea817508fe) (w 0x3223a2cc19058d 0x2c6463b47618346 0x137427184ac8ec7 0x12b612482c5038e)) (q (w 0xa2c47f80d102a5 0x17c031883682a7 0xcf41f9836f06ea 0x304437405f8606) (w 0xaac3ff863480c7 0x1b721f9c53505c6 0x221433f46dd891a 0x1e5407180f70c4a)))))) (q (q (q (q (q (w 0xa3438b47658e4e 0x1e040ba80bf05c2 0x1d9e3b587d9181e 0x123415685050db9) (w 0x1d9a246cb7102ca 0x1dac3ec8175174e 0x12346078781017e 0x141627084df0e1e)) (q (w 0x51c0a287650ddd 0x1dac26e850507e6 0xfce5b887ef09c2 0x1422282ca810a3d) (w 0x55416e8a5309a2 0x249421a890908a2 0xb82223c567088e 0x111c2b586dd8a06))) (q (q (w 0x15ac28189d4888f 0x1b4c0568447054e 0x10042828a810a42 0x14165c68770888f) (w 0x17b2369c073115d 0xc0c36944d189a2 0xb8410f86f9170e 0x1cea2f6c4d10a76)) (q (w 0x14ec26885ed11b6 0x249448484e1006e 0x101c20083ed09be 0x2a7422385650ac2) (w 0x15864528b9c888f 0x1ac422384050861 0xfcc22384050a72 0x1ebc52b877a87e7)))) (q (q (q (w 0x17b65ec8702888f 0x26c2358c1450ffd 0x137454e843105ee 0x14143028bae8da7) (w 0x98c4b28c95121e 0x80416e856b097a 0x2dc426885090396 0x1b72302c01b00e6)) (q (w 0x250466e86050ace 0x1b2c1ae83490702 0x1b4c20284011416 0x142c26e84df09c2) (w 0x22fc09e434987e6 0x260413188ba8c0b 0x12161538485018e 0x1b4e19e8bad0f61))) (q (q (w 0x1b763de8a450f55 0x1e2426388551375 0x131e3dc87ab0e3a 0xfcc28588990909) (w 0x2d5a242cb09054e 0x1ddc24283ed09be 0x1774429886b11da 0x144c16a80c10bb6)) (q (w 0x2dc438f87c70e0a 0xd240a283f316d2 0x4e440080588a27 0xc0c322872080b3) (w 0xf843b2c39715be 0x176c2ee889f10d6 0x2dc41cb84df00b2 0x1e2a3b3c14507e6))))) (q (q (q (q (w 0x19aa289c3490a26 0xa143228227135e 0x30415386f50e26 0x1d9c05c890f0256) (w 0x5141ea8513072e 0x2dda289cb7107e6 0xa1411384c700ca 0x514372803b054e)) (q (w 0x144c1a48b71028e 0x15b41e78a9c8cd7 0x14044cf47678802 0xaac59085018ad2) (w 0x19ac20083e70ece 0x15a61f9850b16e2 0xef41dd83cf0a01 0x142c1a483b7014e))) (q (q (w 0xc521dbc56907e6 0xa41f28a1109be 0xef61f9850b16e2 0x144c1de84850075) (w 0x2c2426f8b90877b 0x100401d84c7054e 0x5140f38073077a 0x2ddc289834916e2)) (q (w 0x11fc3be43b7876e 0x2a721dec605067a 0x137c4da899f0d4a 0x2dc41f9850b1422) (w 0x35a242c40108ff 0xa1404581811606 0xa9c58088971636 0x13740e589648a03)))) (q (q (q (w 0x3c17085030ad6 0x28b41f9850b091a 0x582289c00b076e 0x142c2b584bd112a) (w 0xb845b8850307e6 0x11720b0c3b70a26 0x144c0b0856d152a 0x12345168349028a)) (q (w 0x1d141db83f30a16 0x5861db8349028a 0x11763ba8b8b0f5d 0x584368826315d1) (w 0x142c2468a2d05c2 0x1d943de416187e6 0x227c42388b5148a 0x140e09e85db0bbe))) (q (q (w 0x243c28183bd0f55 0x14242b38430877b 0x137c03983bd06e2 0xfcc5b28cc90386) (w 0xaac16e8a19051a 0x51400d8161055a 0x1214280834916e2 0x13841f9850b076e)) (q (w 0x30a42cc875682c3 0xef615682ab076f 0x121617082ab1431 0x15ca281c1671431) (w 0x1f9c3ec8b2300ce 0x642289c6ef0f6a 0xb8454d84850556 0xaac0de873a8323))))))) (q (q (q (q (q (q (w 0x12161708a9b090a 0x295a2b3c0671069 0x17c1d1809b1356 0x211c44783e10c9e) (w 0xdd41bc83f110d6 0x22b445785dd0bbe 0x1f5c0338303027a 0x1f7c38686ed0f66)) (q (w 0x1d243d187cd0efe 0x1bca02fc50b121e 0xe3428f85370ace 0x177c435884707c2) (w 0x1f7418185990bba 0x264c37987b90e9e 0x139c272805f0b32 0x243c0b081470896))) (q (q (w 0x83c633405f8322 0x139c24843a38422 0x8442b6856b080e 0x147e0b0805f05ba) (w 0x147c13181f70589 0xdb202fc05f0746 0x6cc42743a3932e 0x82c412451f867a)) (q (w 0x15ce05c874e8ad3 0x18161518ab90ad9 0x5ac40e85730511 0x1cc52386090d4e) (w 0x1ae035813c8ae7 0x2c06b460980ca 0x264317466b800a 0x1c15c40998786)))) (q (q (q (w 0xcac4e282888573 0x18d2317c3e90ade 0x9da352c2e7043a 0x2ff40f846a797fa) (w 0x4bc1e982608e8b 0x2c16482c7008e 0x82c3fd412f8216 0xf4e05f870e84c3)) (q (w 0x5423b2c8a51069 0xa241428185048e 0x1d9e20489a282a3 0x656522887f0329) (w 0x8cc3b6c0f71341 0x1fde17d857c8feb 0x1bb23fdc43d0fc5 0x7c400d481380ce))) (q (q (w 0x19c453874e905f 0x21265328a18906f 0x11e023804f06c5 0x211c1ee836106d5) (w 0x177c18282fd10d6 0x19c09e88370bba 0xd860608836809f 0xd8e26684c3129d)) (q (w 0x20521dacaa10769 0x106420e833501e2 0x213e119874a909b 0x211c218837106d5) (w 0x214619e813b0bbe 0x1e2a42dc39707c1 0x2602434ccaf00b2 0xfd435d48758ac6))))) (q (q (q (q (w 0x21e620384908d77 0x25621f0c99907c1 0x1b4c1b54881828e 0x220e51289728da7) (w 0xb82445c2a5165d 0x47655f888b023a 0x2862445c91512bd 0xaac39d8c31065e)) (q (w 0x166c2cc87b70f72 0x1ee2197c1a30076 0x225625884b3125e 0x1ee2452c2ab185d) (w 0xb142c781ab17aa 0x225421d82450a76 0xec4c484450f62 0x12cc2cc8976888b))) (q (q (w 0x1ec45dd86e48a77 0x138c3dc8201043a 0x12241568b7505c2 0x2eec44086e4912b) (w 0x20fc0f482769103 0xb841468703121e 0x20740f288810402 0x1d7c3ba85990b2a)) (q (w 0x243c439837683d3 0x1ee241fc7030eea 0x1cec3d881e91326 0x139c2718445112a) (w 0x2c140ee8a7483d3 0x1d2c222c227058a 0x1edc3ba8703052e 0x1d7c03988818076)))) (q (q (q (w 0x7a627181e909ce 0x1d7a44ac2450589 0x243c22e48a780e6 0x2c3c372820b08aa) (w 0x1aa456c8a70ebe 0x28640d588b3921e 0x312410582e1188e 0x7a43af84eb0dca)) (q (w 0x22b645687af0076 0x22b245ac07300d5 0x2b412948ad961e 0x7a40d58848917f) (w 0xec456845d00d6 0x1d7c372820b1892 0x231664f884888bb 0x5d438bc90f0e2d))) (q (q (w 0x1d7c3ba81e90f5e 0x2302463c8ad051a 0x243c3db859b114e 0xaac6188c04914f) (w 0x243c22e88a7055a 0xec45688c71092 0x78c497884888bb 0x1c5c3ba48a783ba)) (q (w 0x22b64f582788e2f 0x1dd4381890f06ee 0x20a42d788850076 0xcbc17148c790ba) (w 0x166c3db848500be 0x231c197c03b08ba 0x16bc45644858a16 0x22b62cc885d12e2)))))) (q (q (q (q (q (w 0x1edc294859b0c21 0x1c0c0f487af0b1e 0x1ed448788ad0f72 0x264c01d8775090a) (w 0x1dd448788ad0f72 0x1216242803b0f6a 0x1172308c32f13a5 0xa3441f48ad89ca)) (q (w 0x18441228a5d05c2 0x2a442280750dca 0x12401d845d044e 0x7f4162461181e2) (w 0x184601d845d0c22 0x15644878c6f0d71 0x2d9410882e1051a 0x14a429f859b08e6))) (q (q (w 0x1ebc44d858f0f6e 0x6f445681e9081e 0x7a622e803b058a 0x7a43dc8599179d) (w 0x91452f81fe83d3 0x11740f482c10152 0x3c4242816b0076 0xcbc5e741e98c22)) (q (w 0xad20f4c0f103d2 0xb843db828d0b36 0x1dd433982111662 0x11740f482c7044e) (w 0x2cc45b242b58076 0x6f42c782630bee 0x10f427387ae890b 0x12143dc84b3093e)))) (q (q (q (w 0x1ed4197895f0d1e 0xb1c16481ab056a 0xec22e84eb03d2 0x16320f4c8ad0f62) (w 0x7a45ed42b592ca 0x11760788c72865f 0x12165e684bd1825 0x12ce0f483890f65)) (q (w 0x1b940348a4d178d 0x1ecc3ba82010446 0x12f6197875f03d2 0x1ed43d889631865) (w 0x140c1fc84d88b1b 0x12740d5833d0f56 0x10f401d84b1093e 0x1ed426f87af0f62))) (q (q (w 0x1ecc26e895f0d1e 0x12f428444d983d2 0x1ebc2c6847109b2 0x13743ba875f09be) (w 0x12f619781e90f66 0x6ac37282b50269 0x13fc52681ed00d2 0x137c3d781750402)) (q (w 0x1eac1a2841e826b 0x127419a8367067a 0x12f409a85090962 0x1ec4046843d0076) (w 0x163423887b502ea 0x1dd43af84df0f5e 0x1a3c2ca881d10fa 0x7a43d984dd12be))))) (q (q (q (q (w 0x117420f4135865e 0xdac19a833d0f56 0xdc425986e500d2 0x20a440e864b026a) (w 0x1ecc26e87b10b2a 0x4d6197875f03d2 0x5843ff85350c45 0xd0a1a2c5970f6e)) (q (w 0xdcc53288d30986 0x312426e88808687 0xcbc3af8343161e 0xd143dc8b71197e) (w 0x4d40f487b30076 0x2c0258a7886cf 0x130c10f81cb05c2 0xd9c2c8873b1432))) (q (q (w 0x4d41a287b9197e 0x7a43d9803b065e 0x51c62488808077 0x13743af82e516e2) (w 0x13840f487b3043e 0x12e0f487b30e76 0x4d65b888c91459 0x12a1b3c1e90f66)) (q (w 0xee01d83670ea6 0x1eca025c33d1115 0x243c13c436789ba 0xd142ca43738eea) (w 0x7a43d9803b0f72 0x1c5c1368ba88077 0x7943ba817506e6 0x1ecc5e3803b103a)))) (q (q (q (w 0xcbc3af403b83d2 0x1d1c38c403b8076 0x7a60a381450dc2 0x7c40f98c351445) (w 0x4e45de80ea84db 0xcbe1d080970122 0x1e0c2cd88e30ef5 0xb8c0d18c30868b)) (q (w 0x51c409437385ca 0x1bb45d987688743 0x11761d0806700e6 0x10c2259c3710869) (w 0xffc24a44bd87da 0x18c3d98431092b 0xdc41a083650b8a 0x26ac07644c389f6))) (q (q (w 0x1366035820100fe 0x176c021839b0985 0x1c9407a80530276 0x5140a386ed0e1a) (w 0x28c2261c4b308ba 0x80c170815b051a 0x14d6100807f040e 0x1636078841f1815)) (q (w 0xf8a29ac5351969 0x163c20c87e70a52 0x1f7c19e87c105a6 0x1da427384e50fae) (w 0x1d242e786ab0a6a 0x3043d983350f9a 0x51c376870d0e4a 0xcd42c6813b0bba)))))))) (q (q (q (q (q (w 0xb444e343e3828a 0x6e60dc87688a6b 0x14d43c984d905c2 0xa643bf815b039e) (w 0x23544a4828d052e 0x1d243d185a907c6 0x1c343f487250f9a 0x17341a881470dda)) (q (w 0xcd42c6813b0ffa 0x70461443e3828a 0x2afc170821103f2 0xa5c65a877f0ed2) (w 0x3a4075807f051a 0x1ff42e680af0176 0xde461641c18276 0x177c2e0808100aa))) (q (q (w 0x2cc1df84d98276 0x2524074828d0532 0xf8c05e802f11aa 0x1f343a487a30382) (w 0x1bb438687e90e4a 0x1ff42e68351028e 0x51419a858d0276 0x117427d8371097a)) (q (w 0x13621dfc4c30966 0xb84100808100ae 0x3a414682990166 0x2f4017894901da) (w 0x177c2e085dd0b9e 0x6e43c940bd8276 0x8040e78535196a 0xa64170877f02b6)))) (q (q (q (w 0x1f343a4828d052e 0x1d243d1894911aa 0x4ec2ee85cf0f9a 0x47c0ec808081db) (w 0x374070815b1476 0x223a06ec29b0532 0x1fc07780b306f2 0x47a070c7cd0f46)) (q (w 0x13040ed80b300aa 0x1f7c1bc84a1111e 0x3be3e687a309ca 0x3bc3b480e11969) (w 0x1a641ba80ed01ba 0x70405e85a90b3e 0x173c2e0843107da 0x17742ef85d511e2))) (q (q (w 0x1d243d1813b0bb6 0x13ec39283710f9a 0x1bb438687e90a4a 0x2f622e8145028e) (w 0x163c20e8443058d 0x3c46058a5501bb 0x130c1df80bc81c3 0x12cc0a284fb01c2)) (q (w 0x2284413877e817b 0xb144b2822711d2 0x146420e40ed8fd2 0x24143d940ef8832) (w 0x6e627184c914b2 0x134c1468b2f1851 0x1f9c482855d0a7e 0x19dc21e87b308ae))))) (q (q (q (q (w 0x1da427387d714b2 0x6e43ef8c43093a 0x164429484b101da 0x176c47887e90b1e) (w 0x177c42385dd100a 0x10c41f681ab0276 0x1c34070837101db 0xb340bd41b9828a)) (q (w 0x95415d81ad0a16 0x89c3e687490f26 0x706482843082f7 0x5bc0bd8b130ca5) (w 0x29427287691996 0x5ac24d82890b8a 0x13ec392846308be 0x7c43b4417b8fae))) (q (q (w 0x76e100816b03f2 0x2e42a9836502f5 0x1d243d182830512 0x1c3439286ed0f9a) (w 0xd4427d80e10fd2 0xe6c46a417b85c2 0x1d243d18297017e 0x17742e787250f9a)) (q (w 0x6e41a880e10276 0x1bb438687e9017a 0x12cc27d8145028e 0x12f446a425588ba) (w 0x1d243d1817b051a 0x6e41a883710f9a 0x214c2ee85cf1202 0x1174070813b0bb6)))) (q (q (q (w 0x1bb40a287250e1a 0x9543bf84b3028e 0x118a14dc4fb017a 0x154c14d816b06ca) (w 0x1c943e687490f46 0x4ec2ee89010b9e 0x2f40dc835101c2 0x51c376870d0fd2)) (q (w 0x117425984fb028a 0xd94232429b8fae 0x30a450987df0936 0xa2c15082a502d6) (w 0x6e414d80b9050a 0x4ec2ee8901017a 0x51427d845d01c2 0x1f5c12a877f0966))) (q (q (w 0x9ec0ed82e08537 0x7fc53188fa84f7 0x23521dfc1ab09d2 0xefc3d980c107ea) (w 0x30a4509828d04fa 0x5ec16e82a1054a 0x9543bf829b04f6 0x21843e687490f46)) (q (w 0x2f40dc83510bbe 0x214c2ee85cf1202 0x1174070813b0bb6 0x1c9438687e909f6) (w 0x12cc0a386ed028a 0x2f7 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1338782651207984607975840436797446),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(13,1425454),(16,130868802688602808906743815),(17,118761685377159),(18,7969961822626277113990),(20,118761685926023),(21,16644497536),(27,133604085973038),(29,14362787926),(33,126033247002113479417102347),(34,16980459677),(35,1062963875027443851),(37,576520133112717354),(39,247615514166491101916758720529),(40,123615100178951894835863575),(44,1288131758479073302),(45,60755865032504556324528270),(47,75263528319747411435331713),(49,396364600662245401),(53,216198623455789070),(55,11879653422),(59,34458333921665899053891631),(61,2312447264809442618846977190068263),(67,284756435538809090376894529542),(68,435806883542358030672054009992),(69,136901480038566),(70,4722884455657577693222),(73,10552672619533012271118),(76,16617236416925606785221221818539524102),(78,127242468005662085500534803),(79,4612194984013112664081),(85,133605830647955),(90,10183021592041931055122),(94,9150665995396523368490),(99,136905573990583),(100,76473745663680668939780273),(102,139103993233608),(108,14362787991),(109,963873136339771526),(110,1139547059864952986),(111,139102785298641),(112,9335169525956486234139),(113,777499493317219479498777313327),(118,42041865998553757226854492392959189006),(119,986403779598581906),(131,1121529914053157077),(139,576493191252230170),(140,3383607),(142,102816686727343),(148,6826092539524871831700),(149,117660226895895),(150,4036862325767564787853464871448049601174781966),(151,119309562257547),(154,139104395641005),(159,70370489188366),(167,29922832695026112912244742),(168,6899911046515867697290),(169,64986515114354248252702858),(170,98416089710726),(171,124804368777350),(172,1288161447306862704),(173,14905419600110310195234),(174,92918531571846),(175,5903440038778924032017),(176,16712081569),(180,194621209362531),(189,74962256289161229728620554),(190,10847144912192706764806),(192,6899911046515666509959),(197,574474002033400409435051335854),(198,1310769),(200,9187568522633732817071),(202,34760417753075723381899278),(216,9298276039463032750131),(220,5132063720524847698792182951796750),(221,10994736881380184383498),(224,14430109900),(229,1053937981860438154),(230,1053944578930204810),(237,11142914381749125251086),(242,3547447),(244,1288129559791099958),(250,73450729886136376067539078),(262,563012083009585200),(269,4612203994514123972650),(272,623997044361407791257462661287),(284,10552573523844911292438),(285,299616249482075197641676996622),(287,842273747377537158),(295,73450582456316567458594962),(296,1089973376620331187),(297,1089971177462849682),(304,1360149213027319825),(306,626472924366146514227314466984),(310,747788327911460538984306098190),(319,1139544311555612853),(323,103372086837060417840930838),(335,297135834677144667480610062360),(345,1080981566971125846),(346,1139540460647653546),(347,136349106503695),(348,8486470648443270512787),(353,122407908650548009959440401),(357,8486340029208656347238),(359,16711590048),(361,133605361377482),(376,14794739153262386675778),(384,157233853874183),(389,12027736550504451858438),(390,116010826260627),(395,1139477233762361432),(401,601707171482019217629267410998),(406,1089998115900416169),(407,6855736722962762919847370011394073),(408,463918595743883281),(417,76473450263543670596026540),(418,931005871429744064899861381174),(420,16712081627),(425,1414199006430904349),(426,307042983687456028022492430370),(427,13429788193594314203180),(432,391857152744169489),(433,1139543212782477522),(435,129206978478166),(441,12080996512),(443,157233853972505),(446,138548129792015),(447,16980025523),(449,14228791441),(451,1080992019110371495),(455,13355960682153648021546),(456,19109680895795185690677187267669344262),(458,130306826453197),(461,729169),(463,12470404365078758055954),(464,131952200777743),(465,12323397936960361390094),(468,1558314197728321565),(474,73148498570862451714842824),(475,9298239976027773534337),(478,9298280541410641150081),(482,921139219441970303187357696050),(483,216198623455821841),(484,16712081568),(485,124523639479311455545344020),(489,133048557821975),(491,128657559011467),(492,74962034874203995240333425),(496,1932092074401251350),(503,9335174029561080512725),(505,16712081522),(507,4612231017210392829981),(508,1090001416650145997),(510,136903762043084),(513,1121514518809747640),(518,14942313105852063088706),(519,15705358563),(520,9298280542510018601129),(522,7017998479299053705291418459914246),(528,8486488680434569994374),(540,16242262243),(543,194620672491619),(544,194621209395299),(545,136355885244595),(546,9150639005689294733363),(547,69521130654015936266649614),(548,134705611301043),(549,1859759),(552,120410282090635),(558,16107044879),(563,75264635376620353927921863),(570,120410953179283),(571,131952200777756),(573,188030850195478),(575,136905372664023),(576,13282160193960348811304),(577,13282196226605859799080),(578,76171514204273961841655988),(581,15680241395252085268494),(582,136905439977641),(586,139103993274583),(588,133606368043221),(594,73450766923757856256327884),(597,15906463915),(598,1139544312159625399),(601,1310801),(602,136905640845472),(603,8966176092193809948872),(604,116011027546259),(605,139104932692168),(606,1704025),(607,25577393810344079191474197003519500690074068238353),(610,6369256027706776000641441565368346),(611,623987674153044874685237837838),(616,1085495067505434797),(621,576491542320398358),(631,4722911480553876881456),(633,8966203106094724325576),(634,972895731106586825),(637,138555110064257),(640,9187568552322694340791),(641,1089973926376087722),(642,69520097636370898410143791),(643,130307833077937),(646,13208413748962376736809),(649,73148867559786017358495766),(651,4908922549543368172693783256186894),(654,972895729227022419),(655,32342123342433154566053902),(657,1425423),(662,981863892194385942),(664,576510784042360857),(665,157233853964305),(666,17833316235449543199735822),(669,563013732679901244),(672,96768365953161),(676,4722830383870988599310),(678,9298262511619103187123),(679,9298276039463032750258),(681,25577717216070220029365154163137664180975942377482),(682,1116971881083052113),(685,1288129559455301646),(687,136900943093920),(688,1292589723743240239),(691,1504264404861640721),(692,127001176711185),(697,3732416491816081467434044198608913),(702,183623811121199),(703,4722830383871055749137),(704,157236001693710),(706,16711606321),(707,576519582752784426),(708,13356005721448725102683),(709,2974031),(710,1080974971713224731),(714,3539072),(718,1837539574789636208),(719,14351864145614343323654),(720,252231818252861462),(721,14499438098204019736582),(722,1292565532004139034),(723,128451098641342737766514699),(724,14942159955973048975366),(725,15089733908562725388294),(726,15089887040847405711394),(727,3449143),(728,3481969),(729,1771099121151069306894),(730,3547451),(731,15532703475857474396182),(732,126033542186047456325828627),(733,14315123789751604543522),(734,14499591230488700059682),(736,3481873),(737,1914086472320417806),(738,1117024664687747178),(739,14647165183078376472610),(740,14794739135668052885538),(743,3449113),(744,4783645972654636619433760449874160146444328970),(746,3416349),(747,1117024663614005338),(748,2029353540382831616014),(752,8590147598),(753,16711606432),(754,14499591248083033849922),(755,1801510777770672240),(756,1819525176280154224),(757,3187043),(758,7896026149469550739470),(759,1139547611231617208),(760,1053959968669909081),(762,1035945570160394329),(763,76473708765688922161709228),(764,1117024664419311718),(767,3383599),(770,1121515066753458342),(772,216198623455789073),(773,252231818252861465),(774,12618090910408166268950),(775,1139543212446843053),(777,1010267275345448851108805279782),(778,31131906138138427236147242),(781,1288079524898250777),(783,806214706070511642),(784,284758551601710761349782781978),(787,972895725602603025),(789,72544183090859548814827578),(790,131957100691503),(791,616566683599771424286001520790),(792,14647165200672710262850),(793,3318109),(794,1089970077414260850),(795,73148646149317537614151818),(796,15052993570294320398402),(798,15053002578592818323462),(799,481935743770664977),(800,4722911480553876947000),(801,202865264640014),(802,1558314196654506013),(804,4868357726706999575875812679983118),(805,3514703),(807,3187027),(809,9335169527061635563664),(810,1080944184179867760),(811,1925166),(812,1504258905759424519),(813,9298276039463033012434),(815,8486322008206566809616),(817,8929210537655790026898),(818,8633918497494803005611),(819,1121529362820833482),(820,3514715),(821,14362534027),(823,810742502202245148),(824,1089950282311655439),(825,1094477525533655194),(826,1950089428668301334),(827,40686628061198),(830,8590114833),(831,19193348113),(834,972895731106365619),(837,38690090808156164995727385),(838,32644945066125572801159182),(839,3481963),(840,8966158069546815512711),(842,157233854144537),(843,94909679945351480543248443),(845,157236270161967),(846,1116992769119412278),(848,1288161447038025775),(849,563012083009781840),(850,73146801299246691850002546),(851,51509613241051774149857492653679403030),(852,3416435),(853,3449203),(854,563008783400542222),(856,16174653597),(858,842269349062525062),(859,1286201),(861,1540297598853333017),(862,8855473083357954695207),(864,563016481593065532),(865,833196170988953614),(866,102264245534735),(867,837769598262837394),(868,1310777),(869,8929278094399113953484),(870,2170465435547780508135207559380998),(871,1139547609419415733),(872,98968060395688),(873,100953940049993600305070094),(874,508965587872096273),(875,8006855317920656318642),(878,100953792421997815033102350),(892,98967590600728),(906,16980517069),(918,38689795660229544629288977),(919,8486488680986473832648),(921,819735405792378934),(922,252231818856939545),(923,837768498281513018),(925,963869287847886934),(927,981883686357368922),(929,16980312269),(930,50180385245266858240042181398203031566),(931,157234122432529),(933,252231819058159630),(935,19193315345),(937,16980533429),(939,1135006073687965820),(941,563008783400542225),(944,76473745663680668939722921),(945,9335174031206992150696),(946,10588940061697862934542),(947,9150652531333597339848),(950,3209999211993493815325),(951,2535600816102142132265419658395682),(973,842273747645841542),(1017,1094495120471548102),(1018,4243142982560129671197),(1019,183631797157935),(1020,119311240405195),(1021,9150638968851158327395),(1022,3383583),(1023,16174653600),(1024,157236270161942),(1025,12550815771),(1026,3449209),(1027,247615514018863101733507317766),(1028,1035947773545725979),(1029,3383424),(1030,282280555275775397087943393298),(1031,576527280542253112),(1032,3481959),(1034,43985431379982),(1035,544999334170386520),(1036,111230510033572262423887920),(1037,82209907541635740163252238),(1038,3547423),(1039,70374851567630),(1040,11142297321521979711530),(1041,12550619179),(1042,1892398),(1044,3506304),(1045,2351232),(1046,211692274780913678),(1047,1360182748199043086),(1048,11142315338119512449038),(1049,1094477525801844870),(1050,12322934004626560786446),(1051,43985162911761),(1052,118211527385238),(1053,126457864577158),(1054,20334198798),(1056,139104395927767),(1057,14698152090),(1059,3481935),(1060,1089973926577488042),(1061,132503433453728),(1062,120410616758286),(1063,4243016880121228501006),(1064,972836349491232782),(1065,3416379),(1066,2580767),(1067,1134987379708313724),(1068,43985162944529),(1069,12618090910408099020822),(1070,3440768),(1071,16979959968),(1072,3481903),(1073,1914056233065955342),(1074,13355929156955450859567),(1075,10588949044705714552854),(1076,1288149352678916118),(1077,3449175),(1078,702640715297415192),(1079,396364600662245398),(1080,981884781506158646),(1081,1292563883072307222),(1082,616568194867789439816921628840),(1083,1400667868462891030),(1084,9187559540726467076264),(1085,70371965788198),(1086,3547439),(1087,2810191),(1089,576524531696025650),(1090,3514655),(1091,9187573042176412975271),(1092,11437823592292419944470),(1094,3800425643781877055505),(1095,14315123807345938333762),(1096,102816686686381),(1097,102816283844747),(1098,133603213615274),(1099,1121529364296949929),(1100,16174743727),(1102,3948013103322346209294),(1103,3416411),(1105,1135004421198839854),(1106,136905507012789),(1107,76473745411448850015985837),(1108,138554572283928),(1109,136904768676024),(1111,396364600662237198),(1112,14942272563556993163270),(1113,7896026145071303049230),(1114,26391433527318),(1115,819754099772031030),(1116,216198623187353614),(1117,599232499111769452597506064552),(1118,1035930179346415643),(1119,1089987120515678387),(1120,8590114830),(1121,102816619602090),(1122,9335142475223610605741),(1124,136351858475181),(1126,12550750259),(1127,12549775403),(1128,133605831155925),(1129,102816753819802),(1130,3122240455364105195389349438561857214248787978),(1131,9335106446426121814187),(1132,1540287703315832914),(1134,9150639005139001606187),(1136,13208332681419566800943),(1139,6125886919503658430242193880244238),(1140,1117027414004408500),(1142,11585073225236054728730),(1143,16711778464),(1144,3416427),(1145,1103514963975757970),(1147,2072685),(1148,14161502355),(1150,1035946125889290374),(1152,3449191),(1153,972895731106144403),(1154,14564384972),(1155,972895731240755350),(1156,16711885004),(1158,1090000315997306989),(1159,14362787863),(1160,9298194958721318092888),(1161,14698496147),(1163,9298194958721318092921),(1164,8855473062466562695215),(1165,16174546990),(1166,1117027412326662344),(1167,2028404386284037923462673126735878),(1168,1116994424628740273),(1169,136351657132192),(1170,16174973137),(1171,136353804820640),(1172,12282306720),(1173,1646752),(1174,13758603409),(1175,139104933011692),(1177,1094495120471548054),(1178,1035946675981140168),(1179,118211594494102),(1180,819750799357165583),(1182,1094498968359362743),(1183,481935743770640398),(1184,1679505),(1185,563016481593032760),(1187,29058318350),(1188,84629271881429188815798289),(1189,43985431379985),(1190,1292566082363932698),(1191,128657559011532),(1192,252231819058135054),(1193,4722911482202137485337),(1194,131955892592797),(1196,11611144337),(1197,62127373238289),(1198,133603213394067),(1199,3473536),(1200,2744448),(1202,134702725243050),(1203,157234122432534),(1204,8590319642),(1207,16979992749),(1208,8590147606),(1212,70374851567638),(1214,1396163716999209010),(1215,576517383058546710),(1216,8486331036855090659496),(1218,16174973088),(1219,133603213631642),(1222,1080994218401956011),(1224,16174997664),(1225,16980582643),(1226,16174620832),(1228,3514711),(1229,1121523865061089449),(1230,12550750355),(1231,16711868624),(1232,391843957598208026),(1233,15906570445),(1234,130306625142984),(1235,1121529912576630989),(1237,1441849),(1241,136901479940246),(1243,11585037213481465954351),(1245,157236269916174),(1247,1103514961828012178),(1248,129207314825421),(1249,1769629),(1251,2213875024314650247182),(1252,98416425255046),(1253,118761685827607),(1254,544983389170769934),(1257,8590147601),(1258,16711606448),(1260,1094498968963571893),(1261,1040432681274695830),(1262,14698102859),(1265,32644945066119525420056590),(1266,16980582613),(1267,1035947767103152199),(1270,1292601818639646749),(1273,114852675792886373922201692),(1274,8929206035155875692742),(1275,16174547089),(1276,1139544311555875029),(1279,828762948831117480),(1280,11745337489),(1281,132503500488849),(1283,1139544310549012634),(1284,16980517037),(1285,1089991520709935306),(1287,1666447868389384242),(1289,16980467885),(1291,16980582581),(1292,1089973926376145066),(1293,8929291613992276902068),(1295,2089335797133173826439968242941962),(1297,8855274904080005603375),(1300,1139543209024053425),(1301,163425616307353245215308726278),(1302,16174743725),(1305,16980222125),(1306,170158963913317241869693041469126936248326),(1309,16616688715103144019930474951534026758),(1311,139104597401805),(1312,62127104802833),(1313,70372435369998),(1314,1504258906229702670),(1315,13577380161131920097297),(1316,8590319638),(1317,70372435550233),(1318,4722830383871055749134),(1319,463919145969459214),(1320,8486321977422925709326),(1321,136901614207111),(1322,1080966175620202523),(1323,391843957598208014),(1324,100954161410866409458188302),(1325,120410617774255),(1327,810746351097077906),(1329,139104865640627),(1330,102816753819818),(1331,134156727500975),(1332,136123913954110099019494177768791812939782),(1333,968389380350853254),(1334,157236001693713),(1336,1504261105521393678),(1338,136351657099437),(1339,130306692276427),(1340,8929066406522781909138),(1343,139104597450929),(1344,1974499),(1345,8486321992267675230262),(1346,842274847292006575),(1347,16980058293),(1348,102816485294240),(1351,972895731106365586),(1352,9187577558973266985127),(1353,5111783787408652625982233968566452),(1356,74962293209714411527602344),(1357,16711549097),(1358,16175005908),(1359,101166680899729),(1361,13355929156955920621615),(1362,31133049948863736691679246),(1364,136904768684215),(1365,100616656650385),(1368,134704335896755),(1370,131955691233424),(1371,1135035757280059467),(1373,9187451444436852465814),(1374,1049465171511795922),(1375,12349464749),(1376,8929061902373466046630),(1377,1121524962492252266),(1378,102265051635847),(1379,91277773661069779199713294),(1381,1085467577835462710),(1382,837769596718465051),(1383,118211460300960),(1385,102266795671575),(1386,1002761658176755697778466242579),(1387,13208386729564038815782),(1388,12282405040),(1389,136905573892279),(1390,1612345848116207654),(1392,75264635363083714307678375),(1395,10035389090457605701639),(1397,9298280542513306984598),(1400,1116991675178483832),(1403,1630361895557619754),(1405,1292591923034980366),(1407,56524108186546687029100686),(1409,12550594707),(1410,1053945129088696492),(1411,1053945129424298158),(1412,16174735529),(1415,1507473),(1416,1000293334364073782189368819741),(1417,73450729886136926427553966),(1419,463045494264190460142392926347),(1421,842273747646120104),(1422,98967590600871),(1423,810742502202335366),(1424,1135041812513841332),(1425,1089950282312196177),(1427,9150566931049000927325),(1428,842273747780362407),(1429,2332722233172369314840953806209030),(1430,9150404784419448447030),(1432,16711540905),(1433,108203325485551235583762502),(1434,9187451429043555442858),(1435,113643749955257346237980728),(1436,6715403041492127555638),(1437,3166841946425577600608726120151796729356886022),(1438,1099011914909573335),(1439,1094495120471548039),(1440,15089733908563463725062),(1441,1010189298486272970121208676377),(1443,15680295474736128458800),(1444,842273747646161041),(1446,1094477526137757831),(1447,1121515614361501830),(1448,103367622207080622914215958),(1450,1040432681274720431),(1451,103371644061172647422779414),(1453,9298280542513306992820),(1454,1135044011537260713),(1455,11437499272096421175318),(1456,1053941280395296874),(1457,102816082665619),(1458,98967590625448),(1460,119857236893723),(1461,1288149350664855566),(1463,16980517041),(1464,16980582641),(1465,3039519),(1466,1139547611231748280),(1467,1974318),(1468,14361747479),(1469,8633913996085943459883),(1470,126450682748951),(1471,1035858154019414039),(1472,100953939833753197487767566),(1474,810742502202146832),(1475,1035926881885814886),(1476,1035894441594265655),(1477,3800277003555106373646),(1481,9150620988537844391975),(1482,3948013091778749390865),(1483,133605361377434),(1485,183623408468015),(1486,1504258906229653551),(1487,1396163716999208998),(1488,1288061932712206361),(1489,1139544311555645621),(1490,26391433494550),(1492,19193520150),(1494,100953940049925980071526414),(1498,1433745),(1499,1094477526070567051),(1501,563012083009323025),(1503,157233317101585),(1505,563012083009314833),(1506,1914089222441812010),(1508,102816686645402),(1509,14351864159359312551942),(1510,1121530463808970936),(1512,10134487054),(1513,963872585308356635),(1515,166038134448170),(1516,6715006686787539238926),(1519,16174669984),(1520,14698127514),(1521,157236001628185),(1523,1507485),(1525,136905506881717),(1526,14351864157160289263626),(1528,16980025520),(1529,70372703838225),(1531,1932076679426187289),(1532,891425031574052344718489354278),(1533,4125806661722910743014263376384913609589063714),(1534,247607957310063223079140941863),(1536,1080943082922696719),(1537,1116971880478531599),(1539,9335169524304802873450),(1540,599233708074473546525510582444),(1541,1080983767806246939),(1542,70374851321870),(1543,75264524637584925044097192),(1546,8966158054153451397289),(1548,119857237680263),(1549,134702188298408),(1550,837769592356388891),(1551,4496506894),(1553,623997043402050974995499638963),(1554,133603213615258),(1555,1035913682041233436),(1556,1080962878159519856),(1557,539769061058762446553242501160),(1558,594245071879327059109264850984),(1561,108203104088588605979025455),(1562,594281947880267333963476230187),(1563,157234122432526),(1564,1053910490579599466),(1567,7626800101776696917023053826572344),(1569,8855491099955487432747),(1571,1080963428250927248),(1573,837755302261776400),(1575,981887535050621074),(1582,1117012566838542363),(1586,1139547609419407541),(1587,102816418201768),(1590,1288077325338091537),(1599,9298276039463033053394),(1602,11611119761),(1606,12349415591),(1608,9298212957725321977899),(1610,1035929081647349934),(1612,842274297670369430),(1614,1414180314800414770),(1615,16979959979),(1617,8855504605810728960144),(1618,1504317181419773966),(1619,981886983817609243),(1620,9187559513235387695248),(1624,15503065112),(1626,216198623455821838),(1628,4612231017211802476632),(1631,139104463233197),(1632,131955691249808),(1633,16980533461),(1636,130304208887976),(1637,1080964528030990480),(1638,1053939631262097546),(1639,12282405024),(1645,981870489264152590),(1646,8929210539305191768224)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2541302 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f0412aca630831 0x1da4621833d058a 0x5ec27184e70fbe 0x117427d81b9066a) (w 0x5ee05e81ab0966 0x2f40bd804101d9 0x11741b884fb01c2 0x2f6259870d028a)) (q (w 0x38605983c30241 0x22bc1a78319081a 0xfb448480c107ba 0x17a44cf84310f66) (w 0xdc43e687a30ae2 0x14c05e85510e1a 0x176c2ea81470dda 0x3d409d85dd10d6))) (q (q (w 0x12cc22e81450e4a 0xc40cb808081db 0xb640598c2d097e 0x1e8c092812105ae) (w 0x1da2040c7cd0e92 0x1f7c52c81b509ce 0x20421387c11382 0x22bc1a7838d0632)) (q (w 0xfb448480c107ba 0xdc44cf84310f66 0x14c2ed80430baa 0x17042ee886b0b9e) (w 0x3d409d85df108e 0x2f438680ed0fd6 0x1c9422e81470dda 0xb82040c4b3028a)))) (q (q (q (w 0xc6445740ed988e 0x1f4070417b8642 0x2cc1f880e907ba 0x3040bd8375081a) (w 0x1e8c2f4899f0f66 0x51c37683710f9a 0x154438681450e4a 0x173c2ed85d5017a)) (q (w 0x117409d85dd10d6 0x30407441b98966 0x267c21887b307da 0x3041f880e884f7) (w 0x48403e827a8537 0x1bb41b884290166 0x1c340a28725028e 0x17742e785db0baa))) (q (q (w 0x1eca16bc45d0276 0x2f41b882d9933e 0x4842bd811e8633 0x167c057827b00fa) (w 0x223c33b8319060a 0xdc43e687490f46 0x51439281470dda 0x176c2ea80810e1a)) (q (w 0x117409d85dd0b9e 0x12cc05e81b905ae 0xdc40bd82d88103 0x6e41ba80808373) (w 0x1c340a386ed08ba 0x1bb2040c0bd0966 0x49a0dcc14706ea 0x1fc03e806b146a))))) (q (q (q (q (w 0x10a4059829b0062 0x167431c87df0ed2 0x29645a084e309ce 0x173c423836f060a) (w 0x176c2ee85df0baa 0x1e8c060817b027a 0x51c37687cd0e92 0x1c9407985510e1a)) (q (w 0x20422e80bd0372 0xdc416c84b3028a 0x5142c6407f817a 0x20603f83350966) (w 0xd9416c84bd00c5 0x1fc05e870d06e2 0x1f4074407f8102 0x20605980e10782))) (q (q (w 0x1952059c185047d 0x2bfa085c1090216 0x12408e81bd041e 0x6140598b630caa) (w 0x224c1508150824f 0x5fc0938b1b1852 0x49e14480b38166 0x8f452f8b170591)) (q (w 0x71400580b30516 0x95460c4127824e 0x134c0ef82c9069a 0x16442728c29028a) (w 0x13ec17082a505ca 0x297c09386550056 0x2cc4d9823d048e 0x54654385f6824f)))) (q (q (q (w 0x2ce05981270515 0x49e15082a51851 0x9f409381bd0589 0x1e4a059c11d0166) (w 0xb8208ec7c1020a 0x8cc08b4127855e 0x1b6414b86f0822f 0x6e64f6861a82f7)) (q (w 0x2e8412ac85506a5 0x12743d0427b8466 0x1fb214dc2eb05de 0x165c3f382d787e6) (w 0x190c27c42d98b32 0xc8626e87e68633 0xd4608788f90839 0xb1c66689d504a5))) (q (q (w 0x99c31a43bf8592 0xf8e17282e30346 0x1cfa213c1470ddd 0x22e222bc2a50542) (w 0xccc611445d80ca 0x9245ad849105ea 0x225c60744bd847a 0x130632487c0897f)) (q (w 0x2c841dc83cd0ad9 0x130e52f82e08773 0xb241df84a90b21 0x78c25384d6877f) (w 0x13662c8841906ba 0x1bca27cc27d05c1 0x165228cc7eb12b6 0xbf41c845258b32)))))) (q (q (q (q (q (w 0x1f7c43783dd036a 0x1f9c3e687b30f46 0x4e42ee886b0296 0x1ac40e85190a4a) (w 0xd3c21883ed0272 0x10644a7833506b6 0x2f2427180f100e6 0xee42088009097a)) (q (w 0x34c28080130172 0x91c11e84c30036 0x2d2410082490f36 0x13621adc4f904fa) (w 0x91c1ad858f11e6 0x1e6c06982490a02 0x2f24004435b89f2 0xd6c08a83bf0822))) (q (q (w 0x130c27c85e3028a 0x1e6c11e82470492 0x50c477400984fa 0xc0c42d435b925a) (w 0x138424284be8723 0x8f413e824916e2 0x14088823e8773 0xf3c1dd423f8012)) (q (w 0xeec2738abc8777 0x8fc200856d0ade 0x1406b827d0492 0x8fe00d82470012) (w 0x1fda1dfc99f01ad 0x35c4cf83e506e2 0x2e45d485df108e 0x145a7856d1642)))) (q (q (q (w 0x91c11e8009047e 0xefa11fc27d0492 0x140e4898d06be 0x2411f85910772) (w 0x100c4d243b9848e 0x4441dd80d70802 0x16442a183b90592 0x1412382490b1e)) (q (w 0x2611f827d0012 0x205211fc885186d 0xa9c4ff4247867a 0x6743b08ac084fb) (w 0x2e430f82848773 0x1c9403984c08777 0xaa460a43bf8fd6 0x12161bd836c8553))) (q (q (w 0x51c25fc21305cd 0x130e484856e8983 0xa1455f817f1635 0x9544b344d98512) (w 0x324430486f284ab 0xac2008aba89f3 0x1bd4636871c8a03 0x5142f145258db6)) (q (w 0x256466786d08af7 0x2bc22c6c1471556 0x27522e6cc290b36 0xa946464611842e) (w 0x6c46e82608c3f 0xf141668c9c8c47 0x95231cc6a910a6 0x22c14482270172))))) (q (q (q (q (w 0xe1c0454643854e 0x9061208beb114a 0xe1e57885970ead 0x1fba292cc370a49) (w 0x1494095464985b2 0x3dc1e346b9827a 0x1b945ca87b0878f 0xeee1dd89708e2f)) (q (w 0x325458984110979 0x2c7a208c2a713aa 0xa0c0bf81851652 0xa9c55f84d90012) (w 0x22c0048288830b 0x2baa26cc2a7097b 0x1d7e153822108d2 0x2ac225846d03e9))) (q (q (w 0x1c581828b130e 0x123c43a41f58492 0x253c1e786ca8493 0x241454e446d8e2a) (w 0x263428184d6891f 0xf4406f8cdc8ec3 0x10823b4c433086a 0xac461a4421800e)) (q (w 0xd0e0b383428eeb 0x92229ac0f70a69 0x30411d4249890e 0x121e2cd84ee8477) (w 0x154a04cc2ed0131 0xef427d42ed889e 0x13be2cd8640877b 0x30fa132c2a304c9)))) (q (q (q (w 0x34415c42a38b8a 0x4b6082812c8573 0x22422a9c4730d15 0x29dc20f46419192) (w 0x11b42c7468b8b22 0x123e1d2848e88db 0x11b638a894f08da 0x1e6e61b80f71299)) (q (w 0x1ebe0a38597122d 0xc0c198839b115d 0xe34310439b80ce 0x3bc324822701ee) (w 0x27644c0879711ba 0x1ca457882a1160e 0x13843db8421028a 0xe6c26e840f0fc6))) (q (q (w 0x1c440a386f10fb6 0x134401584fb09be 0x24141ff8b090926 0x1f6c1cd87b70862) (w 0x137c38881470de2 0x1cba210c02b09f6 0x10844928385085e 0x137c3ed839b0f6e)) (q (w 0x1bc4015871109f6 0xcc43ed4421828e 0x1bc41b889910f6e 0x108438884350712) (w 0x13ec26f802b09f6 0x20c445144218056 0x137c27d46218402 0x1cbc3d747f78056))))))) (q (q (q (q (q (q (w 0x1cbe54e843305ea 0xb4c551843d0c91 0xffc54c835d0962 0x1ebc2178b09120a) (w 0x13ec3fb872f0fba 0xac21085970f32 0x10d465287b89027 0x1a3c31088131322)) (q (w 0x13ec2758861108e 0x165c3cc87f70fba 0x1c4a310c02b0842 0x10d43dc83710662) (w 0x51404948139322 0x204c1c486f2904f 0x18845bb4813886a 0x1cac07b813b0bbe))) (q (q (w 0x1bcc0338799028a 0x1fdc3ee8813028e 0xac210859709f6 0x188426e87e48c43) (w 0xac27d84210b2e 0x2c1c26883868c43 0x138426e8b090926 0x1ebc217890507fe)) (q (w 0x1f7439786211026 0x13ec21085970fee 0x14fc5b244218056 0x2c6c24788f3058a) (w 0x282458484cd06c6 0x37408785910b1e 0x110c4a743638842 0x33245098a33058a)))) (q (q (q (w 0x16442c7802b0b9a 0x198a249c3630842 0x230c29f84ab02a6 0x332c11e8b290a8e) (w 0x194a0a9c5910b1e 0x124c152815d169a 0x444087836302a6 0x163a0a9c42101ba)) (q (w 0x33040b2823d8a96 0x10840a9814501de 0x298c1424363828e 0x54c0a280ef054a) (w 0xa0a249c421028e 0x124c06b802714c6 0x10840778363075a 0xa940a38153028a))) (q (q (w 0x35c152830c81af 0x28c054828486c7 0x35c1b18493883a 0x155405e40d7854a) (w 0x124e186849286c7 0x164426584d30699 0x244c24982a1001e 0x124e06b84210016)) (q (w 0x166c39480f70f2d 0x166c37644ab94aa 0xacc3db44d18de2 0x6c27385f90606) (w 0x19ac145816b04da 0x163c221854b075a 0x54c210802b0542 0xfe2145c1471982))))) (q (q (q (q (w 0x110c13f89a30dae 0x163c20785cd09ae 0x166c31184e7157e 0xa0a159c4210056) (w 0x8f456c837f03b6 0x1fa435d87b3075a 0x76e1c684210e1a 0xa2c0ed82b30b21)) (q (w 0x21640778cc101ae 0x21842ee886b00ce 0x107c089867f0bbe 0xd8c268894b066a) (w 0x54c210802b0956 0x35e2498145028e 0xeb42728ccb0a95 0x330421087b70b1e))) (q (q (w 0xa841d68652847b 0x8f42cd81db0f66 0x35c27185f90606 0x17742ef886b10c2) (w 0x134442c867f00ce 0x124c0778cc10956 0x514210802b06c6 0x253a06bc14702a6)) (q (w 0xe6c3db41db8e2a 0x35c26e846c847b 0x8f43ed428b8842 0x1c2211ec7110de2) (w 0xace35d83db0606 0x8f41598b090e75 0x1cc35c85dd10d6 0xfb420483330c1e)))) (q (q (q (w 0x138454e89250036 0xa2c13f8499075a 0x137420781db071a 0x51c0a980d709be) (w 0x253a06bc421028a 0x26141c083cd09ba 0x24a42e64153886a 0x217c2198ccf02a6)) (q (w 0x35e06b84210056 0x1f8a0edc4df0f5d 0x1bc43e28b270c7e 0x1f1a11ec7f10e52) (w 0x103213fc7c50b2e 0x1f72145c4250846 0xd42cf830709be 0xfac06980d110ae))) (q (q (w 0x105c447838d073a 0x108c44f837905f6 0x176c4a58677084a 0x3e44dd833d127e) (w 0x1f4c39586f30fca 0x8f42cb87a90eaa 0x13ec0a3814509ba 0xd606b802b04fe)) (q (w 0x47c49e82d10f31 0x115403e815b081e 0xc2c4a480e90532 0x405d8091065e) (w 0xe34406863b0ca2 0x105c2f282f10516 0x175444f85cf06f2 0x19dc212842307da)))))) (q (q (q (q (q (w 0x21442ed85dd1296 0x3e44dd833d127e 0x1c4c39586f30fca 0x165c3d487550fa6) (w 0xd432484dd047a 0x9fc27d8147028a 0x61ea80d70056 0xd637985970de1)) (q (w 0x5142cb84dd0479 0x51c01580d709f6 0x1f40ed87f080fb 0x13ec01a80670002) (w 0x1e3a000c1470056 0x23c442987d5025a 0x1f62ef88610bb6 0xcf438585f100c5))) (q (q (w 0x1ec2031cb9d0606 0x1f40318789136e 0x149c49e801b044e 0x9a454084e109be) (w 0x211c2ed885301f2 0xa1a031c9bb0bbe 0x1c3c1fa80c109be 0x21ac1c680630f6a)) (q (w 0x1c2a031c9bb0bba 0x105c19e87b1139a 0x26ec2ed889f00c6 0x137c613406381f2) (w 0x1c7437a83f5115e 0x22bc26f89e680fb 0x18c3d5870507ea 0x75c1ab406380fa)))) (q (q (q (w 0x1a640b484a3093a 0xdd4040840d0cf2 0x244090407d9296 0x19b42cf8055085a) (w 0x1cf4318888f1856 0x28ea040c7bb0f3a 0xa6404080e10726 0x1f41a0833911aa)) (q (w 0x1eec3ce873d0b36 0x1f61fa80c11292 0x3c45b489870f15 0x175447885cf00fa) (w 0xc0c18285db0bba 0x2734457813d05fa 0x1efc3e183f50182 0x1eac382871f0dce))) (q (q (w 0x15c40a3814501ae 0x35c031407d8002 0x30444e4063828a 0x1c943d980bd0fbe) (w 0x51403e80630e1a 0x30402740638b36 0x1c343e6874907ea 0x51c26e859b09a2)) (q (w 0x51c26e836280fb 0x1f0203ec07d0103 0x18c1b3807d09ba 0x2a72031c59b01ae) (w 0x1f0c54089f91082 0x24600080d70f82 0x2142068c5910001 0x1c9c07c80d3920a))))) (q (q (q (q (w 0x13340e040e18fc2 0x18c00080d101d3 0x2a7427980e081a3 0x3441c2842f0702) (w 0x18c2cd8091028a 0x2f412387de81a3 0x35c06880bd9816 0x166c0318091028a)) (q (w 0x56c0d6853481a3 0x16e4230822d02de 0x201c33c80af0882 0xe3420984230516) (w 0xcdc4e583e505da 0x240424a889f067e 0xbfc18387930b9e 0x12b42ed85dd05f6))) (q (q (w 0x1f9c33f881510b2 0x1c943d187cd0e92 0x6c2688c0b0e1a 0x138c27284dd0bf2) (w 0x24406884970102 0x51c0a280d700c6 0x1e4a031c59b0002 0x16e41138237189e)) (q (w 0x108c40380bb015e 0xae417f8087082a 0x211c27285f90cb2 0x176c2ef84e3113e) (w 0x19fc40a88590f66 0x1c943e6874900fa 0x175c2688c0b0e1a 0x166c0a3814501ae)))) (q (q (q (w 0x1f626e808100c6 0x1cfc337823b0df1 0x1b4c36e40818e76 0x260451482e0810f) (w 0x41406940919176 0xa8422b8b610e6e 0x1c5465f80d70122 0x24600084df09c2)) (q (w 0xae40488b1b189d 0x32fc0a280d709c2 0x1eaa048c4df0002 0x2e428b8b570e2e) (w 0xdfc218828107da 0x7c4043816b06e2 0x177c4358861108e 0x6c58386b90bba))) (q (q (w 0xa8456c88990402 0x137c58480910102 0x51c0a280d7197e 0x1f4031850b0002) (w 0x18c05e85d680c7 0x51406b859b00fa 0x116c25884f680c7 0x138c0f885910bf2)) (q (w 0x1f610082110036 0x40a38a130449 0x16c4170807d09ca 0xd8c4dd85df10c2) (w 0x1b542e280f91482 0x1bc406b87c50fd2 0x5140318729028e 0x284c578407d8002)))))))) (q (q (q (q (q (q (q (w 0x171403e82a1054a 0x35c3e287e90daa 0x18c39481470de2 0xa2a03ec001028a) (w 0xcf449f894b06f2 0x13743f1408181f2 0x1f427585e90102 0x1f4439486f10f8a)) (q (w 0x51406b80630f4e 0xac0008571028e 0xac27084d08003 0x403980670dbe) (w 0x19c5c24001828e 0x1f600089f680c7 0x2063cb85970f31 0x2d82043c0010ffd))) (q (q (w 0x319c39b84dd02be 0x35c6678b850e7e 0x21c48d807d1096 0x166c392407d8002) (w 0x217c2e640878e52 0x333c17282e30346 0x403e802b09f6 0x1e4c2cd87968003)) (q (w 0x1bcc1bd83308057 0x1f62cc81470e26 0xb84048cca30b21 0xb8c03e8611157e) (w 0x2f600082a702c6 0x15bc5c281a51535 0x1b6445783ed18ca 0x51c00082a706f6)))) (q (q (q (w 0x67406d822481a3 0x12f41708c990302 0x2e12069c001054e 0x413286f90662) (w 0xa9c1dc40d788aa 0xf7a06dc1650002 0x2b0405c85ef07da 0x38600082a70512)) (q (w 0x118c00d84f103e1 0x594070816b02fe 0x21ac48080d301ae 0x2914326864710fa) (w 0xc0c1ea814701a2 0x6740fc822481a3 0x415384bd05c2 0x406885e281af))) (q (q (w 0x34403e85e281a3 0x203ec001017a 0xfc407540bd8bc6 0x2bc30e840d053a) (w 0x15c51d85bd02b6 0x13e400d40e180aa 0x2d7427382a909c6 0xc407082570eae)) (q (w 0xc1417e80850106 0x177c1b085cf0b82 0x4f41bd85690bba 0x2f40a386f30182) (w 0x1d543e987dd0e26 0x42a882690f52 0x1ef2090c07d0b32 0xfb4244804f083e))))) (q (q (q (q (w 0x19ac2f78b750226 0xa2456086d10496 0xf5400082a70116 0x57e0bf801a825b) (w 0x5be0b58b1d03e2 0xcd420f8bad0f79 0x28fc374837b06d6 0x2dd40898adb0912)) (q (w 0x1b44125866b0a6e 0x5bc04582891582 0x34c2ef8861108e 0xf5400082a7027a) (w 0x12245ba832c82df 0x57a0bfc001054e 0xcd40b7812d0416 0x1c241bd895b0182))) (q (q (w 0x1ba43e488bd0e82 0x4b61ea80d302fe 0x4b40afc27d0001 0x139c665412d828e) (w 0x4b40b28265028e 0x5fc06d412d8002 0xb9c667815f01b7 0x48409685e282df)) (q (w 0x48603e811b0002 0x5ac078883d03e1 0x415384bd0592 0x181c44286b882ff) (w 0x5fc560816b03e2 0x328c10081dd125e 0x184455f82e10036 0x58c0b383d50236)))) (q (q (q (w 0x48600082a70242 0x9642d58b4301d5 0x3dc16682bb045a 0x20ba058c0b10182) (w 0x1e6425e84e702d6 0x15c02980e10162 0x218404280830062 0xbf442985cf0b82)) (q (w 0x176c2ee85df060a 0xdec2b4813d06c2 0x51c38986f30182 0x1ea43aa87d30fba) (w 0x9a403e82e30242 0x166400082a70aa2 0x34c4b782e080a7 0x1f600082a70f72))) (q (q (w 0x224423480090c5d 0x1f420080d70ade 0x415384bd028e 0x11a445d40098b32) (w 0x694560815f157e 0x10042b78c650bde 0x239a03ec001054e 0x2afc0f1801b125e)) (q (w 0x80400082a702ce 0x16b422a863c8163 0x36c39d825704ca 0xc7c01880550162) (w 0x21840428083002a 0xdec52085df0b82 0x1c0c3728bd3186e 0x1f43c487ad0e72)))))) (q (q (q (q (q (w 0x46c02980090402 0x200ac1470002 0x544ea40d393aa 0x7e400d40158002) (w 0x5ac170820103e2 0xbec1f28ab10506 0x177c063885910c2 0x209c20080f706f6)) (q (w 0x543dc86f30f32 0x41538009028e 0x5605e80530b32 0x41538abf0a45) (w 0x35e06d80d280a7 0x2d52070c14706f9 0x18c00d826506fe 0xa9c0a380d700e6))) (q (q (w 0x38402980638002 0x4153816e81d7 0x407585e28243 0x2d3c36740eb8b32) (w 0x32640c08c671606 0x3841708053033a 0x5407584bd0bc6 0x5600082a70b32)) (q (w 0x1722029c23f0c0d 0x20c12b803100aa 0x2c4100815f010a 0x35c00082a705c2) (w 0x1bb42ef85c110c2 0x5642f3807f0e1a 0x1f340008551028e 0x541d085710e92)))) (q (q (q (w 0x4f4028813a8063 0x1e8c2a8859d0e1a 0x181c44285710e92 0x5ac059801b03e2) (w 0x80400a83a1097a 0x4153803105c2 0xa144c3875e8063 0x4ec25e80b901e2)) (q (w 0x41538159027a 0x1460a386ed00ce 0x5ac00d858503e1 0x415384bd0166) (w 0x13c20d87c080ab 0x2d3c3d980a3061a 0x415383ed0802 0x51c37687490f9a))) (q (q (w 0x1964534404f8172 0x8043eb80850106 0x19241708187046e 0x57c12b88871952) (w 0x1c343a487cd0f46 0x9c027861f0b82 0xd4c11382850c86 0x214c43080550f26)) (q (w 0xcd415387eb0bb6 0x1442ef884706d6 0x1fc0a386ed00ce 0x13e00080150062) (w 0x2754100820f105d 0x1e4c321816b009e 0x1442ef886100aa 0x1fac0a386ed00ce))))) (q (q (q (q (w 0x178c00a80010062 0x166439240158002 0x2b8466540318e56 0x13e00082a70a8a) (w 0x266c06884010e39 0x57c0c181a10e42 0x13c36d80670002 0x166400a81450e56)) (q (w 0x1f2027c0bd028e 0x2e94060871d0012 0x2afc170801b0402 0x51437a872b009e) (w 0x5ac00a8001054e 0x2f423b8599017a 0x328c4974009802a 0x2afc3088ac105c2))) (q (q (w 0x1364153816702c6 0x139c132404f8002 0x4b202ac00102ca 0x1f441b871d0606) (w 0x484031837b01a6 0x13c2c687250db6 0x136404580150af6 0xa9c00482890172)) (q (w 0x15ec01840098002 0x2600080150012 0x5639082550fb9 0xb2a031c67d0dc9) (w 0x51c004806312fe 0x420083ed028a 0x19c2634063817a 0x274c36c407d8dca)))) (q (q (q (w 0x3bc03e8b690182 0x884548824b0a36 0x2e41428289044e 0x24153840100c6) (w 0x2f40a281470002 0x40d289d480c7 0x1c24060801480fb 0x1cc1ea85250ac2)) (q (w 0x89c22484af066a 0x83c00d84e90492 0x57c17081dd03c6 0x31c120807d0922) (w 0x51400082a70ade 0x5603180bd028e 0x204405c8add0471 0x257c142816b110a))) (q (q (w 0x2a4c13186051052 0x15bc23880c70012 0x51400a8001054e 0x140200ac063017a) (w 0x5145e9806397a2 0xeea03ec06713a6 0x1bcc07b80b185aa 0xa9c03e86db0167)) (q (w 0x2f40a38145002a 0x18a00ac0010012 0x1d943a740638012 0x19c031812b0f12) (w 0x51c00a86e30f1e 0x29540584015817a 0x18e39287930fd6 0x2400082a7002a))))))) (q (q (q (q (q (q (w 0x18a00ac0bd028a 0x5140008009054e 0x122c00d4063817a 0x30dc0b581870bbe) (w 0x1f603380010c86 0x1f4391809f1049 0x2fcc395407d828a 0x276a03ec14500fa)) (q (w 0x138c03e409f97a2 0x18c00a80bd0012 0x177c5a3879080fb 0x2aa420086b909c6) (w 0x2400d857308e2 0x1e641bd8145028e 0x415380630ad2 0x27c05e8067002a))) (q (q (w 0x4153807d00ce 0x1b8a00ac0150012 0xa9c00a86db0166 0x5140a380010012) (w 0x2edc5ad4015817a 0x2c1c008846902be 0x1bac35686e706a2 0x12f40c381890306)) (q (w 0x138c3798001054e 0x51c36d86df00e6 0x12f40c380bd028a 0x4600082a7002a) (w 0x32a42a6889102bd 0x60c2b58aa907a2 0x415384bd030e 0x1a7c523805080c7)))) (q (q (q (w 0x7c430385ff110a 0x11c4008816b0012 0x61c00d807300c6 0x41538015097a) (w 0x34c10080bd028e 0x40c284108023 0x22ea008c011002a 0x36c132815f157e)) (q (w 0x5600082a70192 0x6742a2896f02bd 0x34c00a84bd1522 0x560008011054e) (w 0x6740c381470121 0x415384bd0bc6 0x21ea00ac0150022 0x5ac00d82010012))) (q (q (w 0x13c2c682248013 0x36c00080090116 0x57a004c011002a 0x36c0048abf00aa) (w 0x4400082a7002a 0x20d2004c00113aa 0x3dc2d9401192c2 0x51c501401580e6)) (q (w 0x2f40b08000809f 0x14e423340018012 0x1c1405f87768013 0x2da44a68b6a80a3) (w 0x18e14b87c480ab 0x1f65b58ca70275 0x22e1d8824d0a4d 0x1f1a048c0f90e31))))) (q (q (q (q (w 0x162c1b5409f956e 0xe3432240b1893a 0x2f612e8b108167 0x31e3bd80c30e11) (w 0xf72064c0010075 0x149a063c8d9018e 0x10744e480a302ae 0xeb4014834b07ce)) (q (w 0x43442140d185a6 0x35e0fe82c881a7 0x24141c1838912a9 0xdb206dc92d159e) (w 0x2a92070c073158e 0x164a075c20b00e6 0x1b543be40ef896a 0x4863bf87190dc2))) (q (q (w 0x1342095c3031665 0x329a096c9590ffe 0x26ac5af415996d2 0x259a0afc5dd0b5e) (w 0x4491416f90ce 0x60660e877682ff 0x8920c1c20b0fd1 0x19c44e4185828e)) (q (w 0x6260b08030830f 0xa5c0cec0010e31 0xc240bc84648343 0x6860d086f48383) (w 0xb1c164824506e5 0x1e4421e878e83b7 0x7e6541877c83c7 0x6ea110c6890905)))) (q (q (q (w 0x2fb45d4422d8bfa 0x8ee63f80288473 0x22140a385330db5 0x1bd4219859b1052) (w 0x1ca40d0894307da 0x12e4627419d833a 0x8f627a89348343 0xff417c800907c9)) (q (w 0x8fe0178ae68013 0x20a06dc14301b5 0x177c0b98a3b0b82 0x2ea445c8293051e) (w 0x1c9c38780bf0e96 0x1f3c3d2874d028a 0x90603280010f02 0x43c083d31491))) (q (q (w 0x82c5918240848f 0x1bbc04782270ed6 0x1d2c14b82d68483 0x89c00087810e1e) (w 0x9043f386ef00ca 0x1b243a542418ed6 0x90438780010f02 0x89c3b586ef00ca)) (q (w 0x92654f86a48483 0x431a82ad1245 0x9040a3824912b2 0x2f340c242418486) (w 0x16bc13c81750fb2 0x43c0876b0bba 0x9260328426830b 0x92e00087810e96)))))) (q (q (q (q (q (w 0xb840c282490279 0xb8c12582970fda 0x89c3c0876b017e 0x97c0b38165137e) (w 0x1c3c000824104a6 0x5d427187d8830b 0xddc2ee85af04f2 0x9060008781017e)) (q (w 0x2fc1bb829710e5 0x452187808493 0x2504484424b8e1e 0xb3c1b942558866) (w 0x9f6105860884cb 0x9940a386ef017e 0x166c3f682c50356 0x61400087810496))) (q (q (w 0x1cc3b587e70e1e 0x91c3b5424b8ed6 0xa0626e8b04848f 0x92c1238649197e) (w 0x5b41aa4185830a 0xb34168886503e6 0x1544788861084a 0x1cc2ed85df127e)) (q (w 0x1c9c07d81b30d36 0x13ac00087810e9a 0xf8c2c740558f86 0x15207dc1450d62) (w 0x1e5432480fb05b2 0x15426e87e080ab 0x117202ac1850ed6 0x80437780fb817e)))) (q (q (q (w 0x1e0417182e1028e 0xaac31a42478002 0x16442658247055a 0x138c3ec81750e1e) (w 0x91e00087810ed6 0x1bbc10580bf0029 0x560008781028e 0x51c1008b950ddd)) (q (w 0x2e52125c2e305c2 0xa0e0a386ef0416 0x19c459182010a3d 0x18d414182e512b2) (w 0x1f8412582ad0556 0x1f9c2cd87ed048e 0x1e543b5864900aa 0x1c3a02ac7c3030a))) (q (q (w 0x15400087810a62 0x1563e181850f2a 0x292a123c7690b1d 0x43c082470c92) (w 0x91e3b580550e1e 0x20c45fe82410fc1 0x1e9400a820b04c2 0x1bbc00087810f9e)) (q (w 0x30dc2ef886101ee 0x51c33881450e4e 0x21843a283c6802b 0x1ed2120cc370bbe) (w 0x1fb41c6848f0d76 0x1fbc1f98715129e 0x543f3832101c6 0x176c2ee885310d6))))) (q (q (q (q (w 0x5143388727186e 0x1dac3878247028e 0x5602a81850f2a 0x3fc4b88097082d) (w 0x5202ac8290cd2 0x71c4b240e389ca 0xd040b8891e81ff 0x91e2738014830b)) (q (w 0x1f9c10685910fdd 0x541008507042a 0x1f0a125c3710fc2 0x152c1e7894f030e) (w 0x6442c789a304ce 0x1f8400a82e10b22 0x2b14012418786e2 0xcd417d8913083e))) (q (q (w 0xdac41b87b50f86 0x1f641988067113a 0x259c2ef8847048e 0x61c393870f0f2a) (w 0x1bbc05f867d0c92 0x51c21787270e1e 0xdc43f08269028a 0x9612582e50496)) (q (w 0x10c200ac4e10029 0x10042894187804a 0x2fc33e859b0fda 0x91c0a3870f0dde) (w 0x10d40c380150fce 0x13ba00ac0e3004a 0x43c04025852e 0x82403d4015802a)))) (q (q (q (w 0xafc41881f304b6 0x176c2ef885310c2 0x1ee0d98137138e 0x17cc08080fd0b45) (w 0x824102817d00f6 0x1ee0d9806b105a 0x5d4071c20b0e59 0x250437e80370db2)) (q (w 0x24141ff800109ca 0x100438884730b36 0x32e438940378e12 0xdc3888015019a) (w 0x1c241fd83ff07da 0x137438640378802 0x1b6201bc4e3006e 0x1c1207ec9411786))) (q (q (w 0x1a420c8319067a 0x1b64221820b06f6 0x2504258835d160a 0x1c4c2c785911466) (w 0x166c37d870b01fa 0x139c26f87110e1a 0x3f62008905006e 0x32c2080c3ad0d2d)) (q (w 0x40400a417d8a76 0x1c440be85290a56 0x16542da86ff0802 0x40601b870b01fa) (w 0x2614386818d1775 0x1bd406d81450db2 0x1c2c1fd810105aa 0x40607e86ff006e))))))))) (q (q (q (q (q (q (q (q (w 0x542c8835d05a5 0x1bf437d81b3022e 0x1a2c078800109ce 0x1c2c48281010e26) (w 0x40601b80fd0dfe 0x1c44080859b1961 0x82c28f41018802 0x1a426f870d06f6)) (q (w 0xdc38584e70df6 0x40438280fd0dfe 0x3f648289410db2 0x51436c875b0de9) (w 0x14ac29d41019282 0xdec4a086d8822f 0xdc38589050d46 0x1c24200871108e6))) (q (q (w 0xfb418b417d81fa 0x3f438484010e22 0x5f6386817d0e26 0x2cf438281011321) (w 0x61e420817c8203 0x80410a857f0df5 0x1b6417080010dfa 0xfb4407828d009e)) (q (w 0x165c0be80fd0e12 0x100438881870e26 0x14ac0808014831b 0x61c389818d0a52) (w 0x1c2c07e840f02fa 0x10044828711006e 0x6d411c85ba806f 0x1a452685490406)))) (q (q (q (w 0x1bf438387010dee 0x1bec02786d90002 0x1c4c2cb8595103a 0xa4414a87090e16) (w 0xa3400086fd0e22 0x9ca080c28d1132 0x138437d8175088a 0x1bf42ca81e50202)) (q (w 0x1c2438885970002 0x1b62080c4dd0e26 0x270c0a386f50e8e 0xdc2ca881d0866) (w 0x1bfc38887130b2e 0xe9c11e41018202 0x540bec431153a 0x40401b847e830f))) (q (q (w 0x137c0be410189be 0xdc54e417d806e 0xcf447b80b0831b 0x1c1426e870b087a) (w 0x1c241b8817d002a 0x10c41c486d900ce 0x2132058c0370202 0xdc403380b1074a)) (q (w 0x63421883890db2 0x1622058c4df006e 0x2cc3824101887a 0x5d423980e28167) (w 0x138c27287090df6 0x1c342cd80010dfa 0x37438240e38162 0x1bd45df89bb01e2))))) (q (q (q (q (w 0x8344158713008a 0x19438587110b36 0xdec058870d0416 0x1c4407180b10e1a) (w 0x2a3c5318640831b 0x164423a89a309ae 0x11437a86d50e0a 0x11cc1bd86a30e26)) (q (w 0x63400d84e70e12 0x4058870d006e 0x38e38880e30e16 0xdc0c6c1470865) (w 0x8261058486840b 0x38e10280e30db1 0x285c4d18a1b0ec1 0x81600085911326))) (q (q (w 0x38e07180b1006e 0x83603383a30e9d 0x1c3438985990c4d 0x10c41b880e30162) (w 0xdc21981470db2 0xf943f980b281c7 0x21642ed82fb113e 0x1c4c36c80f70cfe)) (q (w 0x270c4c981470dea 0x38c37f80370866 0x2b1406a40b386e2 0x27d4053841f0473) (w 0xbec19a83e907ca 0x2ad407b88591296 0x270c0a386f50db2 0xdc405880370866)))) (q (q (q (w 0x38c37f80010166 0x2ad2053c0370862 0x2ce0588037031a 0x2cc1c1820d0db1) (w 0x1654414881d0c96 0x29c388859b006e 0x2ce058870d06e2 0x10dc0a2814710d9)) (q (w 0x29c388859b0166 0x2c438680e30dfe 0xbcc3b34037806e 0x223437040a789ae) (w 0x111c03a874b0d3a 0x89c419890f17b2 0x35c16280f10092 0x139c01d805d03fa))) (q (q (w 0x135c17983128093 0x2ac0ae8591005a 0x22ba02ecba318ce 0xec5ec874b0d3a) (w 0x2ce03386e080eb 0xe842cd8b370be9 0x266435983df056e 0x2cc4be86190232)) (q (w 0x4487803b00ea 0xb417d831300b6 0x17416382271066 0x4172828d01b2) (w 0x67c2c785370a52 0xb845d18c67034e 0x67c02481ff038a 0xa342c78c670a6e)))))) (q (q (q (q (q (w 0x2e8c27084e505c2 0x12600084e70896 0x402489931191 0x1d4c633404985c2) (w 0x1260248211041e 0x85402dc0a70b21 0x163c2a2854701fe 0x54202ec21118ce)) (q (w 0x64442481c709c2 0x124000805d05c2 0x1740de850280bb 0x1b9a024c0010092) (w 0x140a02ec7c104fa 0x248a03ac001193e 0x417182e5114e 0x328c53a40a782ce))) (q (q (w 0x58c00085911326 0x124053814701af 0x1d6000813500ea 0x80400d890f1169) (w 0x319c50c8a9b0356 0x1240008993142e 0x233c4a8411980ea 0x154c374413580d6)) (q (w 0x1b6437884d10cbe 0x2e220a8cc0100ca 0x22e409a8b9302ea 0xa345cf415d82a2) (w 0x177417081750b5e 0x57409e82011232 0x155a0a8c00102a2 0x177c40285b11032)))) (q (q (q (w 0x11cc2cd820b0bba 0x1b843bf877b027a 0x54434e89390f06 0x12401d801b121e) (w 0x29420a8c0010232 0x46401d869d1272 0x22220aec0010092 0x20b42ee81ab0b5e)) (q (w 0x67e0398175027a 0xa5c3a582270501 0x1f6c374870900ca 0x46403a815d033e) (w 0x243c024801b02a2 0x2a1c49141518002 0x40a8814705c6 0x30c3bf41518232))) (q (q (w 0xdfc2fb415d8e1a 0x137c0a8419f960a 0x67c29e805a841b 0x83408c80750b1e) (w 0x1260a884e30092 0x319c58282c10569 0x16e10f84dd09fe 0x1df43b881b3078d)) (q (w 0x1d600d87190dc2 0x5b45cf819703e1 0x177c43085dd0b5e 0xa5c35382488233) (w 0x264c00a415181ee 0x15446488bfb032f 0x4dc2ed86a902ea 0x5b42dd8bcb03d6))))) (q (q (q (q (w 0x2ff40b9814b035a 0x2dec0d987a10f96 0x836000801b0562 0x15d4621851107e5) (w 0x1aa415d820d0b32 0x10fc09b85db10a6 0x16b42dd867b1796 0x5b40f581ad0296)) (q (w 0x1f2c5fe817502e6 0xac45bd81b30f42 0xf2209bc0010036 0x213a0f5c7df02c2) (w 0xa5c000877d00e6 0x10ca106c0010efa 0x16bc0a8415382a6 0x1c8c5d080bf0bba))) (q (q (w 0x1f2c000877d028a 0x21dc13b41518f42 0x137c3ea81750606 0x26441f6803b0186) (w 0x1df414b81510866 0x7ac46e870b0002 0x5463ef81e70f22 0x89c07882490e15)) (q (w 0x15c416282c91872 0xb8a0f5c0010efa 0x5843ff823d9586 0x7ac3f285970fc6) (w 0x5460d587df02a2 0x450b89931431 0x4de147813683d7 0x2fc12088b90e96)))) (q (q (q (w 0x1c8c375877500e6 0x79c0a281470e16 0x1e843e580010efa 0x16643f281eb0f22) (w 0x6ac0a884eb0b8a 0x9b46618382848f 0x1df41198bfd002a 0x1e443d087cb0002)) (q (w 0x91c21a81ab03d6 0x16643f284eb0b8a 0x4dc13a424782a2 0x16bc430824704f2) (w 0x2fc09e85dd0bbe 0x43be81e700e6 0x16643f281eb0f22 0x6ac0a884eb0b8a))) (q (q (w 0x137c3c741378e16 0x7940a8c27702ea 0xa5c0618a710c9a 0xe2437186ff00d2) (w 0x264401d843506e2 0xac0a9878b0002 0x45bd81e711ba 0x1832123c1370366)) (q (w 0x282c3c58a7110fe 0x1bfc49780c3002a 0x1fe4034835f0076 0x2ad41c583ed0802) (w 0x95449584330dc6 0x91c5b8843506e2 0x4dc0d9800116f6 0x68c0538c66848f))))))) (q (q (q (q (q (q (w 0xb8c1728849048a 0x6ac0008247058a 0x10044c884fa814f 0x1a40ca4245814e) (w 0x1f6a123c3710fba 0x91c2cb8c03032a 0xd44a7801504fe 0xdc41c483cd11a2)) (q (w 0x103c21a8985124e 0xec1f684fb09be 0x204447041958002 0x10f413b82478c2e) (w 0x137c0618b8702ea 0xfcc3ff86f9116e 0x1744018424b8002 0x2dc13a81310c32))) (q (q (w 0xd3c162899d044e 0x1c34376815d016f 0xbe43e687a30efe 0x2da098c28d0002) (w 0x1c4c37989090186 0x16643e987a90f0a 0x256417281e10262 0x1014156824b076e)) (q (w 0x52c1468195080e 0x2a241f68137036a 0x29c00082450076 0xe4c1e540b78356) (w 0x3940198c2d0852 0x16fc11f80850d9a 0x1a43d187cd035e 0x10cc05b82e281cb)))) (q (q (q (w 0x1bcc2cc86ec816f 0x8d411586cc8263 0x9dc13a816d02e6 0x1e142cc877e832b) (w 0x8434041e18002 0x18401781c10612 0x8d402786cd0dc6 0x9e4146828f0526)) (q (w 0x1e34061824704ee 0x1bfc0ba81b30f0e 0x6cc3c7808107e6 0x844c8803a8043) (w 0x1e4c1f984df03c6 0x2dec64880810b32 0x6cc00080a7016e 0x6e43e04021826e))) (q (q (w 0x2864342838d075a 0x3b2017c70d058a 0x233452b404f8556 0x15c07240618356) (w 0x14a4042808301ce 0xa3c170856d0402 0xec08c8061051a 0x177c3fe85c1005e)) (q (w 0x1fc60080bf027a 0x13c00085990e1a 0x10b2017c1ab03ce 0xe641c9812300ae) (w 0x3cc04e82db023e 0x1b343198629015e 0xa3c135815b0b92 0x6bc0d9814b00c2))))) (q (q (q (q (w 0x17540b9816d0bba 0x19405f813d0bb6 0x3cc28e809c809f 0x9ac366808f015e) (w 0x5cc0b680bf051e 0x1774027803b026a 0x2fc032813d1172 0x1ea43f587130416)) (q (w 0x784000802f0fa6 0x16643e9402f8262 0xcc56a40818f9a 0xa3c042815b0d9a) (w 0x6bc0a5870d00fe 0x166402787128067 0x22e41a781730066 0xa3417082011212))) (q (q (w 0x170423d83dd00c2 0x17742ef811910d6 0x2040f08065027a 0x4200803b07da) (w 0x40178401121e 0x2fc071402f8262 0x82c5c54033921e 0x13e03287eb0fba)) (q (w 0x4dc0f5802f0311 0x840d58147028a 0x92436a87e8805f 0x1dfc2cd878280c3) (w 0x175c03080838002 0x164406b84d7072a 0x89c129851b01e2 0xb244ce896501c6)))) (q (q (q (w 0x21c2c78049058a 0x51c01784fb09a2 0x6ac0f38001028a 0x1032017c021026e) (w 0x15c1e182c31036 0x27416d811f0246 0x1b3431480af01e6 0x1d2c147815b0b92)) (q (w 0x16640d781b30296 0x22e40b9816d0bba 0x177c2e085db0baa 0x15e03280bf027a) (w 0x15c1358195032d 0x4f445c85dd0b5e 0x288c64880bf00ca 0x166437f871b0dc6))) (q (q (w 0x310c0158145028e 0xbc5bd878d0f0e 0x8409b81b30002 0x17742d78150805f) (w 0x23740328297027a 0x51c0b086ff0dc6 0x8409b81b303ce 0x23343a54057805e)) (q (w 0x19402b81ab00c3 0x2e4c0d88278810b 0x444a84df081e 0x4f42ee85af0356) (w 0x23e017805700ca 0x2e4c3ed843d17f1 0x23c00a84df0002 0x4f42ee890109d6)))))) (q (q (q (q (q (w 0x1a24017829700ca 0x4dc0d7828f0b5a 0x23e0a580850526 0x13ac04785710bcd) (w 0xa3c2e4802f052e 0xa4c0a58137035e 0xbc0108161010a 0xba41758b9a810b)) (q (w 0x18614b8060811f 0x21403081610fa1 0x84032802f0356 0x584010406180ae) (w 0x165c3884085805e 0x38c02440a78e26 0x15c0308085014e 0xb84111817a80c3))) (q (q (w 0x17742d78275051a 0x2dc411380f10272 0xd2042c2c50592 0x184042814702c2) (w 0xbc01081ab00ae 0x28b402d82e080af 0x2494074850880b7 0x6a4424806193f2)) (q (w 0x16c16e8a65055e 0x1e1402482c91502 0x40b087830b2e 0x15a02dc0010ee2) (w 0x84017805b0066 0x79c0d581370366 0x15c05f86ff0002 0x6cc010802f00b6)))) (q (q (q (w 0x860f381ab026e 0xabc0d48a8100c1 0x416e8a651092 0x29fa017c04902c2) (w 0x15e10f82191836 0x2b2c26f8615170d 0x84000828d04be 0x86410f8201044e)) (q (w 0x1e142cb878280b7 0xd430480bf00c3 0x2160008161014e 0x88c02b805b05c6) (w 0x1c4a02bc2010042 0x2fc01b405b8b32 0x25f413a803b016f 0x1940f786030b5e))) (q (q (w 0x85c09880d78002 0x89c171828d077a 0x15c01081e10402 0x2fc01986fe81c7) (w 0xc40988609078e 0x7840718145028e 0x15c10080210002 0xaac5878c4681c7)) (q (w 0x396000899304a2 0x51c04383c709a1 0xf1c04340e7828a 0x2842e68129025a) (w 0x1b1c12f81a30152 0x39401580e705c6 0x80401081e70002 0x1342050c0e300ae))))) (q (q (q (q (w 0x5fc0a380330c12 0x2a610080010106 0x264c20088bf0d09 0x1242c782630152) (w 0x15c01080010142 0x169403e405781c6 0x231460440a182b2 0x2a612f800104a2)) (q (w 0x194105874b0e19 0x20c26880d781ae 0x51c14680211326 0x3960be85ec81c7) (w 0x1dc43bb80f101b9 0x1b840f489bb0cfe 0x40a28719028e 0x35450388fc81bb))) (q (q (w 0x93416081cb000a 0x232426f8049005e 0x4054850b07e6 0x1dc407b82be805f) (w 0x3742ed8853005e 0x1cc072874b0e32 0x2a428580e307e6 0xb94170828d028a)) (q (w 0x89c01081e70002 0x1d2c030402f80ae 0x401a80a700ca 0x35c09840a9828e) (w 0x51c054816103c2 0xb94170828d0153 0xbc02b82270042 0x2fc01b890e805f)))) (q (q (q (w 0x1f742cc87d680af 0x38e032813081af 0x39600080651165 0x1762030c00100c1) (w 0x18401a817500ca 0x1f6a073c161014e 0x1e6a074c7dd0b2e 0x39c07440ed80ca)) (q (w 0x137c172814702c2 0xb3c5c340e78042 0x8040428219043e 0x137c01080e70446) (w 0x5d41678aca8247 0x88c10080850246 0x4a6000802101ce 0xd241678af70e7d))) (q (q (w 0x180447883f3087a 0x4a411e812303da 0x8040428219043e 0x48e01080e70446) (w 0xea094c1e71609 0x10d44c88371148a 0x181c32580690002 0x80404280e91042)) (q (w 0x88c01a80610042 0x21626f812301ce 0x2dc4073c001024d 0x107c0a2811281d3) (w 0x1a3419e873f02a6 0x2e1439b834d00d2 0x48e5b0800f001a 0x212093cb6f0109)))))))) (q (q (q (q (w 0x2dc409380e70ea6 0x3a40424127810a 0x3a45f8808481d3 0x301c106870a81d3) (w 0x4b60428b7109d6 0x21943bb86950e09 0x181c4788885025a 0x403981ef0c02)) (q (w 0x49c25880150042 0x1b2a096c0e90402 0x163c21889050a8e 0xcf403489e2826b) (w 0x4b43c8878b0dc6 0x141c5828123026a 0x133407482010446 0x840f384b1099e))) (q (q (w 0x3a60938085005e 0x3a607485910109 0x2214058869501b9 0x7cc4168607121e) (w 0x1ae2058cb710002 0x1572091c695006e 0x1dec218845907da 0x14a426f84fd093e)) (q (w 0xa342c8858f0962 0x2dc43c1821f05c2 0x177447888050002 0x2dc405880dd0bb6) (w 0x43be82e500e6 0x3a410f80850042 0x10e1a0804281bb 0x8a4118891f1476)))) (q (q (q (w 0x1c8445e820304ea 0x1f543e4879f0f1e 0x63c000865f16fe 0x2c40b981750292) (w 0x17742d785db051a 0x48c2ef886103de 0xbc0b182e1160a 0x5140a3821f03ce)) (q (w 0x21407480dd132a 0x21626f802100e6 0x2a8c251833b06a9 0x5d40b981690b52) (w 0x7cc2f5815f0462 0x56c2dd80bf0e96 0x1e8c38688f110c2 0x176c2ef87490f9a))) (q (q (w 0x30dc0ec82cd0416 0x21c26880ed078e 0x17140158045028e 0x63c1568b050106) (w 0xbc01081e702c6 0xb841468571010a 0x68448140b185ca 0x37602482c7189e)) (w 0x82c65a880300e9 0x79c000877f0dc2 0x1d6042802f0042 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,183),(1,1338782651207984607975840436797446),(4,75264598429080214484648136),(6,98967590600843),(7,98967590600851),(8,4722875446258225520654),(10,1982578),(13,1425454),(16,128651517878315),(17,118761685377159),(18,4464621029226359218201),(20,118761685926023),(21,1117024661466521658),(23,128654873993263),(24,1135039057962737692),(25,102816551460887),(26,1135043455203942416),(27,1761304),(29,14362787926),(33,126034464487222344247509003),(34,16980459677),(35,1062963875027443851),(36,16980295867),(37,576520133112717354),(39,623994323835069286799552725009),(40,119858981978135),(41,166579971268622),(42,70374851690515),(43,12214263831),(44,1288131758479073302),(45,138547123068952),(46,72543592605861715365937174),(47,75263528319747411435331713),(48,138555109154870),(49,9150566894760553275417),(53,216198623455789070),(55,11879653422),(58,70727916480196072566022158),(59,34458333921665899053891631),(61,10414459303744202999921057524890788622917408243718),(62,1288149352678916110),(63,131950053294161),(64,138554572284005),(65,136355549028406),(66,132506855677999),(67,1117024659453255708),(68,435806883542358030672054009992),(69,1094498968694907027),(70,4722884455657577693222),(71,22414909487),(72,819740900195745819),(73,10552672619533012271118),(76,2028471242300489109506482273075206),(78,127242468005662085500534803),(79,1135035763588563019),(80,65893320060386690793291790),(83,138555109154840),(84,76168267068308514094309418),(85,133605830647955),(88,76473191959578243177504782),(89,100065222246415),(90,10183021592041931055122),(91,14428856343),(94,1000293334364073784938147889181),(99,12618608874393092939858),(100,1753174),(102,139103993233608),(104,1094503916765905111),(105,120409073909917),(107,1135039062928793702),(108,14362787991),(109,14429692049),(110,9335034404775606501532),(111,139102785298641),(112,100956448244176647748976687),(113,9298239956233677561871),(114,963796711690813457),(115,136351522881704),(117,34155954825249610090799121),(119,1139547610761601184),(125,2029358046731238055953),(126,127008157392920),(127,1103511113872875695),(128,109412398879118454434881627),(131,1121529914053157077),(133,8855279414832968810608),(139,4612231017211802509372),(140,10588822941716588077070),(142,1080983769819512859),(144,72544183072845150305345590),(148,1053945129088679983),(149,108203325485551235583762519),(151,119309562257547),(152,1135039057157431312),(159,70370489188366),(167,29922832695026112912244742),(170,98416089710726),(171,124804368777350),(172,119859250954267),(173,14905419600110310195234),(174,1080963973643952151),(175,10589223795069578305558),(176,16712081569),(183,4243016879570331869206),(191,16644472992),(192,981886985562406939),(193,9150665990444492906513),(194,145657968881034064474700805100757015912454),(195,1085493968530759794),(196,9298280497977985343516),(197,574474002033400409435051335854),(198,1769617),(200,9187568522633732817071),(203,16980582514),(206,9150287690829002579996),(207,626472622208523650349191774380),(220,4612095891077146583065),(221,10994736881380184383498),(230,1053944578930204810),(237,133603213443226),(240,138554572283958),(242,3547447),(244,1288129559791099958),(250,133603213631635),(252,8634112154473641828406),(258,1139547611030290619),(260,4464621029225822281745),(269,4612203994514123972650),(272,15053083657681976754216),(278,14905446625006609326090),(284,6863008536324444709010),(285,76171477315281166639186055),(288,16616688732438838669024236502295650318),(295,73450582456316567458594962),(297,1089971177462849682),(298,16711418001),(304,1360149213027319825),(306,16711508128),(317,4612203964823819755545),(333,199027308986435),(335,297135834677144667480610062360),(337,931005871798913197877985361976),(347,136349106503695),(359,16711590048),(361,133605361377482),(384,157233853874183),(401,601707171482019217629267410998),(408,463918595743883281),(417,9335137971623983227054),(418,931005871429744064899861381174),(429,16711393425),(433,1117024658647949393),(441,12080996512),(443,157233853972505),(446,138548129792015),(447,16980025523),(451,9298276004824792498305),(455,13355960682153648021546),(456,12618090917005437362198),(458,130306826453197),(463,12470404365078758055954),(468,1558314197728321565),(474,73148498570862451714842824),(475,9298239976027773534337),(478,1135039059909247105),(479,76171182126839188633288751),(482,921139219441970303187357696050),(483,2176931999321182937105),(491,128657559011467),(492,74962034874203995240333425),(496,1932092074401251350),(503,9335174029561080512725),(507,4612231017210392829981),(508,1090001416650145997),(510,136903762043084),(513,1121514518809747640),(518,14942313105852063088706),(519,15705358563),(540,16242262243),(544,194621209395299),(552,120410282090635),(570,120410953179283),(576,13282160193960348811304),(578,1504264402646474766),(582,136905439977641),(588,133606368043221),(594,73450766923757856256327884),(597,9150666026735557943323),(601,1310801),(603,8966176092193809948872),(605,139104932692168),(607,101166815117457),(608,12349464721),(609,136904768585912),(610,6369256027706776000641441565368346),(616,1117024658647949328),(621,576491542320398358),(637,138555110064257),(642,69520097636370898410143791),(646,13208413748962376736809),(652,9298239956233342238746),(662,981863892194385942),(664,576510784042360857),(672,96768365953161),(676,4722830383870988599310),(679,9298276039463032750258),(685,1288129559455301646),(687,136900943093920),(691,1504264404861640721),(702,183623811121199),(704,157236001693710),(707,576519582752784426),(714,3539072),(719,14351864145614343323654),(720,252231818252861462),(722,1292565532004139034),(723,128451098641342737766514699),(724,14942159955973048975366),(725,15089733908562725388294),(726,15089887040847405711394),(727,3449143),(728,3481969),(731,15532703475857474396182),(737,1914086472320417806),(738,1117024664687747178),(739,14647165183078376472610),(742,9150666023438097121409),(746,3416349),(747,1117024663614005338),(752,8590147598),(759,1139547611231617208),(763,76473708765688922161709228),(764,1117024664419311718),(773,252231818252861465),(774,12618090910408166268950),(777,1010267275345448851108805279782),(781,1288079524898250777),(789,72544183090859548814827578),(790,131957100691503),(795,73148646149317537614151818),(796,69293554643706700057063938193233428509),(805,3514703),(807,3187027),(810,1080944184179867760),(811,1925166),(812,1504258905759424519),(813,9298276039463033012434),(815,8486322008206566809616),(818,8633918497494803005611),(819,1121529362820833482),(820,3514715),(823,810742502202245148),(825,1094477525533655194),(826,1950089428668301334),(830,8590114833),(834,972895731106365619),(839,3481963),(840,8966158069546815512711),(842,157233854144537),(848,1288161447038025775),(852,3416435),(853,3449203),(854,563008783400542222),(858,842269349062525062),(859,1286201),(861,1540297598853333017),(862,8855473083357954695207),(864,563016481593065532),(865,833196170988953614),(866,102264245534735),(869,8929278094399113953484),(870,2170465435547780508135207559380998),(892,98967590600728),(906,16980517069),(921,819735405792378934),(922,252231818856939545),(923,837768498281513018),(927,981883686357368922),(929,16980312269),(935,19193315345),(937,16980533429),(944,73148867591322213893497014),(945,9335174031206992150696),(950,3209999211993493815325),(951,2535600816102142132265419658395682),(1018,4243142982560129671197),(1020,119311240405195),(1021,9150638968851158327395),(1024,157236270161942),(1028,1035947773545725979),(1029,3383424),(1031,576527280542253112),(1032,3481959),(1035,544999334170386520),(1038,3547423),(1039,70374851567630),(1041,12550619179),(1042,1892398),(1044,3506304),(1045,2351232),(1046,211692274780913678),(1049,1094477525801844870),(1050,12322934004626560786446),(1052,118211527385238),(1053,126457864577158),(1059,3481935),(1065,3416379),(1070,3440768),(1072,3481903),(1073,1914056233065955342),(1076,1288149352678916118),(1077,3449175),(1080,981884781506158646),(1084,9187559540726467076264),(1086,3547439),(1089,576524531696025650),(1090,3514655),(1102,3948013103322346209294),(1106,136905507012789),(1108,138554572283928),(1109,136904768676024),(1111,396364600662237198),(1112,14942272563556993163270),(1115,819754099772031030),(1116,216198623187353614),(1119,1089987120515678387),(1120,8590114830),(1124,136351858475181),(1128,133605831155925),(1129,102816753819802),(1131,9335106446426121814187),(1140,1117027414004408500),(1142,11585073225236054728730),(1144,3416427),(1147,2072685),(1150,1035946125889290374),(1152,3449191),(1154,14564384972),(1155,972895731240755350),(1156,16711885004),(1158,1090000315997306989),(1159,14362787863),(1160,9298194958721318092888),(1166,1117027412326662344),(1167,2028404386284037923462673126735878),(1168,1116994424628740273),(1169,136351657132192),(1173,1646752),(1177,1094495120471548054),(1178,1035946675981140168),(1179,118211594494102),(1180,819750799357165583),(1184,1679505),(1185,563016481593032760),(1187,29058318350),(1191,128657559011532),(1192,252231819058135054),(1193,4722911482202137485337),(1196,11611144337),(1197,62127373238289),(1198,133603213394067),(1199,3473536),(1202,134702725243050),(1203,157234122432534),(1204,8590319642),(1208,8590147606),(1212,70374851567638),(1218,16174973088),(1224,16174997664),(1225,16980582643),(1228,3514711),(1230,12550750355),(1231,16711868624),(1232,391843957598208026),(1233,15906570445),(1235,1121529912576630989),(1237,1441849),(1248,129207314825421),(1249,1769629),(1252,98416425255046),(1254,544983389170769934),(1260,1094498968963571893),(1262,14698102859),(1266,16980582613),(1273,114852675792886373922201692),(1274,8929206035155875692742),(1275,16174547089),(1280,11745337489),(1287,1666447868389384242),(1289,16980467885),(1291,16980582581),(1292,1089973926376145066),(1295,2089335797133173826439968242941962),(1297,8855274904080005603375),(1301,163425616307353245215308726278),(1305,16980222125),(1309,16616688715103144019930474951534026758),(1312,62127104802833),(1316,8590319638),(1318,4722830383871055749134),(1319,463919145969459214),(1321,136901614207111),(1323,391843957598208014),(1325,120410617774255),(1331,134156727500975),(1333,968389380350853254),(1334,157236001693713),(1340,8929066406522781909138),(1346,842274847292006575),(1347,16980058293),(1351,972895731106365586),(1358,16175005908),(1362,31133049948863736691679246),(1370,131955691233424),(1374,1049465171511795922),(1375,12349464749),(1382,837769596718465051),(1385,102266795671575),(1387,13208386729564038815782),(1403,1630361895557619754),(1405,1292591923034980366),(1429,2332722233172369314840953806209030),(1430,9150404784419448447030),(1432,16711540905),(1434,9187451429043555442858),(1436,6715403041492127555638),(1437,3166841946425577600608726120151796729356886022),(1439,1094495120471548039),(1448,103367622207080622914215958),(1455,11437499272096421175318),(1456,1053941280395296874),(1458,98967590625448),(1464,16980582641),(1465,3039519),(1467,1974318),(1468,14361747479),(1470,126450682748951),(1472,100953939833753197487767566),(1483,133605361377434),(1485,183623408468015),(1488,1288061932712206361),(1492,19193520150),(1498,1433745),(1503,157233317101585),(1505,563012083009314833),(1506,1914089222441812010),(1515,166038134448170),(1519,16174669984),(1520,14698127514),(1521,157236001628185),(1523,1507485),(1525,136905506881717),(1531,1932076679426187289),(1532,891425031574052344718489354278),(1533,4125806661722910743014263376384913609589063714),(1534,247607957310063223079140941863),(1541,1080983767806246939),(1542,70374851321870),(1548,119857237680263),(1551,4496506894),(1554,133603213615258),(1561,108203104088588605979025455),(1563,157234122432526),(1571,1080963428250927248),(1573,837755302261776400),(1575,981887535050621074),(1582,1117012566838542363),(1587,102816418201768),(1602,11611119761),(1617,8855504605810728960144),(1626,216198623455821838),(1645,981870489264152590)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2541302 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x172074c8d70589 0x12840f9833d04e2 0x288c47888610142 0x1f465a85db0bbe) (w 0x176042802102b2 0x1b2c25d83270315 0x10e421889a309d2 0x264c4f285650ac6)) (q (w 0x163c2c8826701ce 0x98437540a185c2 0x177c430805d0fbe 0x8447b807500fa) (w 0x3a40508147008a 0x214058802f05ca 0x1994162405d83ce 0x1f6000855a80eb))) (q (q (w 0x7ba050c00115a5 0x284010820100a6 0x181c442807d027a 0x1d4010820103de) (w 0x1140f3802f00ba 0x69445580e480a7 0xb8c0a382250262 0x13ec01081e7077a)) (q (w 0x1e4a02ec201010a 0xc40498c370b32 0x16643ef4075828a 0x5b448f407d8fca) (w 0x24e182827704ea 0x10ca058c00102ba 0x2c401d80e58802 0x43c9807f06da)))) (q (q (q (w 0x3a607284fa8163 0x3a401d80c30125 0x166424287130f32 0x13ec00082eb0162) (w 0x214098808103c2 0x2c6259836a8127 0x1f405883410125 0x1d4171828d010a)) (q (w 0x73c0ee8217058a 0x16bc442864b00ba 0x8040f786030c0e 0x214029802f0042) (w 0xcc442807480bb 0x40f9882d0c0e 0xce04281e10042 0x1d62bb85791675))) (q (q (w 0x148400a822b1655 0x127c21d846f0ac6 0x1e4c16380f100ea 0xdac17d8341123e) (w 0x1c343f5807f0afa 0x176c10585d50f46 0x4f4035864d0d26 0x5cc13880d7128e)) (q (w 0xcc0b5816d02ea 0x73c0988031029a 0xef40a381450152 0x17417082e5051a) (w 0x13ec0f0808100fa 0x214017802100a6 0xbe2cc87c08043 0x40ae80c300b5))))) (q (q (q (q (w 0x82c35e403383c2 0x14e0f981ef0cbe 0x3ba010c0730041 0x16e16e81a31946) (w 0xec3128bf7006d 0x407b89a1057e 0x1d607b85a480bb 0xb8a042c14704a9)) (q (w 0x1e62049c217077a 0x1f1a054c7930b32 0xdec03f402f805e 0x80427180d7154a) (w 0x321409882e500d2 0x169a058c1e10042 0x2ff448f8a3b067e 0x5240b982310452))) (q (q (w 0x1db460f85df0232 0x4c4034813b0e6a 0xc4017808103c2 0x73c08280b112b2) (w 0xb8c017828d077a 0x185c0ba8862805f 0x1a4271827501ae 0xa341628131044e)) (q (w 0xb8c13282010126 0xcc01780a905ca 0x40f080e50076 0x16c172402f8042) (w 0xbc04281e705c6 0x2ad43fc8666805f 0x264c21a80850866 0x1a42e1865c80b7)))) (q (q (q (w 0xdc4181813107be 0x10cc21a825507da 0x35c072803b0066 0x401784e300b6) (w 0xbe01084dd0042 0x1b6202dc4dd0041 0x214384837101d6 0x16c38684e3086a)) (q (w 0xbc37e80370076 0x2fea017c0210002 0x9d415d801504ba 0x3dc12081ad1326) (w 0x1bfc42986a90b5e 0x5b40ba85db0bba 0x22e42c085990092 0x243c032820b00d6))) (q (q (w 0x1bd438688a90076 0x1c1c01b86f70db2 0x125c00086fd0e02 0x5140a385510042) (w 0x2e82034c02f02c2 0x1134035c51116e6 0x82049c23308a6 0x1041b540b189c6)) (q (w 0x2fe422082330376 0x16b42fd867b0d12 0x9e413b82590b8e 0x80c2d78901108e) (w 0x177c3a4807f040e 0x166445c882d0bba 0x2fc0278175027a 0x20409880e301ae)))))) (q (q (q (q (q (w 0x812020c021092e 0xbc0b080490802 0x45118504809f 0x24d4361840280ff) (w 0x13c03f823300e6 0x2c42a880690082 0x54017814702c2 0x1b0c26140c38802)) (q (w 0xed44fa82f30656 0x5403f823300e6 0x264c061840107de 0x1a40588041009e) (w 0x1544017814702c2 0x107c11c883881c7 0x164426484a705f2 0x30c07183af133e))) (q (q (w 0x514000840107de 0x104010804f1326 0x51c0b080690162 0x295a061c551005e) (w 0x69426140e3851a 0x132407182e1044a 0x1cc0f385910996 0x8cc061803b0042)) (q (w 0x1fc0008993002a 0x15440348041009e 0xbc0a381610162 0xcd448684f68083) (w 0x256c520836501c2 0xf1c0d580f70042 0x1dec3b886e10416 0xe7404e40698002)))) (q (q (q (w 0x3dc05d8237015e 0xb3411782ba80ff 0x1a622a8068813b 0x1a4057c4e30ef5) (w 0x16c443088471326 0x13c3b88c370bbe 0x1dfc0f087191272 0x840f380010082)) (q (w 0xbc0b08145028e 0x88c07d8034805f 0xb94020c20109f6 0x13e0178061014e) (w 0x9da020c04100c1 0x4f42ee85af1356 0xd403280bf0082 0x184053804f028e))) (q (q (w 0xa5c0c14035805e 0x134405f85a101f6 0x51426e80830956 0x2a1c01082df028e) (w 0x137401540418562 0x3c43058082809f 0xb844698343051a 0x840f38041009e)) (q (w 0x13e2cd870c8083 0x84020871109ba 0x241448e4041805e 0x10cc4a0892b0b1e) (w 0x16c6238147005e 0xd601a804103ce 0x20c0ba84e30bf1 0xbc02d8021006a))))) (q (q (q (q (w 0xd450985cc806b 0x10602d8021005e 0xd41c3821901cd 0xd6017804109f6) (w 0x5fa020c04f0e21 0xd6017803502ca 0x82c2ee85b70fd1 0x19407d80bf027a)) (q (w 0x5d401a814709a2 0x2c401780830bf2 0x8401784dd0082 0x175c169854a8043) (w 0x227417b835d0076 0x99c05f80670662 0x134404384d70bf2 0x1714041804106c6))) (q (q (w 0x1394270858f0b22 0x23240a2814709ce 0x6c170800105ca 0x845bb402f8042) (w 0x7dc4b2858e806b 0x83c10a82110b9a 0x13e010801b005e 0x54119843d00d5)) (q (w 0x17143a980870a52 0x13942fc80450b1e 0x1734020808309ce 0x13c015820f0422) (w 0x8400d802f042a 0x6400f836e8057 0x1abc31c849b029e 0x1544049807f0b5a)))) (q (q (q (w 0xb4404e85df108e 0xafc0db814b11da 0x64c07c85db10a6 0x17742d7827916be) (w 0x46c20582b110d2 0x1c1c14f40198466 0xb440a581930032 0xafc04e8b5f04f2)) (q (w 0x177442985af11da 0x102c2a888690bb6 0x8cc158811b01f2 0x7e05b8b788033) (w 0xfb4200860d0075 0x285c6338736805f 0x83c59885710032 0xac00f8993002a))) (q (q (w 0x19ba00cc0210036 0xac5988a171386 0x1cda020c0210036 0x198440e8a171002) (w 0x104200802f0092 0x2cc4000801f0032 0xac4c98015041e 0x22da00cc0210036)) (q (w 0x83c5988001142e 0xbe010801b0056 0xbc00c8a1716c1 0x8400d820f1662) (w 0x264c01540198056 0x1640af862a805f 0x540a38b71003e 0xac000802f0322))))))) (q (q (q (q (q (q (w 0x6c00c82e5028a 0x51c0a281210042 0x2dc4000801905ca 0x57c5d040198056) (w 0x1c7c028878b0e0a 0x7fa020c0010eee 0xebc06a8023004e 0xbe43658a5b1072)) (q (w 0x159426981df0862 0x1042c789e50b22 0x83c0178191002a 0x11401580190002) (w 0x107a011c0210036 0x44c06a8637120e 0x1d8c39f85430aca 0x319c2c7800d001e))) (q (q (w 0x2cc4000802314a6 0x1140158a170032 0x283a011c0210036 0x176c20e82330d52) (w 0x2e842948113002a 0x3400787630e7e 0x22dc33787370b1e 0x8c55f8c670df2)) (q (w 0x2cc40008a17008a 0x8400d802b0032 0x36010801b09ca 0x52007c22714cd) (w 0x138427d40198a9e 0x8e00680210036 0x247c51d81b70085 0x3dc1148231183e)))) (q (q (q (w 0xb140b881790152 0x16bc0a6822704ee 0x19c2ed85dd12a2 0x73c272807d0e9e) (w 0x8400d828d077a 0x6240f0801f0102 0x51c0988023028a 0x3401a80d705ca)) (q (w 0x8400d84e705c2 0xd40b781e0804f 0x84412402b801a 0x83c1de8be6805f) (w 0x6c0138035001a 0x21e45f540418042 0x83c1db8023114a 0x9c1088035001a))) (q (q (w 0x10e01780210036 0x17c054827b1221 0xfb420088a905c6 0xef40f080230002) (w 0x84c0208031041e 0xd4010801b004e 0x10c00a802f001a 0x10f427287e4809f)) (q (w 0xb442d686af078a 0x5c442986a911da 0xac13d85db0292 0x1544119896701ee) (w 0xedc12b80810046 0x5406b80410062 0x83c01782110086 0x22a4010801b004e))))) (q (q (q (q (w 0x3401a81e1003e 0xac59a80a88057 0x83c1db83bd0046 0x9c108804f001a) (w 0x9e01a80210036 0x6ac119807512cd 0x7dc170402b804e 0xbe010801b004e)) (q (w 0x146406b86590309 0x204218837109ce 0x1740e781470262 0x177c423828d0b42) (w 0x214c15e82d50f52 0x78400f89670bb6 0x6ac0df807d01ee 0x8c13281450312))) (q (q (w 0xbc1de81bd0152 0x34010801b004e 0x1354023402f806a 0x10bc02f84e3039a) (w 0x101c452849104ca 0x8441078b651212 0x8400d8001042a 0xbc0138023001a)) (q (w 0x159400782748083 0x19840f282e1051a 0x784181803307be 0x10427384e101ae) (w 0x8400d80010076 0xbc1f68023001a 0x3e01780230802 0x2a40a287f50061)))) (q (q (q (w 0xef415581bd06e6 0x100401d82e1051a 0x6c000803503c2 0x9c011800d0042) (w 0xd60078015005e 0x540a2802b0061 0xec01981e1001e 0x4011802f0802)) (q (w 0x8400d8035042a 0xef405482e3001a 0x6c01a8215041e 0x992006c00d0042) (w 0xbc200800d00be 0x8400d8023004e 0x3e415800d8002 0x1782010c00d0b29))) (q (q (w 0x2302011c0f1001a 0x344b44027801a 0xbe0068a488057 0x2bea018c1210eed) (w 0x20a2019c74f00ce 0x6e43924035801a 0x1fac38687c10efe 0x10e006867c8083)) (q (w 0x52023c28d0981 0x20cc00a404f875a 0x16e285825280a3 0x156202ec00d0aad) (w 0xecc00a405f801a 0x1961d8801480c3 0x160a034c51b0029 0x142c474406b801a)))))) (q (q (q (q (q (w 0x1f632d801480eb 0x5203fc00d09b5 0x41c00a4081934e 0x21e006880a8107) (w 0x2172049c00d101d 0x344af409d801a 0x2a60068970814f 0x52058c8d10029)) (q (w 0x276400a40b7849e 0x30e19180148177 0x52046c00d0119 0x142c53c40d792ba) (w 0x38e59f801481c3 0x52073c50b0bed 0x17bc00a40e9972e 0x3b60068a4c81d7))) (q (q (w 0x336a077c50b1431 0x12dc00a40fb801a 0x41e0068978820b 0x52089c50b07f1) (w 0x1a4400a40ab8156 0x46e00685488233 0x52091c4990029 0x19cc00a412785a6)) (q (w 0x4c62528014825b 0x123209ac00d0a59 0x142c36541378a16 0x4f600685308273) (w 0x161a0a6c00d1819 0x34025414f801a 0x54628587608097 0x5209fc00d027d)))) (q (q (q (w 0x34441415383ea 0x46006801082bb 0x52068c0d10029 0x76c00a415f8ea6) (w 0x58e00689f282c3 0x207a0b2c00d12a5 0x22c00a4169801a 0x5ae61280148117)) (q (w 0x52004c0090029 0x142c45f416f9266 0x5611d801482e3 0x67a006c00d00a9) (w 0x1ad416440558a16 0x10f45e240d781ae 0x12c3be4173814e 0x5cc273877a82f3))) (q (q (w 0x259407f81ab0efa 0x163c2c880750962 0x10a420680bc80eb 0x58c08b847d0856) (w 0x13843bf40bd8336 0x1cc43bc877d017a 0x17427287850ee6 0x250c04386b30d7e)) (q (w 0xfb403a8785165a 0x1d620087830e32 0x1ddc23a84510e65 0x2f64a08939029a) (w 0x21f4078882304c1 0x137c010802b0efe 0x24144a086e10036 0x1c5402a40ff80ea))))) (q (q (q (q (w 0xa02ac0cd1466 0x2efc28880f501e6 0x1aac3bf84dd03f2 0x27440b8299110a) (w 0x1e145968943006a 0x2f4370801300aa 0xffc1fd80371282 0xfb43b98731120a)) (q (w 0x1d400d82b10e32 0x3fc3bd84010f06 0x10a414c876e8027 0xfdc4a1806b00ba) (w 0x1dcc39882d5165a 0x1acc3c1871907da 0x1563b880870d7e 0x1dfc02a80df0f09))) (q (q (w 0xdc1fd8985086a 0x22140f480130802 0x4e0098771006a 0x2a202ac90f0151) (w 0xe3403ac41d01e2 0x2664306877707ba 0x2f601d83ed006a 0x4e009890f0026)) (q (w 0x4c1f686b71285 0xd6c3a786e0819b 0x10044878035110a 0x33600980cd0f06) (w 0x100448784010179 0xe3403a8776817b 0xd44cc86bb0c1a 0x1bf41f6803b121e)))) (q (q (q (w 0x10d203ac0bd0f06 0x1d406f80bd828a 0x4e00980cd0f0a 0x1d6306886b0139) (w 0x1bf45f18a010035 0x33601d8035110a 0x9a06fc90f005d 0x50c21940f3921e)) (q (w 0x33606d80cc81eb 0x26441b882090efd 0x13943ac8145086a 0x33437082f70812) (w 0x293a07fc77b0f06 0x3341ff803b0166 0x22bc01d414387da 0xec18183ed029b))) (q (q (w 0x1bf40a180ff120a 0x1b8403384e30ef6 0xc0c05740ff819a 0x50e1f6803b029a) (w 0x50c4828347024d 0x8c20e41438026 0x253a011c013009e 0x10244e682f3071a)) (q (w 0x50c09180230076 0x8e00987830dfa 0x192c5c083710179 0x8c3bb80ff006a) (w 0x8e06686e100ce 0x2f60a280130865 0x138c3ac807b0ef9 0x1dcc398877909ce)))))))) (q (q (q (q (q (q (q (w 0x211c24283050ef6 0x243c008874f0bbe 0x2f421984010076 0x33405981450dc2) (w 0x3ca008c7710efe 0x3ce066807b8166 0x100454e8083030d 0x4600880bd01e6)) (q (w 0x4600880231385 0x248a041c90f0085 0xf5404140f3828a 0x3ca041c0cd0dc2) (w 0x8c21940f382be 0x1df441a80ae8047 0xdec2ef8033108e 0xec487874f00ce))) (q (q (w 0x1dfc01184330802 0x34c3bb80cd0dc2 0x264403d40118022 0x460a28011019a) (w 0xaa011c811014d 0x2ac074403381f2 0xe542c8407b816e 0x13c200890500fa)) (q (w 0x30c071807d8162 0x13c03d841d0222 0xc44082840e8157 0x2ac02783eb061e) (w 0x2c605c80a8815f 0x13c20e80f1015e 0xca42358314815f 0x1ccc05183eb02de)))) (q (q (q (w 0x49c20e804d015e 0x243c026c0ab009e 0x2ae1f080348147 0x23a057c073027d) (w 0x1192047c0350c96 0x13843ae81750046 0xbbc17484df0f3e 0x23e047875c816f)) (q (w 0xda427684e50535 0x2404423868f08be 0xbac174809d014e 0x1e8c3cf808f05de) (w 0x23e04784e7016e 0x23e04780010ee5 0x1b603681030275 0x241205bc37f00b5))) (q (q (w 0x270448240c39282 0x172066c04f01a2 0x17623c845f0636 0x46427386a10035) (w 0x44432a40d3801e 0xddc38640f9821e 0x1dfc0788035110a 0x43bf40ff8002)) (q (w 0x44607f841c8207 0x144163406180c2 0x446056811080a3 0xd444280730b01) (w 0x3fc08882c68233 0x1a8425f801a8223 0x1c94376828d0282 0x2fc5d0874f00fe))))) (q (q (q (q (w 0x8cc01a88850e1a 0x4443c980010efe 0x424028406180c2 0x1e4a028c00b000e) (w 0x1843e08051027a 0x30408340518e1a 0x5a2084c0db0f66 0x1e4c08486ed00ce)) (q (w 0x1dfc03087c102a6 0x10a028c70d00a2 0x1bb4000877f003e 0x1d61f680748087) (w 0x144000877f003e 0x10c07a80610f82 0x14406d87b280a3 0x302c05440438086))) (q (q (w 0x40c00f80610086 0x14600f80a88087 0x16a2081c08f0d99 0x23c2d54109811e) (w 0x48e047859e8223 0x28aa09fc08f1161 0x23c50f4143811e 0xe0478002829b)) (q (w 0x106547838d0081 0x6c35e86750041 0x2804376408f8efe 0x186c047874f0e4a) (w 0x22143bf87c1017e 0x184547408f806a 0x102047c08f009e 0x2af402780651386)))) (q (q (q (w 0xa5c3f480eb0ade 0x1063bf808f051a 0xc44047c0f901d1 0xcf45cd882481d7) (w 0xd432580eb0f82 0x3ae27187df05f6 0x35207cc0430ca9 0x2e07c80010016)) (q (w 0x89c00d86bd04f1 0x1c3405f82c701ae 0x401081e50efe 0x1c9430d870c82a7) (w 0xd444281530216 0x404787c10efe 0x3ac09783e88217 0x3e600580f90216))) (q (q (w 0x35c00d858f077d 0xfac03480f909c6 0x2c047810b01d6 0x1f2005c0ff058e) (w 0xfac1888105081e 0x2c071804f126e 0x1c00281150162 0x2482002c0f10016)) (q (w 0xb8c00d8401150a 0x7c057804105ca 0x43bf81450e1a 0x3c4005800501a6) (w 0x1c940a28160800b 0x1c3401a88850c36 0x14000877f0f82 0x7a2002c00501d2)))))) (q (q (q (q (q (w 0x22c03d400b8002 0x12740eb81428083 0x2b5a03dc33d15ee 0x3c401540238046) (w 0x23e08387c480fb 0xba057c02b0035 0x30c21940b1817e 0x1cac0ce87248187)) (q (w 0x55c0aa801881a7 0x2417a813081c7 0xfc0a7400987fa 0x6f400d403f807a) (w 0xfd4060808e81d7 0x1ddc04880a8811f 0x1d3c37140918022 0x1dec53686e88183))) (q (q (w 0x52c0a481f281f3 0x28e06780a281ff 0x42085c0db0191 0x42c02c4115803e) (w 0x1b8c37f801f16a2 0x42e00f8b5e80b3 0x3c09d80730cad 0x13c49b8104801f)) (q (w 0x1f6c1c887c4825f 0x1c603883008263 0x3f4085813d00c5 0x21a2031c09d0b5e) (w 0x162085c9c3003e 0x7c3cb878b0e9e 0x2664442810b00c6 0x11c5af4059806a)))) (q (q (q (w 0x11e04e85af026a 0x1e2c371807501e9 0x21a400d874f008e 0x16406480cf1752) (w 0x10ca02cc035110a 0x4c3b880638016 0x401a888500b2 0x3f434a882480b3)) (q (w 0x1d601a88850216 0xd44428ba91049 0x1d406480cf01fb 0x1df403b882480eb) (w 0x138c03a87770ee2 0x1154000805900eb 0x1de00f80fc80b3 0x1dc401a888500c5))) (q (q (w 0x403bc0770026 0x13c03e841c81fb 0x16407e84e70036 0x3f60788be080b3) (w 0x6c02c81190191 0x3dc015405989ce 0x1643b880110e32 0x16600084e70036)) (q (w 0x1b8a085c4010215 0x6c3a7804706b6 0x32406788691752 0x16401a88850216) (w 0x3ec04280b2808f 0x11c3b88001017a 0x352023c0590002 0x1961f483e500ca))))) (q (q (q (q (w 0x1154000804700e9 0x13c0408008808f 0x3dc27184c48013 0x1cc61b85db10a6) (w 0x1e1203ac7710e32 0x4640418075032e 0x139c00d80090192 0x1dc02380590002)) (q (w 0x27745cd40098002 0x3c402a404785f6 0x744084822c80b3 0x4cc08d80ed007a) (w 0x1b8a01ec0c50196 0xbc3a7801b176a 0x1d601a88850142 0x3174382808f0049))) (q (q (w 0x2a4083811d1012 0x7c009806280ef 0x1d40008035110a 0x28c09780c880c7) (w 0x60400740758172 0x40318075003e 0xbc32b400f8012 0x4079400f801e)) (q (w 0x7c07e80a880c7 0x312a03ac0010022 0x2a40138067176a 0x1d4004800f09d2) (w 0xfb4146834480cf 0x2cc0c682550982 0x1dfc38c800b186e 0x1d4033801f0ee2)))) (q (q (q (w 0x21c3598035110a 0x2400784e90002 0x7c566813a80cf 0x2f7c00d802f00e6) (w 0x401a888500ce 0x1d3c625406780ea 0x20601a88850152 0x20400f800b0ee1)) (q (w 0xd44428067028e 0x1e5a005c0750002 0x1e3c3c986ff004a 0x32448783ed00ee) (w 0x2c06d835b01ea 0x2600480010022 0x302012c0010229 0x2c0048025026a))) (q (q (w 0x142004c035110a 0x96005800902b2 0x24400080c3121d 0x19e0058001004a) (w 0x403380250061 0x96004800b001e 0x940a380510061 0x240ac800f0002)) (q (w 0x5144fb40098016 0x9c09a86c4801f 0x4008801f001e 0x2ba007c0090016) (w 0x3c0ac800909c2 0x84c00d40098016 0x3e0e3801a8017 0x6a012c1c50035))))))) (q (q (q (q (q (q (w 0x79c03c406783fa 0x1de0fd801a80eb 0x6a03cc1f70035 0x2cc400d408194d6) (w 0x21659c801a8107 0x6a047c12d0035 0x35c00d40918d6a 0x6e2af801a8143)) (q (w 0x2aa051c01f005d 0x1d3c37540ab85f6 0x1c141c88708815f 0x3061588008817b) (w 0x2450b808318cd 0x32616480088187 0x2206ac2430011 0x72400440d78386))) (q (q (w 0x3e007800881b7 0x22079c10f0011 0xb1400440f5821a 0x3ee163800881ef) (w 0x22075c0eb0011 0x234c0044025804a 0x41e4ce800881fb 0x22085c0c10285)) (q (w 0x313c00440e181c2 0x23e0478008821b 0x22077c0ef0011 0x22c004410f82a2) (w 0x4560b580088117 0x22001c0c10005 0x37400440498092 0x466094800881bb)))) (q (q (q (w 0x22048c0910011 0x1400440a18142 0x26060807a800b 0x145201ec0c10079) (w 0x31404a809703f2 0x2ec00a80e280f7 0x13c1eb804f0082 0x1e14596850e802b)) (q (w 0x1fec3ed404183f2 0x25e06a80e6812b 0x2ee3bd821b0f09 0x3063bd838f0eed) (w 0x3163eb838f0f81 0x41c06ac0b701ed 0x10f4006800881c7 0x1a3c3ee87e5013e))) (q (q (w 0x8440e806d014e 0x2441d7841c8013 0x1d0c09c400d8192 0xadc09586ea8043) (w 0x6342c080f90ace 0x204401a864b110a 0x1045bb8061014e 0x1aac06383ed0042)) (q (w 0x2741c683ab1332 0x3c048841d006a 0x36064800d0076 0x1e4010c0e105c1) (w 0x3600680070192 0x2ac01640618142 0xb8406c890f034e 0x1e403b808f0076))))) (q (q (q (q (w 0x10741c680e900ce 0x36064800d00c2 0x2445bb809701f5 0x3ea016c0eb0cae) (w 0xb60168007016e 0x1ef43e3821b0f7d 0x2b44e488fc80c3 0x96048802501f6)) (q (w 0x1d3c00481010dd1 0x221400f8071015e 0x26053868f006a 0x2f2033c0110241) (w 0x104067813116a2 0x2664012803b072e 0x18404e86ab006a 0x6ac01680910086))) (q (q (w 0x965bb800d0cae 0x8201dc0610f81 0x240624021800e 0x2c033801f015e) (w 0x1a3c01a88850042 0x195c0d5803b014e 0x34016802516ee 0x24c3e240098192)) (q (w 0xa425883ed0096 0x14a403485910546 0xb842c780a1051a 0x1acc0d5804901f6) (w 0x2d94037800f010e 0x1fa005c0eb022a 0x2140bc4021803e 0x843bb87850efe)))) (q (q (q (w 0x6411382e1051a 0x4545b2806f0016 0x3ac0d58009001a 0x265bb800f081e) (w 0x1df438c83a90f09 0x322005c7770022 0x2ec3bf40098012 0x66028800d8efa)) (q (w 0x143c01b81650129 0x268c1c683ed0026 0x14a40878113072a 0x274355858f0b22) (w 0x1bac10d86e88043 0x62012c37d0dda 0x3c45bb80198042 0x8600780090356))) (q (q (w 0x2a400f80c10ef9 0x3c053868f0042 0x3e00480f10356 0x2400780f301a9) (w 0x1e1408b877e8043 0x2d2014c7830efa 0xa4092811f06ee 0x42c2e581d303aa)) (q (w 0x640a580390246 0x1ec00b80ef04ae 0x174c078813b0152 0x1aac01a8885010e) (w 0x34c0078657013a 0x2ddc00480f50042 0x3e00780e2802f 0x2407880510015)))))) (q (q (q (q (q (w 0x5c32b80350cd2 0x7c059400f801e 0x49c1ae894e802f 0x16402780150b22) (w 0x240078657081e 0x30640348080802b 0x22c022810d0b1e 0x6607880a90172)) (q (w 0x2a400c801f0015 0x2407880350cd2 0x3c32b840f002a 0x2600480f100aa) (w 0x3ac167801b16c9 0x9c3a780248017 0x340058147003e 0xd444280c316ee))) (q (q (w 0x195c00481ab01d6 0x20c5b2400b8192 0x2c064811501d6 0x39402a400b8012) (w 0x26005800901e2 0x221405480170275 0x3c40048147006a 0x2641280010016)) (q (w 0x29c430807300a5 0x29400388fc8017 0x3ec024805b02e2 0x2c0a08372801b) (w 0x1504044400f8356 0x16c07d4015828e 0x3c03a8014802f 0x2c10e8017000e)))) (q (q (q (w 0x2406d80d716ca 0x3bc004862d0356 0x9c01e813a800f 0x3e26e80068017) (w 0x1c2200acb7d004d 0x3fc00540178162 0x29c4308035110a 0x8ac14882728017)) (q (w 0x1434227815a8033 0x6bc21e8c330212 0x2c03d80cb036a 0x218401380ff0236) (w 0x6435580a71022 0x1cc04e85af02ea 0x444309401b8012 0x1ec0658199036a))) (q (q (w 0x1aac01380ed0236 0x20440ba8461013a 0x1f8c039801f814e 0x13ac00d8751012a) (w 0x4fc1cf401b8012 0x120434186870c9e 0x17c0ae83c1064a 0x5b413782711286)) (q (w 0x32c29580870d66 0xa540cc805e8043 0x640f881f30206 0x4ec03d80cb0042) (w 0xd444280270b02 0x29c43080870d66 0x1d0404e86ab0b5e 0x1cc29587d50f92))))) (q (q (q (q (w 0x2400d87db0fba 0xd6404c401989d6 0xc12d86c100d6 0x7404640038136) (w 0x4ec01f800302ee 0x1afc01a8885004e 0x17404e86ab0a22 0x21c35980a71022)) (q (w 0x1e0c596877d00e6 0x1dec020878503f2 0x1aac00c87310ef2 0x1c004800f013a) (w 0x1cc0054003801a 0x2400b8009092e 0x2c21e801e801f 0x1cc053886101fe))) (q (q (w 0x54004855109d6 0xc007800900e6 0x89c07d400b800e 0x73c0a6852f0a22) (w 0x3e04e86ab0ef2 0xc740cc81110441 0x23401181f1003a 0x3c09b88b6802b)) (q (w 0x4ec03d803f002a 0x1cc42a884eb004e 0x218401a88850f0a 0x1dec04e86ab014e) (w 0x1374039877d03f2 0x2400680030016 0x2f5c1704003800e 0xc06480fd0356)))) (q (q (q (w 0xe00480a710c2 0x1e0b3837f0231 0xe004807d0005 0x9a005c0730011) (w 0x2e6a005c00b00ae 0xfa417d804710e2 0x2e407880490012 0xd4013802b0c96)) (q (w 0x2c3be80130012 0xc271800900e6 0x3e0178008801b 0x2f0c3704015921e) (w 0x1dfc0098009031a 0x137c27187850efa 0x4006800b0006 0x10c441d80648007))) (q (q (w 0x1c6401987768017 0x2fc007400d8022 0x32460c800a801f 0x164426484a9120a) (w 0x65c0008063019a 0x2e001804909c6 0x253a009c003032d 0x1242c8804f072a)) (q (w 0x3740348684802f 0xc200cc0490002 0x641f683d902ca 0x163c0bf8529028e) (w 0x137c0098007000a 0x12402280370012 0x1600180170002 0x18b400c84cd1209))))))))) (q (q (w 0x5c2c880050b1e 0x24024800b008a 0xc06840058006 0x1e001810507fe) (w 0xdc003800f0019 0x5427180010012 0x28c00440078002 0x1ddc02680de8017)) (q (w 0x1df400887190d5a 0x400580730f0a 0xc0048007000a 0x0) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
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
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1862 := (m.upC 36 0 [37, 52, 4] (by decide))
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
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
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
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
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
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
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
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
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
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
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
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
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
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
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
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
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
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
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
  intro h15 h16 h31 h39 h55 h59 h61 h76 h79 h94 h95 h96 h97 h110 h111 h112 h114 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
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
  have u103 := (R u39 Z1958 39)
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u39 (R u15 Z2402 15) 39) 63)
  have good : Claims4 f s2541302 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z1182,(R u112 Z2255 112),Z3538⟩,⟨(R Z374 u16 16),(R Z1388 u95 95),Z2670,Z3792⟩,⟨(R u15 Z632 15),Z1754,(R u119 Z2891 119),(R Z3926 u76 76)⟩,⟨Z951,(R u112 Z2051 112),(R Z3198 u61 61),Z4047⟩⟩,⟨⟨Z113,Z1227,Z2335,Z3593⟩,⟨(R u65 Z440 65),(R u96 Z1421 96),(R (R Z2724 u55 55) u61 61),Z3828⟩,⟨(R Z693 u16 16),(R u34 Z1810 34),(R (R Z2960 u123 123) u125 125),Z3955⟩,⟨(R u82 Z1000 82),Z2088,Z3318,Z4093⟩⟩,⟨⟨(R u1 Z213 1),Z1265,Z2512,Z3670⟩,⟨(R u15 Z519 15),Z1490,Z2779,Z3874⟩,⟨(R u96 Z817 96),(R u39 Z1868 39),Z3001,Z4005⟩,⟨Z1057,(R u34 Z2119 34),Z3395,Z4129⟩⟩,⟨⟨Z306,(R u82 Z1322 82),(R (R Z2616 u55 55) u59 59),Z3724⟩,⟨Z573,(R (R u96 (R (R Z1654 u94 94) u95 95) 96) u128 128),(R u127 (R u119 Z2841 119) 127),Z3901⟩,⟨(R u82 Z903 82),(R u98 Z1944 98),Z3111,Z4024⟩,⟨(R u82 Z1114 82),(R (R Z2196 u47 47) u59 59),Z3465,Z4159⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1189,(R Z2273 u76 76),Z3543⟩,⟨Z400,(R (R Z1392 u95 95) u123 123),Z2682,Z3800⟩,⟨Z650,Z1766,(R Z2911 u128 128),(R Z3934 u76 76)⟩,⟨Z963,(R u112 Z2057 112),(R Z3202 u61 61),Z4054⟩⟩,⟨⟨(R u65 Z129 65),Z1236,Z2348,Z3602⟩,⟨(R u65 Z449 65),Z1429,(R u119 Z2730 119),Z3835⟩,⟨(R Z718 u94 94),(R u98 Z1827 98),Z2965,Z3959⟩,⟨(R u82 Z1011 82),Z2096,Z3325,Z4101⟩⟩,⟨⟨(R u65 Z231 65),Z1274,(R (R Z2538 u97 97) u114 114),Z3684⟩,⟨Z528,(R (R (R Z1497 u94 94) u95 95) u125 125),Z2787,Z3882⟩,⟨(R u18 (R u1 Z833 1) 18),Z1887,(R Z3013 u114 114),Z4009⟩,⟨Z1069,(R u34 Z2135 34),Z3405,Z4141⟩⟩,⟨⟨(R u39 Z310 39),Z1341,(R u119 Z2627 119),Z3739⟩,⟨(R Z587 u16 16),(R u34 (R u1 Z1663 1) 34),(R u119 (R Z2855 u103 103) 119),Z3912⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R (R (R u39 Z1979 39) u47 47) u55 55),(R (R Z3118 u123 123) u128 128),Z4030⟩,⟨Z1135,(R (R Z2221 u111 111) u123 123),Z3491,Z4163⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u96 Z1213 96),(R (R Z2297 u47 47) u61 61),Z3572⟩,⟨(R u1 Z415 1),Z1398,(R Z2696 u114 114),Z3808⟩,⟨Z664,Z1792,(R (R Z2934 u59 59) u61 61),(R Z3938 u76 76)⟩,⟨(R u18 Z971 18),Z2067,(R (R (R (R Z3227 u94 94) u110 110) u125 125) u128 128),Z4060⟩⟩,⟨⟨Z158,Z1247,(R (R u112 (R (R Z2482 u110 110) u111 111) 112) u128 128),Z3633⟩,⟨Z471,Z1447,Z2753,Z3854⟩,⟨(R (R Z723 u94 94) u110 110),(R u98 Z1837 98),Z2977,Z3983⟩,⟨Z1037,Z2106,Z3335,Z4119⟩⟩,⟨⟨Z244,Z1283,(R u34 (R u18 Z2560 18) 34),Z3703⟩,⟨Z554,Z1508,Z2795,Z3886⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1906 34),Z3071,Z4013⟩,⟨(R u18 Z1077 18),(R u98 Z2157 98),Z3437,Z4149⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),Z1355,Z2647,Z3756⟩,⟨Z618,(R u34 (R Z1729 u2 2) 34),Z2877,Z3916⟩,⟨Z926,Z2011,Z3177,Z4034⟩,⟨(R (R Z1154 u31 31) u55 55),Z2227,Z3498,Z4167⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u96 Z1223 96),(R (R (R Z2323 u110 110) u111 111) u125 125),Z3578⟩,⟨(R u1 Z424 1),Z1410,Z2710,Z3816⟩,⟨(R Z668 u79 79),(R u34 Z1800 34),Z2947,Z3944⟩,⟨(R u18 Z983 18),Z2077,(R u63 Z3266 63),Z4064⟩⟩,⟨⟨(R u1 Z206 1),Z1256,(R (R u112 (R Z2487 u110 110) 112) u128 128),Z3641⟩,⟨Z512,(R (R Z1469 u31 31) u61 61),Z2762,Z3864⟩,⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),(R u39 Z1855 39),Z2994,Z3995⟩,⟨Z1044,(R Z2114 u97 97),Z3349,Z4123⟩⟩,⟨⟨(R Z296 u66 66),(R u18 Z1290 18),Z2598,Z3718⟩,⟨(R (R Z561 u76 76) u79 79),Z1520,(R Z2804 u114 114),(R Z3895 u76 76)⟩,⟨(R u18 Z890 18),(R u34 Z1922 34),(R Z3093 u59 59),Z4017⟩,⟨(R u18 Z1087 18),Z2179,Z3460,Z4155⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R (R Z1367 u31 31) u59 59),Z2655,Z3773⟩,⟨(R u15 Z622 15),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2883 u55 55),(R Z3921 u76 76)⟩,⟨Z937,(R u39 Z2018 39),Z3192,Z4042⟩,⟨(R u119 Z1162 119),Z2243,Z3506,(R u119 Z1162 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1185,Z2257,Z3539⟩,⟨(R Z377 u16 16),(R (R Z1389 u95 95) u123 123),Z2673,Z3793⟩,⟨(R u15 Z633 15),(R u39 Z1763 39),(R u119 Z2892 119),(R Z3929 u76 76)⟩,⟨Z952,(R u112 Z2052 112),(R Z3199 u61 61),Z4048⟩⟩,⟨⟨(R u65 Z125 65),(R u96 Z1228 96),Z2336,Z3594⟩,⟨(R u65 Z443 65),Z1424,(R (R Z2726 u55 55) u61 61),Z3829⟩,⟨(R Z694 u16 16),(R u34 Z1811 34),(R (R Z2961 u123 123) u125 125),Z3956⟩,⟨(R u82 Z1007 82),Z2089,Z3319,Z4095⟩⟩,⟨⟨Z218,Z1267,Z2513,Z3680⟩,⟨Z522,(R (R Z1494 u94 94) u95 95),Z2781,Z3875⟩,⟨(R u112 Z818 112),Z1872,Z3003,Z4006⟩,⟨Z1058,(R u34 Z2122 34),Z3397,Z4130⟩⟩,⟨⟨(R u39 Z307 39),(R u82 Z1323 82),(R (R Z2619 u55 55) u59 59),Z3733⟩,⟨Z574,(R (R u96 (R (R Z1655 u94 94) u95 95) 96) u128 128),(R u127 (R u119 Z2843 119) 127),Z3902⟩,⟨(R u82 Z906 82),(R Z1955 u110 110),Z3112,Z4026⟩,⟨(R u82 Z1115 82),Z2200,Z3467,Z4160⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1192,Z2276,Z3553⟩,⟨Z402,(R (R Z1393 u95 95) u123 123),Z2690,Z3801⟩,⟨Z652,Z1770,Z2912,(R Z3935 u76 76)⟩,⟨Z964,(R Z2060 u103 103),(R (R (R Z3224 u110 110) u125 125) u128 128),Z4055⟩⟩,⟨⟨(R u65 Z130 65),Z1239,Z2349,Z3613⟩,⟨(R u65 Z450 65),(R u96 Z1433 96),Z2736,Z3837⟩,⟨(R (R Z720 u94 94) u110 110),(R u98 Z1828 98),Z2966,Z3960⟩,⟨Z1023,Z2097,Z3327,Z4114⟩⟩,⟨⟨(R u65 Z237 65),Z1277,(R (R Z2539 u97 97) u114 114),Z3686⟩,⟨(R u15 Z529 15),(R (R Z1499 u95 95) u125 125),Z2788,Z3883⟩,⟨(R u18 (R u1 Z836 1) 18),Z1898,(R Z3015 u114 114),Z4010⟩,⟨Z1072,Z2140,Z3412,Z4143⟩⟩,⟨⟨(R u15 Z314 15),Z1343,(R u119 Z2632 119),Z3741⟩,⟨(R Z588 u16 16),(R u34 (R u1 Z1666 1) 34),Z2859,Z3913⟩,⟨Z917,(R (R (R u39 Z1982 39) u47 47) u55 55),(R (R Z3119 u123 123) u128 128),Z4031⟩,⟨Z1141,(R (R Z2222 u111 111) u123 123),Z3493,Z4164⟩⟩⟩,⟨⟨⟨Z88,(R u96 Z1216 96),(R (R Z2299 u47 47) u61 61),Z3574⟩,⟨(R u1 Z417 1),Z1402,(R Z2697 u114 114),Z3809⟩,⟨(R Z665 u79 79),(R (R Z1793 u97 97) u103 103),(R (R Z2935 u59 59) u61 61),(R Z3939 u76 76)⟩,⟨(R u18 Z972 18),Z2068,(R (R (R Z3229 u94 94) u110 110) u128 128),Z4061⟩⟩,⟨⟨Z159,Z1248,(R (R u112 (R (R Z2484 u110 110) u111 111) 112) u128 128),Z3635⟩,⟨Z472,Z1452,Z2755,Z3858⟩,⟨(R u15 Z735 15),(R u98 Z1839 98),Z2978,Z3984⟩,⟨Z1038,Z2109,Z3337,Z4120⟩⟩,⟨⟨Z249,Z1285,(R u34 (R u18 Z2561 18) 34),Z3706⟩,⟨Z558,Z1509,Z2799,Z3890⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1910 34),Z3088,Z4014⟩,⟨(R u18 Z1081 18),(R u98 Z2158 98),Z3451,Z4151⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),(R (R Z1363 u31 31) u59 59),Z2652,Z3763⟩,⟨(R u15 Z619 15),(R u98 Z1735 98),(R Z2880 u55 55),Z3917⟩,⟨Z934,(R u39 Z2014 39),Z3188,Z4036⟩,⟨(R (R Z1155 u31 31) u55 55),Z2231,Z3500,(R (R Z1155 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1224,(R (R Z2324 u110 110) u111 111),Z3579⟩,⟨(R u1 Z426 1),Z1414,Z2719,Z3817⟩,⟨Z671,(R u34 Z1801 34),Z2948,Z3945⟩,⟨(R u18 Z985 18),Z2080,(R u63 Z3269 63),Z4081⟩⟩,⟨⟨(R u1 Z207 1),Z1259,Z2488,Z3644⟩,⟨(R u15 Z513 15),(R (R Z1470 u31 31) u61 61),Z2767,Z3866⟩,⟨(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),Z1862,Z2995,Z3996⟩,⟨Z1048,(R Z2115 u97 97),Z3363,Z4125⟩⟩,⟨⟨(R Z298 u66 66),(R u18 Z1293 18),Z2604,Z3719⟩,⟨(R (R Z563 u76 76) u79 79),(R Z1522 u32 32),(R Z2805 u114 114),Z3896⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1932 98),(R Z3094 u59 59),Z4018⟩,⟨(R u18 Z1094 18),(R (R Z2191 u47 47) u59 59),Z3462,Z4156⟩⟩,⟨⟨Z363,Z1369,Z2656,Z3774⟩,⟨Z628,Z1746,(R Z2884 u55 55),(R Z3922 u76 76)⟩,⟨Z938,(R u39 Z2021 39),Z3193,Z4044⟩,⟨(R u119 Z1168 119),(R u112 Z2250 112),Z3521,(R u119 Z1168 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1186,(R u112 Z2261 112),Z3540⟩,⟨(R Z378 u16 16),(R (R Z1390 u95 95) u123 123),Z2678,Z3795⟩,⟨(R u15 Z634 15),(R u39 Z1764 39),Z2897,(R Z3930 u76 76)⟩,⟨Z960,(R u112 Z2054 112),(R Z3200 u61 61),Z4049⟩⟩,⟨⟨(R u65 Z127 65),Z1231,Z2338,Z3595⟩,⟨(R u65 Z446 65),(R u96 Z1425 96),(R u119 Z2727 119),Z3830⟩,⟨(R Z695 u16 16),(R u34 Z1813 34),(R Z2962 u123 123),Z3957⟩,⟨(R u82 Z1009 82),Z2091,Z3321,Z4097⟩⟩,⟨⟨(R u65 Z225 65),Z1268,Z2525,Z3682⟩,⟨(R u15 Z524 15),(R (R (R Z1495 u94 94) u95 95) u125 125),Z2782,Z3880⟩,⟨(R u112 (R u96 Z819 96) 112),Z1877,Z3004,Z4007⟩,⟨Z1063,(R u34 Z2125 34),Z3399,Z4131⟩⟩,⟨⟨(R u15 Z308 15),(R u82 Z1328 82),(R (R Z2620 u55 55) u59 59),Z3735⟩,⟨Z579,(R (R u96 (R (R Z1656 u94 94) u95 95) 96) u128 128),(R u127 (R u119 Z2847 119) 127),Z3907⟩,⟨(R u82 Z907 82),(R u39 Z1959 39),Z3113,Z4028⟩,⟨(R u82 Z1121 82),(R (R Z2217 u111 111) u123 123),Z3488,Z4161⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1198,Z2281,Z3559⟩,⟨Z404,Z1394,Z2691,Z3803⟩,⟨Z654,Z1780,Z2920,(R Z3936 u76 76)⟩,⟨Z966,Z2064,(R (R (R Z3225 u94 94) u125 125) u128 128),Z4057⟩⟩,⟨⟨Z139,Z1241,(R Z2350 u48 48),Z3620⟩,⟨(R u65 Z452 65),(R u96 Z1438 96),(R u119 Z2739 119),Z3840⟩,⟨(R (R Z721 u94 94) u110 110),(R u98 Z1829 98),Z2969,Z3981⟩,⟨Z1025,Z2102,Z3328,Z4116⟩⟩,⟨⟨(R u65 Z238 65),Z1280,(R u34 (R u18 Z2551 18) 34),Z3688⟩,⟨(R u15 Z530 15),Z1506,Z2793,Z3884⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z1901 u97 97) u103 103),(R Z3016 u114 114),Z4011⟩,⟨Z1074,(R u98 Z2145 98),Z3432,Z4145⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),Z1344,(R u119 Z2633 119),Z3745⟩,⟨(R Z590 u16 16),(R u34 (R u1 Z1668 1) 34),Z2871,Z3914⟩,⟨Z922,(R (R (R u39 Z1983 39) u47 47) u55 55),(R (R Z3120 u123 123) u128 128),Z4032⟩,⟨(R (R Z1151 u31 31) u55 55),Z2223,Z3495,Z4165⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u96 Z1217 96),(R (R Z2300 u47 47) u61 61),Z3575⟩,⟨(R u1 Z420 1),Z1403,(R Z2699 u114 114),Z3810⟩,⟨(R Z666 u79 79),(R (R Z1795 u97 97) u103 103),(R (R Z2938 u59 59) u61 61),Z3942⟩,⟨(R u18 Z974 18),Z2070,(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),Z4062⟩⟩,⟨⟨Z194,Z1251,(R (R u112 (R (R Z2485 u110 110) u111 111) 112) u128 128),Z3637⟩,⟨(R Z483 u2 2),Z1453,Z2757,Z3860⟩,⟨(R (R (R u15 Z745 15) u16 16) u31 31),Z1852,Z2991,Z3985⟩,⟨Z1039,(R Z2111 u97 97),Z3339,Z4121⟩⟩,⟨⟨Z261,Z1286,Z2594,Z3707⟩,⟨(R (R Z559 u76 76) u79 79),Z1510,(R Z2801 u114 114),Z3891⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1911 34),Z3089,Z4015⟩,⟨(R u18 Z1082 18),Z2170,Z3452,Z4153⟩⟩,⟨⟨Z332,(R (R Z1364 u31 31) u59 59),Z2653,Z3765⟩,⟨(R u15 Z620 15),(R u98 Z1736 98),(R Z2881 u55 55),(R Z3918 u76 76)⟩,⟨Z935,(R u39 Z2015 39),Z3190,Z4039⟩,⟨Z1156,Z2233,Z3501,Z1156⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u96 Z1225 96),(R (R (R Z2325 u110 110) u111 111) u125 125),Z3582⟩,⟨Z429,(R Z1416 u32 32),(R (R Z2721 u55 55) u61 61),Z3823⟩,⟨Z681,(R u34 Z1802 34),Z2958,Z3950⟩,⟨(R u82 Z997 82),Z2083,(R (R Z3290 u32 32) u48 48),Z4083⟩⟩,⟨⟨(R u1 Z211 1),Z1262,Z2499,Z3651⟩,⟨(R u15 Z517 15),(R (R Z1471 u31 31) u61 61),Z2768,Z3868⟩,⟨(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47),(R u39 Z1866 39),Z2997,Z3997⟩,⟨Z1051,(R Z2116 u97 97),Z3366,Z4127⟩⟩,⟨⟨Z300,(R u18 Z1299 18),Z2610,Z3721⟩,⟨Z568,(R u96 Z1649 96),(R u127 (R u119 Z2834 119) 127),Z3899⟩,⟨(R u82 Z901 82),(R u98 Z1937 98),(R Z3095 u59 59),Z4020⟩,⟨(R u82 Z1103 82),(R (R Z2193 u47 47) u59 59),Z3463,Z4157⟩⟩,⟨⟨Z366,Z1370,Z2664,Z3787⟩,⟨(R u15 Z630 15),(R u39 Z1751 39),(R u119 Z2888 119),(R Z3923 u76 76)⟩,⟨Z941,Z2027,Z3194,Z4045⟩,⟨(R u119 Z1171 119),Z2252,Z3524,(R u119 Z1171 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1188,(R u112 Z2266 112),Z3542⟩,⟨Z388,(R Z1391 u123 123),Z2681,Z3799⟩,⟨Z637,(R u39 Z1765 39),Z2901,(R Z3932 u76 76)⟩,⟨Z961,(R u112 Z2055 112),(R Z3201 u61 61),Z4051⟩⟩,⟨⟨(R u65 Z128 65),Z1235,Z2339,Z3596⟩,⟨(R u65 Z447 65),(R u96 Z1427 96),(R u119 Z2729 119),Z3832⟩,⟨(R Z697 u16 16),(R u98 Z1826 98),(R (R Z2964 u123 123) u125 125),Z3958⟩,⟨(R u82 Z1010 82),Z2093,Z3323,Z4099⟩⟩,⟨⟨(R u65 Z226 65),Z1273,(R (R Z2537 u97 97) u114 114),Z3683⟩,⟨(R u15 Z525 15),(R (R (R Z1496 u94 94) u95 95) u125 125),Z2783,Z3881⟩,⟨(R u112 (R u96 Z823 96) 112),Z1886,Z3010,Z4008⟩,⟨Z1064,(R u34 Z2134 34),Z3403,Z4132⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),(R u82 Z1329 82),Z2623,Z3738⟩,⟨Z585,(R (R u96 (R Z1657 u95 95) 96) u128 128),(R u127 (R u119 Z2850 119) 127),Z3908⟩,⟨(R u82 Z910 82),(R u39 Z1971 39),Z3117,Z4029⟩,⟨Z1129,(R (R Z2219 u111 111) u123 123),Z3489,Z4162⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u96 Z1210 96),Z2294,Z3560⟩,⟨Z406,Z1397,Z2693,Z3806⟩,⟨Z663,Z1781,(R (R Z2933 u59 59) u61 61),(R Z3937 u76 76)⟩,⟨Z970,Z2065,(R (R (R (R Z3226 u94 94) u110 110) u125 125) u128 128),Z4059⟩⟩,⟨⟨Z146,Z1242,(R u112 Z2479 112),Z3632⟩,⟨Z460,(R Z1444 u76 76),(R Z2751 u125 125),Z3849⟩,⟨(R (R Z722 u94 94) u110 110),(R u98 Z1836 98),Z2972,Z3982⟩,⟨Z1027,Z2103,Z3333,Z4118⟩⟩,⟨⟨(R u65 Z239 65),Z1282,(R u34 (R u18 Z2557 18) 34),Z3697⟩,⟨(R u15 Z531 15),Z1507,Z2794,Z3885⟩,⟨(R u18 (R u1 Z840 1) 18),Z1905,(R Z3017 u114 114),Z4012⟩,⟨Z1076,(R u98 Z2151 98),Z3434,Z4147⟩⟩,⟨⟨(R u15 Z317 15),Z1349,(R Z2644 u123 123),Z3747⟩,⟨(R Z591 u16 16),(R u34 (R u1 Z1669 1) 34),Z2872,Z3915⟩,⟨Z924,(R (R (R u39 Z1984 39) u47 47) u55 55),(R (R Z3122 u123 123) u128 128),Z4033⟩,⟨(R (R Z1153 u31 31) u55 55),Z2226,Z3496,Z4166⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u96 Z1222 96),(R (R Z2302 u47 47) u61 61),Z3577⟩,⟨(R u1 Z421 1),Z1404,Z2700,Z3813⟩,⟨(R Z667 u79 79),Z1799,Z2946,Z3943⟩,⟨(R u18 Z981 18),Z2076,(R u63 Z3265 63),Z4063⟩⟩,⟨⟨(R u1 Z205 1),Z1254,(R (R u112 (R Z2486 u111 111) 112) u128 128),Z3639⟩,⟨(R (R Z509 u66 66) u76 76),Z1464,Z2761,Z3861⟩,⟨(R (R (R u15 Z746 15) u16 16) u47 47),(R u39 Z1854 39),Z2992,Z3986⟩,⟨Z1043,(R Z2112 u97 97),Z3341,Z4122⟩⟩,⟨⟨Z262,Z1288,Z2597,Z3716⟩,⟨(R (R Z560 u76 76) u79 79),Z1519,(R Z2802 u114 114),Z3892⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1917 34),(R Z3092 u59 59),Z4016⟩,⟨(R u18 Z1083 18),Z2174,Z3458,Z4154⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R (R Z1366 u31 31) u59 59),Z2654,Z3769⟩,⟨(R u15 Z621 15),(R u98 Z1739 98),(R Z2882 u55 55),(R Z3920 u76 76)⟩,⟨Z936,(R u39 Z2017 39),Z3191,Z4040⟩,⟨(R u119 Z1159 119),Z2239,Z3505,(R u119 Z1159 119)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u96 Z1226 96),(R (R (R Z2326 u110 110) u111 111) u125 125),Z3591⟩,⟨(R u65 Z437 65),(R Z1420 u32 32),(R (R Z2722 u55 55) u61 61),Z3826⟩,⟨(R Z692 u16 16),(R u34 Z1803 34),(R (R Z2959 u123 123) u125 125),Z3951⟩,⟨(R u82 Z998 82),Z2086,Z3317,Z4091⟩⟩,⟨⟨(R u1 Z212 1),Z1264,Z2511,Z3665⟩,⟨(R u15 Z518 15),(R (R Z1473 u31 31) u61 61),Z2778,Z3873⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),(R u39 Z1867 39),Z2998,Z3998⟩,⟨Z1053,Z2117,Z3392,Z4128⟩⟩,⟨⟨(R u39 Z304 39),(R u82 Z1316 82),(R (R Z2615 u55 55) u59 59),Z3722⟩,⟨Z569,(R u96 (R (R Z1653 u94 94) u95 95) 96),(R u127 (R u119 Z2837 119) 127),Z3900⟩,⟨(R u82 Z902 82),(R u98 Z1943 98),(R Z3096 u59 59),Z4023⟩,⟨(R u82 Z1109 82),(R (R Z2195 u47 47) u59 59),Z3464,Z4158⟩⟩,⟨⟨Z372,Z1375,Z2665,Z3789⟩,⟨(R u15 Z631 15),(R u39 Z1752 39),(R u119 Z2889 119),(R Z3924 u76 76)⟩,⟨Z948,Z2030,Z3195,Z4046⟩,⟨(R Z1176 u95 95),(R u112 Z2254 112),Z3536,(R Z1176 u95 95)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
