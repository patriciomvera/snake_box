import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2404126 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 16107044899) (lf 548875) (lf 548875)) (lf 7315267629) (lf 53331750363153) (lf 1933500)) (node (node (lf 113811198828687) (lf 126458199326806) (lf 113811198828687) (lf 113811198828687)) (lf 12148170901) (lf 14430134471) (lf 3440955)) (node (lf 50029859659795) (lf 1532079) (lf 133056343859362) (lf 3359083)) (node (lf 123156108132496) (lf 58829979623499) (lf 16175177933) (lf 12482723864))) (node (node (node (lf 4765048839) (lf 16107552880) (lf 4765048839) (lf 4765048839)) (lf 11745452175) (lf 123709085524113) (lf 3285391)) (node (node (lf 3422773267) (lf 133055940280416) (lf 3422773267) (lf 3422773267)) (lf 12282388631) (lf 51133398278219) (lf 3342661)) (node (lf 6862900449933387776138) (lf 680003) (lf 127008828350631) (lf 3359091)) (node (lf 1482925) (lf 129207314768011) (lf 132506990739632) (lf 100066027552796))) (node (node (node (lf 2885902347) (lf 113262180548666) (lf 2885902347) (lf 2885902347)) (lf 797232803100295312) (lf 102158438002440724053245970) (lf 3359007)) (node (lf 47830433718291) (lf 136351858475176) (lf 53332555817037) (lf 3359063)) (node (lf 10551960965571011592206) (lf 98530627489893313900199942) (lf 132506789404873) (lf 3187075)) (node (lf 1384489) (lf 1695823) (lf 134156727894226) (lf 100066161770526))) (node (node (node (lf 17043571204107) (lf 15704342595) (lf 17043571204107) (lf 17043571204107)) (lf 133602945163411) (lf 6241820755) (lf 3162411)) (node (lf 118209782210711) (lf 12550824091) (lf 1843297) (lf 3490145)) (node (lf 2214846481) (lf 1646665) (lf 130307900334283) (lf 9664225296)) (node (lf 1400875) (lf 936862535504150670) (lf 16712114357) (lf 12215148598)))) (node (node (node (node (lf 1335431) (lf 16643981347) (lf 1335431) (lf 1335431)) (lf 15906218155) (lf 132505178595533) (lf 25636634718)) (node (node (lf 26940249612303) (lf 136353804124246) (lf 26940249612303) (lf 26940249612303)) (lf 1499191) (lf 15101255893) (lf 3350935)) (node (lf 50031738707987) (lf 1433759) (lf 893029) (lf 3506539)) (node (lf 811043) (lf 58829979607051) (lf 1974385) (lf 14630469656))) (node (node (node (lf 13355835527) (lf 12214362166) (lf 13355835527) (lf 13355835527)) (lf 3288702993) (lf 8265082710607389065360) (lf 3449251)) (node (node (lf 10403111059) (lf 16107044965) (lf 10403111059) (lf 10403111059)) (lf 3825655849) (lf 12765570287955625001034) (lf 3424585)) (node (lf 720662262378037388) (lf 11953940565911115726914) (lf 127558852591782) (lf 3539315)) (node (lf 56628540137479) (lf 1679437) (lf 1990771) (lf 117658213859356))) (node (node (node (lf 11476770955) (lf 12483076154) (lf 11476770955) (lf 11476770955)) (lf 32439150206995) (lf 118211795902611) (lf 3490079)) (node (lf 47830433718279) (lf 33539064487963) (lf 12839352759550854397980) (lf 3490135)) (node (lf 10805829775) (lf 127007486189767) (lf 136905372803273) (lf 3383707)) (node (lf 7046766631) (lf 52232104534087) (lf 2007157) (lf 117658348077086))) (node (node (node (lf 43432789794823) (lf 117661569302606) (lf 43432789794823) (lf 43432789794823)) (lf 1482805) (lf 1745107) (lf 3211569)) (node (lf 963870386419851398) (lf 4094124077) (lf 12987084341976450695200) (lf 3309923)) (node (lf 2214830105) (lf 5436416009) (lf 129758144315562) (lf 123154966773776)) (node (lf 10994736873683535806474) (lf 1712209) (lf 66528306077753) (lf 13825064995)))) (node (node (node (node (lf 89070240874630) (lf 1425475) (lf 89070240874630) (lf 89070240874630)) (lf 15906349229) (lf 114912858284177) (lf 8657969249)) (node (node (lf 97317584773263) (lf 128657491050586) (lf 97317584773263) (lf 97317584773263)) (lf 30239992635415) (lf 16711868617) (lf 3506497)) (node (lf 120407060603027) (lf 3825606689) (lf 57731273252903) (lf 3309933)) (node (lf 1859747) (lf 129206509478091) (lf 13577380161132188991568) (lf 15704342552))) (node (node (node (lf 92918464454791) (lf 123157516910646) (lf 92918464454791) (lf 92918464454791)) (lf 7583703057) (lf 50033618231379) (lf 3383707)) (node (node (lf 14161240211) (lf 131956831289446) (lf 14161240211) (lf 14161240211)) (lf 3825639449) (lf 120410684874907) (lf 3359055)) (node (lf 1302559) (lf 14228750536) (lf 62129454243881) (lf 3309941)) (node (lf 127005875314855) (lf 6241787981) (lf 63228563054643) (lf 126454307012636))) (node (node (node (lf 13624270987) (lf 133053390143546) (lf 13624270987) (lf 13624270987)) (lf 63225610002451) (lf 133605361377491) (lf 3227941)) (node (lf 47832446984211) (lf 1414163272303001626) (lf 6510338127) (lf 3440987)) (node (lf 1318945) (lf 127007083520135) (lf 1117020816129196200) (lf 3506559)) (node (lf 7046897705) (lf 12322848423588720623630) (lf 13724904574675183108148) (lf 126454441230366))) (node (node (node (lf 113809185431687) (lf 126457662455886) (lf 113809185431687) (lf 113809185431687)) (lf 4094107701) (lf 16443416725) (lf 3359031)) (node (lf 10330428900450345598996) (lf 11658617006051033448476) (lf 15101198496) (lf 3424615)) (node (lf 2214797329) (lf 15638012103) (lf 62129722712109) (lf 133050571571216)) (node (lf 6862972516324592599178) (lf 62127843434569) (lf 1693423836756508728) (lf 14630469667)))) (node (node (node (node (lf 2617368583) (lf 15033811040) (lf 2617368583) (lf 2617368583)) (lf 11879702695) (lf 132506252353741) (lf 3187075)) (node (node (lf 1812111379) (lf 15033213024) (lf 1812111379) (lf 1812111379)) (lf 1396146674501730326) (lf 123159665344712) (lf 3195205)) (node (lf 120407194820747) (lf 1441222253529661472) (lf 1612345298024710182) (lf 3441009)) (node (lf 1417379) (lf 129206375243915) (lf 132507057856721) (lf 86871887822876))) (node (node (node (lf 1138699) (lf 131953610063926) (lf 1138699) (lf 1138699)) (lf 132503030849705) (lf 50033618214931) (lf 3424537)) (node (node (lf 117108525670547) (lf 136355146301546) (lf 117108525670547) (lf 117108525670547)) (lf 8120639513) (lf 14698496154) (lf 3211601)) (node (lf 10551681742394114621454) (lf 56630687899719) (lf 66528037642281) (lf 3424633)) (node (lf 127005875298439) (lf 15906480331) (lf 1666395090623021106) (lf 136349911810076))) (node (node (node (lf 95118293082253) (lf 14630469699) (lf 95118293082253) (lf 95118293082253)) (lf 133602945179827) (lf 981902380739747986) (lf 3162407)) (node (lf 47832446984199) (lf 12685107371) (lf 6376087583) (lf 3342685)) (node (lf 53328528793629) (lf 127008023044231) (lf 1630362445917470794) (lf 10939924496)) (node (lf 12416589993) (lf 114912858300559) (lf 136905641320629) (lf 136350046027806))) (node (node (node (lf 113810124955787) (lf 136353267253326) (lf 113810124955787) (lf 113810124955787)) (lf 7852171285) (lf 1540282755446358086) (lf 3506487)) (node (lf 32437673631771) (lf 12685058205) (lf 106994141352965631956762658) (lf 3211625)) (node (lf 123705863954589) (lf 1646729) (lf 132507057873101) (lf 286744)) (node (lf 3288703019) (lf 62127843434513) (lf 16443613373) (lf 15435874339))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 16107462768) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 7315365933) (lf 62128917192721) (lf 16376496316)) (node (node (lf 6420178585566483398790) (lf 128657222615126) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 16443154611) (lf 14430134423) (lf 3506491)) (node (lf 32437673615371) (lf 1532063) (lf 133056612294818) (lf 3391851)) (node (lf 319523) (lf 58829979639883) (lf 16175177901) (lf 548888))) (node (node (node (lf 11208302727) (lf 16241770610) (lf 11208302727) (lf 11208302727)) (lf 11745419407) (lf 132505178546321) (lf 3293443)) (node (node (lf 5570256915) (lf 136354475212896) (lf 5570256915) (lf 5570256915)) (lf 828762948696850582) (lf 51133398278171) (lf 3162439)) (node (lf 1286173) (lf 811075) (lf 127558852821190) (lf 3391859)) (node (lf 98967590600866) (lf 981897982156300426) (lf 132506990543024) (lf 102265050841116))) (node (node (node (lf 5033385995) (lf 117660227125306) (lf 5033385995) (lf 5033385995)) (lf 1466419) (lf 102158438020455122562727954) (lf 3408159)) (node (lf 17044108140551) (lf 136351858458792) (lf 53332555816989) (lf 3408215)) (node (lf 88521357615247) (lf 98531217785703672605851654) (lf 132506789404841) (lf 3219847)) (node (lf 3288670247) (lf 44535523139655) (lf 134156727894194) (lf 102265185058846))) (node (node (node (lf 17043571204103) (lf 16107044931) (lf 17043571204103) (lf 17043571204103)) (lf 133603213598867) (lf 7852433491) (lf 3244331)) (node (lf 118209782145159) (lf 12550758555) (lf 70925010313297) (lf 3514795)) (node (lf 53328528793617) (lf 5436416071) (lf 130307900137643) (lf 113259361976336)) (node (lf 58827831877675) (lf 114363102478478) (lf 16443416757) (lf 12482723875)))) (node (node (node (node (lf 1204363) (lf 16644333688) (lf 1204363) (lf 1204363)) (lf 12685025453) (lf 114912858316945) (lf 8658034801)) (node (node (lf 44533509398543) (lf 123159932829786) (lf 44533509398543) (lf 44533509398543)) (lf 31339772796967) (lf 16711868629) (lf 3375425)) (node (lf 50031738707979) (lf 102266796621982) (lf 958565) (lf 3539307)) (node (lf 1368227) (lf 99739700883462732043010058) (lf 62129722695761) (lf 15033171992))) (node (node (node (lf 11208417415) (lf 113261912113206) (lf 11208417415) (lf 11208417415)) (lf 7583703085) (lf 8855378520966094717072) (lf 3482023)) (node (node (lf 12013723795) (lf 16241279077) (lf 12013723795) (lf 12013723795)) (lf 3825655833) (lf 12765570287955625000986) (lf 3195211)) (node (lf 846764701413228692) (lf 1679561) (lf 127008761233574) (lf 3178869)) (node (lf 10846928731713944436742) (lf 5436448843) (lf 64329148555347) (lf 119857237147676))) (node (node (node (lf 13624254603) (lf 126456320278586) (lf 13624254603) (lf 13624254603)) (lf 63225878454323) (lf 133605361361107) (lf 3522847)) (node (lf 47832447000599) (lf 32439015923739) (lf 12839366271999003951132) (lf 3539287)) (node (lf 10671579279) (lf 113812943986823) (lf 136905372803241) (lf 3408255)) (node (lf 3825606697) (lf 43435743043599) (lf 66528306159701) (lf 119857371365406))) (node (node (node (lf 9961593089371192508422) (lf 119860592590926) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 3825639475) (lf 16443416787) (lf 3162419)) (node (lf 31337759301653) (lf 4094124061) (lf 106390194929471084095471648) (lf 3342691)) (node (lf 53328528777241) (lf 12101532530700077023240) (lf 129207784521898) (lf 126453501706256)) (node (lf 129204361732267) (lf 53331750412365) (lf 1693423836756607080) (lf 13825761358)))) (node (node (node (node (lf 1105927) (lf 13825851470) (lf 1105927) (lf 1105927)) (lf 15906218125) (lf 132506252353743) (lf 1056881)) (node (node (lf 114909770817679) (lf 131956025983066) (lf 114909770817679) (lf 114909770817679)) (lf 11437233557518980268054) (lf 16711950549) (lf 3522881)) (node (lf 120407060603019) (lf 1441184869865881632) (lf 1612345848116297798) (lf 3342701)) (node (lf 434217) (lf 113813212455051) (lf 13577380161132188991536) (lf 16107044888))) (node (node (node (lf 110510650499207) (lf 12214640694) (lf 110510650499207) (lf 110510650499207)) (lf 11216124826914660876304) (lf 63227757764691) (lf 3211535)) (node (node (lf 14161436819) (lf 133056342933606) (lf 14161436819) (lf 14161436819)) (lf 8120639541) (lf 14698561738) (lf 3457359)) (node (lf 18144022454295) (lf 1630279) (lf 66527500755017) (lf 3342709)) (node (lf 127004935774343) (lf 7315529805) (lf 1666395641519816786) (lf 128653330300956))) (node (node (node (lf 11476885643) (lf 136351925076026) (lf 11476885643) (lf 11476885643)) (lf 63225878437907) (lf 120410953375891) (lf 3260709)) (node (lf 30238650327047) (lf 1414163272302936090) (lf 6510338079) (lf 3473755)) (node (lf 18144022470681) (lf 127008023109831) (lf 1117024664621220008) (lf 3539327)) (node (lf 11879653543) (lf 12322848423588720590862) (lf 13724918087123332661300) (lf 128653464518686))) (node (node (node (lf 113810124972175) (lf 128656685744206) (lf 113810124972175) (lf 113810124972175)) (lf 7852204085) (lf 1761367) (lf 3408183)) (node (lf 10330428900450345598984) (lf 12685107381) (lf 1859683) (lf 3457383)) (node (lf 53328528744465) (lf 1712329) (lf 13429720636300764741676) (lf 136349106503696)) (node (lf 8633913991695816810658) (lf 44535523123217) (lf 13872528070710125199416) (lf 14631067738)))) (node (node (node (node (lf 4764852231) (lf 1425509) (lf 4764852231) (lf 4764852231)) (lf 97318524477583) (lf 123709085556881) (lf 3195139)) (node (node (lf 1812127763) (lf 126458870415456) (lf 1812127763) (lf 1812127763)) (lf 1396146124410372118) (lf 136353804878024) (lf 3227973)) (node (lf 120409073901723) (lf 1441222253261226016) (lf 128108608643271) (lf 3457393)) (node (lf 1482915) (lf 129207314800843) (lf 132507057660081) (lf 10469269532))) (node (node (node (lf 1812062219) (lf 133053121708086) (lf 1812062219) (lf 1812062219)) (lf 132503030849681) (lf 63227757748243) (lf 3490073)) (node (node (lf 1237015) (lf 133057014022256) (lf 1237015) (lf 1237015)) (lf 136901614297269) (lf 120410617757850) (lf 3244369)) (node (lf 10551960966121102983190) (lf 56630687948871) (lf 108807456308923179341512744) (lf 3449251)) (node (lf 6715398561535624495238) (lf 15906513101) (lf 134706483716307) (lf 10603487262))) (node (node (node (lf 918828891648401546) (lf 15033172035) (lf 918828891648401546) (lf 918828891648401546)) (lf 133603213615283) (lf 1089988771796639890) (lf 3211559)) (node (lf 118208171532435) (lf 12685107355) (lf 6376054863) (lf 3318163)) (node (lf 18144022437905) (lf 963883583378350214) (lf 1630362445917470762) (lf 11678122000)) (node (lf 11879653513) (lf 114912858267791) (lf 16443662549) (lf 1425443))) (node (node (node (lf 113811198697611) (lf 119861129461846) (lf 113811198697611) (lf 113811198697611)) (lf 93091568025198314593337364) (lf 1540282755446358038) (lf 3522871)) (node (lf 50029859676187) (lf 12684992669) (lf 106994141370980030466244642) (lf 3260777)) (node (lf 123705863954577) (lf 15638012041) (lf 132507057873069) (lf 1335320)) (node (lf 4094009387) (lf 62128917192781) (lf 1999084) (lf 15436374118))))) (node (node (node (node (node (lf 1138823) (lf 16241279011) (lf 1138823) (lf 1138823)) (lf 11879686315) (lf 101553901283135817486237712) (lf 16376496316)) (node (node (lf 1187857) (lf 131955757547606) (lf 1187857) (lf 1187857)) (lf 12685090997) (lf 14430036119) (lf 3522875)) (node (lf 50029859659787) (lf 1499311) (lf 827491) (lf 3441003)) (node (lf 352291) (lf 50033081278475) (lf 15906480301) (lf 13825064984))) (node (node (node (lf 10134610055) (lf 16644423800) (lf 10134610055) (lf 10134610055)) (lf 792729753094504590) (lf 132506252353681) (lf 3326211)) (node (node (lf 12013707411) (lf 15435874405) (lf 12013707411) (lf 12013707411)) (lf 1515577) (lf 51133398212635) (lf 3211591)) (node (lf 85837127663781805736280084) (lf 598083) (lf 127558852821158) (lf 3424627)) (node (lf 1368103) (lf 1053955576194228362) (lf 132506722107568) (lf 10469531676))) (node (node (node (lf 5033517067) (lf 119859250413626) (lf 5033517067) (lf 5033517067)) (lf 32439284441139) (lf 120410953392339) (lf 3440927)) (node (lf 30238650343447) (lf 1531963) (lf 53332555767837) (lf 3424599)) (node (lf 10805829787) (lf 98531217821732469624815622) (lf 136904835915977) (lf 3416479)) (node (lf 3825541159) (lf 44535523139599) (lf 134156727763122) (lf 10603749406))) (node (node (node (lf 43432789811215) (lf 16241279043) (lf 43432789811215) (lf 43432789811215)) (lf 6863008549520194945170) (lf 7852499029) (lf 3309867)) (node (lf 819742003734659206) (lf 1548349) (lf 53332555735073) (lf 3539297)) (node (lf 6509830175) (lf 7047028807) (lf 129758144512202) (lf 117657408552976)) (node (lf 58827831861259) (lf 114363102445710) (lf 1117027414004367540) (lf 12483584058)))) (node (node (node (node (lf 1335435) (lf 12215238710) (lf 1335435) (lf 1335435)) (lf 15906250925) (lf 123709085573321) (lf 8658034785)) (node (node (lf 44533509398537) (lf 14630559834) (lf 44533509398537) (lf 44533509398537)) (lf 31339772796951) (lf 15101255881) (lf 3440961)) (node (lf 87421711769747) (lf 4094107697) (lf 1892455) (lf 3178861)) (node (lf 1400995) (lf 99740291179273090748661770) (lf 62129722499121) (lf 827416))) (node (node (node (lf 13356032135) (lf 117659958689846) (lf 13356032135) (lf 13356032135)) (lf 3288670225) (lf 8855446076609772716176) (lf 3514795)) (node (node (lf 14161207443) (lf 16643981413) (lf 14161207443) (lf 14161207443)) (lf 8120639543) (lf 12765570287955624935450) (lf 3244363)) (node (lf 846763051944411276) (lf 1745097) (lf 1908841) (lf 3228021)) (node (lf 10847144904496058220550) (lf 6241755211) (lf 64329148555315) (lf 123155772080156))) (node (node (node (lf 10403045515) (lf 128655343566906) (lf 10403045515) (lf 10403045515)) (lf 32439284424723) (lf 120410819158163) (lf 3178789)) (node (lf 30238650327059) (lf 11584825526706189451290) (lf 6510338139) (lf 3359067)) (node (lf 10671546511) (lf 127008023060679) (lf 132506789159081) (lf 3441023)) (node (lf 3288670217) (lf 12322848423588720623686) (lf 66528306159669) (lf 123155906297886))) (node (node (node (lf 113809185431691) (lf 123159127523406) (lf 113809185431691) (lf 113809185431691)) (lf 4094074931) (lf 2007253) (lf 3277107)) (node (lf 31338296188951) (lf 4094074909) (lf 12987084341976450596896) (lf 3359079)) (node (lf 2214830097) (lf 14027399367) (lf 1941613) (lf 128652524994576)) (node (lf 129204227498123) (lf 62127843434573) (lf 13872528070710125199416) (lf 14362001443)))) (node (node (node (node (lf 1006706695) (lf 14362722390) (lf 1006706695) (lf 1006706695)) (lf 11879702699) (lf 123709085573265) (lf 1056865)) (node (node (lf 7674638247921714299016) (lf 133055537627226) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1396146674501828646) (lf 16711950537) (lf 3547567)) (node (lf 120409073885339) (lf 1441222253529727024) (lf 1612345848116297766) (lf 3285391)) (node (lf 10773348927599370633250) (lf 129207314784459) (lf 13577380161132188794928) (lf 16241279000))) (node (node (node (lf 109960827576454) (lf 126456051843126) (lf 109960827576454) (lf 109960827576454)) (lf 132503030849709) (lf 63228026200147) (lf 3244303)) (node (node (lf 7748434236364146507923) (lf 136354877866086) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3825541145) (lf 120410617757850) (lf 3490127)) (node (lf 18144022421519) (lf 47834058006599) (lf 66527500754985) (lf 3252619)) (node (lf 127005875364007) (lf 7315628109) (lf 1666395641519816754) (lf 131951865233436))) (node (node (node (lf 13624369291) (lf 13825065027) (lf 13624369291) (lf 13624369291)) (lf 92487031301390908245950482) (lf 133605092909203) (lf 3309861)) (node (lf 47830836371463) (lf 1414162721943142426) (lf 6376087639) (lf 3490139)) (node (lf 18144022470673) (lf 118211393151111) (lf 1925227) (lf 9663873040)) (node (lf 12416524455) (lf 12322848423038629232654) (lf 16712114419) (lf 131951999451166))) (node (node (node (lf 113811198713999) (lf 131955220676686) (lf 113811198713999) (lf 113811198713999)) (lf 4094074901) (lf 52232641470487) (lf 3424567)) (node (lf 1269787) (lf 12685107373) (lf 63229100089443) (lf 3506535)) (node (lf 6509830169) (lf 15638077641) (lf 13429734148748914294828) (lf 10469212184)) (node (lf 8633913990596238000266) (lf 62128917192783) (lf 16712114409) (lf 15033172003)))) (node (node (node (node (lf 2617434119) (lf 15436464230) (lf 2617434119) (lf 2617434119)) (lf 11879702671) (lf 132505178579089) (lf 3227907)) (node (node (lf 3422740499) (lf 128657893703776) (lf 3422740499) (lf 3422740499)) (lf 12416639155) (lf 136354475966664) (lf 3260741)) (node (lf 120409073868947) (lf 581699) (lf 128108608643239) (lf 3482023)) (node (lf 1417385) (lf 120410416439435) (lf 132506789224625) (lf 10940022812))) (node (node (node (lf 2885804043) (lf 136351656640566) (lf 2885804043) (lf 2885804043)) (lf 132503030833297) (lf 63228026183699) (lf 3522841)) (node (node (lf 17044108140563) (lf 136355548954736) (lf 17044108140563) (lf 17044108140563)) (lf 136901614297257) (lf 120410617757850) (lf 3277139)) (node (lf 10551960966121102983182) (lf 47834057990151) (lf 108807751488355205353373736) (lf 3473785)) (node (lf 8486322021408760414342) (lf 15906480269) (lf 134706483716275) (lf 10940039198))) (node (node (node (lf 918828892453707914) (lf 827459) (lf 918828892453707914) (lf 918828892453707914)) (lf 133602810945683) (lf 1089990970819895442) (lf 3260711)) (node (lf 118209782145171) (lf 103916399648939) (lf 6376054815) (lf 3375457)) (node (lf 2214846489) (lf 1035941177416278150) (lf 1630362445917274154) (lf 100065222246416)) (node (lf 15637815465) (lf 113813078204559) (lf 16443662517) (lf 1425571))) (node (node (node (lf 113810124955783) (lf 123159664394326) (lf 113810124955783) (lf 113810124955783)) (lf 12416622771) (lf 1540282755446259734) (lf 3359035)) (node (lf 50031738724379) (lf 851282596235411612) (lf 133606435250403) (lf 3309929)) (node (lf 123705863938193) (lf 1663051) (lf 15906726093) (lf 1425432)) (node (lf 7315234859) (lf 53331750395921) (lf 16376496316) (lf 15704342563))))) (node (node (node (node (node (lf 1204359) (lf 16241680498) (lf 1204359) (lf 1204359)) (lf 12684992683) (lf 123709085573325) (lf 1056863)) (node (node (lf 26939175854089) (lf 133055269191766) (lf 26939175854089) (lf 26939175854089)) (lf 16443220149) (lf 118211594469526) (lf 3277117)) (node (lf 50031738740763) (lf 1499295) (lf 860261) (lf 3457387)) (node (lf 417827) (lf 58829174300683) (lf 1080994218401956012) (lf 14362001432))) (node (node (node (lf 11208351879) (lf 102266795671606) (lf 11208351879) (lf 11208351879)) (lf 1450033) (lf 8855446076609906966728) (lf 3350935)) (node (node (lf 14161191059) (lf 15704342629) (lf 14161191059) (lf 14161191059)) (lf 3825655861) (lf 50033349713947) (lf 3293511)) (node (lf 103914654638235) (lf 630857) (lf 1044962122311188646) (lf 3506547)) (node (lf 56628540153895) (lf 1053962173263995018) (lf 1085497268139327664) (lf 113260167282716))) (node (node (node (lf 9597722763) (lf 123157785346106) (lf 9597722763) (lf 9597722763)) (lf 63225610018867) (lf 133605092925651) (lf 3473695)) (node (lf 47830836387863) (lf 33539064487979) (lf 53332555702301) (lf 3473751)) (node (lf 10805829783) (lf 118211393167559) (lf 136904835915945) (lf 3359103)) (node (lf 2751782921) (lf 44535523106831) (lf 133605831098546) (lf 113260301500446))) (node (node (node (lf 43432789794827) (lf 16643981379) (lf 43432789794827) (lf 43432789794827)) (lf 8929061900174174208146) (lf 6241820693) (lf 3326251)) (node (lf 963870386419851410) (lf 4094124085) (lf 12987084341976450695248) (lf 3162467)) (node (lf 18143888220177) (lf 7047094345) (lf 129758144512170) (lf 119856431841296)) (node (lf 10994520700901422022666) (lf 113813011087502) (lf 2039929) (lf 548899)))) (node (node (node (node (lf 1335443) (lf 12483674170) (lf 1335443) (lf 1335443)) (lf 12684992653) (lf 132505178595529) (lf 1056889)) (node (node (lf 114908697059469) (lf 126458467762266) (lf 114908697059469) (lf 114908697059469)) (lf 31339772698647) (lf 16711950551) (lf 3473729)) (node (lf 120407194837147) (lf 4094107681) (lf 57731273482311) (lf 3244397)) (node (lf 1466531) (lf 120410416455883) (lf 62129454063665) (lf 15435874328))) (node (node (node (lf 7305658333200028598407) (lf 119858981978166) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 7583703081) (lf 1728595) (lf 3547567)) (node (node (lf 12013756563) (lf 128658296356966) (lf 12013756563) (lf 12013756563)) (lf 66524279136281) (lf 12765570287405265141786) (lf 3342667)) (node (lf 846764701413179532) (lf 1745101) (lf 66528037642343) (lf 3277173)) (node (lf 127005338443943) (lf 7315497035) (lf 64329148424243) (lf 10469810204))) (node (node (node (lf 11476787339) (lf 131953878499386) (lf 11476787339) (lf 11476787339)) (lf 63225878470707) (lf 133604958691475) (lf 3195173)) (node (lf 47830836371475) (lf 1414163272303001642) (lf 6510338135) (lf 3391835)) (node (lf 720663361889681550) (lf 118210990497927) (lf 1080992019110232232) (lf 3473791)) (node (lf 7046832169) (lf 100948774286038799349235726) (lf 66528305913909) (lf 10604027934))) (node (node (node (lf 87420906365063) (lf 13825253454) (lf 87420906365063) (lf 87420906365063)) (lf 7852171315) (lf 1745045) (lf 3391797)) (node (lf 84626873552489231146975240) (lf 4094009373) (lf 15101206689) (lf 3408231)) (node (lf 6509830173) (lf 1646791) (lf 62129722712141) (lf 131951059927056)) (node (lf 129204361715851) (lf 53331750412361) (lf 1693423836756607032) (lf 14362632278)))) (node (node (node (node (lf 1543626759) (lf 14631157850) (lf 1543626759) (lf 1543626759)) (lf 97318524510351) (lf 132505178595473) (lf 3162371)) (node (node (lf 7674638256168252850316) (lf 136354072559706) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1396146674501828630) (lf 1117015867253227720) (lf 3178821)) (node (lf 120407194820755) (lf 1441222253529727008) (lf 1612345848116068390) (lf 3375473)) (node (lf 1384611) (lf 120410282221707) (lf 13577380161131920359472) (lf 16643981336))) (node (node (node (lf 109962438189190) (lf 128655075131446) (lf 109962438189190) (lf 109962438189190)) (lf 97318524493969) (lf 63228026216531) (lf 3375385)) (node (node (lf 46732801122323) (lf 131957099724906) (lf 46732801122323) (lf 46732801122323)) (lf 8120639529) (lf 14698561690) (lf 3178833)) (node (lf 17044242358287) (lf 56630151028807) (lf 66528037642313) (lf 3375481)) (node (lf 127005338427527) (lf 14027432139) (lf 1666395641519685682) (lf 133051376877596))) (node (node (node (lf 13624500363) (lf 14362001475) (lf 13624500363) (lf 13624500363)) (lf 92487031319405306755432466) (lf 133605361344659) (lf 3326245)) (node (lf 47832447049751) (lf 12685107379) (lf 6376087631) (lf 3244381)) (node (lf 2214846493) (lf 127007486173319) (lf 59930565173291) (lf 86871082516496)) (node (lf 15637749927) (lf 114912858300615) (lf 136905641320661) (lf 133051511095326))) (node (node (node (lf 96217938911371) (lf 133054732320846) (lf 96217938911371) (lf 96217938911371)) (lf 7852236853) (lf 47834326425623) (lf 3473719)) (node (lf 17044376608779) (lf 12685107357) (lf 106993846205060452603936802) (lf 3178857)) (node (lf 6509830161) (lf 1908937) (lf 16175177963) (lf 10603446296)) (node (lf 1417261) (lf 53331750412305) (lf 136905574121656) (lf 15033720928)))) (node (node (node (node (lf 4764917767) (lf 15704899690) (lf 4764917767) (lf 4764917767)) (lf 11745452199) (lf 132506252353737) (lf 3260675)) (node (node (lf 5570224147) (lf 131956428636256) (lf 5570224147) (lf 5570224147)) (lf 12416639143) (lf 1794139) (lf 3293509)) (node (lf 120409073868939) (lf 614467) (lf 128108608413863) (lf 3506545)) (node (lf 1482921) (lf 129206509461643) (lf 132506990739664) (lf 11678220316))) (node (node (node (lf 5033287691) (lf 12482797626) (lf 5033287691) (lf 5033287691)) (lf 132503030800529) (lf 102157552558725185994768402) (lf 3522845)) (node (node (lf 30238247673875) (lf 136355683172466) (lf 30238247673875) (lf 30238247673875)) (lf 136351858475188) (lf 53332555817045) (lf 3342675)) (node (lf 10551960966121102950414) (lf 56630151012359) (lf 136905372803303) (lf 3539321)) (node (lf 8486322024707295297670) (lf 1062963875027697804) (lf 134706483585203) (lf 11678236702))) (node (node (node (lf 1171471) (lf 15435874371) (lf 1171471) (lf 1171471)) (lf 133603213631667) (lf 1744981) (lf 3309863)) (node (lf 118208171532423) (lf 12550824107) (lf 6375989279) (lf 3440993)) (node (lf 53328528793625) (lf 1035945575462789254) (lf 1630361895557480490) (lf 102264245534736)) (node (lf 8560118009301034123400) (lf 114363102478534) (lf 16712114389) (lf 12214255651))) (node (node (node (lf 113811198697607) (lf 14362124374) (lf 113811198697607) (lf 113811198697607)) (lf 12685058227) (lf 12617996332616565440534) (lf 3391803)) (node (lf 32437673615379) (lf 1532087) (lf 128658297348258) (lf 3342697)) (node (lf 88521290514576) (lf 50033081294923) (lf 15906726061) (lf 12214255640)) (node (lf 4094042157) (lf 62128917192777) (lf 1999036) (lf 15704809578))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d6a460c5090ae5 0x13441e648c38462 0xc8c28948c587ea 0x62428a48c7863a) (w 0xdcc19848c98306 0xf9c1b683e29197 0x233e3a486ec919b 0x1a2c320c7490c81)) (q (w 0x228a469c13b11a3 0x1a2a46ac89b0a5e 0x41c09d48d78e92 0x214c266816511b3) (w 0xf8a46dc8970fb2 0x237e03a88dd8816 0x1a42349c62f0d25 0x2386324831b0c5a))) (q (q (w 0x1a34471c73b0e71 0x239e18d85ed11cb 0x1c6639c873b0e31 0x211a474c2310635) (w 0x13f429148eb820e 0x23be320873691db 0x1ce639c873b0dbd 0x23ce2f788f189da)) (q (w 0x23d60b284d309d9 0x212a47bc52f0bd5 0x1b7247cc88f020e 0x1d1c30448fb8c82) (w 0x1d2439b48fd8c62 0x24063a4874691ff 0x13b4481c6090dba 0x241e4678736920b)))) (q (q (q (w 0x1d5a33ec7490cf9 0x13b2484c7d50806 0x18ac379490b82ee 0x1cda487c519121b) (w 0x244630489019202 0x23fc338491391ee 0x24561cd84b291ff 0x232a48bc1d70aa5)) (q (w 0x24661f288cb876e 0xcc248dc7490e2d 0x192a208c40b0822 0x1cd4387491d8c5e) (w 0x15ce0ca85730ca2 0x247e44984c30f69 0x1d4a490c7510c11 0x192e32586090c5e))) (q (q (w 0x1ed2491c33307cd 0xbac3d5492585d6 0x41c09e4927862e 0xf9a495c1651253) (w 0x13425c49199232 0x133426987ca925b 0x222c26c87cc925f 0x5843b4492f925e)) (q (w 0x1b74276493182ca 0x63c13180109267 0x24de20a83e4926b 0x95432687410cd5) (w 0xab414a4255832a 0xdc428f85508cd7 0x164448d86ec9273 0x57c062813e8ddb))))) (q (q (q (q (w 0x24ee13e82649237 0x24f610382090bf9 0x167a49fc67d0d15 0x11a446549418aee) (w 0x12e425b84f11287 0x251e2ea85c4928b 0x424a4c5770ac9 0x1b8c370494b8fde)) (q (w 0x1aca4a7c691129b 0x18543e646b38e3a 0x254e30a878a92a3 0x19d235ac6e30d69) (w 0x13543e546298c52 0x1b363a486cc8ceb 0x1d1433f49558dba 0x255e30a88468cff))) (q (q (w 0x424acc6151115 0x1fdc00847f38fe6 0x1f963f2801092b7 0x195c19486270d41) (w 0x257e1a983de92bb 0x12e24b0c74d0c11 0x253c18c4963871e 0x135c26d887a929f)) (q (w 0x134426d887c92cb 0x21b4040881892cf 0x21a4040881492d3 0xcc24b4c969099e) (w 0x1374434496b880e 0x136c3e4496d8f8e 0x19c24b6c96d09be 0x23fc14c496f8e92)))) (q (q (q (w 0x25ce47285ee92e3 0xa644bac96f0d15 0x25e612182d092ef 0x12ca4bdc62d0cf1) (w 0x1b124bec4f11196 0x2606322897f8e76 0x1d24360498388fa 0x19124c2c7370d83)) (q (w 0xeec2fd49878c52 0x1f863f080109313 0x19224c5c6c10db9 0xab4451462d8c5a) (w 0x188433646499062 0x68a12bc65304ae 0x1a5c19446218fde 0x65431386568cdb))) (q (q (w 0x195e05684b68c4f 0x1fbe26e84cf0f99 0x1de03c80771025 0x170a4c6c5810b3d) (w 0x13f42b3498f8baa 0x1ac63a486b09323 0x1d1436749938dba 0x1f624cbc6c3132b)) (q (w 0x183c44449998c1e 0x267635986469337 0x267e30586111145 0x228a4d0c5810b45) (w 0x14a24d1c6150c1e 0x269e0d789a58a86 0x20524d4c90d0d8d 0x20a4d5c7bf09ba)))))) (q (q (q (q (q (w 0x26b61f283df00a2 0x1efa4d7c983027d 0x1f224d8c81309be 0x136443d46758cea) (w 0x12ca33ac67509ba 0x235c3a349b3873a 0x1ec246bc6090632 0x21424dac84b05d6)) (q (w 0x225a3dbc7b705d6 0x145a4dbc7d909b2 0x137c43c49b98a5e 0x137444449bb8fb2) (w 0x238409f49bd8fb2 0x26fe3ee801091c3 0x1f223f5c7eb0021 0x1fbe3f7887d09a6))) (q (q (w 0x270644d84d30fa1 0x1f5c4e1c4f50fa5 0x271e27a889c938b 0x27264e284d31142) (w 0x1fde3fb84d30f79 0x272e0e981d70b49 0x168c2d083750aa1 0x1d463718750939b)) (q (w 0x22f24e7c64b027d 0x267e4cf889f0c1a 0x27461b983770b49 0xf9c1b983b70859) (w 0x18ac38d49d387ca 0x81c108856893ab 0xcb4197842c93af 0x1c063a4870093b3)))) (q (q (q (w 0x1c662c887190be1 0xafa4edc35707c9 0x1c9215fc2c1033e 0x1a0634082c18e76) (w 0xf9c4eec3b7074d 0x1d2439049df87ca 0x278e1aa83e493c3 0xcc24f2c1d90481)) (q (w 0x1d1433949e7888a 0xd541f349e98e46 0x27b639b85f093d7 0x27be06f80db0021) (w 0xb424f8c3e907c9 0x185a4f9c317127e 0xc32689f58e82 0x172c2f749f7832a))) (q (q (w 0x1c8e3a2872293f3 0x27a62da89e9052d 0x1c8431887370bdd 0x23fc2f747218c0e) (w 0x1c842db8475052e 0xab445c44758c0e 0x186430b80028e43 0x18661b6835e8c2f)) (q (w 0x90c3188671052d 0x23fc2f846318e6e 0x18641f146718532 0xab43cb461987ce) (w 0xab440649fb8556 0x27fe08d84b693fb 0xcc2500c2af0eed 0x18bc3424a03881e))))) (q (q (q (q (w 0x281615785ee8c5f 0x15aa280c1910a01 0xf9a503c05300aa 0x1442b54a098736) (w 0xab418d4a0b809e 0x27b629789ec941b 0x159a507c52f0be1 0x18ac3474a118aee)) (q (w 0x134426987c68c57 0x21b426f87cc9427 0x24bc1cd8a139426 0x285e2e485fa942b) (w 0x27ce30382eb13e5 0xc6c315c62b0e35 0xb942ff4a198b2a 0x17ea50ec5c91437))) (q (q (w 0x93c4f94a1f8aee 0x1ddc269878a9443 0x20c426987c09447 0x289e12785b8944b) (w 0x42514c2ab0f15 0x11b42f247f78fee 0x28b64ba82969457 0x15b450b4a2f862e)) (q (w 0x134c3df4a318b66 0x17242ff4a339032 0x28de08e84b6946b 0x28e644e84d30fa5) (w 0x17ea51dc71d0e0d 0xb4251ec601050e 0x15b42fd4a3f849e 0x1c0e3a287029483)))) (q (q (q (w 0x161a521c46b08b5 0x1cec3824a458b36 0x1c962d985590e4a 0x1562523c5410b3d) (w 0x15b42cf4a498ada 0x293611385a49497 0x293e03e8081137d 0x23a2528c52d0be1)) (q (w 0x177c2ff48e98c0e 0x2956461882094a7 0xcc252bc607141d 0x296624383470912) (w 0x296e243836f06b9 0x1bc252ec4510979 0xd4c1f346f18e76 0x298602683e294bf))) (q (q (w 0x298e015802d090d 0xf7a040c08107c5 0x7742a84a65868e 0xcc22a8c59f0b46) (w 0x12341984a6788da 0x82c17e4a698912 0x29b61aa848694d7 0xcc2537c17909e1)) (q (w 0xdbc1984a71892a 0x29d60a484f094e7 0x25aa518ca310ab1 0x104c1ef4a77881a) (w 0x1dee3bd801094f3 0xca400189f50d2d 0x91412689f68d2f 0x65e0cb801093eb))))))) (q (q (q (q (q (q (w 0x126a20fc41f0661 0x29f61958a7b865e 0x259443584d510d1 0x25764ae819492cb) (w 0x13c253fc2270b4d 0xb943004a8186e6 0x2a1623685fa9507 0x2a1e3b284db0ec5)) (q (w 0x2a2640984db1029 0x2a2e44284db10e9 0x205a546c62f05a1 0x1df2547c81509aa) (w 0x2062548c80d0556 0xd6a549c81309a2 0x100c2764a9586de 0x2a66371871e952f))) (q (q (w 0x12da54dc3950971 0xe6c1ef4a9d8896 0x2a861b78486953f 0x2a8e14b89750635) (w 0x161a12bc2570329 0x17041dc82110ac2 0x13a2552c5ff0bf6 0x2aa609d8aa791f6)) (q (w 0x4ea555c4510965 0x190a556c4dd018e 0x24042f74aaf8e8a 0x240c27449018c12) (w 0x12a44ca874a9563 0xe1434b4ab38c12 0x13f42e0437f86fe 0x17fc10885fa870b)))) (q (q (q (w 0x12cc02a83a4956b 0x261c09f4ab7896e 0x25cc18b4ab9852e 0xb2c2dc49738c1e) (w 0x17242f54abb8abe 0x2af629185c10a5a 0x13b255fc53f0b49 0x1b3a560c47d1316)) (q (w 0x10c434b46cf955e 0x1d3c3044aaf8872 0x1bcc561c71d0e9f 0x2b1629685a48de7) (w 0xae418d85f1044e 0x29c62498a70958f 0x12b220fc419083d 0x2482564c38301f6))) (q (q (w 0x1b4a565c6d50dc6 0x157c25487070e3a 0x23ec27646d38706 0x1941fb813d0e0f) (w 0x23ee07c813a8e3b 0x2b3629788f10be1 0x2b3e55680c71305 0x26b2568c353090d)) (q (w 0x2982569c3e5004e 0x25542744a6180aa 0x1a243574ad58956 0x2b5e001838d0c4a) (w 0x2b663be82b90be1 0xe4456dc57d0ac9 0x2b7e03983e495bb 0x1712370ca990dc1))))) (q (q (q (q (w 0x57c3be4a998486 0x13b44c983cc95c3 0xa5c4bd86c89327 0x2b8e4c3829692f7) (w 0x32c3be4ae58276 0x182c2bb882095cf 0x11ec4c0813e95d3 0x2bb6383813a95d7)) (q (w 0x4ea577c3f50b21 0x2bc606b89839306 0x13b2579c3ef09d9 0x1d2419486dd0802) (w 0x182455887470982 0xc31286890d42 0x1f6c40880d5019e 0xfd44104af59036))) (q (q (w 0x1b742bb8af789da 0x2be630487470e92 0x5ce3ad81730ef9 0x1d4630487510d91) (w 0x192c46c4afb88fa 0x1d2e3a5860895fb 0x2bfe3df8afd101d 0x130c580c2f70f3d)) (q (w 0x1efa582c5ff1607 0x1a841944b0795c2 0x3b6076877c8d43 0x1df2584cae708f9) (w 0x176c2e04b0b82ea 0x2bfa587c4fd161b 0x2c463df84d902be 0x12ba589c64b0275)))) (q (q (q (w 0x2b542608ad71596 0x189434486bf0882 0x57c06180bd0006 0x1f6c408877d1622) (w 0x1334239845f0aaa 0x2c5640787bf020e 0x2c5258bcb110ef9 0x2c5601c83c1060e)) (q (w 0x208429786f30a25 0xa861508a588de7 0x441508b151031 0x176c2e2826104be) (w 0xa8619785a90fba 0x14bc28989070be1 0xccc2bb881d1042 0xf9a483c2af090e))) (q (q (w 0x121400880e500f2 0x1f743be89070156 0x170427985c5101a 0xa8424588250bb6) (w 0x1bb428942a1902e 0x57c5828ab08ddb 0x241e06587bf1622 0x241c03985770859)) (q (w 0x13842eb832f0efa 0x17da483c80d102a 0x1b42168599053a 0x206448382610022) (w 0x1f742eb85c50926 0xd7c1ef83e7065e 0x35c49a8b16920f 0x58c48249358f7e)))))) (q (q (q (q (q (w 0x1efc49a806d0eb6 0xafc0ef493587d2 0x16642cd81a3006a 0x44216825d0af6) (w 0x6fc49a807900e6 0x138440a87dd101a 0x58c57a8afe806b 0x1dc03687bf0eb6)) (q (w 0x98412f80110072 0xcbc3ee85c5006a 0x176c40a83c108be 0x241c1af83df07ce) (w 0x1644561871a806b 0x206453c88210a5e 0xfa44838825006a 0xa84547835f07be))) (q (q (w 0xd640b881d0ada 0x1de29783f50e31 0x1df426b817515f1 0x6fe1978a691032) (w 0x77e06581751581 0x1d3439d86c51611 0xcec26b880d0c12 0x2b8457c42a1903a)) (q (w 0xa8418384d70f7e 0xa8424988188543 0x14bc1fa86ec8543 0x1b1637186c8857f) (w 0x2072364c0d715f5 0x13cc2bb86ed8de6 0xcec26b85db0b82 0x6fc40a82a1104a)))) (q (q (q (w 0x207440b80351026 0x6fe3178752806b 0xd2150c60905aa 0x244c41040358966) (w 0x1c662b08b0c8de7 0x1a5433d4035806a 0x182414b87530cf7 0x1d3606582af0e37)) (q (w 0xf7a483c1751561 0x139a49ac3e30052 0x941f34ac39206 0x121a57aca6d06aa) (w 0xabc199880d01c6 0x1df44128077057e 0x29a424588131032 0x2a3203bc32f15ea))) (q (q (w 0x18243df8753020e 0x9fc4078265060e 0x1f742ff82e505ae 0x176c2e280070486) (w 0x13cc03b8a8f006a 0x15dc2ed88210b82 0x205c01a881d0ada 0xd638c84b30e32)) (q (w 0xd203bc4131269 0x29c440c4035961e 0x20942bb88210c22 0xd6197803515d2) (w 0xafe1ef893506bd 0xd438cc57d0661 0x2a362348330806b 0x4ea01ac0350afa))))) (q (q (q (q (w 0x1d4423c4ae981ae 0x1df257dc33b15f3 0x1cdc56c4aff8572 0x1a7c36d87309613) (w 0x144a587c3290ba2 0x6c42924b118a5e 0x1a6c1944b158a8e 0x2b0e1fa8ac28d37)) (q (w 0x148c292802d06b5 0x14aa58cc52d162f 0x5442764b1b86ae 0x148c48b852a963b) (w 0x2c7e01383e4922f 0x2c1a590c5d50bf5 0x2c824f7c7dd13de 0xe542594b07806a))) (q (q (w 0xafa592c8171647 0xcc453b8b278722 0x153e0eb854e9653 0xca2595c1070959) (w 0x13cc2e0469f8d3e 0x17c2597c5c9165b 0x2c1c24e4b319222 0xb6402381f09667)) (q (w 0x15a44eb83bf07c6 0x17aa023c391080e 0x11c40984d71222 0x2ccc2fd86010b92) (w 0x182c19880350fba 0x208458388250a5e 0xcc45918817103a 0xefe39c85ea808f)))) (q (q (q (w 0x14f239cc9070ef9 0x241e28985190392 0xc5a488c4190aa1 0x1efc18389fd02ee) (w 0x1a2c34282d3020e 0x1d1c3a987490d2a 0x1834172880f0c12 0x18043ad81e105b2)) (q (w 0x10742b488191526 0x154420483b7083e 0xcc401a8b21104a 0x2c044074047808e) (w 0x2c92342c10701f6 0x2032023c331008e 0x1b523a3c80f05fe 0x6fc30446d58dc6))) (q (q (w 0x1d2606b8296837f 0x11a379c6f31039 0xd42fd40478bb6 0xb42023c047164b) (w 0x5a44f941bf837e 0x159402b83a29667 0x24545474b358ace 0x2ce62ed85fa966f)) (q (w 0x7c2573cae71019 0x2c5a16ec2dd040e 0x180259dc48f0bea 0x171c2b2805705ba) (w 0xd4023899109fa 0x14b42f540478fba 0x167a3eec825162e 0x1944e74b3d8a7e)))))))) (q (q (q (q (q (q (q (w 0x2d0615c8972967f 0x203a5a1c0650279 0x182c4124b4585a6 0x64427f4b479642) (w 0x99e0c7826689ff 0x140a0ddc18b0375 0x6340f845038322 0x7ce0c681f283e3)) (q (w 0x6f20fac18d03e9 0x63c13241bd8316 0x24ee0c7893a84cb 0xb72527c079149d) (w 0x6140f442dd831e 0x23de30588f683d3 0x174229dc5070a75 0x185447a45d18a16))) (q (q (w 0xd1618e834491eb 0xe2a1c6c31f0719 0x141c29e438b863e 0x174e28585d28a7b) (w 0x15d20d5c1830355 0xc8422145758a12 0x10fe190843e8887 0x79a220c3210881)) (q (w 0x60c0d641e7830a 0xd0e18e8342835b 0x13e21a0c31d0681 0x62427b44f98312) (w 0x13ee0c484fa89ef 0x1fba48dc4d31235 0x1834502496992d2 0x236626c88d8940b)))) (q (q (q (w 0x24aa54bc611152d 0x61c12a492b89a6 0x2b5e18f8ad684ab 0xdfa560c4cf1581) (w 0x13444c9437f863e 0x1c7626f871c9327 0x2aba567c4d3159d 0x134c5764aaf8642)) (q (w 0x2b562668ad495db 0x24ca566c60d1599 0x188c00149338c1e 0x189631280028c47) (w 0xa30dc61b0005 0x187c001461d8c3a 0x187e32681948007 0x652326c64f0329))) (q (q (w 0x194c0ca464f8ca2 0x65632a81948ca3 0xca213dc66f04f5 0x1a7419446538d32) (w 0xdae354836a8653 0x9ea304c7530c11 0x1cec31c427b8e8a 0xdae39d836a8c73)) (q (w 0x18f231dc6e30c75 0x1a5431f463d8d2a 0x19563a086e68c7f 0x1962337c7410d45) (w 0x1d0433046598e82 0x1a563a186aa8cc3 0x193230dc7430c35 0x1d0c329464d8e86))))) (q (q (q (q (w 0x1a6639a872c8ca7 0x193a30ec7350c39 0x1cd434d464f8e6a 0x197638a865c8d37) (w 0xa34ec7150df5 0x1c5432840038e2a 0xca638a83288ca3 0x188a351c6db0d4d)) (q (w 0x1b6c34f46238db6 0x199e34486668d3f 0x42312c6890c49 0x66c008418b8316) (w 0x6460c880108337 0x420c6c18d0021 0x664008418f831e 0x1a263de80108333))) (q (q (w 0x42353c7fb0021 0x200c00846a9900e 0x1b6e3ce80108d57 0x42371c80b0021) (w 0x1d6400846e78ffe 0x2600481a28023 0x68a006c00d0345 0xc8c27c400f801e)) (q (w 0x13de19184f68347 0x68a27cc32309f5 0x141427b41a38a0a 0x13e628284f889ef) (w 0x25a227dc1d71271 0xeec52246fb92ce 0x1cb626e8ae88e2b 0x2b3a38ec1630e39)))) (q (q (q (w 0x1374364473582be 0x1cee4d485128d93 0x11c198846b0bf5 0x10bc57c4741806a) (w 0x17ea3a2c0470e87 0x15443a9c59f0bea 0x1d145a388210832 0x205459488130676)) (q (w 0xcbc40e8035151e 0x1bcc41247458e82 0xedc24785510eb3 0xd42e485bb0aca) (w 0x1e7659280470e82 0x101c1c88a4f07c5 0x135c26c88130f7e 0x1fee19983de8f7b))) (q (q (w 0x11c22a87bd0f39 0x123c2a8479d8e82 0x1e745a388210832 0x205c3a080350e8a) (w 0x15942dd85fa8e8b 0x11c01a8745072a 0x6e413247418e82 0xd640f8852b0342)) (q (w 0x2cc0c782df08b2 0x27f411388e68e8b 0x245c29681b90b46 0x12040c685230a56) (w 0x2cec412849b08aa 0x5443a285c30b92 0xedc197805709e2 0x264454683950722)))))) (q (q (q (q (q (w 0xd427e8565008e 0x183c412479d8e82 0x1d142e18b3b0f7b 0xcbc1ca83910f3a) (w 0x264402b8047151a 0x1d0401a84fd0aca 0x1d1652085908e83 0x17023cec67f05a1)) (q (w 0x176c3ffc74109fe 0xc342f648038662 0xcc42348802900f 0x202e2258b0c9007) (w 0x239e0068009031d 0x1df43df81071559 0x13c249cc15102f2 0xc5a4b3c5fb0776))) (q (q (w 0x1a4c0a889fd1436 0xf8440949698c12 0x12bc02f837d0706 0xc5a4d4c107027a) (w 0x1e7c15c8a4185d6 0x203c4d487bf02f2 0x1b54349896904be 0x54449086090c5a)) (q (w 0x1efc52783e484bf 0x97c26b84d91026 0x259c24084ef0efa 0x13fc2e180b308b2) (w 0x200c1978741103e 0x20943ff842f102e 0x116405985c284bf 0x97c3ff848f12d3)))) (q (q (q (w 0x1d04401832f09fe 0x1ffe2c085fa84bf 0x291630589a99042 0xcbc059848f08b1) (w 0x17042e18a45104a 0x200c12f874109fe 0x1bcc26b881284bf 0xc6a522c419080e)) (q (w 0x1df40bd88c30572 0x136439f87bf0d26 0x207441086f311ee 0x1542567c151102e) (w 0x13c45678ae98b02 0x20942e48803148a 0x97c2ea881704be 0x2b3e47e868a948b))) (q (q (w 0x18ae18c862b0b29 0x2032592c3070f7d 0x32c3df8b29860e 0x1b1459dc47b018e) (w 0x16044884b499242 0x200c412860b1042 0x97c52285d51697 0x29161c989be84bf)) (q (w 0x18041728b410ef9 0x5442e085c9104a 0xee41db84f10baa 0x2d0627f85c10966) (w 0x11ea5a6c3970971 0xafa4c2c5ef130a 0x2bec4094b4f871e 0x293c1f04afb880e))))) (q (q (q (q (w 0x31c40987bf071e 0x11e423d83330676 0x2d3a3a8cafb0ea2 0x1df43a88a89080e) (w 0x10bc2288457102a 0x97c3a0881d1682 0x1d465a5825f9006 0xeec20c8b471041)) (q (w 0x175430989a895f7 0x97e401825f0ea2 0xa5a3a8c79d0c85 0x3ec396479d8cf6) (w 0x170c23585c69007 0x26764ce813c9683 0x1efa5a3c2310b29 0x1441d34b4b827a))) (q (q (w 0x2d4e1f283df16a3 0x17ea5aac10903cd 0x1d3c51d8b579492 0x205c2ed838309e6) (w 0xcc440f83c1156e 0x234449c4b598e82 0x54417e82b9062e 0x203c2c3841309e2)) (q (w 0xb9416b821104fe 0x1df441285fb0bfe 0xcc42448a71102a 0x17145ac88130e82) (w 0xc1c09381209273 0x9fc209826509e2 0xb8405785ff154a 0x205c25984b71366)))) (q (q (q (w 0x2d6440985c51272 0xcc458683310bb6 0x19945aa86169273 0x7f41da869f0cda) (w 0x12bc01e833d066a 0xf342ac855f0952 0x1acc51d86d507a2 0x204440d874f1242)) (q (w 0x161a586c3830fb6 0x17ec2ff8b558422 0xcc4234893896b3 0x2d6e0a284b69273) (w 0x2d762258447151d 0x1e7c40789fd1665 0xc0c183824301ea 0x20942e284b7021e))) (q (q (w 0x11b454789ab0efa 0x24e45ae848914e2 0x230c2ca49398662 0x245a599c3e9082a) (w 0xcd434b4b5d8666 0x10bc5964b5f867a 0x1562596c4af0ab2 0xfe450c4b6189e6)) (q (w 0x1df43ad88c30572 0xc6a50cc15102fa 0x13cc58c4b63959e 0x2d9627985c69633) (w 0x106c5b3c17d09e1 0x2dae0e7862696d3 0x204a5b6ca9116c5 0x2dbe1be838312be))))))) (q (q (q (q (q (q (w 0x14b418d88e50be1 0x2dc62d1859f044e 0x26fa5b6c30716d9 0x2dce006800f0012) (w 0x2dd6121842f0b89 0x2dde29681a50a51 0x2c4a53dca7b1271 0x2de60a880c70d0a)) (q (w 0x1efc0bd88c316d9 0x13c40a8877d16f2 0x17fc2c083bb1042 0x205453d85d51642) (w 0x26741e84b6d9272 0x24024cec68500ca 0x26745924b79855e 0x1df45bc880d02e2))) (q (q (w 0x180440985c90706 0xeec203875b0bf6 0x1d0440f83e90836 0x1a5a4cec939104a) (w 0x5c05e84610a6e 0x12b425785f300ce 0x1b34471813d0276 0xc5c345868d0c82)) (q (w 0x18042e482e50d0a 0x1f6c408881b0bf6 0x17ce15c89390752 0x1a2c36687011659) (w 0x15b417285f9062e 0x90c2178b648bf3 0x1c0416884af0ab2 0xc5c345867d0d9a)))) (q (q (q (w 0x4f2366c80f05d6 0x1a2c1f2864100be 0x1a14409831706a6 0x2dbc30085f305ca) (w 0x97c15c84f102a2 0x1df44128741103e 0x1b322f9cb6d133a 0x17245bc880d05fe)) (q (w 0x1e7c07d85f90bfe 0xee44af88131432 0x5445b785f30ada 0x207c12f82b909e2) (w 0x24e44ce877d104a 0x17ce3a0882116da 0x1efc0bd88c316c5 0x13c40a888210be6))) (q (q (w 0x26743be88250572 0x17cc2c08b708be7 0x13c40a8877d0572 0x123c49c8825133a) (w 0x3ec55645f396da 0x9ac29c82548bf3 0x24042f5828d013a 0x1b1447e873708f6)) (q (w 0x35c47042559242 0x20344fe815700ca 0x45417f87bf0f3e 0x95416846cd8236) (w 0x17ec30085c905ca 0x19fc38b85950ae2 0x1b34407874b11fa 0x207c2d4881b1186))))) (q (q (q (q (w 0x1d6c2f988170e82 0x10bc228881501ea 0x12cc25c88211026 0xedc1dd8419080e) (w 0x17cc40b83e90836 0x235a12ac8251272 0xee430046cd94aa 0x150c10582408e83)) (q (w 0x16042cf85a30c02 0x37407189be933b 0x2c962cf88209433 0x2cb62e482e512e5) (w 0x2d961dc85fb0c02 0x1df45b6c4b30572 0x13c40a88a7b08a2 0x209449c85f3102e))) (q (q (w 0x43c3df425584aa 0x29ee0b4815d0f3e 0x3d45b7c42f096d 0x2dee1db84b296f3) (w 0x1b325bec64b1559 0x3d45be87bf02f6 0x13c4172877d02a2 0xee41dd85ff0972)) (q (w 0x205459085d50b02 0x17cc40b8255091e 0x115424342559272 0xf9452780db0be7) (w 0x204c3df840706a6 0x205c54784d709b2 0x12cc2288a8896fb 0x293a5bfc3b7080e)))) (q (q (q (w 0xe3c1f184b308ae 0x121a5c0c9ab1512 0x45c4df80df06b2 0x12cc1cb838f1362) (w 0x2dfc5c08451096e 0x97c49c825516fa 0xcc424987bc84ab 0x104c278493984aa)) (q (w 0x2dfe309825496fb 0x20844c6c53f1319 0x97c307882516fe 0x95612a893915f6) (w 0xf3212fc43d06fd 0x1a4c18b49398666 0x2616065898495f7 0xf925bfcacf062d))) (q (q (w 0x2e06028800506be 0x2e1615f8b83874e 0x13cc48b833308f1 0x248439186c50b66) (w 0x11c40954b878e96 0x1a1407d85ff0f3e 0x93c572447181ea 0x2b9609d87be8d0b)) (q (w 0x17fa5c4c2e511ad 0x93c4bd4b8b85ee 0xf4401d84ae92f7 0x187c1bf8617171b) (w 0x14dc40980c10192 0x2ccc23d822b045e 0x1b142e683150b22 0x1a2c38b89950d6a)))))) (q (q (q (q (q (w 0x23f43a589211202 0x10dc3ed88111036 0x2cea064c2b907d2 0x322599c68b0d82) (w 0x17fc2fd82e50ada 0x11b4410845f09e2 0xcc424488150efa 0x32641282551046)) (q (w 0xc5a4c2c2af1309 0xae42ff82e51666 0x1df4064843702a2 0xcc4244846d102a) (w 0x32612a8823104a 0x2c662d98b190bd5 0x2cce2ff82e516fd 0x13c4212875b02e2))) (q (q (w 0xcc4236877d0572 0x2cd2064c0c9104a 0x1be429d4b3b8aee 0x28ec3634b8f8c9a) (w 0xcec27a84790ab2 0x2cca5c8c4370706 0x544236877d0572 0x32641283310192)) (q (w 0x12c45308935137d 0xb9453d8b7e9667 0x29ee25b82b90bfe 0x1df25c9c15b1559) (w 0x205c234846d14f6 0x32641283310192 0x59c15c8a211651 0x208c27884150eb6)))) (q (q (q (w 0x2a244d5882504aa 0x1a2c3808b5682cf 0x27cc18b89730b5a 0x59c0a882b905d6) (w 0xdf412a8823104a 0x43c40f880f0f3e 0x2cdc3be80f50236 0x26ac54484b3096e)) (q (w 0x1224234846d151e 0x245a064c3310192 0x45c4df41678a06 0x124c0644a7b8232) (w 0x177c5ac40c98662 0x2cde07a84b69653 0x17ea5abc0f50971 0xdf42594b958bbe))) (q (q (w 0x2e661438600972f 0x1b425cdc2870bc9 0xa424346d18582 0x2e7e296859e973b) (w 0x258416088e31631 0x2e6c3004b198de6 0xd45aa4b9b8bf6 0xcc42ed85fb0bfe)) (q (w 0xcf401e8aae9743 0x2c342af88c507a2 0xfd43ed881b0706 0x248435a874b0e06) (w 0x23d44aa84ae961b 0xc1c40787bf020e 0x17c1e8495585fe 0x89c52a8383012e))))) (q (q (q (q (w 0x15f41dd8595103e 0x1c5c2fd856d077a 0xfd449088fd0d6a 0x5cc18c40979042) (w 0x16842cf8227083a 0x2e8e1f4859e82e7 0xb4423c810916bd 0x2d042e08243085e)) (q (w 0x156419881e509e6 0x160440782e50aba 0x17ec58285ff0ada 0x204440d84c108ca) (w 0x2d7e1c185c90fb6 0x2e962ac81fd0ae9 0x1a6c279870f0abe 0x10c41f783eb0b82))) (q (q (w 0x2d7c25484e7085e 0x25fc4ca8703129a 0x25843a589210c5e 0x204440d83830c12) (w 0x2402218c5c90b12 0x25344854b5f95fe 0x5cc20e86910eb6 0x150c2cf83e90b3e)) (q (w 0x177417282fb16e6 0x1e7c2c085fb0c02 0xae457d41738986 0x15643be870b02ea) (w 0x15b4172890b89e6 0x111c2fd85ff0b82 0x2e9e0b983310bb6 0x2c625d4cb030c01)))) (q (q (q (w 0x26c3124b19942e 0xe0c2ae84af0082 0xdfc5c686248137 0x26c27b85b9013a) (w 0x1a843748b190ada 0xcf426084bf0d3e 0x11ec273833b066a 0x1c0c35a894d08f2)) (q (w 0x24844bf82c1132a 0x20841fa89610e96 0x204c3ed88111036 0x2d7a04dc815086e) (w 0xe0c559437f942e 0xd1600d83449567 0x2c661fa83d1118a 0x203c17281f905a5))) (q (q (w 0x173458285ff032a 0x2d7e3ed881b0b92 0x13dc5af84a10b65 0x1ba458c8383094a) (w 0x14dc329869f0d4a 0x16442ca852f0a72 0x12fc26088111036 0xb04304862f07ea)) (q (w 0x1c5c49086b512c2 0x6942924b1991fa 0x93c2f8866b0a5a 0xc0c40689fd101e) (w 0x1a5a5afc7bf060e 0xf541f7803d00d2 0x14b42918333079a 0x12bc21e85ab0bd6))))))))) (q (q (q (q (q (q (q (q (w 0x13d440e8b5f08e2 0x16042ac855d0662 0x1f6c408881b0ada 0x16a42aa85030706) (w 0x2d7e2bb881f08e3 0x20325c6c1d10a75 0x2eae183880f049e 0x20625d6c32f0939)) (q (w 0x26a5d7c8211586 0x209440c8b1908e6 0x2e6a04dc8131042 0x15b458cc5fb08da) (w 0x26e2d4809b1763 0x26c4118bad1741 0x11c204dc813175e 0x238c38184e707d6))) (q (q (w 0x1ad436a894d0cf6 0x248430489610e96 0x15dc198881f08be 0x1272238c8250b02) (w 0x206423884e7950a 0x2e860ba84e888e3 0x1df42ac8709129a 0x176c23485c109e6)) (q (w 0x160440f83310706 0x2dca5d7c56d006a 0x139a5d9c23f047a 0x20642388823175e) (w 0x11c640b809b1026 0x19ec471870316bd 0x25843a586b50daa 0x16a458c89210c12)))) (q (q (q (w 0x242c2e044e7904a 0x176c23485ff05ca 0x160440f83310706 0x204c412856d006a) (w 0x139c1bf8823102e 0x26c23884c1097e 0x205c40988251032 0xdfe55d84ae8137)) (q (w 0x2402238c175062d 0x1a7c0ca85cd0566 0x165429c85370456 0x1d3c4ea83f50b22) (w 0x26a273c4bf0982 0x242e24f84e10782 0x16a45cd856d09cd 0x253458e890b065a))) (q (q (w 0x209456183f51242 0x139e40d88110fb6 0x242e1a685410a45 0x2b1a525c52d1495) (w 0x1df40ba84ed07d2 0x238c4128921129a 0x208430489610d26 0xd3429144e789ce)) (q (w 0x207a5d7c4fd16bf 0x13f44854bb58706 0xdc41b6859e976f 0x168c1ba85a086db) (w 0x2ede5db80349773 0xd161e883450799 0xcf423e801707a9 0x2eee476881e867b))))) (q (q (q (q (w 0xd25dec4fd0ac9 0xd141c1881f175e 0x14b429b86530d4a 0x204440d856d0b22) (w 0x23125d7c81d08e6 0x2cd41be832b16ba 0x2ed41e084fd0aca 0x209440e8baf068a)) (q (w 0x20841fa8473093e 0x204440d86530d4a 0x17c413985d096bb 0x2d7429788f7175f) (w 0x26c1b083290e5e 0x1ad44a689d5163a 0x2584490874f11c6 0x204440d882107ea))) (q (q (w 0x127c27088250782 0x208c39c84bf0982 0x111c2e0409b89ce 0x13cc4858ba6963b) (w 0x2edc40f83830ab2 0x6c42944b5d8ada 0x150c4fe834d174f 0x176c5b989010662)) (q (w 0x17ec17d82f90b92 0x1d2c3818b5d0c02 0x20940b984c30f3e 0x1ce404d84e71046) (w 0x2c762ed8b1c96bb 0xc5a5d7cbaf0bd5 0x1a4c48085d104ee 0xf342728aff0c12)))) (q (q (q (w 0xca43978baf0a1e 0x156458e833106c2 0x160440f84ff0706 0x204440d856d0aee) (w 0x238c25f84c11046 0x1ad43a5870312c2 0x20925dac81d1242 0x17ec2e4890115fe)) (q (w 0x209404d8b5d176a 0x231204dc4e70e72 0x2eea57fc4790942 0x208c40e81a3161a) (w 0x204440d869f0dd2 0x1cbc5d7852d0676 0x2bfc19983350652 0x24844bf88e30d6a))) (q (q (w 0x1304408881b12c2 0x10c43ee4aff897e 0x68c374869f06c2 0x207c1c1855909e6) (w 0x204440d856d0aee 0x208c25f84c10782 0x205457f8821103a 0x209427387390136)) (q (w 0x1d2c381896111c6 0x27f41b68ba68863 0x2dcc48083310a86 0xbec17c85c90bb6) (w 0x1e7c21886010bf6 0x207441181730986 0x26c40a8aff1042 0x10c641284e70e72)))))) (q (q (q (q (q (w 0x15b42bb855d103d 0x2ea41728b448fbb 0x2abc01e87dd0c02 0xcf41e683d507de) (w 0x1ad423c84a10946 0x2484317897f0e06 0xcec30489610e96 0x205457f88210862)) (q (w 0x20943ed881b0136 0x26e27387390982 0x170a218cb0b09d9 0x2abe12c84e78bba) (w 0x2bfe2bb8581156d 0xa3c0d54b0d8782 0x145c2f881c7002a 0xfbc299836b07a6))) (q (q (w 0x204440d865d0652 0x205a0e3c8e30de2 0x25fc23c842f161a 0xf32147c33b12c2) (w 0x10a21b5c3b1075a 0xcbc2cf85a11766 0x17ac2968b9b065a 0x18042fd85c9050e)) (q (w 0x5c3124517904a 0xf4e1e983cd007e 0x110c32ec5a90a2d 0xa3c1b581c70d7a) (w 0x11e423e8461013e 0x24844bf88e30d6a 0x20941e0833b12c2 0x71e40a809b09c2)))) (q (q (q (w 0x64c0e885d11201 0x1be43988baf0a76 0x258447186530d3e 0xf0c5b085228327) (w 0xcc423c85410666 0x206c0c9845f08c2 0x25fc40e85891022 0xa3e3a5870312c2)) (q (w 0x9a417782b70329 0x8fc5b983190636 0x14ee3ed881b044e 0x7e416785ad0ab5) (w 0x203c18c82b70466 0x17242ff82e505e6 0x150c2f585f116e6 0x132429d85a50a5a))) (q (q (w 0x1a6c34f86690dae 0x1624408881b0ca6 0xccc29145ad8eb6 0xcc423c85410ba3) (w 0x140c2d6845f08c2 0x160440f828f0b52 0x1a4c40e85830aee 0x238c4bf86090c5e)) (q (w 0x15b43a5870312c2 0xfac1fb84e507d2 0x205404d882507de 0x10ec1e9428f838e) (w 0x1a6c19a847908fa 0x16b626486d70db2 0x10c6490894d0861 0x148c395852d175d))))) (q (q (q (q (w 0x13cc40e81a30caa 0x1efc087814e8e57 0xf4c35f4135826a 0x11e423e809f0886) (w 0x207c5cb855887a7 0x238c2178abd09fa 0x205c3a5870312c2 0x10c2221c3331046)) (q (w 0xcd41e9428f851e 0x17c09a433587de 0x64a09ac0bb02a2 0x1ad419a85891036) (w 0x1f6c4b0897f1242 0x110c23d41939022 0xf4419981350e56 0xeb41b5879f09da))) (q (q (w 0x64c26383b50762 0x238c4bf881d102e 0x24844a686b512c2 0x138441283c10cba) (w 0x238c0e388150136 0x2dca0c9c28f12c2 0xbec17c852903a6 0x1804199852d0b42)) (q (w 0x11943cf84790bd6 0xa3c0c984c508c2 0x20944b0897f11c6 0x64e0e3881d102a) (w 0x71e08983a10971 0xa3e198844b008d 0x17ba221c23d0a75 0x194c37c85eb171a)))) (q (q (q (w 0x197618885948a77 0x5bc2d686f9876a 0xfd43ed88111036 0x206c0b785ac961b) (w 0x2dca2d6c7db1022 0x285c2ff857f05f2 0x203429481b10b92 0x4d423d85af052e)) (q (w 0xdac3cf83d10666 0x14b42d684c7075a 0x205c58689010be2 0x238c4bf86090cf6) (w 0x1d3c4ea86b512c2 0xfd4490894d09da 0x11ec07685f0968b 0x2af4291842f0a5a))) (q (q (w 0x208c1e984fd0666 0x25fc3ed8811168a 0x13b435a896111c6 0x20841fa8921129a) (w 0x26c41288150326 0x4d42d5847a81db 0xeb43cf83d10ab2 0x24042d684c7076a)) (q (w 0x25844bf8817161a 0x275435a874b0e06 0x24844a684ed0e9e 0x1b5c26445ad87ea) (w 0x1cac2ac44c98d36 0x5bc26483b5075a 0xf4c19988111036 0x3b440f85ad066a))))))) (q (q (q (q (q (q (w 0x25fc3ed8811103a 0x1d2c381896111c6 0x24844a684ed0d6a 0x20540c9882107ea) (w 0xf4a076c09b104a 0x23dc37684790b56 0x2044076850d0676 0x205404d88250fb6)) (q (w 0x2584471897f07ea 0x64c41089210d6a 0x1efc53d84b881db 0x14a44fe88f50372) (w 0x4d429683d106fa 0x1bcc48085eb0666 0x11943cf847908f6 0x13b407684c508c2))) (q (q (w 0x25fc47186b5129a 0x20841fa89611242 0x205c41288150326 0xe542b240ed8136) (w 0x2b8427641358af2 0xd3c019802e8327 0x1efc53d80df00de 0x1d6c28c813d034a)) (q (w 0x13b41fb83c3078a 0xdf425c80f51616 0x242c40e84f50ab2 0x140c55b84450662) (w 0x15b42bb8581103e 0x3b427083c10a2e 0x238c3788609123a 0x25343a5870312c2)))) (q (q (q (w 0x16a404d88171242 0x5bc37c84c88067 0x206c48085eb0a6e 0x27544b088e31022) (w 0x24844a684ed0e9e 0x14bc351834480df 0x13241d6822b032a 0x165429c853702de)) (q (w 0x173450b856d0b22 0x1f6c408881b00de 0x13b43a789d50d6a 0x1be490894d07ea) (w 0x27e45cd856d0cb9 0xfd4276806f08be 0x20942d480331042 0x258447180ed08e6))) (q (q (w 0x1d3c4ea8921129a 0x110c2d340338136 0x14b44a08ab70b02 0x132434f8731175e) (w 0x1be40b88111036 0x250455b832b0939 0x117c23285eb0a5a 0x1394410875b00de)) (q (w 0xfbc1fa83eb07ee 0x138441283c107d2 0x1be40b882308a2 0xf3419989ef090d) (w 0xdf402a806f09da 0x208c22884b3096e 0x238c35a894d0066 0x18244b089210d26))))) (q (q (q (q (w 0xce04d881701da 0x1562037c36f0939 0x1ce204dc3b5075a 0x14c2b540338066) (w 0xdc429240ed8972 0x2e7c28943358a56 0xf0e0338696868b 0x25021e9c32b1759)) (q (w 0xc6a221c37306ee 0x2c422d44e58d16 0xe5459185178972 0x55c18c45a7865e) (w 0x13c22d6c3070f7e 0x3d44bc465d883e 0x1162351c4b70b8a 0x11e236bc3a30016))) (q (q (w 0x10bc23c46f98676 0x1ce611581948e57 0x16da47bc4890cb9 0xcbc5cd49ef885e) (w 0x13c40648abd8776 0x2c3601988191502 0xc6c34f85cd0e71 0x14e429b89f91202)) (q (w 0x204440d8b090572 0x238c47e81510fb6 0x1df4304869312c2 0x1ce62c08b9a8a6f) (w 0x2c05883a50971 0xc5a1d2cab708b6 0xae450ec901143a 0x2094584c6090d26)))) (q (q (q (w 0x2c345a2c77d02a2 0x2c345408254961b 0x1df2019c0331032 0xca586c8251612) (w 0xa9418b4033968a 0x193c33181e8968b 0x2d7648184ea8c9f 0xbf408788cb0971)) (q (w 0x16842ef85e10416 0x287c29f86010b3e 0x13b25b0c3030aee 0xfd44824b8d929a) (w 0x1efc5b08821172f 0x89c18c4b618066 0xb941ca83311772 0x287c30085650bbe))) (q (q (w 0xbac1684b9f8aee 0xc1c407880d049e 0x2e7c57b4bb38606 0x2484304894d0d26) (w 0xcc40b8b610a02 0x5bc58081f096c3 0x15942b383a1040e 0x2d82580c5770c02)) (q (w 0x15244a04b619616 0x2ed61f483f51042 0x12d25b0cb611031 0xb40dd4bb78902) (w 0x148c18389cb1777 0x2ada5dfc53f0a4a 0x16d421785c90ffe 0xc0c5d54bc18b72)))))) (q (q (q (q (q (w 0x10bc1be8a309757 0x2f02518c4b70972 0x13d44b082c11756 0xfd44108bbf103a) (w 0xcc40f83c107d2 0x14945dd8522977f 0x208c5df89049777 0x206458588170a06)) (q (w 0x148a5b0cb610f7e 0x11fa5dfc54506de 0x15925e0c43b019e 0xfac1e14bc38af2) (w 0xf341ea843307de 0xcec19e8bc108f2 0x12442458330867b 0x2f1602981f08787))) (q (q (w 0x2d7a5e3c5450a45 0xdbc58b45458a8a 0x25340c94b5f8a46 0x2f120c9c3f51242) (w 0x145c25942e385c6 0x15fc4eb86008a2f 0x253e4a784ec93af 0x2b84172822707d2)) (q (w 0x14fc30085a10b3e 0x64c4104bc58aee 0x2f160198bc50327 0x15aa580cb01173d) (w 0x64a171c9d705c6 0x140430486931602 0x2d8440c8033178a 0x44425b4b01902e)))) (q (q (q (w 0x1b1435a833c973f 0x1604465859e867b 0x12041e1848b0966 0x2f1629f852316be) (w 0x1d1629685f50e89 0x2f262f082bb0bed 0xcc1e08bc50325 0x6ac311865e8327)) (q (w 0x11f41c381c9003a 0x144c28c8bc10d92 0x204440d833b067a 0x72636284f50fb6) (w 0x189419ec4610d41 0x2f403385b307de 0x17242768ab10186 0x17ec5708b13027a))) (q (q (w 0x1b743ed88111036 0xb04490862d11fa 0x160457b4ae192c2 0x1df407a8ae102be) (w 0x20541e18a310752 0x1bc416087030392 0x24844b0874b0dba 0x64c40e84f511fa)) (q (w 0x206440b88230066 0x2c0440f850316c2 0x7261ca8ada8327 0x17fa56dc2f50c01) (w 0x2032570c5e105e6 0x77e15e877d03be 0x2dca171c2e30971 0x19840f341df83be))))) (q (q (q (q (w 0x16ca57bc61f0cc3 0x11ea580c9610582 0x1efc063813b16f2 0x1b3453f831896c3) (w 0xb945b0815102f6 0x17ec30081510bea 0x145c46583b909e2 0x2484345862d0d8a)) (q (w 0x123c40a877d11fa 0x205c0c98a710926 0x2efc38c41938066 0x16e42e484f30bf6) (w 0x1802366cbab0b6e 0x32253fc57f05f6 0x2b9a5b0c32d065e 0xb9418b4ae7857a))) (q (q (w 0xbec5b94bab82a2 0x10f43124bbf85f2 0x1a84407837f03ca 0x206c26084bf1752) (w 0x15b42af87db1022 0xfa449c4bc18ab2 0x1df249cc59f0a46 0x24e44104bc588e2)) (q (w 0x97e21a825e9273 0x2b9605d80e115c9 0x130c3cf8bbf0bfd 0x130c53f879e9797) (w 0x2f365df860494ff 0x1644261856d0f3e 0x208438b83f51586 0x17d429f854711fa)))) (q (q (q (w 0x2f3e01981930a5a 0xfa41fa89411041 0x2f3c218c43117a3 0x23142c2893897a7) (w 0x148c58a833316e6 0x2f3c01983c31792 0x2d7a49cc9210d6a 0x2f4c2818bcf0782)) (q (w 0x2f5e1f485a497ab 0x74c46283cd1042 0x148c2928bbb0666 0x248435a8bd51272) (w 0x24e65e78bd30a06 0x24e41c18431103d 0x10c640c8bcf0326 0xf0c49cc57d0bf5))) (q (q (w 0x1be25e7c0330bea 0x2f045d046f9886e 0x13d4289833f066e 0x14b45e7881f0706) (w 0x1b5447e86dd1032 0x1c0c4b082c10de2 0x1be440a877d0e96 0x10c440e89210d8a)) (q (w 0x13b25e7c8230326 0x1b7440c8bd102ea 0x2f3e5e7877d11fa 0x23f436e8ba11031) (w 0xcdc5e04ba18efa 0x2f4627a8383067e 0x14641f780191781 0x2e845e883cd07aa)))))))) (q (q (q (q (q (q (q (w 0x2f3c40f838309ea 0x1b5437882c10e06 0x24844b0874b0d6a 0x64c40c8431103a) (w 0x2d243be44319046 0x2d262478815086e 0x64c41180330862 0x2d7c24080468327)) (q (w 0x10c647684fd06de 0x25525e7c3e90b45 0xb84132495587ea 0x9f4057829d17a3) (w 0x4ea13ec5f70b8a 0xee42594bd3818a 0x2f66197849897ab 0x2f541e14bdb8656))) (q (q (w 0x5bc5c64bdd88a2 0xfd43a2879f0e3e 0x14fc2a38821177e 0xcec39585c08e3f) (w 0x2c82395c81d09fe 0x64c01983c30afa 0x15fc14281de8e8b 0x207419d8b210bfe)) (q (w 0xddc5da85f70862 0xf043a28815160e 0x64c01985d51032 0x20845e58ac283bf) (w 0x175440c853f0a8e 0x26a2218c1930066 0xcc2ea88191586 0x2eac04b47458326)))) (q (q (q (w 0xa943a281730bfe 0x175440c84310bee 0x23f434581930066 0x20844aa8264812f) (w 0x2c145e58581033e 0x10bc22a8ab30bf6 0x25c27f85c10b86 0xcc2ea88190786)) (q (w 0x77c40f83830326 0x17fc1728bc4812f 0x206421885f7054a 0x1a2c0c980330baa) (w 0x25c40a872b11fa 0xcc2ea89210d8a 0x2c8204bc1df0326 0x2dd423d443197ba))) (q (q (w 0x1a2c4b786c1052e 0x1df44068175062e 0xa145b98ae7057a 0x84438f85f7054a) (w 0x206459085ff05ca 0x205c21888150baa 0x1c7e0198193012e 0x13fc19d87430b81)) (q (w 0x10c440a871f103a 0x17540ef8097102e 0x2c8204bc0330326 0x112c0efc3310b02) (w 0x1cae4b485c08e3f 0x9523a1c4fd0a89 0xcc0c98097092a 0x25e02781f08067))))) (q (q (q (q (w 0x64e48a84690a2d 0xafa3a2c3530a45 0x24524aac3df06de 0xb640f8496988d2) (w 0x17c5278b4a9353 0x2b0e1c785169567 0x2d2a573c3910661 0x10bc25e80f514f6)) (q (w 0x24d4199805f08f2 0x7c2583c3df07c6 0x19343344b4b8412 0x1b44df42338466) (w 0x9bc2e9466980e2 0x13dc5bac5b30b72 0xca434f872f0dd2 0x2e3623589148653))) (q (q (w 0xcc214fc29f0375 0xcbc5614bab9652 0xb8e1cd82e29587 0x1efa5cacb950661) (w 0x3d45594bb5827e 0x11e400f8342978b 0x5345da434388f6 0x2e6a5dac05f0176)) (q (w 0xf8a5eec3310afa 0x2a1424b404f809e 0x4fa5efc5770886 0x11243df8ad10176) (w 0x102c33480730662 0xe445e14be180be 0x12e42298bc49787 0x2cca5f1c39b122a)))) (q (q (q (w 0x245425c8b338162 0x2acc4914be58736 0x10bc07a80b108f2 0x248e1cd89150972) (w 0x6ec22280dd15a1 0xe740138331137e 0x257c1f28377071e 0x17aa5f3c1d706a6)) (q (w 0x2fa62968599142e 0x15c42c981f90ab5 0x145434f81c5032a 0xfec2e585cd0be2) (w 0x2084379852f07fe 0x13d43ed88111036 0x1bc447e87370e2e 0x20743a5870312c2))) (q (q (w 0x1a9632986a497d7 0x2fb6115822f0c4d 0x2fbe29a81a70a29 0x2fc63df80f50279) (w 0x4fa5f9c5af052d 0xd240234bf581ae 0x2fe601381ba97ef 0xd419883911779)) (q (w 0xd627e8743163a 0x122c3a1cbb51231 0x2cca5dac35315a2 0xe745554bfb8776) (w 0x2ff601988131432 0x23b45ffc377122d 0xf7a600c35309fa 0xa3c1a488ed06ea)))))) (q (q (q (q (q (w 0xa3e27e839b0392 0x1bb25bbcb770be1 0xf8a376c6f3165e 0x1bce33489bf073e) (w 0x167a46ec39111b9 0x102429f895f0772 0x300e24083de965f 0x280a602c39107bd)) (q (w 0x103c5324a038812 0x2c9e1958b2694cb 0x110c603ca850661 0x7642d24c098aee) (w 0x1a4c5a285f69817 0x257c5a883e4968b 0x2ddc14c4b5186a6 0x1efc070880d055e))) (q (q (w 0xd4c56880bb11b2 0xcac197849681c3 0x303606b88d896ef 0x2d4a24bc377092d) (w 0x992607c32b068e 0x35c3a34c1184fe 0x4f409f8817020e 0xf941ef805f0736)) (q (w 0x177412e85c49827 0x272c0138b73137e 0x15042cf85290b06 0x305e34f8730982b) (w 0x144a60cc53f0e89 0xd5c1f34c1b86ce 0x24743608922983b 0x206427686e50dba)))) (q (q (q (w 0xcc4098be507d2 0x17ac1b3853a9247 0x1b7439b84ed0a77 0x3d422684b6983f) (w 0x9c198813d137e 0xf94295854100be 0x7942af4c218a46 0x30964f88aec9847)) (q (w 0x14a25cfc457173d 0xd5c2078541163e 0xe3c22589bf0662 0x2c7e25c84b7073a) (w 0x2b44613c46908b9 0xf9402889bf004a 0x1172614c35312be 0x1272615cbb50916))) (q (q (w 0x19a41b98c2d93b2 0x30a41a9839f07ce 0x180c581880e985f 0x11a4236856101c2) (w 0x24741b98919122e 0x1b7c47186e50cf6 0x1df41a983e7104a 0x24746158c291607)) (q (w 0x206440b8ba10dca 0x2bd2618c0331026 0x19a41ec89d908ba 0x30a461789bf1862) (w 0x204c372891d1856 0x246c3a34c298066 0x15845cd47479252 0x11a419883770e8a))))) (q (q (q (q (w 0x1d1c3df80db15a2 0xe4402f83c30efa 0xd4c40c895f07ca 0x20a615c0331026) (w 0x10bc48c840b0d9a 0x208c5da848b0786 0x2f8461646cd86a6 0x30ac36683731606)) (q (w 0x278461480070016 0x2e8437286dd123a 0x205c0198813102a 0x192c3a346cd9032) (w 0x1cc02f87bf0efa 0x2a5c1f4875b07ca 0xd4c41086cd09da 0x205c0198813102a))) (q (q (w 0x1d045a846cd9032 0x2efc27683e912be 0x148c47e81d70dba 0x1e7c36685030a56) (w 0x2e8440c88170986 0x2054019881306a6 0x16840e985288d9b 0x15dc3008bbf0a86)) (q (w 0x2c0e5d68b508e83 0xcc45d6c46d0c09 0x2efc58184090b32 0x148c60c890b03ae) (w 0x1b343a085030a56 0x2e8440b84c30f3e 0xcc40983531032 0x2a456846cd902a)))) (q (q (q (w 0x19a44f147418162 0x1d1c3be46f38de6 0x1d1e02f80730f7e 0x122c412852f15b1) (w 0xf941c883470662 0xcc409874707c6 0x24843168737103a 0x2a5c3ad84ed07d2)) (q (w 0x206441088fd0dba 0x1454010851293c7 0x12842ac8bc10b16 0x207427a8beb16ea) (w 0x1c8c38189210daa 0x1cc44b086f10e96 0x206c41083ff0d3e 0x206426084bf1022))) (q (q (w 0x278c40f4ad99742 0x23f436e84ed15b2 0x7c24f1c8151032 0x2ea42b28567073e) (w 0x189256cc57714fe 0x144c389843d0042 0x15d41bf81e50a2a 0x167c0fe880f0a5a)) (q (w 0x16042ac855f1752 0x20441ef8b5306fa 0x162440b84c10fb6 0x2d21bfc81f09ea) (w 0x90c0418485021a 0x16e400584490172 0x128404283e31566 0xcc4202837d094a))))))) (q (q (q (q (q (w 0x15b42c086b90ab2 0x14b41b3859f0ca6 0xccc1a383550a26 0x1bc427683e906fe) (w 0x18b436a87030e46 0x24843a589610dba 0x2b6440f84f511fa 0x207428089e30b12)) (q (w 0x1304408881b0d9a 0x1e7c40a8823097e 0x2e8440c88170986 0x2f2a041c0331026) (w 0x1ca205ac5470bea 0x6c42d98a9115f6 0x17ec1728bbf0b92 0x14a427985610c02))) (q (q (w 0x130c3cf80b50a46 0x4365ff8522816b 0x1b042e487370bd5 0x14b40eb83431796) (w 0x19b429585230cde 0x2f745cd83610ac2 0x12fc26088111036 0x20942868823086e)) (q (w 0x158450b8b8686ff 0x2e841bf832d122e 0x208c04184371032 0x2d41bfc033102e) (w 0x10dc019881307be 0x2e8441188170106 0xefc27644499032 0x2ea404b8568877f)))) (q (q (q (w 0x2fc4094409794fe 0x24c047807308de 0x25c2be842d0662 0x130c3cf83e700be) (w 0xca41b080b51032 0x1304408881b0bce 0x155440c8ba1097e 0x1ce28680331026)) (q (w 0x23e336866f0685 0x27643a3837f07cd 0x23c1b0881317ba 0x130425f850d0d82) (w 0x206c40880331742 0x247436e89e100e6 0x205c04184370dca 0x11241f484ed1046))) (q (q (w 0xb9418c40739032 0x25e1998af88127 0x208c041843700e6 0x1b143934073902e) (w 0xca61138092816b 0x150c39485a10d26 0x18042e48bbf0b66 0x2b642bb8a1f09e6)) (q (w 0x2e84261879f00e6 0x208c04184371032 0x1ce0198813102e 0x1d6c199874707c9) (w 0x13b454b847907d2 0x248436e862d0d8a 0x140456c882111fa 0x2e84019881300e6))))) (q (q (q (w 0x208c04184371032 0xffc0474073902e 0x248436e86c509da 0x204440d882111fa) (w 0x2f240dd437f8066 0x167c0e9820d16e6 0x1b7c27683e90b4a 0xccc1ab847912fe)) (q (w 0x10b629f85230a4a 0x2932224c32f0e71 0x17fc5e580930a86 0x1b043498c1f0b92) (w 0x2d4c19984790d96 0x1624408881b0892 0x14341bf842d104a 0x140c5d084c1097e))) (q (q (w 0x208c40b843700e6 0xcc40988190106 0x6c42cc8bcc890b 0x17244fe852b0a46) (w 0xccc1b285f10bd6 0x1b044718479011e 0xfa427686dd0dbe 0x209428688111036)) (w 0x216c813085a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(25,95666102321231),(26,75264598447103409422721198),(35,1094503916161794222),(39,936862535503929483),(55,136354475966663),(57,599234011671149637921938325536),(59,1085491219147604103),(64,936862535503962271),(65,599230686903586585132539756576),(71,465523227633263795085064679353706904879170),(73,1441255793197711392),(75,896286700899852370),(77,1630361895557636173),(90,3039575),(100,1013422079767593088),(112,281384922989391088857444232585509021080473670026264601),(118,1058470171944501387),(134,1117024664487215302),(154,1085496717980950733),(179,74962330121231253187920070),(185,40380189004671561710169699228024807515),(197,91819019944070),(198,94018043199622),(199,98416089710726),(200,124804368777350),(201,8929282597998741283018),(202,14905419600110310195234),(203,92918531571846),(204,95117554827398),(205,99515601338502),(209,194621209362531),(213,1324087979945549830),(214,1324114368224616454),(221,819750800968704134),(222,1035927981128999046),(223,4722789854223926706202),(227,129207314391179),(228,129207784661197),(239,1121529914053001416),(243,1342104577746755594),(244,1342130966025822218),(248,837765199746654346),(249,1053944579064430763),(250,1053944578930204810),(281,277328793864097631546246447120),(298,133605763907758),(299,2312442300355490579888528234397714),(303,2332724719933924086383570313297926),(306,837769598330101906),(307,1089973376486105234),(317,126034796609696959604080660),(318,9187577560622668857499),(327,8966176092743565697198),(335,833261599850815622),(336,4722789853673566847002),(351,8486466158589753508040),(352,3449203),(366,851278747542053002),(369,1058470171944542382),(404,1441255796486701088),(410,127008761258150),(414,123314123368387317909225538),(416,12027664488512367419398),(417,846849518089057877544720253000),(418,108207753249116707321823302),(437,12322848430735546228806),(438,132506990485703),(447,326699985549410245200422818179353621921824),(450,1099011915513651410),(453,12175256455500821782538),(454,12175328513094859710474),(466,73148646149317541506957516),(479,316949224343213745701196005408),(481,16711868620),(489,16644833485),(520,116562259992721),(527,132506252378321),(534,1477498576762408552042254562909839410427269451368387674144),(536,136905506906327),(543,12470404365078758055954),(544,12470512451469814947858),(545,16175161545),(548,136355684163789),(568,11806492721256757395481),(570,299616552599009877521965965362),(578,4908915120089743703961997950042144),(587,1117020815726657748),(612,247616118703174372530829410332),(626,1855553418979311648),(627,133605830860978),(635,194620672491619),(636,194621209395299),(637,136355079839911),(639,15705358563),(640,16242229475),(641,16242262243),(651,1089991520709935306),(667,430851797658463306143236866124),(669,511805949951482805687534735418539180130370),(670,13282196226605859799080),(674,1121523315976626377),(679,1080992019110232231),(680,9150670557827942711496),(697,269902968788123804504984715298),(698,1639371844329504812),(723,1090000317138518221),(726,96720817861198019605954589),(744,127558852821063),(745,1675405039931916340),(761,1094492920239800467),(764,86441553801698162977775641),(772,28992077918),(779,14351864145614343323654),(780,8486466158039661658246),(781,14499438098204019736582),(782,14647012050793696149510),(783,14315123789751604543522),(784,963869287847886934),(785,14942159955973048975366),(786,15089733908562725388294),(787,15089887040847405711394),(788,3449143),(789,38689795678261536197312544),(790,3514655),(791,3547451),(792,1697955469567909910),(796,3449113),(797,3514649),(798,3547417),(799,3547421),(800,3383583),(804,1117015865104793657),(805,19261292638),(806,14499591230488700059682),(807,262473513392650549699564290058),(808,14794739135668052885538),(809,14499591248083033849922),(810,3187043),(811,120406859243667),(812,3186983),(814,132506252378272),(816,1751932143837470730),(819,3350827),(820,932340790176391311),(821,1396182408629731366),(822,14315123807345938333762),(823,3187015),(824,38690090808139122565496854),(826,119861130018911),(829,3547447),(830,3383611),(831,3416379),(832,3039547),(834,2332709854981049872613224501952534),(836,711649014735487006),(841,3547457),(842,3219787),(843,2028448957264014187361744988487686),(844,3252597),(845,14647165200672710262850),(846,3285353),(847,14942313105852063088706),(848,15052993570294320398402),(849,94909679945351480543248443),(850,12064621030353373036610),(851,1035908187906162790),(852,1089951383434608754),(853,1080944184179867760),(856,3383631),(857,3481935),(858,3514703),(864,3383639),(866,3514711),(868,576508585757302815),(871,2842911),(872,3039579),(873,264948790558054204299589312554),(874,3514715),(875,65894353330339971014951115),(877,702641815480746012),(880,3023201),(881,1116972981198831736),(883,1053922586415644778),(886,4929219814427195939599981226999878),(888,3449191),(889,71032324939173692745859217),(892,103367400792110192407535695),(893,123159664779359),(896,3383659),(897,3416427),(899,10589007612394208886816),(906,1067481768574460076),(908,130307900211400),(909,4722789852024635015190),(910,4722803375466290036753),(911,9187573055922657452232),(912,1117021357562339383),(913,3416435),(914,35063092006408789468790858),(917,9003105606939157643476),(918,10551929453568162258970),(922,3579060201952221806617),(925,1544791853705740358),(928,1040449725315375251),(929,708165783177520947498178035744),(930,1044962122311327951),(931,5801281706414265241768546311823392),(932,11437373169657520209951),(933,27918336094),(934,38690090763120168722120729),(935,28455207006),(936,1292566082363998234),(937,136905372827856),(940,74962256289185969814274142),(957,80273610948632),(974,1950089428668399638),(987,1089973374874959933),(990,16644423809),(1006,13356528207179717099562),(1008,819735405792378934),(1010,837749804301860922),(1013,927821796849270862),(1015,123159664902239),(1017,981864992377716826),(1019,8264852994036614611039),(1021,114363102478407),(1023,16376537293),(1025,86441553801710807428620317),(1027,113643749955257345633656881),(1029,133605831172309),(1120,1639370194860736556),(1121,95667176218673),(1122,12322934001327489499206),(1123,196819561537603),(1124,196819561537571),(1125,14228791499),(1126,113813011112078),(1127,3383655),(1128,2629919),(1129,11843233051280771596310),(1130,9150621011627119288416),(1131,576512433376854048),(1132,10551947470165694996502),(1133,708176663915671796788658708502),(1134,1058459725644046478),(1135,932357836364963985),(1136,316941061880069820791631560718),(1137,3449209),(1138,3088705),(1139,810746350761476242),(1140,11806425166162566578193),(1141,8264979067335235330075),(1142,1094503917638443206),(1143,3088671),(1144,13909421545661928177696),(1145,316949224343182218853597249568),(1146,193520556703775),(1147,132506252402848),(1148,8486484160886587252763),(1149,86441664356061815668711446),(1150,27717009502),(1151,3088695),(1152,576527280542302264),(1153,23690477662),(1154,576514084926259232),(1155,7302553858654636807934968194465862),(1156,8855148803293056737310),(1157,1085494518957662409),(1158,3481959),(1159,1914086473058533414),(1160,74962293209726507833467080),(1161,4722911482203815600222),(1162,129207314825423),(1163,9150666051479267770566),(1164,116562125701262),(1165,10551974489564368805902),(1166,3547423),(1167,8855419025868775497821),(1168,28723642462),(1169,581899526390484749431371128864),(1170,1080949679992578107),(1171,792347517355773034457127649312),(1172,86441664500191847218667534),(1173,10551974509357457203214),(1174,120410080403595),(1175,123159933337695),(1176,123154966257695),(1177,15200662105624205197344),(1178,114363102478471),(1179,1013423728900579470),(1180,16376488141),(1181,837771247731761298),(1182,16375980203),(1183,2629947),(1184,132506923630800),(1185,14161682635),(1186,123709756276890),(1187,136905506832562),(1188,132506923581642),(1189,963850593868234838),(1190,3514721),(1191,38689205319400782708473888),(1192,123155906568222),(1193,15033442328),(1194,1035945575999725770),(1195,123157785616442),(1196,123159933100122),(1197,1008886590141939808),(1198,2028448957264014187371642338213922),(1199,1040449725382910154),(1200,28186771550),(1201,120410416455834),(1202,119861130412127),(1203,134155519762592),(1204,129207314849999),(1205,1013426478418354376),(1206,117661569892447),(1207,3383607),(1208,1697887849535553558),(1209,544999330613231648),(1210,2629943),(1211,1445686270402805782),(1212,1414228693312036890),(1213,12654984380961251581974),(1214,1013430326910402720),(1215,3449175),(1216,2810143),(1217,28412966809682179250143254),(1218,316949224343168704206558650393),(1219,2547999),(1220,16376275149),(1221,2892119),(1222,1121528813870252237),(1223,136905506963634),(1224,1094504467595583658),(1225,38689205256349839109177376),(1226,3416411),(1227,2842967),(1228,136350046101534),(1229,136353804197974),(1230,8892371089404894494864),(1231,136355549806721),(1232,132505111470256),(1233,16644833409),(1234,1085494517078237350),(1235,1085494517078286505),(1236,851275998628765834),(1237,117659422408799),(1238,62871780463815627174445190),(1239,28412966809682179250110478),(1240,113261375897695),(1241,120410617798795),(1242,1035930179346415677),(1243,1117012564959494239),(1244,13208413754460270542886),(1245,1117005967889727583),(1246,1117010365936238687),(1247,95667310641286),(1248,1035951070201561183),(1249,8633787858466026315806),(1250,8929278060856559296542),(1251,8634085096041432768608),(1252,73148646171804746002489439),(1253,132505111175335),(1254,9150670557827942449320),(1255,4722789838828884639758),(1256,16174882992),(1257,8855446075509857976462),(1258,3481969),(1259,15772237997),(1261,1040445877024571527),(1262,1053962173599539338),(1263,8634058125027579117706),(1264,3383667),(1266,833263249520951440),(1267,986406530055766216),(1268,35063091961344752762634262),(1269,968387732895285383),(1270,15200693644017011580984),(1271,1666447868389384242),(1272,113812742193233),(1273,28714165183877209697525786),(1274,16616688732438838669006218255830958086),(1275,2028404384168011861222355525255174),(1276,13872528070710057934904),(1277,16643465271),(1278,100067236061241),(1279,120410617634975),(1280,711635265403674654),(1281,132505379938511),(1282,13872496542762679066649),(1283,129207784136843),(1284,1058466322848465038),(1285,129207784038539),(1286,11806492734450561318944),(1287,13872528070709923864632),(1288,132506923581610),(1289,123159128031327),(1290,1058469071358771295),(1291,1933429),(1292,968374536876777610),(1293,1998909),(1294,11806492734453178630176),(1295,16376537323),(1296,284754923200821343185275166746),(1297,123155906289688),(1298,1008906382693097526),(1299,13651108582383788974135),(1300,123151745228855),(1301,136355885498548),(1302,1445686270402904086),(1303,38687840089188797795008534),(1304,111838994743435552883564642),(1305,123156980547679),(1306,1540213),(1307,120410617634963),(1308,1053965468711075935),(1309,3481963),(1310,1933493),(1311,11585073225236054728730),(1312,11806492700365767835677),(1313,1103514963975757970),(1314,7637875396051473678470),(1315,1085497268072218825),(1316,1630433364417462346),(1317,132505110683753),(1319,113810124980367),(1320,1693481561586868280),(1321,16711852220),(1322,131953073455153),(1323,13872496541113814605880),(1324,8302003222551797006486),(1325,8486470663288824971398),(1326,1094495120404332698),(1327,1040449725315760270),(1328,114363102093451),(1329,118211594215559),(1330,1085485721589465289),(1331,16443343048),(1332,15101255884),(1333,851282596235452572),(1334,968389382498336903),(1335,123709018071197),(1336,16711950540),(1337,14228750535),(1338,123709018071183),(1339,123709286916303),(1340,1085491219147604166),(1341,986383986577334406),(1342,16644751565),(1343,8670753436092917850203),(1344,15101141152),(1345,1933373),(1346,1933525),(1347,963883579619401744),(1348,117661570023519),(1349,1080981572138434655),(1350,14161641672),(1351,119861130149983),(1353,123159128162399),(1354,117661570228358),(1355,12987016787982039646225),(1356,134156727762995),(1357,129207314784410),(1358,133605361361050),(1359,1058466322915647686),(1360,118211594494102),(1361,38687692510729859577937942),(1362,1099011915849023691),(1363,10589007612394208985120),(1364,316941969976585239749042847766),(1365,133605361377482),(1366,10551929440923711389721),(1367,133605830877365),(1368,576514084926357536),(1369,708164270802527116120000036890),(1370,1999021),(1371,1053962723422486732),(1372,232749654376493142173167042574),(1373,7505387856700126030729720984199195),(1374,136355683901645),(1375,1121528813870252208),(1376,38689205287875585987837974),(1377,1089991520709894349),(1378,132505111232617),(1379,931027632500442599685479464985),(1380,856686849419560108616812060701),(1381,23287824478),(1382,299615645461932319830211756064),(1383,21542994014),(1384,1040449725517127830),(1385,62871780463815627778539664),(1386,38689205310399632243949594),(1387,262466865186225991416331452422),(1388,596758131666316314068996825179),(1389,15839223981),(1390,129207784562893),(1391,936862535235395729),(1392,16711639221),(1393,1292563883072307222),(1394,708166688986333843892734263322),(1395,1058462474557808840),(1396,9150670554527931408584),(1397,28412966863725374778556430),(1398,38689205256323997699883030),(1399,111225898279994892219064399),(1400,28412966809694823701012506),(1401,106390194929471083222999072),(1402,968389382498762887),(1403,247605539200120032794440384522),(1406,38689094625413994817773590),(1407,1085497817022742734),(1408,4722888963654916227154),(1410,9002853376764601409627),(1411,56830298131232406931857391168057434144),(1412,576527279065399321),(1413,11677736993),(1414,1116988373690204192),(1415,289712427268365160154757873716),(1416,13208413754460270772294),(1417,4722789838828884672534),(1418,1121523315976364201),(1419,8560329705974331457736),(1420,16644980972),(1421,1040455772629418119),(1422,133605831139541),(1423,601711705396708759192089084050),(1424,16712098028),(1425,129207314825421),(1426,1062977069368328304),(1427,8671005660219488985293),(1428,1121528264315805900),(1429,104575551798932479471476767),(1430,1103485820675227680),(1431,9187564043225576104141),(1432,576527279736995896),(1433,8080624278169261031579),(1434,8707921672962785788108),(1435,14698561563),(1436,16309387477),(1437,8892389113699881304268),(1438,1121528814205984976),(1439,38689094571355955815170065),(1440,133605831123122),(1441,86441664446133808216096785),(1442,130875407550838176536297504),(1443,13577380161132188794897),(1444,75263934089540547048620123),(1445,1067455377946534026),(1446,120410281820299),(1447,69521315265630145689002184),(1448,70730683825120790760251596),(1449,8634058125577939419334),(1450,1080994218401956029),(1451,14698496027),(1452,134156526633164),(1453,120410617421983),(1454,4722803383716721328160),(1455,1044962122311319758),(1456,123709353738368),(1457,576512433108418592),(1458,923349532161802272),(1459,123709018054801),(1460,123708816728209),(1461,123616539322239865447612450),(1462,8080619772914593693721),(1463,14698102867),(1464,72846488431803298042282016),(1465,98967724851368),(1466,112443752355270242096283730),(1467,136354475983053),(1468,14697521179),(1469,120410617815245),(1470,132506252337312),(1471,576512433376919584),(1472,69521130771167260804972683),(1473,4746653365566915466453483746058440),(1474,579425459663930110651060027592),(1476,851250704625827872),(1477,16376094877),(1478,1103511116020621519),(1479,2271889873848535090615370251567138),(1480,284758853980834212433132970063),(1481,10551929440373620023313),(1482,136905037021384),(1483,4722875442960160907296),(1484,16443605173),(1485,136355684122836),(1486,968389378673074311),(1487,133605360902291),(1488,1008901982633312348),(1489,132506990739537),(1490,901329760518984575619112189995),(1491,1044962120432017577),(1493,1121528264315732168),(1494,15839436988),(1495,113652751997893262736949332),(1496,16644980845),(1497,11585338992043653046298),(1499,986406529451745434),(1500,132506990485680),(1501,8560329705972183711912),(1502,1094504467595583690),(1503,103915527143581),(1504,276899940508776635486028089636686652236426768244342790),(1505,1085496717980852429),(1506,708164270802567650169202655264),(1507,1121523315976511686),(1509,9002794826670910709851),(1511,132506990280785),(1512,819754100241686674),(1513,86441664338047417159204889),(1514,130306826453197),(1515,132506721845329),(1516,123159665287368),(1517,15034138829),(1518,1117025764267163848),(1519,1117025214511448278),(1521,5801351044659463526171548853190688),(1522,1058466322915647662),(1523,576949881853712245505601683623),(1524,13873037039046910541945),(1526,15089945614031377539106),(1527,13208413748962376736809),(1529,93696068076206599713513494),(1530,86441664482175249685929998),(1531,73450914551750342389325998),(1532,819750800968704143),(1533,71636935436444397972340891),(1534,601705055714242920642851635294),(1536,74962367014719950362960079),(1537,968389932321726666),(1538,1058460275534569670),(1539,15839363272),(1540,16175161548),(1541,1085495067505270953),(1542,86441553801713007995387935),(1543,8634058129426297249993),(1544,851282596369686674),(1545,47524667730613226158438312633931399199),(1546,40380189004673074122151632830247067786),(1547,13761721485134651785282),(1549,13208332681419164295238),(1550,1040445326933213319),(1551,37635094573679397771181485928570039609376673120288),(1552,214032624202094794925426560023920250115279750365970463),(1553,13355924648406880313355),(1554,4198949055133042188014904538251286),(1555,133055538421906)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404126,get4 s2404126 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404126 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18042f1858316e5 0x15045df8bcb0662 0x1296261879f0a86 0x14341bf842d0909) (w 0x1e7c25f84c10066 0x10dc40c8ba10986 0x140c40b88230106 0xe24312437f80e6)) (q (w 0xce404e86a11782 0x11ec23c85b9003e 0x1b1436a87030e46 0x207427a89210e96) (w 0x206c039881f06fe 0x12fc26087db1022 0x20c21b88191742 0x2f8a039c8171046))) (q (q (w 0xe6c1f483e70e0e 0x204c1a9881917ca 0x2b940dd40838066 0x12dc5688a6301ea) (w 0x258c5e283e686ff 0x11142298331071e 0xdd4383835306fe 0x14ac5f381d707d2)) (q (w 0xd4c04185030e8a 0xcc40980731032 0x205449180728107 0xd245e3437f8106) (w 0xf5c4e5829e885b 0x148c29285f706ae 0x2eac198853f0bbe 0xbac169429f885a)))) (q (q (q (w 0xbfc312880f03ca 0x1cb409d880d01aa 0x1a842648bb30f7e 0x19fc27683b107fe) (w 0x24843a586dd0c5a 0x204440d882111fa 0x207c24f88190fb6 0x205421d843306fe)) (q (w 0x12dc07a88230106 0x12160398ba1085e 0x19fc60f85af05a1 0x190c32082eb098e) (w 0x44409e880f0f3e 0x6ec4df87bf05fe 0x206c02f80270296 0x10cc28688191022))) (q (q (w 0x26cc4118083102a 0xa7c41284b701ea 0x2e8421784b3071e 0x75c03984850b12) (w 0xcc40985230a56 0x2fa235cc37f0a06 0x1ae41f283e911e2 0xa7c41288190a46)) (q (w 0x140c21784b3071e 0x204c039848506fe 0x7944fb46b98066 0xb4c0e5826b03f2) (w 0xbac18c831705a2 0x2474317813b01aa 0x204440d86e50d26 0x16bc4b946cd8fb6))))) (q (q (q (q (w 0xbac15182d1054a 0x1c1e407867d0616 0x17c415282a30615 0x14b427d87070e6e) (w 0xa7c41280f51046 0x12cc1bf8503071e 0x2bc054811d14f6 0xd5c4df81110f3e)) (q (w 0x10bc25b89b30d72 0x13ee03980331026 0x238c16885af0a75 0x16b4345868d0cfa) (w 0x16945dd822705d6 0x1434408881b09f6 0xe3c14f88250866 0x131c24285890a06))) (q (q (w 0x47440786cd09da 0x26cc4df81110f3e 0xf5c1ab8a7b0f7e 0x12dc07a84b30d72) (w 0x207c21d8ba1085e 0x20c40a882306fe 0x2064019881300e6 0x150c4e5852489f7)) (q (w 0x121435c83d709f6 0x10bc259837f0a06 0x121603980331026 0x2acc09e81170f7d) (w 0x28d227dc05f01ea 0x2e6c2f585870422 0x245c47e832d0e6e 0x23a29dc5230a5a)))) (q (q (q (w 0x11e427683630762 0xcc44bf86dd08be 0x30842a086450c82 0x6ec18387bf0a76) (w 0xa7c0eb8027104a 0x204440d852b0a46 0x20542868ba11032 0x12141bf85030106)) (q (w 0xf7c1c7839d07ca 0xa7e03980331026 0xa7a1bfc1d30375 0x12140418815012e) (w 0x25e1f489048107 0x2c92041c8190106 0xccc289852d0b16 0x15641f483e50ada))) (q (q (w 0x1c0c37884ed09f6 0x1d2c4b086dd0c5a 0x207c27a88fd1242 0x12cc25b891506fa) (w 0x1cc01988131032 0xa7e4118083103a 0x13b451883e91665 0x1d2c36e87030e46)) (q (w 0xb8c40f84f511fa 0xcc40980731032 0x208c041881d0a02 0xeec1984073853e) (w 0x17ec1dd8b548107 0xd4600429f8bfe 0x10bc5fb83e4806b 0xffc3ad808f0e8e)))))) (q (q (q (q (q (w 0x1b142768a9707d2 0x23f449086dd0c5a 0x12fc26088111036 0x13f456c88210a1a) (w 0x204c40c8ba100e6 0x2b6401a88150066 0x2e84019881309fa 0xd60398819102e)) (q (w 0xcb41a387431541 0x16ec50f408f808e 0x1d6c201882115b2 0xfa404784550de6) (w 0x17543768824811f 0xf8c1f28aa50666 0x208454b875b0e8e 0xfa403980331026))) (q (q (w 0x2efa171c81909da 0x15dc300859f0a9a 0x1e7c039804705c6 0x13b41f48ba10986) (w 0x29c09440479032 0x16c0a58149149e 0x304c3a3839f0f7e 0x11e419983e507be)) (q (w 0x20545938047085e 0x1b1427683e9011e 0x23f449086dd0c5a 0x130c3cf80331026) (w 0x1cc40c8ba114fe 0x180201ac817006a 0x15642b6858d0126 0x19541f181a306fa)))) (q (q (q (w 0xffc3ad866d0e8e 0x1c0c2768a9707d2 0x1d2c316894d0d16 0x206c410892111fa) (w 0x16a401988131022 0x2e8425f84c100e6 0x203a023c81f1032 0x19ec4718b0501c2)) (q (w 0x1b7c2ed8447123a 0xcc43be88250dca 0xfa420783c309da 0x5cc019881316a2) (w 0x2e8401a850d008e 0x23e40c881700e6 0x10bc25189790b89 0x1a2c33e86c108f2))) (q (q (w 0x2c141728093101e 0x89c19885db0bfe 0x2d4c2d283330692 0x5cc25280331026) (w 0x1cc01a850d008e 0x205440c8ba1102e 0x18430b40a7811e 0x236449480d5019e)) (q (w 0x27f430f83070f7e 0xa942fb88250566 0x204440d83170452 0x704407891d0fb6) (w 0x2f2c58282e50126 0x1b942ed86930bfe 0x103c276875b0662 0x205405383e9082e))))) (q (q (q (q (w 0x11c0b984a5011e 0x1cc01988130a1a 0xd440c8ba1102e 0x23e1dc83de808f) (w 0xd1c1aa8a450661 0x11e440a8b1d08aa 0x1d1c1f283e30666 0xb8c54b842f0eb6)) (q (w 0xcc40980731042 0x24e40c84ed07d2 0xcc42c08b210aa1 0x13fc58e8c0f014f) (w 0x2e0419783a681c3 0x5ce07082bf014e 0xc6413881fb0c4d 0x157411389010382))) (q (q (w 0x16944128b730942 0x177423c856d0b06 0xdb41b885c90baa 0x2d4c39586a10666) (w 0x5cc195832d06c2 0xfa404980e1102a 0x2534345870309da 0x23f43a5862d0d8a)) (q (w 0x206c02384ff1242 0xcc40987db1022 0x2e8425f84c100e6 0x205c01a881f1032) (w 0x17242ea8758806b 0x17c42c7831a808f 0x2534471868b09da 0x24e490896111fa)))) (q (q (q (w 0x37c0128c250f7d 0x2b443a080bb137e 0x2812070c0f506a6 0x1efc406813b11de) (w 0x121c06f80bb17fa 0x17240578347137e 0x2c742e085c7093a 0x3d43be80e109fe)) (q (w 0x26cc25b8915104a 0x1cc40c84510862 0x3860198813006a 0x5ce4b18bfb17a9) (w 0x17ec2ff82110b0e 0x2ccc2594271851e 0x13ea147c38f12c6 0x115c25b82e38c96))) (q (q (w 0x240c54b875b0cd2 0xa3c198834907ca 0x204c01a80731032 0x9c42ed80970066) (w 0xd403988191042 0x2692138c0331026 0x9945b983570372 0xb6c057827f137e)) (q (w 0x6e64d984b70b8a 0xcc458f840f1665 0x16040dc844b08ae 0x6e62fd85ff0b06) (w 0x148c1ce85bb1829 0xd242a083df07ca 0x280c2ed828f0662 0xd413881b90bb6))))))) (q (q (q (q (q (q (w 0x6e603980331026 0x23f42d2868b0651 0x9fc1988b730a9a 0x161c2e085c30896) (w 0x844019881302e6 0x206404b85fb0bfe 0x2054039892309fe 0x25e0dc803501c2)) (q (w 0x1cc04b81b9008d 0x189c19e8478808f 0x1f742ac81e30a1e 0xec4296859f0ada) (w 0x2c1c27685eb06fa 0x238c38182b70566 0x240431686c5129a 0x203c49089610e96))) (q (q (w 0x1f6c408881b05fe 0x207c01988131032 0xd407088151246 0x175441285c9103a) (w 0x25c2ed80a706c2 0x2e8403981b9008e 0xd44fe8900806b 0x25c2ea88250b92)) (q (w 0x176c0238a0300e6 0x1cc0198813012e 0x2a5c3708596806b 0xd2c1f240478806) (w 0x2064585803480e7 0x25e21b847a806b 0x26fa053c43708f1 0x10dc57540e1873a)))) (q (q (q (w 0x23f44f64173818e 0x9c624785168373 0xa3e0b981490f7d 0xa3a194cb490069) (w 0x20543be84f102a2 0xdbc1f2805f091a 0x204c01a8b6114ee 0xd45b08bdd0066)) (q (w 0x2092147c8230652 0x13c406483a90a6e 0xcc4098b6114ee 0xca61948821006a) (w 0xca4195836f16a5 0xd45b08a77051e 0x208c40b80331026 0x17d45c48604851f))) (q (q (w 0x168c2cf8151044e 0x29dc538858109e2 0xcc409803516c2 0xd422480c88653) (w 0x110c5a9433d8652 0xcf41a5c32b06de 0xd45b08a77051e 0x2092147c0331026)) (q (w 0x9543be84950572 0x23b440e852f1662 0x204c5b08a7716a6 0xddc410832b0066) (w 0x95424a882506de 0x9541a58035051e 0x204c5b08a77051e 0x17fa147c0350066))))) (q (q (q (q (w 0x161c0d082110bca 0xf8219eca711736 0x145c259848105c6 0x54419e838f12c6) (w 0x29dc1478be509e2 0xcc409803516c2 0xa3c1948b0c851f 0x2d8453b84f102a2)) (q (w 0xa3e0198813006a 0x209427881511611 0xa3c12a877d092a 0xcc4098b6114ee) (w 0x17842ff4033806a 0xa3e23685f6806b 0x24e2171c6151031 0x2ae2194ca710bea))) (q (q (w 0x184c410433d818a 0x13d439d44858066 0x207440f833b0df2 0x167c296853f0652) (w 0x9542c088151046 0x205c24a8a71091e 0x17fa194c2e31026 0xca43de449d8bba)) (q (w 0x1ef2194c4850066 0xca420c803314e2 0xca601982e3090a 0xca242c62f05a5) (w 0x16043a944a18c2a 0x101c3098821094b 0x2064194803314e2 0xca601987bd0942)))) (q (q (q (w 0xcc427dc469156d 0x14ee2c085770a6f 0x17ec2fa86131649 0x124c12a85170772) (w 0xca424a8a71091e 0x153625088190066 0x14ee12a853b1631 0x163e019854d0f79)) (q (w 0x123c24983b70a2d 0x182c41045ad94e2 0x9542d688250a76 0x128440c858f06e6) (w 0x29c2194c3290066 0x153417184a1880e 0xcc3de83290066 0xb8e31187308067))) (q (q (w 0x1dfa194c6490bd9 0xf7425e453b82e2 0x20f21eec453090e 0x8c441c44bd8572) (w 0x163e0b5877e8a9b 0x16b61f3840b074d 0x29b41aa84b107cd 0x192e23489188bcb)) (q (w 0x1892334ca6d06aa 0xc5a35cc0ff0206 0x2682366c2e70562 0x343f046df883a) (w 0x86429446e1801e 0x9c10d837e8ddb 0x1bce10e85a286ff 0x1702370c0090dc1)))))) (q (q (q (q (q (w 0x1f02383c46d08d2 0x31c3bf47398612 0x1d0e27e87068e77 0x148c281827d096d) (w 0x1ec1f3427d8a7e 0x1d4e1dd85688e8f 0x2b5a3acc27f0bfd 0xe6c0c9475b807e)) (q (w 0x12e405884b28f3f 0x1f6e17c85fe8f7b 0x14923eec0c7135d 0x15b45e7480f835e) (w 0x12bc4cb84789037 0x23be60b8bae903f 0x1802478c6151241 0x6f2481c20b041a))) (q (q (w 0xddc198492383ae 0x265e10585a292f3 0x4a4095820f00b5 0x83e1a483308253) (w 0x22842e3891509fd 0x1d0405780f51442 0x55c3f78a1308a6 0x211c08887ad0f9a)) (q (w 0x2894514892f023a 0x3d40b58a20823b 0x26962b68a849343 0x19dc51d85591232) (w 0x29b405d8025052e 0x1e6408887f706aa 0xe741be824f1342 0xf0c3ec82af0962)))) (q (q (q (w 0x24bc509838f1446 0x28e427a84d30fde 0xc0451949a1942a 0x268626989a10f86) (w 0x29b439f80bb0f39 0x2bc2e487f7140a 0x1f5c2e385c10486 0x285428684ff1342)) (q (w 0x1f6415784b1073a 0x284c1c78a230786 0x1e7626987ef125e 0x11b42f886310b89) (w 0x14a448c85030a5a 0x1fdc53180250a56 0x2b443a083530176 0x288c157879d0fa2))) (q (q (w 0xe7425883c30fb2 0x1fbc3038a15071e 0x18c6269892f1426 0x1fdc3cec07f1465) (w 0x1d041a983e7009a 0xf9a4d0ca130fde 0x1fbc50983550f3a 0xcc422284b28f3b)) (q (w 0x12d405487f6935f 0xd16486834493b3 0x278e1aa807107c9 0x1fda318c631096d) (w 0x27b63f780dd01c6 0x27624fec3051465 0x24bc50987ef15ea 0x27a612789e893b3))))) (q (q (q (q (w 0xe741f3804d0969 0x1ec03f87f69463 0x1e7449687f6948b 0x24bc2298a1307ce) (w 0x6f4112479d8fde 0x6f617e819d0416 0x2e6c30083050bc2 0x28cc53083bb0bf6)) (q (w 0x14c026811f0226 0xd1c3fb83310972 0x1434509879d06aa 0x1fbc222845108a6) (w 0xdcc1f2411f925e 0x114c1ce87f700fe 0xe3c2228331068e 0x1fbc4978a13023e))) (q (q (w 0x18c4259411f9466 0xc14318ca25125e 0x47e3e6811f1466 0x2b4451889ed0c61) (w 0x47c3e883530f9a 0x18c649787ef1426 0xf0c198890b0219 0xd4c50a838f0a06)) (q (w 0x1144509811f0fa2 0x1e7649787ef088a 0x1f443ce89a10971 0x47e318892f023e) (w 0x14ac29681a50ce1 0x1cdc52846318a46 0xa5c531896f0a52 0x171412180ab031e)))) (q (q (q (w 0x228c15786310a06 0x181c236848b1446 0x27b451280bb122a 0x47c26983531462) (w 0x284c3f78ad1125e 0x17bc0d289708ce3 0xddc4518529055e 0xe3c2e483310786)) (q (w 0x2ec3038a5d0b8a 0x2ac3a089ed144a 0x246401287f71446 0x134c1a98a310ce2) (w 0x1fbc568892f023e 0xe3c4ec47419426 0x140c29183770662 0x245451886710e82))) (q (q (w 0x284c3f7835315a2 0x27642434671925e 0x284c49787ef1462 0x28cc18088468e83) (w 0x19ec3cec297049e 0x181c29685f10e7e 0x24b608f84d31146 0x228c15780bb0f39)) (q (w 0x28c44f68a250786 0x1d041c78a23090e 0x47c269892f1426 0x26942ac49718fde) (w 0x25c433b8a3b1343 0x22843a0837d1472 0x47c26989151392 0x19c44e08a13125e)))))))) (q (q (q (q (q (q (q (w 0x15b42cf889e92e3 0x28ec39b855914ae 0x232c3ce867712de 0x22844e4892d12e2) (w 0x245451c86711382 0x228c157837d0176 0x28c44f68a250786 0x1d041c78a23090e)) (q (w 0x134c3f7892f1426 0x940c74677823e 0x1c1c2e389190156 0x121c27f8a310cee) (w 0x24bc50987ef122a 0xe3c25940ab8ce2 0x12dc4fe811c8ce3 0x1fdc08f84d3125e))) (q (q (w 0x284c3f780ab06aa 0x67411a89cc8157 0x24bc4d980aa823b 0x291448c40ab9426) (w 0x24bc22284531426 0x28cc05587ef0902 0x47e1db84288157 0x19de30382ab145d)) (q (w 0xaac551474185d6 0x1fbe4bb831a8f3b 0x171c2e0828304c9 0x24b64ee83e48fef) (w 0xc5a497c94307c9 0x181c17582ab12ee 0x25c622885c69287 0x11442e082830b8d)))) (q (q (q (w 0x25dc13285c692ef 0x181c3ce497788a2 0x269618480aa8f3b 0x148c29581d70375) (w 0x27064d288168377 0x1e22325c64b090d 0x5a44a149c98556 0xbac0b683189287)) (q (w 0x2776514883093b3 0x29b24f6c1690f15 0x5c447449fd88d2 0x270426688189427) (w 0xe6c25c49c1934a 0x288e03e89da942b 0x12da512c9a51031 0x2d2c2b24a2988a6))) (q (q (w 0xddc2944a2f8ad6 0x13444d288129467 0xd4c2954a39944a 0x293652780aa948b) (w 0x1bea0a6c14d0155 0x28e44e0811707ba 0x28e4526814d0156 0xf76155877a829b)) (q (w 0x1aa41ee816f1441 0x1f9436d819112ee 0x179440943dd8fc2 0x289426889a507ba) (w 0x43c07a8303060e 0x5344e0814f0232 0x133c4d288150156 0x269440a43dd944a))))) (q (q (q (q (w 0x12e2267ca25099e 0x26fc2f2c39d0232 0x114425b46db81be 0x133c36d88128df7) (w 0x27044d280ab07ba 0x53a1eeca2509a2 0x5341ee81170cae 0x6ea0a6c9c10156)) (q (w 0x13d42d9414f86a6 0x5340a280aa87bb 0x5340a380aa8caf 0xc743528340828f) (w 0x1a9639185b68683 0x38236dc24f0529 0x205c25b84b908a6 0x51c40c84cd0cd2))) (q (q (w 0x2b42070c657134a 0x51e1a98a5f125e 0x195e23484811231 0x1dee191850513ed) (w 0x3864d280e11525 0x38240cc7230b71 0x133c0a680ab0292 0x38654e83308157)) (q (w 0x2b120a6c53f0a49 0x13c405544cf87d2 0x26961a48a32925f 0x2ac4dfc4a109e1) (w 0x289612787409383 0xd7a51cc4f51121 0xdbc1af437186e2 0x19d41848a8e86bf)))) (q (q (q (w 0x293e27a85b4949b 0x17fa528c5490b3d 0x29762ea85c305ae 0x297449d89790bed) (w 0x17542e185c10166 0x25e62ea89390e0e 0x29762b383b90ad5 0x298e055848f12d9)) (q (w 0x1e9a53dc0d708f5 0x29fe42087c701f2 0x213c3ea80f90f69 0x2a462bd8566951f) (w 0xf52549c0d71571 0x2a7643a88b10676 0x1992551c61115dd 0x1f92552c1e70c46))) (q (q (w 0x20e2559c00d0012 0x3c5594ac58b46 0x2400686889567 0xcd41ad4ad7801e) (w 0x2b9627e852a95b3 0x169208ec5830239 0x130c3d14aeb883e 0x15dc2d04aef908e)) (q (w 0x2be61c183cc95eb 0x29a257dc45514b5 0x13d441a4b038772 0x2c1e0b88776960b) (w 0x106e20d84210661 0x108611c823515ad 0x153a0f5c1eb1521 0x10a22a7c5f706ee)))))) (q (q (q (q (q (w 0xcec4834a91865e 0x2c2e1fa84ea9613 0x2b5a586c52f0b25 0x25b211ec23d047e) (w 0x2e6450f4b1f890e 0x14fc2d04b258aee 0x265e2c18996964f 0x2ee2599c5830c01)) (q (w 0x2d262c18b330416 0x160c5a5ca85083d 0x2dce155877696c3 0x1a4c18b83050f82) (w 0x2ac3e686150c12 0x5b417287bf16c2 0x180417d87990eae 0x14b41df4b618b06))) (q (q (w 0x17ec2e487d90b42 0x1f340b78615172a 0x2d84212841d0156 0x180417d820b0f32) (w 0xefe2c183e91692 0x2d262f082f30bf9 0x302a5b0c2c10b71 0x5d43bb4b878a96)) (q (w 0x25345eb84ec9713 0x18540ba83170d22 0xa940ec82e50eee 0x2ac2a585f70bfe) (w 0xec44ae4b9989c2 0x13a40ff846704ea 0xc5c18d80f109da 0x23f434586370dba)))) (q (q (q (w 0xd8415580cb02ea 0xf0c19887c90eee 0x1f3c3e287bb0b02 0x1f0430a84e10156) (w 0x25345d184ec86c3 0x18de27080ab0d22 0x5bc31b8b73062d 0x180417282f70f32)) (q (w 0xbfc30a87c106c2 0x2e642ef854b0382 0x29c420c84a486c3 0x2b5c1b087cd0c6f) (w 0x15dc2fe436195c2 0x2e863ff8a709733 0x78c15a833912b9 0x24342ad83170a26))) (q (q (w 0x2ac41d887030d16 0x24143a588fd0e9e 0x27143cc81690c2a 0x17fc38382e505f2) (w 0xcc43e4877708be 0x17ec2b685810786 0x14b43e787c50f76 0x2e843e680ab04d2)) (q (w 0x287c3e984ff0a92 0x2b5c29f87d10bea 0xad61b087c30a96 0xd862d284210f7d) (w 0x1f340bb8615129d 0xb94501841f14c6 0x1d5c1f48601150a 0xd84113823d0b36))))) (q (q (q (q (w 0x13b45a286e4847b 0x17fc172861502ea 0x1ddc05587cd0bbe 0x16842c08a710662) (w 0xd841b983e9047a 0x17842fd423d856a 0x17fc14285f686c3 0xad411e84218bc2)) (q (w 0xad61c184ac847b 0x12da4a7c4230661 0x5ac3bb4115822a 0xdbc476416b8f32) (w 0x15f45de495d86ee 0xd243a183310722 0x2d162a3852494c7 0x23f439b8a010bd9))) (q (q (w 0x172453187c709ae 0x1f6430584fd0b82 0x2e8425b87ca9743 0x149429685430faa) (w 0x13f456b81f1035e 0x81c3004ba180ae 0x2bc3e08ba11747 0x158c059825d04c2)) (q (w 0x168c1058ad69743 0x7c25d4c5430c02 0x2ea42a9819d060a 0xedc39585dd04ca) (w 0x2c5c2b183a3065e 0x2e84344835106b2 0x2ea627e8a6300ae 0xe545d7c80b0661)))) (q (q (q (w 0x2e8434483511752 0xb7e16f805709fa 0x2e861ad800708b1 0x2ea61ac84550d11) (w 0x2ece19883951741 0xd4459a84570d11 0x2d045d48bb30656 0x158c02b82df0b8e)) (q (w 0x1a2216fca6309fa 0x1b5c5d4c4570742 0x2b5c0d787be8daf 0x17042e382830afe) (w 0xd341a883350dae 0x29742b38a63065a 0x2ebc36bc4fd05be 0x2ebe27e82df14ba))) (q (q (w 0xe8c0028b1d06b5 0x297436b8331175e 0xb7e53184fd05be 0x2ef438c84fd1639) (w 0xfb447743a385be 0x275439b859107e2 0x10bc23c86c70d82 0x176c3ea85c10c16)) (q (w 0x14b438c845f0aee 0x135c1d187c9162e 0x16a43e787c50f96 0x298c3e3833309fa) (w 0xb7c5de856d0fb2 0x2ef440587188747 0xe8e1d184fd05be 0xb7c2b581ef0f7d))))))) (q (q (q (q (q (q (w 0x2bc25d46c189fa 0x1dda25dc4570b8e 0x98c2e3842f130a 0x6c40d787c1145e) (w 0x17743ea8ad70c16 0x15ac5de82090aee 0x12ec39585c909fa 0x1f244b686c10d12)) (q (w 0xcb41a68351066a 0x13f43ec82df0746 0x24f44c841b194c6 0x96458a8ad70afe) (w 0x13f42ea89790b86 0x2b5a0d8c1b104b3 0x7bc0f681bb155e 0x13f429581d7000a))) (q (q (w 0x7c20f6c1b111da 0x2cc12d8689036e 0x96e2ee85c10b86 0x14ac0eb820915ae) (w 0x7b40d888ed09fa 0x14ac0d0825a84c7 0x7b60f681b109fa 0x2b5c10382630c01)) (q (w 0x13f429581d703da 0x168a0f6c1b111da 0x2543ab425b877e 0x164c2c8822707f2) (w 0x1f1c26b88fd0e2e 0x282c1cf804b0f96 0x1efc0db86891752 0xdd41bd85dd0b82)))) (q (q (q (w 0x1f542a98ad70c16 0x9642bb857f0fb2 0x23b429581d70a5a 0x159c2b6856b0362) (w 0x2b5a12cc4fd03da 0x75c12e82638afe 0x159c0d888ed0a56 0x96612c84fd03da)) (q (w 0x9642e185dd04c5 0x14ac0eb81ed0ace 0x6c627e81b111da 0xf8a0f6c39b07c5) (w 0x1d3a12cc41500ea 0x99a131c4f5121e 0x99e14185bf0166 0xb7e19785870c09))) (q (q (w 0x16a19aca7707c5 0x6c43eb405b877a 0xd4606587768363 0x10dc04b80b50b71) (w 0xdee0a98bd2816b 0x1f321d1c6670d5d 0x12ee498875702ee 0x20aa2a9c57d0c01)) (q (w 0x20b2333c83907ea 0x178c19846af8e76 0x17fc1dd8a668bc7 0x2d52360c3730c02) (w 0x104c53b8a8512d2 0x1b5e4e084f114fa 0x1c5238cc4731499 0x13645954715841a))))) (q (q (q (q (w 0x202e00788e68e77 0x25a473c4dd14f5 0x135c564409789aa 0x24c626f8b42921f) (w 0x1be2494c4d91251 0x54c2fc46f989ae 0xd2e1b9834a8bf3 0x23c249ec4dd17e9)) (q (w 0x6243bd48f189a6 0x26163088b0a8ef7 0x2a92238c61508e1 0x5a45124a0b830a) (w 0x1d060b48740944b 0x1b4a489c60b1225 0xcac5a746d389ae 0x207e26a881e94c7))) (q (q (w 0x1f720b9c4d902e5 0x124c13847dd89ba 0x29ee3078b7084e3 0x3a253ec60f158d) (w 0x29a073c0e7000e 0x13444c240a789aa 0x261626d8b9081d3 0x1aa552c2eb11ad)) (q (w 0x2e7231ac61d0c6a 0x1c0904025804a 0x3143c04ac7800a 0x2c2e18288271593) (w 0x1452575c23b15d5 0x147c4914b1589ea 0x15c30c402d805a 0x159402b81f08a3f)))) (q (q (q (w 0x196c0d546198ace 0x2cae17e85fe962f 0x24006800f0dc5 0x2b6656c852a9687) (w 0x2284445809710f9 0x2d561c1855e969f 0x17212dc58304b5 0x1d404a405d877a)) (q (w 0x2dc621b85b2877b 0x24006800f0321 0x2e76007818a9723 0x2ea63b883f910ed) (w 0x29c2343c6510d0d 0x13bc4aa4baf871e 0x2ed629785ec9767 0x17025dfc07f1839))) (q (q (w 0x2fb43504bc188a2 0x2f1e19d87c6978b 0x2e425e4c24f052d 0x1df25e5c2bb057a) (w 0x181c3f74bcd8612 0x3c004818c8fdf 0x3400487ea979f 0x3e43d547eb801e)) (q (w 0x2f5e29f8bba97a7 0x222a5f0c5d50bed 0x2f4a5f1c86d0706 0x3143c34bd3820e) (w 0x244ad4be581ae 0x24124adc00d001e 0x41c3cc4be78c1a 0x13643e34be981fa)))))) (q (q (q (q (q (w 0x3ec3d14beb89ae 0x1abe5f286ae97e3 0x425fac0c50f1d 0x105c2d24011801a) (w 0x2fee06b829897ef 0x1e2a5fec0f906f5 0x57418b4bff82ba 0x9cc0ca4c018556)) (q (w 0x268a605c50b038a 0x1b145a74c0f8bc2 0x184c30788bc969f 0x1e3c0ae87d09827) (w 0x2d8e1568b62982b 0x1a1641686af0d09 0x2c6a60bc2b908e1 0x740d64b1b836e))) (q (q (w 0x307635787c89833 0x7b260fc15d0f0d 0x115c51b4c2180ea 0x30a603889da984b) (w 0x30ae30f86590359 0x1ef2616ca3b0ab5 0x74c5dd4c2f8736 0x30c61cd89349777)) (q (w 0x1b6036839d07c5 0x17da619c1030c2d 0x6bc5a24c358a7e 0x2b3e5678c00968b) (w 0x2dfa242c4850c11 0x252a61bc4d302ca 0xe442b44c3980fe 0x19d261ec5791877)))) (q (q (q (w 0x126a61fc96d0736 0xe7461c4c4188d2 0xcc41b789551232 0x2d0422c4c3994c6) (w 0x124c20f44598b8e 0x298e2038a629887 0x892622c0d30c2d 0x31260d28c4783c2)) (q (w 0x4fc14982cf00be 0x1a2c320896f0cfa 0xbe417d86208527 0x31362a18af49897) (w 0x7645f08b631111 0x89c30a8c4b03ba 0x2f161fd8bc4989f 0x313e43e80ab189d))) (q (q (w 0x17242ea8a051111 0x238c62785ff140b 0x21f430a831b0d1a 0x2222627c2270556) (w 0x2ac2e485d51202 0x2c4c164871a98a3 0x2ff4468847098a7 0xbac15580ab10fa)) (q (w 0x315602f8c4688e3 0xdf42b085591105 0x21ea62bc56d09e6 0x316607a81070972) (w 0x1886625849d0c41 0xcc44a58a7700e5 0x12dc4b1839d0896 0x155c27c4c4b8972))))) (q (q (q (q (w 0x14bc58882d30b26 0x187c374888105d2 0x185c311833306ae 0x252c0308063005e) (w 0x312c07a81130272 0x93447e8b9f12da 0x236414b887b048a 0x25bc33e88cf13aa)) (q (w 0xc6c345868f0c82 0x2f843b286131112 0x76411b81db110a 0x18840e0823903ba) (w 0x86410e8c4f1206 0x1fb443f8857044e 0x20b415585a90f92 0x170c62b85fa805f))) (q (q (w 0x4ec62c8a050383 0x1a34320870111c6 0x76e43e80ab0d16 0x30041728c510bfd) (w 0x1abc43e861503b6 0x76e41687870556 0x4ec09386d712d9 0x236443d8c590972)) (q (w 0x17bc44442378f92 0x8dc0e085c90baa 0x1a34320870111c6 0xaac3578c010d16) (w 0x1f240ed882d0f0e 0x160453841c185ca 0x222444282379642 0x70427cc60f0c26)))) (q (q (q (w 0x2b3a0e0c7c903b6 0x1e1c15586af18a6 0x88c48c4557905a 0x30e424d836f134a) (w 0x25b433a8a77173e 0x176c444860f0aae 0x76c0e085ff0baa 0x13c20e0c8430f92)) (q (w 0x5fc36b81db8d82 0x186c319806b010a 0x64169824d007a 0x19d426f87410fde) (w 0x19f41bd813912da 0x215c189868b0c82 0xaac07c82eb0fda 0x1f243d4878708e2))) (q (q (w 0x17c62482d2810b 0x19f41bd81391286 0x155e07c82eb0c82 0x155c34584f91801) (w 0x11c41758085044e 0x1abc3e487a90f0e 0x1f2441688430382 0x11c623185d2810b)) (q (w 0x16a27cc6590c3d 0x214443405b8426 0x20b44218243049e 0x89c5168312810b) (w 0x1e1c15587c90d5e 0xa4c6004557905a 0x20b435786770556 0x8dc44442938f0e))))))))) (q (q (q (q (q (q (q (q (w 0x1dec13c80ee846f 0x1d94116808700c6 0x10bc0be85b70b72 0x7e425b8887128a) (w 0x3d407f810310f6 0x23641678313046e 0x19fc391868b0276 0x19cc4b7863b0c5a)) (q (w 0x2ae443e88850cf2 0x18543078613052e 0x19dc15585570526 0x1e1c41687c90d5e) (w 0x3e43a88bfc810f 0x1abc33b80870f52 0x21e41687870f92 0x17fc25b85c913dd))) (q (q (w 0x3d4083872310f6 0x221c5e486850ce6 0x39c113802f0f3a 0x1e1c15587c90d5e) (w 0xbac3d482e5105a 0x5f402d402f810e 0x183c095812d18a2 0x222400580af014a)) (q (w 0x16f42ea82670fee 0xaac0e085ff0c02 0x1ea4172882d0f0e 0x210c042808705d6) (w 0x29659b868480b7 0x78444081b70449 0xb544a584f500be 0x3d408888830272)))) (q (q (q (w 0x12dc259839d0736 0x1f2446c887b12da 0x16d42db842f014a 0x236443d85ff0b92) (w 0x19cc316867f0e46 0x16c4438bc90cf2 0xb9417587a9005e 0x1e1c35782ab010e)) (q (w 0x2143e4882d1086 0x1972017c7c9183e 0x172450f405b8926 0x21e237812e810b) (w 0xba052c5d50bfd 0x19f451f402f8612 0x182c5da40e78d16 0x14641b2853c81df))) (q (q (w 0x1094278412b8a2a 0x30ca09cc17b025f 0x8de30f81c181fe 0xcc2133c0cd1889) (w 0x11c42dc42798b02 0x1ccc27b82938b6a 0x11c630f86270caa 0x205229ec4fd12f1)) (q (w 0x2cc132402f805e 0x16f62ed85fe8aaf 0x2d9a310c5770b45 0x104c2d24655884a) (w 0x19f627e8ad88cef 0x3b61cd80ed145d 0x1a16102820d0ad1 0x205236bc41d129d))))) (q (q (q (q (w 0x16e23a0c02f060a 0x4d45ca475189ea 0x1dee17286048ecb 0x1a3447180850bd9) (w 0x81c599479d862e 0xebe1d785748fdb 0x108e2a084230b49 0x2d9a3f7c3070ce9)) (q (w 0x201c5864903882a 0x2e0a403c60f0a5e 0x10b45d549438696 0x5e40878944929f) (w 0x27be15687a092f3 0x11fa502c54317ed 0xc6a516c31d0642 0x2b3e1548ab9845a))) (q (q (w 0x2b8e06b8ae30e59 0x9b4178c68705e1 0x2cde153861e8d0f 0x2ff6108820b164d) (w 0x30ce41a853f1071 0x14a2554c0fb1551 0x8fc2d24c398a8e 0x1dfa622c4170a96)) (q (w 0xd4225ec9fb097a 0x2f3a1a8c4730d5e 0x17543954bcf801a 0x30ee2be8c3a9893) (w 0x200e40184c3154d 0x11ea553c4c31551 0x2ac458986c50946 0xab43ae4aa99242)))) (q (q (q (w 0xe842b44c4b8ee6 0x1ed407d88928743 0x314630b870c989f 0x314e26384c50d41) (w 0x17aa43ec61510f9 0x2dfa62bc50b0a0e 0x31663ec87c1055a 0x21ee43d80d7105d)) (q (w 0x12b262dc5030a49 0x1d2c5ae89950756 0x3c0084c5d8982 0xa0c40540118012) (w 0x3186083882698bf 0xa1e2fd828705f9 0x2812631c5430b49 0x93c0df4a05847e))) (q (q (w 0x12b412f84aa98cb 0x185415685f084bf 0x31a619d851898cf 0x21e24f7c9ef0f71) (w 0x2aca635c82b055a 0x2a92636c2fb05f2 0x188a552c61502de 0x1a5a637c1090216)) (q (w 0x130c4874c718866 0x4141c484ae921f 0x8161028bce98e7 0x243c3d141dd83ba) (w 0x2ed4429490f909a 0x11625dac84b109e 0x56447d4c759016 0x200e0ac880298ef)))))) (q (q (q (q (q (w 0x2aa25c4c1651711 0x2e4463a4aa9818e 0x243f94c75801e 0x1dd23f9c00f001a) (w 0x5ae0b5815f02b2 0x23ba63cc7070e55 0x15dc30c48ef88ca 0x25c4c088d898f7)) (q (w 0x31fe1dc85a298fb 0x320606e80e30321 0x12e2641c3530219 0x245ce4c858772) (w 0x1bc2434b9d801a 0x153e2ea854e80df 0x2112643c3531231 0xee45a94aef95de))) (q (q (w 0x32261a9895f0b46 0x23ba569cad31489 0x244c39b83fb07fe 0x14bc47e8be71562) (w 0x322e0c6856a91df 0x302a02ec21300b9 0xa241a842138306 0x302e17b8c6c86a3)) (q (w 0x31da57cc4d715f1 0x136463944d389a6 0x13462688af298db 0x2bda579c60b1619) (w 0x13745494af7830a 0x2bc626e8af09527 0x23ca401c4cd1005 0x184402348f38c1a)))) (q (q (q (w 0x2c3630a8c36808f 0x2a9a4fac18713e9 0x183426844cd899a 0xad626b82b489a3) (w 0x2d2553c5db16b1 0x183c5b140b589aa 0x13360ac84cc89ab 0x97a5b1c2fb1665)) (q (w 0xcb4548425f89ae 0x309e61380249523 0x178a61bc209179d 0x1f42639c5ff0892) (w 0x31c47d4bc7978e 0x1f540a987b498ef 0x13c4465851682a7 0x323e5168856991b))) (q (q (w 0x34007818b15b1 0x3f4447400d8012 0x31dc3da400f8f62 0x221442787930faa) (w 0x54e0a9879295b3 0x31de28a80210681 0xf8a1a0c5cb0681 0x29a210bc569042e)) (q (w 0xb42648c4511646 0x104c5694c9381f2 0x12dc5e94ad386a6 0x130c44b4c9581ea) (w 0x32660b18a96992f 0x171264dc1750f01 0xc140194447888e 0x327e0b287c6993b))))) (q (q (q (q (w 0x32860b781750ee9 0x189a096c2810259 0xc14412428185d2 0x61c0c485b89947) (w 0x13e02b804e830f 0x2ae23a8c4370ea1 0x2ba41984ab9856e 0x1fb63f68a1095d3)) (q (w 0x6345084c7b98f6 0xee42a8418d8322 0x32965a983df0656 0x329e197840915d1) (w 0x287647e868b1439 0xf7a141c2830eb1 0x2c42e347599406 0x5d43aa40b1815e))) (q (q (w 0x10ec6384ca982ee 0x1b620b806c98e3 0x2caa655c44b14ed 0x32b62ea8b2b956a) (w 0x220e3e984dd1105 0x32be0558baf0971 0x2fac3e584df10d5 0x27ca658c30717d7)) (q (w 0x136c3d3884102da 0x1cc198416d8e82 0x2a9c53b49f394ee 0xc144d54cb3880e) (w 0x24d265bc307196b 0x27f453b8331071e 0x2ac65b80e3091a 0x26c618289b09973)))) (q (q (q (w 0x29a40554cb99972 0x1f4426f88709977 0x32fe0ae8784997b 0x33063ea84df10e9) (w 0x1e1265cc3071971 0x1fba661c77709be 0x13643e847ef9972 0xc1412a4cc5911e)) (q (w 0x29b422e80ab091a 0x32e45f589fd000e 0x309a071c7ef01c6 0xc1c071445d800e) (w 0x224c26c87d481c7 0x205c26c87be8fdf 0x111e2ed84468f7f 0x27f63c484d90eed))) (q (q (w 0x1a22613c3050f7d 0x1f42344c94b09ba 0x1f524a5c88109ba 0x2d6265cc88509ba) (w 0x25b456189b31486 0x2862521c00b0cea 0xb0c1514a19860a 0x66c0c58cb51432)) (q (w 0x123c0718197031e 0x29620c5c0ab196a 0x114c3de8a5b071e 0x32d4071818b01ba) (w 0x1f4a0c5cc270156 0xcd2161c89109b2 0x26cc25c8445009a 0x2c62026c0ab073a))))))) (q (q (q (q (q (q (w 0x2ac2418a6917aa 0x62c02689b0866b 0xe5c259404d996a 0xe5e26f88768317) (w 0x120e3e984df10e5 0x309a1cbc3970fad 0xae44fe404d809a 0x225426c87d69433)) (q (w 0x84451585fe94b3 0x161a52dcb190342 0x2b0c58c8a5b0f3e 0xcbc1dc85168b0f) (w 0x222426d88788f3f 0x136183804c984f 0x123c244848d15d1 0x331e0558cb58826))) (q (q (w 0x12e2664c1191699 0x17ca530c39d14c2 0x17ce28181911902 0x3224048830715a5) (w 0x245c47b8a45036a 0x29a41c78c050be6 0xf94028848f091a 0x38c055895f06a6)) (q (w 0x59a2f9ccb7009a 0x2db20b3c4510902 0x26ec53484f102a2 0x17cc65b80ab1986) (w 0x2ac246804d02ce 0x11445ee4ad3996e 0x12345348ad31646 0x2b4e65b80ab0912)))) (q (q (q (w 0x2b4a0c5c18b156d 0x32dc055848f060e 0x204c26b881695a7 0x17cc5698cb089af) (w 0x29a424784489027 0x32dc0558813102f 0x2b4c2288b6c95a7 0x26ec0a88a691986)) (q (w 0x2ac65b848f11ee 0x17cc1838beb1026 0x1064534896c8be7 0x204e2f980ab0826) (w 0x2af62478abd14d1 0x210e42184dd0f85 0x17cc569c40714d1 0x18aa5b6c9b10156))) (q (q (w 0x1ef2315c56d05ca 0x290c48b868907ae 0x204c07185031756 0x26c4203840d009a) (w 0x2db433a80ab0be6 0x17fc31585fa809b 0x1d5c583804d171a 0xc14461874109ba)) (q (w 0x19d465c82ff14ee 0x204c1f4860716da 0x2ac2f989b1082a 0x112c48a8aa6809b) (w 0x1345b6867514ee 0x2ac40989b1080e 0x20aa026c3070be6 0x38e02687c109be))))) (q (q (q (q (w 0x137e4b688170155 0x137c5cd816717a9 0x123c534848d0912 0x12245ee896d0156) (w 0x25b4055848f091a 0xd8c285834082cf 0x15642c883dd0792 0x2e6c58f856d085e)) (q (w 0x14541998021066a 0x1c044f089d51622 0x295c39b873d119e 0x13d426f8cc10a5e) (w 0x11cc1cb86070906 0xabc53483a90912 0x2ac24789bb1986 0x59c65e80e312da))) (q (q (w 0x123c244848d17ba 0x2ada0b3c96d0156 0xabc661433596f6 0xe3c53440e381c6) (w 0x12ca1cbc0ab0683 0x59c1cbc3971806 0x1f0426e882c8793 0x30fc0c943dd809a)) (q (w 0xbcc563419382ce 0x150c0048c7305f2 0xd5c01385270a82 0x17244f4400993b6) (w 0x27ec2ff87d7138a 0x210c09384dd06a2 0xf740268ac7005e 0x1c423689f28907)))) (q (q (q (w 0x45416d817f0bfe 0x140c004894b0906 0x64c2c384f114b6 0xf240558ac314e2) (w 0x28fa004c4b702ce 0x19cc2ff867f05ca 0xabc23a82970b92 0xd443eb8777049e)) (q (w 0x28dc017884309ba 0x12dc07a80090d12 0x29844de83dd009a 0xf240558ac314e2) (w 0x8744d6400982ce 0xdbc4e883e50122 0x11a422d849b000e 0x29c42c384f10012))) (q (q (w 0x2ac0b383c91586 0x242038cba8013 0x16e208ac1670156 0x13cc1278a3f0d02) (w 0x48426e8a070fae 0xf74026802f1086 0xb9409382db01ea 0x1ef425c842f0bfe)) (q (w 0x45420985868327 0xf2605581670012 0x177c61f81931229 0x29dc1e489c11756) (w 0x104c2068407022a 0x2605581670012 0x2d441dc837f0b45 0x4564af8a45190e)))))) (q (q (q (q (q (w 0x1343e084d9105d 0x64e1c88a6882cf 0x257c2a8857914d1 0x15aa1e4c48d0326) (w 0x32ec33a44758442 0x140c08a8c828907 0x13661dc8b18822b 0x2c441998b5307be)) (q (w 0x1fbc52b8737119e 0x45466284f5198e 0x19d402684891432 0xb0c0558beb14b2) (w 0x2ac2478009136e 0x19d456980090cea 0xb0e00480ab17d6 0x123c244848d17b9))) (q (q (w 0x2433a82c30156 0xb0e0a88a7a8013 0xabc3bb84dd0f0d 0x309418544dd87ba) (w 0x246411180270d12 0x13424d836f134a 0x9e004896d14c2 0xbc33d8351052d)) (q (w 0x156412182e10e16 0x1c1c23684f30b8a 0x12dc259837d004e 0x13741ee8009009a) (w 0x24d43444223937a 0xf764b68a610f7a 0x18040a880e31659 0xcd45ea84f10bf6)))) (q (q (q (w 0x114405589bb156e 0x114425983410012 0x88a071c0ab0012 0x9c161844b0ada) (w 0x2ac27884dd0012 0x8744d54223937a 0xcc41b789d11232 0xe3c11184ff0e0e)) (q (w 0x220c4b6800907ba 0x2c45e8422381c6 0x137602684b70b8e 0x115c344807f1355) (w 0x246401384ff09ba 0xdbc5ac85dd073a 0xf741c78aa70662 0x2411180e312da))) (q (q (w 0x88e1a88c1c804f 0x9c26ec4131965 0x2405580e312da 0x38e24780aa804f) (w 0x38c4b68baf07b9 0x25b425080ab004e 0x9e055802701c6 0x9c0048c910155)) (q (w 0x245465583dc81c7 0x9c071896d187e 0xb0a013c0090156 0x29a4663895f0772) (w 0x2b42071c0ab09e2 0x2d944af42c38176 0x27f41578a6917d6 0x59c33a848f136e))))) (q (q (q (q (w 0x9c05584f102a2 0x314474875687bb 0x90c12a829704b2 0x2fac1ef84810b8e) (w 0x19ec349848d0012 0x27f41578a570e7e 0x19d4055848f136e 0x29a45b2802702ce)) (q (w 0x33143f784f102a2 0xabc07183dd09fe 0x123c4db816713fa 0x9c33a8beb0156) (w 0x9c5f580ab09ba 0x13cc23a40098012 0x1cdc4678b110f7e 0xabc662833314ae))) (q (q (w 0x27f44af83e307be 0x1fbc4db81670326 0x2fac24780090792 0x2601380ab0cea) (w 0x2fac00484070905 0x514004c0ab004e 0x2c640a28c84804f 0x13c40558a690012)) (q (w 0x9c25b40e38156 0x2ac27880e308a2 0x38e5108840804f 0x9c0b3c30909ad) (w 0x32445ee40278012 0x112c55b43c98912 0x9c24d43dd865e 0x46c54c816c88eb)))) (q (q (q (w 0x2a1c25b84bd01ea 0x5e40bd844b08da 0x2402684f108ea 0x5b601389650156) (w 0x259423a832f09f5 0x38c3d34475804e 0xbc26d88771056 0x12dc07a811b097a)) (q (w 0x13c4234815102f2 0x2594004804d0156 0x5b423a85a70662 0x22013c02712ca) (w 0x2ac12a80e38612 0x24040882082db 0x295c40e408189b2 0x295418d868d11c6))) (q (q (w 0x20407188250c0e 0x5ec08a8cc7097a 0x13c42448a6902a2 0x9c004804d0156) (w 0x5c43c9408182da 0x29d41f140e38ede 0x2ac01381930012 0xe5c01340818102)) (q (w 0xc0c01740278102 0x2402680270e32 0x45600283a68103 0x126c2348b5b0101) (w 0x9c055800909e2 0x13fc5118190804f 0x59e0b380088103 0x5b6013848d0155)))))))) (q (q (q (q (q (q (q (w 0x64e3d484db0f4d 0x5b400483091511 0x221c26d887682db 0xe5e0a481ec84ab) (w 0xcb41b781491231 0x24bc004816d004e 0x20b426d882a804f 0x136c3c3416d809a)) (q (w 0x14b45f044758f0a 0x32b44ea82850b26 0xc5c118811b0d1e 0xb941558a8b0972) (w 0x29c42b685810772 0x2594543816d08ea 0x181c2478b21014a 0x240bd817902a2))) (q (q (w 0x263a241c0270156 0x46c0408cad04fe 0x17945d78caf0f7a 0x123c0528a4d072e) (w 0x240bc80270906 0x14fc5af43978156 0x32c51288408907 0x5b4026802f09b6)) (q (w 0x11d412a8303009b 0x5e4013848f0326 0x135e1cb80ab0012 0x2ac013848f1499) (w 0x135c5d7851689b7 0x2ac0138493091e 0x2ac27884db072e 0x2ac0b38ad3004f)))) (q (q (q (w 0x114455e4397949a 0xe5c01380ab066a 0x9c56980aa89af 0x11a419a44d789ae) (w 0xe5c01380ab083e 0x17ec2e485ee89b7 0x238c4ea85950ada 0x284c118868d0d1e)) (q (w 0x5ec23a89fb150e 0x5b41f480090c0e 0x2ac26d8a8b184e 0x31020b6c4d7004e) (w 0x2ac19a816d1502 0x5b626b8397004e 0x29da26bc2af0f25 0x101c2098b5908da))) (q (q (w 0x5b601380ab02da 0x136e05584ef004d 0x29c413883bb1641 0xcd426d89450962) (w 0xe5c055816d004e 0x104c2068baa84e3 0x2ac0b68027080e 0x13412a416d84e2)) (q (w 0x25e4055404d8326 0x2af401341938012 0x32440b342558156 0xc2454480ab02da) (w 0x13423a416d8012 0x64c004830304aa 0x322026c16d02ce 0x101c00486070612))))) (q (q (q (q (w 0x9c055804d081a 0x1e040b487a28013 0x13656582b4804f 0x12aa055c00918b1) (w 0x21b2064c009020e 0x59444e4167993e 0x64e0b287ca82db 0x1e4a0b6c16d0fa5)) (q (w 0x55c3d5425582be 0x5743ba42718f96 0xe5e0ba8790866b 0x1e12206c0091561) (w 0x31446944758572 0x2272255c0091802 0x5c43b44397872e 0x222a26dcca90f16))) (q (q (w 0x5945ff41938326 0x21b4026889c89bb 0xc1c25e404d8012 0x13ee118876c89bf) (w 0x5842c3c15d0ea9 0xcd60ab83348bcb 0x17ce43583f51125 0x181e3e381610ec5)) (q (w 0x225a315c60f10f1 0x2447e46758c1e 0x1eb40ab87cc8d03 0x2ffc3e6416b82d6) (w 0x8ec21146899712 0x1c662bb8bb88d1f 0xb4239ec2b30c3d 0x12f418d473f97d2)))) (q (q (q (w 0x1db600488d68ec7 0x1e623c3c00916fd 0xcd619a877702d2 0x30e23d4cc9b108d) (w 0x6dc29547bf835e 0x6cc29447ef86b2 0x3143c941b386b2 0x205e13b82f09027)) (q (w 0x1eb226ac00909a9 0x1f6240ecca113da 0x1802410c8a302ca 0x152c2cf482d8aee) (w 0x220e0d282249087 0x4fc14c822700be 0x1a4c48e867b0636 0x2409d48c38012))) (q (q (w 0x4fe004813e8277 0x13b223cc00908f1 0x2427444ed8012 0x4f6004813c89d3) (w 0x12b20a0c0090281 0x2425444ad8012 0x13ae00484ea8953 0x11fa23ec00908f9)) (q (w 0x2423d447f8012 0x12be00484ae88f7 0xf42467c0091265 0x241e743d18012) (w 0xf3600483cc879f 0x273a1eac00907a9 0x2447048d38012 0x23860048a9691af)))))) (q (q (q (q (q (w 0x2b32474c00911f5 0x2438d48fb8012 0x1d36004874c8e37 0x182247ec0091201) (w 0x244b046098012 0x1d2e004874a9203 0x1d3a48bc0091241 0x24150474f8012)) (q (w 0x24860048b128543 0xca1b5c00906d5 0x241a140338012 0x24be0048a9c8687) (w 0x98a482c0091209 0x2458042638012 0x23ce00488f29267 0x244a4a5c00916b9))) (q (q (w 0x241bd49138012 0x11e004804686f7 0x2f9a0dfc009037d 0x2462e49618012) (w 0x1216004848492cb 0x2cfa4b6c0091459 0x2455249798012 0x26ae0048aa8934b)) (q (w 0x319219ec0090679 0x2447749b18012 0x6e600481b891df 0x2cc24dbc00915b1) (w 0x2464749bb8012 0x27060048c9c937b 0x24a4e2c009172d 0x244c140938012)))) (q (q (q (w 0x273e0048afc9307 0x28724f4c0091931 0x129453840098012 0x27ce063898293db) (w 0x1f024fec6c508f9 0x5fa111c6af0446 0xa7449d4a078606 0x15ec34285a2853b)) (q (w 0x1a1618480328af7 0x20d249dc98108fd 0x220644087d11526 0x284e09d88d917e1) (w 0xca50cc065027d 0xc243eb4a1d844a 0x288e20c898c9443 0x1aa2512c3051075))) (q (q (w 0xed42ca46a9873a 0xfec36e871709d6 0xfac26084ea87f7 0x11e296804689d7) (w 0x13b2516c0f90279 0x1a5a521c6410dba 0x1a5a051c4610146 0x2b42233c4670132)) (q (w 0x83455f469788a6 0x26409d420d967a 0x182204cc0bd01e2 0x5745104a4d923a) (w 0x4fa510c8230f2a 0xde401b4a57923a 0x263078008806f 0x10b40ea828f0661))))) (q (q (q (q (w 0x3022147c5470a4a 0xde62bb8b3d0812 0x29661b9836f153d 0x12e252dc0c50f29) (w 0x1b44257411b8236 0x93c57146d18b72 0x29ee1f483cc94eb 0x1f62543c437095d)) (q (w 0x8e40194a89847a 0x1b3e36784ae9517 0x5fa549c50316bd 0x31442ba4a978612) (w 0x254025805c9533 0x8ec1de404b87c6 0xef630a895a812b 0x256e30a8613113d))) (q (q (w 0xf0a54ec5830bf5 0x167c2fa8a9f8ffe 0x123c245895b1406 0x2aa62fa87fe954b) (w 0x256c1e185811549 0xbd41de4aa5891e 0x2672558cb490bfa 0x321c2c085a3043a)) (q (w 0x12242468ae90662 0x2a944d18c130826 0x2b2e3078852954b 0x147a566c60f117d) (w 0x7cc0fa800500f6 0x147e2a58ab083e7 0x22ea569c6151135 0x185444e4ad98c26)))) (q (q (q (w 0x228453a883095fb 0x15245c24a758c2a 0x168c55f85a50b02 0xa141de45498c42) (w 0x41c53a4b01932e 0x2c1e30a88a094eb 0xef2589c6151061 0x2c7e3008a3d132e)) (q (w 0x2b8a596c24f109d 0x256a598c24f020e 0x22e259fcc13092a 0x183c5a14b498c1e) (w 0x2d4610e80329687 0xcb459f891913a2 0x2e1c5804b5b86de 0x75450e4b5d9346))) (q (q (w 0x7cc1de859b07b2 0x17dc16d828516ba 0x17fc5428583154a 0x11b4234827d096e) (w 0x2d6c1c783310926 0x4f44a842db8736 0xf9402f814b0976 0x3d454282db0b32)) (q (w 0xcc42498469096e 0x2c1a0a5cb5b071e 0x1c0c2ac84f50e0e 0x13fc569814b0c86) (w 0xdf4249827d15fa 0x15b4234846d0736 0x2d6c1c78331150a 0x49c0a1817e8297))))))) (q (q (q (q (w 0x268c20984f107ca 0x12dc23685ff0296 0x2d6c1c7833108d2 0x49c0a2817e8287) (w 0x11b42ff89a309e2 0x25444f98952828b 0x124c43e86850976 0x50c19983d7028a)) (q (w 0xcc423484b701ea 0x50e1c78b5b154a 0x50c6098a7112b5 0xa0c2e14143871e) (w 0x46c664808105fa 0x24e4093858502fe 0x13c459085d5014a 0x1ef453b85170662))) (q (q (w 0x304c4ad84930972 0x2060a18b5b154a 0x1ef4234871f08b5 0x50c5ad8aa50966) (w 0x66c5a1411b8102 0x1ef4093c199032e 0x268c209807714c2 0x1de0a180810236)) (q (w 0x1f62040c60f0f2d 0x17c3cb87dd0292 0x183c444860f02a2 0xf8c53c8333154a) (w 0x46e4d1841309e2 0x124c15f8a230661 0x86c62d41438826 0x30d45ae89e5014a)))) (q (q (q (w 0x8342c0833108da 0x152429f8379167a 0x50c03b82bf07c6 0x5165528b5b0236) (w 0x17145fe827f18e9 0x14a428181d5014a 0x52e61a853f0a46 0xa7400581f51439)) (q (w 0x2ff42cd82d70a42 0x29459085c50b82 0x1b6c5894197986a 0xa9457082bb12ae) (w 0x160c5fe86048333 0x1b2c33d8199077a 0xa3c29280a7034a 0xf6c0cb8503160e))) (q (w 0x14fc61a814b0666 0x1dc4ac8aa510fa 0x11a423684091812 0x160c54241999406) (w 0x7e00f82e28337 0xef20eac98108f5 0x17dc2a58599147a 0x4fb)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14794586003383372562438),(4,8120631328),(6,69823804974949733592563880),(7,8486484144393913065499),(8,810742502202146832),(15,112734952413978905945456650),(18,118211594018951),(19,102265050841121),(22,128106460790951),(23,117660227911766),(25,174),(26,16711647413),(27,11275411590),(35,8596691698436079353873),(37,586846450401634976841080094856),(38,579423645832091459789945266202),(39,114363102224523),(45,136905372737696),(46,130302598029450),(54,1085487920612253835),(55,9150593985088197378198),(57,936862535436583047),(59,120410415956097),(64,16644055064),(65,130306356682952),(66,16175161461),(67,959370085461631116),(71,1067467474789310662),(73,4722911480553474031648),(74,72845455409657410814574728),(75,1540294300586926102),(76,86448526531346436739768339),(77,1630361895557636173),(81,16617236416925606785221221818539524102),(82,16712097980),(83,1540294300586926150),(85,74960116142588953004081182),(88,133605830647955),(90,4243192539750297124886),(100,12765561280206010277919),(112,1094495119666118810),(113,131951059927073),(115,11843327642267988451354),(116,12987016787981905813536),(118,8670987648569691291822),(119,13872496542763753201720),(134,1117024664487215302),(138,1053962173263995015),(141,9150670541883144536193),(142,1117025214175502509),(143,8265082710607321956496),(147,1116972981198831745),(148,61661120465599488792330378),(149,891425031574052344718489354278),(150,6936791021664173506700),(151,132506251952273),(154,1085496717980950733),(156,132506251944081),(157,1288047087694594070),(158,1288047087694594062),(159,1288047087694561294),(160,1288046537603203086),(161,75264524615081771925061832),(162,8892267506063507587201),(163,1040449725315334286),(165,5050924178894851949596295242072262),(166,1121528813870399654),(167,69823804979453883109982342),(169,1080950782457413665),(179,1008919576832491553),(181,123155906789409),(182,1053965468711075873),(185,34759975013172765759053838),(195,203417369329699),(197,1053962723422486667),(198,1085496712611577990),(199,98416089710726),(200,124804368777350),(201,1008926173902356513),(202,14905419600110310195234),(203,41377170878460503059157706362030973070),(204,616566985868155841590741565569),(205,16174981293),(209,194621209362531),(213,1324087979945549830),(214,1324114368224616454),(216,1058472916629209118),(217,1044962121572753543),(220,576527280341049400),(221,8523413684433464967302),(222,38219138714800128892264596842663231622),(223,576493741612089370),(224,117570471193471488694116358),(227,129207314391179),(228,129207784661197),(234,157785757728790),(237,15101034656),(238,128105185681579),(239,1121529914053001416),(243,1342104577746755594),(244,1342130966025822218),(245,1085496717980590253),(246,1058466322915647630),(248,837765199746654346),(249,70730646913613845308473515),(250,1053944578930204810),(258,98967926169768),(262,1121528813870252205),(263,1040448076048335047),(265,1819518574713471015),(267,71335294263840300300902575),(273,117659959279639),(281,277328793864097631546246447120),(283,16616688732437931716369072554770653190),(286,1121528809910419486),(298,1080925489729904671),(299,2312442300355490579888528234397714),(300,1013423729169260689),(301,1085464278830661662),(303,57491443542417847953778846112267059206),(305,4722884455657577693222),(306,837769598330101906),(307,117570471175457090184601610),(312,981871590655082529),(316,132507057684680),(317,126034796609696959604080660),(318,616567892931455434035270353025),(320,123616354679162591376637986),(321,1482931),(323,1062953428391919772),(329,112443752355270242096021554),(334,102266997989522),(335,134156526633169),(336,576493191252230170),(346,12765628834750780792858),(352,3449203),(353,1040449725517127703),(366,851278747542053002),(367,9003092100537986285740),(376,247606446115881701997610811420),(404,7626800096939074717809861051875424),(410,10604478497),(414,16926990841650492131713038),(416,1013430327111704779),(417,103375185313601849316196424),(418,128457260727661745998151750),(421,132505782575305),(424,86867257516055),(431,126458200121478),(432,16712040629),(437,1504253408134668358),(438,132506990485703),(440,1049465171377447046),(445,10551785325185745502233),(447,100067437764751),(450,1099011915513651410),(453,12175256455500821782538),(454,12175328513094859710474),(459,128657893703713),(464,1062978719373934731),(465,2711851),(466,73148646149317541506957516),(471,1639371844329496620),(478,1008905284121591937),(479,1085482420772519966),(481,16711868620),(484,9150643530182126395592),(486,1504246261309063238),(487,12322785372643846045710),(488,1504246261309063182),(489,16644833485),(490,1504245711217672206),(494,1094503367010066638),(509,124524082295749764014538784),(518,70375254491168),(520,116562259992721),(525,123709286916241),(527,132506252378321),(528,16712007861),(529,1085494517279621265),(534,1121523315976560841),(536,136905506906327),(543,12470404365078758055954),(544,12470512451469814947858),(545,16175161545),(547,133605092925618),(548,136355684163789),(556,8966135553199758000274),(558,1089990971020664967),(563,16617236399593237087901235419493253126),(568,503637843795665278203456558679590902759458),(570,113257818472505),(572,188022327492678),(573,188022327492630),(574,188022327394326),(575,1540278906820018198),(577,9187564043226314358990),(578,576493741612023834),(587,1117020815726657748),(590,16308994229),(592,136904298864847),(594,136905372598477),(596,1558296054712647754),(597,38687840084672552508801049),(598,1558296054712582170),(599,1558295504352788506),(605,123155906691105),(606,16644489273),(612,247616118703174372530829410332),(614,4722803382063359827990),(615,132502963167313),(616,12987052816778052313120),(617,10551974491763392094230),(618,66524144861216),(619,1080930438539059255),(620,136355683868875),(621,15033565217),(622,15032655903),(623,16644300857),(626,1855553418979311648),(627,133605830860978),(628,1585337444088905760),(629,106390194929469433955590176),(630,1585337444088807456),(635,194620672491619),(636,10884029392041627942946),(637,1053921485226065969),(639,15705358563),(640,16242229475),(641,16242262243),(651,1089991520709935306),(655,616567892931509490427622809729),(667,1053962723154034888),(669,100059182276625),(670,1121529913650503862),(674,1121523315976626377),(678,1080963969751326737),(679,9187573055373639614631),(680,9150670557827942711496),(681,15772262588),(683,950361788171845811),(697,269902968788123804504984715298),(698,1639371844329504812),(701,1085496716772851885),(707,79167052046352),(711,819708462119526429),(723,1090000317138518221),(726,579421832554398342737652990090),(734,16309199036),(744,127558852821063),(745,1675405039931916340),(753,134703866249397),(754,9663946783),(761,8855419053355559501905),(764,10551947485558790660121),(771,927828394321231905),(772,3539072),(779,14351864145614343323654),(780,8707921672960638042284),(781,14499438098204019736582),(782,14647012050793696149510),(783,14315123789751604543522),(784,132506923434160),(785,14942159955973048975366),(786,15089733908562725388294),(787,15089887040847405711394),(788,3449143),(789,136353267327054),(790,3514655),(791,3547451),(792,571996609764141094017264181270),(794,193138594659002634868287946758),(795,16712081633),(796,3449113),(797,3514649),(798,3547417),(799,3547421),(800,3383583),(804,1117015865104793657),(805,968387732626915470),(806,14499591230488700059682),(807,262473513392650549699564290058),(808,14794739135668052885538),(809,14499591248083033849922),(810,132506251927697),(811,118211661652110),(812,3186983),(814,132506252378272),(816,1751932143837470730),(819,8855364996965891448886),(820,968387729405624455),(821,1396182408629731366),(822,14315123807345938333762),(823,3187015),(824,120410617798861),(826,136354072633434),(827,1085495068646301872),(829,3547447),(830,73450914551752541345202310),(831,3416379),(832,3383424),(834,159),(835,247606446115877198397983440924),(836,15033679905),(839,1085494517279613073),(841,3547457),(842,3219787),(843,8523382168583599734931),(844,3252597),(845,14647165200672710262850),(846,3285353),(847,14942313105852063088706),(848,15052993570294320398402),(849,94909679945351480543248443),(850,1878064824006098994),(851,1035908187906162790),(852,73148092692946082948235378),(853,1080944184179867760),(855,117659958239255),(856,3383631),(857,3481935),(858,3514703),(860,123615100291544634567647238),(864,1712316),(866,3514711),(868,576508585757302815),(870,11806492700365566509081),(871,1292583126337929242),(872,34760233285631686878838810),(873,32342381650910976496230442),(874,3514715),(875,132505379938449),(877,11437499272096421175334),(879,132504909906065),(880,819754099772031030),(881,1116972981198831736),(883,1053922586415644778),(886,1044962120431968431),(888,3449191),(889,1085497266528444559),(892,12618090917005437362255),(893,133605361377434),(896,3383659),(897,3416427),(899,16309305557),(906,130307833077937),(908,132506923376816),(909,576491542320398358),(910,4722803375466290036753),(911,9187573055922657452232),(912,1117021357562339383),(913,3416435),(914,35063092006408789468790858),(917,9003105606939157643476),(918,10551929453568162258970),(922,3579060201952221806617),(924,100067302621214),(925,12765561280205473407007),(926,117270269065076169429549090),(927,94906506713487256108621874),(928,14362820694),(929,133606435250389),(930,1044962122311327951),(931,932356186829086859),(932,11437373169657520209951),(933,3408000),(934,4722911466257004249113),(935,3473536),(936,111829881547431942942285874),(937,1058460825156141226),(940,1085484072322023622),(941,262466865186225991416331493382),(945,11807033199945849372704),(946,75264524664632913973436616),(950,70372771102752),(957,16376496189),(963,70372771168288),(974,596758128050367127568580542496),(975,1090001416650145997),(980,123157785034785),(987,1089973374874959933),(990,14698496147),(991,1121523314097250473),(1005,16376045725),(1006,3210048738393644539918),(1008,819735405792378934),(1010,837749804301860922),(1013,927840490828922958),(1014,132506923581613),(1015,1040455773166362759),(1017,981883686357368922),(1019,8966135548799832473746),(1021,114363102478407),(1023,16376537293),(1025,38689205305893831781376029),(1027,931042135182645058132356423741),(1029,98968060395688),(1031,1044962122311000233),(1033,1080925486911315991),(1035,289708194589033360018655952924),(1036,1878064273109434418),(1037,132502963200081),(1038,15033663521),(1039,3357699279667662995482),(1040,1117015863494377505),(1046,16175161532),(1057,1121528814205796521),(1085,8043744286519219970071),(1086,123159664664662),(1088,4665484102188652763256395961466894),(1089,792729753094307879),(1120,1639370194860736556),(1121,8782716688778993129001801920798742),(1122,12322934001327489499206),(1123,196819561537603),(1124,196819561537571),(1125,14228791499),(1126,113813011112078),(1127,1855549573440340000),(1128,2629919),(1129,576478346570022926),(1130,9150621011627119288416),(1131,38687692479194765440761870),(1132,10551947470165694996502),(1133,708176663915671796788658708502),(1134,1058459725644046478),(1135,932357836364963985),(1136,1585329197751205905),(1137,3449209),(1138,3088705),(1139,1540278906819895327),(1140,10551803340134145040406),(1141,8264979067335235330075),(1142,1094503917638443206),(1143,2596448045215476163395107301113888),(1144,28723388447),(1145,4464634536726169583648),(1146,193520556703775),(1147,132506252402848),(1148,8486484160886587252763),(1149,36574175471427284195803168),(1150,70376865300536),(1151,3088695),(1152,3440768),(1153,123708950945937),(1154,70375254392864),(1155,7302553858654636807934968194465862),(1156,8855148803293056737310),(1157,1085494518957662409),(1158,3481959),(1159,7018293135022669957784852675117087),(1160,74962293209726507833467080),(1161,66528239034471),(1162,129207314825423),(1163,3506304),(1164,116562125701262),(1165,10551974489564368805902),(1166,3547423),(1167,8855419025868775497821),(1168,576478346570055702),(1169,1049465169229701254),(1170,1080949679992578107),(1171,792347517355773034457127649312),(1172,10551947470165694996494),(1173,10551974509357457203214),(1174,70730204160228680669446282),(1175,827016490278240978391219650574),(1176,10551893412126692425745),(1177,576524531696156754),(1178,114363102478471),(1179,1013423728900579470),(1180,16376488141),(1181,1292580927314640918),(1182,10551929453568162258958),(1183,2629947),(1184,132506923630800),(1185,4888640139939716502281938619957451),(1186,123709756276890),(1187,136905506832562),(1188,132506923581642),(1189,576514084792041504),(1190,3514721),(1191,75264487762135368276238540),(1192,123155906568222),(1194,1035945575999725770),(1195,123157785616442),(1196,123159933100122),(1197,16107962497),(1198,133606435250377),(1199,1040449725382910154),(1200,66526963695648),(1201,120410416455834),(1202,4722803382066446860314),(1203,134155519762592),(1204,129207314849999),(1205,1013426478418354376),(1206,188022327369750),(1207,3383607),(1208,1094498968963571890),(1209,544999330613231648),(1210,2629943),(1211,73450582456316567458594962),(1212,4722722284834474082321),(1213,12654984380961251581974),(1214,1013430326910402720),(1215,3449175),(1216,2810143),(1217,3210048738393644548118),(1218,34760602292582301121044559),(1219,2547999),(1220,16376275149),(1221,2892119),(1222,1121528813870252237),(1223,136905506963634),(1224,1094504467595583658),(1225,38689205256349839109177376),(1226,3416411),(1227,132505111339181),(1228,136350046101534),(1229,136353804197974),(1230,8892371089404894494864),(1231,136355549806721),(1232,1630420170277929034),(1233,16644833409),(1234,53330273763357),(1235,1085494517078286505),(1236,851275998628765834),(1237,38689205305893830237872153),(1238,62871780463815627174445190),(1239,986406529585987784),(1240,4722884429816101527578),(1241,120410617798795),(1242,1035930179346415677),(1243,708174245916458614943048925216),(1244,13208413754460270542886),(1245,70376865202232),(1246,188030850195478),(1247,136904298848416),(1248,183),(1249,8633787858466026315806),(1250,576522881220599840),(1251,8634085096041432768608),(1252,119852807692343),(1253,132505111175335),(1254,9150670557827942449320),(1255,4722776342873476685846),(1256,16174882992),(1257,8855446075509857976462),(1258,3481969),(1259,15772237997),(1260,11806492700365230940177),(1261,1040445877024571527),(1262,123157516910649),(1263,8634058125027579117706),(1264,3383667),(1265,968388282986668167),(1267,986406530055766216),(1268,1585329197751197713),(1269,968387732895285383),(1270,136905372737744),(1271,1116992773615460380),(1272,113812742193233),(1273,3210048738393644548121),(1274,2028404386284037923462673126735878),(1275,2028404384168011861222355525255174),(1276,13872528070710057934904),(1277,16643465271),(1278,235851083202582),(1279,120410617634975),(1280,711635265403674654),(1281,132505379938511),(1282,1085494517682217105),(1283,102815143002256),(1284,1058466322848465038),(1285,19949416044135956002979846),(1286,11806492734450561318944),(1287,13872528070709923864632),(1288,132506923581610),(1289,86445058993852977741291542),(1290,129207314800794),(1291,1933429),(1292,10551893412126692392977),(1293,1998909),(1295,16376537323),(1296,16241279009),(1297,1121528813870391501),(1298,133052651946038),(1299,13651108582383788974135),(1300,120410952908947),(1301,136355885498548),(1302,10551803340134145040398),(1303,8670987639222433071242),(1304,986403781008212107),(1305,127007083511974),(1306,1540213),(1307,120410617634963),(1308,8634058074443668545626),(1309,3481963),(1310,1933493),(1311,11585073225236054728730),(1312,11806492700365767835677),(1313,1292603468309725216),(1314,1040455773166624934),(1315,1085497268072218825),(1316,1630433364417462346),(1317,132505110683753),(1318,2351232),(1319,13651113095330943262770),(1320,1121528814205796553),(1321,16711852220),(1322,131953073455153),(1323,1950076232918024206),(1324,129207314800841),(1325,1089933785677684759),(1326,129207784546474),(1327,1040449725315760270),(1329,8486515704233438339277),(1330,1085485721589465289),(1331,16443343048),(1332,15101255884),(1333,851282596235452572),(1334,968389382498336903),(1335,123709018071197),(1336,16711950540),(1337,14228750535),(1338,40213690582894088644775386634004987935),(1339,123709286916303),(1340,1085491219147604166),(1341,1504317179809054790),(1342,113650834045464184061427737),(1343,7600896314770914394139),(1344,15101141152),(1345,1933373),(1346,1933525),(1347,12765664862997775466522),(1348,1085462078800461854),(1349,16174686377),(1350,14161641672),(1351,8855274911783164182555),(1352,1008923428546789520),(1353,8929278101547080401102),(1354,117661570228358),(1355,96218073235600),(1356,2271899769509577041454780643360774),(1357,129207314784410),(1358,16376537261),(1359,136905574195415),(1360,118211594494102),(1361,13577312604388730871887),(1362,118211392700545),(1363,1094506666551582924),(1364,136905372803277),(1365,133605361377482),(1366,10551929440923711389721),(1367,133605830877365),(1368,75264635345091306299129985),(1369,837768498281513018),(1370,1999021),(1371,1053962723422486732),(1372,11806492734449621663761),(1373,7505387856700126030729720984199195),(1374,133056008216785),(1375,1121528813870252208),(1376,38689205287875585987837974),(1377,1089991520709894349),(1378,8707800051580771631158),(1379,837756402579759239),(1380,837701420219359255),(1381,136351925149754),(1382,136355683246194),(1383,11806492698165737947153),(1384,1040449725517127830),(1385,126458870636646),(1386,38689205310399632243949594),(1387,810742502202261534),(1388,133057014145138),(1389,15839223981),(1390,129207784562893),(1391,936862535235395729),(1392,16711639221),(1393,26296202859679909463449626),(1394,1094503917571063974),(1395,1058462474557808840),(1396,9150670554528199868616),(1397,8892375602350840471697),(1398,38689205256323997699883030),(1399,8265123232005697019962),(1400,3210048751038095417370),(1401,13577348635934797389872),(1402,132506923630768),(1403,30225285546889652440727562),(1404,12322906976431257542726),(1405,73450730012249808406995078),(1406,128657893892202),(1407,1085497817022742734),(1408,72846045709979068413575297),(1409,130307229147339),(1410,8486321992267675230262),(1411,133055940403314),(1412,59822521210098784730603259450071048264),(1413,837765741850910743),(1414,53330340937759),(1415,289712427268365160154757873716),(1416,13208413754460270772294),(1418,13208386729564038815782),(1419,1765440743427858438),(1420,16644980972),(1421,1040455772629491847),(1422,133605831139541),(1423,8892393616199325646977),(1424,16712098028),(1425,129207314825421),(1426,16175161525),(1427,1121528814205984944),(1428,1121528264315805900),(1429,134152902312092),(1430,8855274888140710928435),(1431,9187564043225576104141),(1432,284753715308032908034016804895),(1433,16174776493),(1434,8707921672962785788108),(1435,117269494108169190139822114),(1436,16309387477),(1437,8892389113699881304268),(1438,1121528814205984976),(1439,16107774081),(1440,133605831123122),(1441,1116991675178483841),(1442,1121523315976298665),(1443,13577380161132188794897),(1444,136355146375274),(1445,132506990682321),(1446,120410281820299),(1447,129666223386726832070721558),(1448,1450127),(1449,8634058125577939419334),(1450,13355924648408021327914),(1451,14698496027),(1452,134156526633164),(1453,13893181569),(1454,8892339564206429249665),(1455,1044962122311319758),(1456,1896078671618916402),(1457,16174653597),(1459,123709018054801),(1460,123708816728209),(1461,123616539322239865447612450),(1463,14698102867),(1464,13651113095330339184727),(1465,86865244250142),(1466,112443752355270242096283730),(1467,136354475983053),(1468,14697521179),(1470,132506252337312),(1472,69521130771167260804972683),(1473,4746653365566915466453483746058440),(1476,10603995169),(1477,16376094877),(1479,2271889873848535090615370251567138),(1480,124806650757288),(1481,10551929440373620023313),(1482,136905037021384),(1484,134156593750204),(1485,136355684122836),(1486,98967590600871),(1487,133605360902291),(1488,65894353330339971014918343),(1489,15839109291),(1490,901329760518984575619112189995),(1491,1044962120432017577),(1492,8929151952371149840465),(1493,1121528264315732168),(1494,15839436988),(1495,1121520016971915467),(1496,16644980845),(1497,8486515701484189466785),(1498,7626800101776549144912080545464376),(1499,986406529451745434),(1500,132506990485680),(1501,70126220951324129169359015),(1502,1094504467595583690),(1503,1040445326933483655),(1504,1099011914909573335),(1505,1085496717980852429),(1506,18777373921608059924081185396179214370),(1507,8486430102296889712670),(1508,11437499272096421175318),(1509,1121521114201645228),(1510,1302552),(1511,98967590625448),(1513,981870484633411611),(1514,130306826453197),(1515,75264524642109965081100456),(1516,123159665287368),(1517,15034138829),(1518,1117025764267163848),(1519,1117025214511448278),(1520,136905507012792),(1521,8265123242997524987979),(1522,117651435413527),(1524,711654509138894875),(1526,15089945614031377539106),(1527,13208413748962376736809),(1529,93696068076206599713513494),(1530,1035883993079472151),(1531,1085495067438088337),(1532,819750800968704143),(1533,11437373169657520111647),(1534,1121528813870096557),(1536,11806492700915456532505),(1538,1058460275534569670),(1539,15839363272),(1540,16175161548),(1541,103915124400186),(1542,86441553801713007995387935),(1543,134705208270977),(1544,851282596369686674),(1545,16644964481),(1546,126454441230369),(1547,1441218407722090521),(1548,1324114368224616471),(1549,13208332681419164295238),(1551,117653515804703),(1552,8670956117324985655441),(1553,13355924648406880313355),(1554,133605361148051),(1556,1040445877024596103),(1557,252569993078367505851036745734),(1558,1914089222441812010),(1559,129207314800787),(1560,1058466322915647623),(1561,9187527987483609186358),(1562,1121530463808970936),(1563,130304208887976),(1565,129206509478058),(1566,1085496716705767594),(1569,136905372737745),(1570,1121528812259319953),(1571,792729752825872427),(1572,9187573047676253159636),(1573,1116992772810154000),(1574,1085496718316142761),(1575,8855419025868774957083),(1577,123314123386407213708361757),(1578,792729752825061391),(1579,206716776947813),(1583,134702188298408),(1584,6863008500583537827867),(1585,1085494517749383337),(1587,1693419987324903479),(1588,13208332681419566997542),(1589,1117005969499996217),(1590,12765628834200420605963),(1591,122407096840672632358789126),(1592,19109680895795185690677187267669344262),(1594,8966099522201434030248),(1595,487301631484064890391735115939970007236679),(1596,1099011914909565142),(1597,1085496717980680366),(1598,34759975013187609233186838),(1599,1085481873164558512),(1601,9150666051479267893455),(1602,130306826412186),(1603,1040449725651345550),(1604,596757829619378413292138127536),(1605,8670987639219748421766),(1606,8929237562002467618976),(1608,1094503917168582871),(1609,11584825526706189361181),(1610,945841687614447643),(1611,9150566911255912357917),(1617,16644497528),(1618,614091105900292572028834799814),(1619,9150670554527864299720),(1626,1085493969134739663),(1631,113254932422687)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2404126 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12ec4a88a7512ad 0xaf401983090602 0xa9443e8285077a 0x25640cd827d0bfe) (w 0x514501846d00ee 0x46c5528b5b0286 0x11a40cc84ff0b82 0x10245018c0908da)) (q (w 0x2a9408d8143028a 0x25ac4ad411b96b6 0x1f740a487d48287 0xf7c1f1833300be) (w 0x184c442879302a2 0x256c249814309e2 0x2d6c552811b1826 0x304c249895a8237))) (q (q (w 0x2d6c1c88c090662 0x329c5c141438236 0x268c60984130286 0x46c03b8b5b154a) (w 0x17f20a4c9ed028b 0x16cc42785c905ee 0x1b0c48e872311b2 0x5fc06380970d96)) (q (w 0x13d401983090faa 0x1e4c45b8ad9086e 0x52444288931162 0x13c41dc81511642) (w 0x1dc552814314e2 0x25ac0a286130236 0x5160a28b5b0926 0x29c5ba80c1003d)))) (q (q (q (w 0x10dc4bf82c1012e 0x7c38289a0803f 0xe42e08b0709ea 0x11b423483a70f16) (w 0xdf4465840908be 0x2a9443e895b0c1e 0x216c569807712b2 0x227427f811b0fea)) (q (w 0x7e0a286150286 0x7c5c08bd9074d 0x2d6c55281450286 0x17fa00fc11b00ee) (w 0xcc42368c3516ba 0x256c0cc8b3d0b02 0x30600f8b5b1346 0x26640bc860f0f71))) (q (q (w 0x281a0a2c0fd020e 0x6662ff814985ee 0x2b2c21b8145103d 0x9920cdc1990e82) (w 0x11a42e282831382 0xf94199819b159a 0x304c20984f100a2 0x19d419783a70016)) (q (w 0x46c1be814300ee 0x11b40608493154a 0x2b342e285ff05ae 0xf9427883330336) (w 0x304c33a80510826 0x11a42498143074e 0x1dc552832f08da 0x146060811b06fa))))) (q (q (q (q (w 0x1445ad8aa50935 0x9f6309884e8337 0x207a142c6130f69 0x224a147c43701fa) (w 0x184c3ea42bf8c26 0xa140838a6f05b7 0xa3e21b828f103e 0x1440608b5b12d5)) (q (w 0x1d04147827c80a3 0x17d429183330292 0x17ec300850315b2 0x288c1dc82bf1642) (w 0x144278814314e2 0xdf400f80c10336 0x7e55280770236 0xafa028c6130f25))) (q (q (w 0x1de07a80fb12c6 0x2b62060c6131109 0x17c15f8b2102e6 0xf7c48c838f0772) (w 0x1dc06089f30666 0x288c14282db00a2 0x544247849314e2 0x7c278817d02f6)) (q (w 0x126c0488c868237 0xcac19785810b46 0x5265238c068287 0xdbc0cdc0911231) (w 0xca147c3310846 0x176036805d012a 0x2d4c19989f30101 0x1d045658c9500ba)))) (q (q (q (w 0x11b423485ff05e6 0x5242c18b43051e 0xdc0a18a691812 0x46c6098999140a) (w 0x5f40bd81511852 0xda036c01f09e2 0xbf4563805d033e 0x160c00f817d02f6)) (q (w 0x12dc23685ff150a 0x32d45d98b81074e 0xcbc604806d09e2 0x2066098469065a) (w 0x1c4018823f0095 0x28dc17981271686 0x17fc2c183a70102 0x11a45428b811812))) (q (q (w 0x5f4196832f08da 0x304c65a8bb3003e 0x2742018c06d09e2 0xc424d836f0336) (w 0x7c2788c13196a 0x10dc56c403180da 0x298c1dc82bf1642 0x19144bf847b1766)) (q (w 0xa1403b8151155a 0x1254249833102fa 0x5ec16d8051018e 0x27b424780c1003e) (w 0xc6278806d0062 0x8c03a823b0449 0x250c02e8033006e 0x16041e1895503e6)))))) (q (q (q (q (q (w 0x30d42bb82f915c2 0xef460785ff16ba 0x256c6228b1f0b06 0x8e01889a3003e) (w 0x7c20b841512b5 0x4544aa401f8046 0x8e5a983c306be 0xc600f861510d9)) (q (w 0x1be42b683450d8d 0xde27a833b130a 0xc8434d83f30ed1 0xad4257846109c6) (w 0xef413482930596 0x1c3c11d82350d32 0x2d540f185750066 0x1b54381872315f2))) (q (q (w 0x144c37a86ef0d6a 0x256c2c489a30bce 0x142427a80310706 0x31bc21e84ae8097) (w 0x15d438687110c2e 0x2d540c281e503c6 0x1bd437786d50e06 0x94c368405d8706)) (q (w 0x78c54c406d887a 0x1dec169407183ca 0x2d54385862f00ef 0x2061c1806d00e2) (w 0x1b4c16084650b65 0x19b45aa84350e0a 0x42c084861700e2 0xcfc02e88c90102)))) (q (q (q (w 0x1424025831d066e 0x13d4018895b0b12 0x2dd423287248097 0x156438282c10946) (w 0x20630a889880bb 0x1de08581e500ed 0x12a2036c10900d9 0x1a8421a84af00ba)) (q (w 0x1dc03686250e66 0x14542898021066e 0x1bc436a88c71192 0x1c2c38287090c5e) (w 0x17d42a5804b0ab2 0x16042d1859f0a5a 0xdc43e83c30752 0x268c2f3895b09ea))) (q (q (w 0xde01883830102 0x17543838a9f0e55 0x268c4ac8037160e 0xddc2fb403792b6) (w 0x170438f80b3053a 0x14da025c5d5131e 0x12441d2405d894a 0x12c02e832b065a)) (q (w 0x7c57e84ff006e 0xb14569895b1346 0x12e2528c08806f 0xde4ad89a3006e) (w 0x250442185f51561 0x1b64ad89a30aee 0x268c2cf85f50a3d 0x175463c407792b6))))) (q (q (q (q (w 0x268c4ac8985160e 0x17fa040c87d0062 0x17dc04ac1d91602 0xe92059c95b1346) (w 0x27441bb80b30baa 0xf0c040805d065a 0x13fc03b856d0b02 0xdc4ab806d15fa)) (q (w 0x256c4d1801f15a6 0x175404a8be0806f 0x16041e18b5f0a06 0x14fc55f8b3d1282) (w 0x256c4d1801f006e 0x26142418ad2806f 0x122c43e80310ada 0x302455b895915fa))) (q (q (w 0x1704583801f083a 0xdc36b846908da 0x1b5c54289a312b6 0x65a018c95b006e) (w 0x2adc0a5835b0052 0x11a4604850309fe 0x1074018846d0916 0xdcc4d1801f0dae)) (q (w 0xef2014c95b006e 0x268c11a823906c2 0x2aa42d0403192b6 0xa421483bb0062) (w 0x256c01b83730066 0x2d22014c01f1346 0x18aa018c02914e2 0xde014801f14e2)))) (q (q (q (w 0x22d202ec6371599 0x1b6014860f14e2 0xa203bcb4b0051 0x16a454940819886) (w 0x2c0944095803e 0xa0c13280af05fa 0x17142ff83050602 0x160c2128095159a)) (q (w 0x11bc2368a690b32 0x204277865d08d2 0xa420c80770aee 0x13bc383865c812b) (w 0x15dc04a84ff0052 0x26144cd40b380ee 0x25403680b300ba 0x29a42348ab70cea))) (q (q (w 0xdc01880810cba 0x7c03b856d0aee 0xcc01484ef0832 0x2b2c0a282d080ef) (w 0x156438582d70c5e 0x1dc278870709e6 0x7c55b86750706 0x2ce42b68031006e)) (q (w 0x171412185ff05ca 0x124c1978c0908da 0x20f2040c4690052 0x25630787970196) (w 0x150c2d2823f0331 0xbcc4c28b4300da 0x2c642ff856d0b06 0x265425781451596))))))) (q (q (q (q (q (q (w 0x1dc278846d0d86 0x10dc01880370706 0x12244cd808100ba 0x11a46048ab70cea) (w 0xa4249801f065e 0x14ac0da80328063 0x25428180a70666 0xc437c806d012e)) (q (w 0x174244899b006e 0x302455b86750102 0xa4249801f08d2 0xddc5af4031865e) (w 0x261201bc33114d2 0x266c1d286751762 0x18ac0148a6900da 0xda036cb49003e))) (q (q (w 0x1124604806d0a06 0xa402e8031003e 0x12940148a71006f 0x2ba201bc03700ee) (w 0xddc01880770a1a 0x22d202ec0290c6e 0x265c5a1406d8c1e 0x1dc02e806d0a86)) (q (w 0x180451e80290c6e 0x2a5a02ec0770b3e 0x2d0c2ee85ff05f2 0xcc57589d10472) (w 0x160c2c0833106ee 0xdc31b803100ba 0xc6014807709e2 0x31c01bc30905b5)))) (q (q (q (w 0x1b6182883880bb 0x88c18088d904f9 0x1c2c18282db123a 0x13c42ac830902a2) (w 0x31242b683bb09e6 0x124c198848f1642 0xa40188b3f1826 0x302c2ff4077893e)) (q (w 0x3042fc88d9050a 0xc46098051091e 0xc40a880370052 0x2d145af85f512ce) (w 0x124c198848f003e 0xa40188b3f1826 0x20630988b0806f 0x7f400c80a11415))) (q (q (w 0xec05a855f1576 0x13d419d89850a32 0x1acc43188b1125e 0x1c8c3638a3b121a) (w 0x11ec3618995095e 0xdc3098383086e 0x7c23d86cb123a 0x2b6421b85550a06)) (q (w 0x123c060838300ee 0x17401880291826 0x304c028848f0182 0x13c201bc0310052) (w 0x1de0bd805d8836 0xca04ac3071071 0x260409d4037806e 0x12e421780f508f6))))) (q (q (q (q (w 0x202059c3b917aa 0x16cc27a80818a46 0x1c3618a950e46 0x7c217845b08f6) (w 0x1554590850315b2 0x2cc2fd85f50b92 0xb6c02880c702ba 0xafc24780c10d0a)) (q (w 0x2cfc2498331006e 0x2d60188c130052 0x27cc199833b0101 0x17d405a84b701ea) (w 0x2cc59085fb0a06 0x1a1416d80c702ba 0xcc4028848f0182 0xa459f8c130926))) (q (q (w 0xc401b82bf0aaa 0x7c3098874806f 0xc045b489b6803f 0x1b2c019876f123a) (w 0x5740b9809700ca 0x252040c131018e 0x1b2c34983130556 0x32c04a40b38c26)) (q (w 0x295407180b3012e 0x20416d830900ee 0x2b642d382e5057e 0x22dc2be8b210c02) (w 0x14424780c10c26 0x2cfc60984930662 0xc400f80370052 0xa6127829a803f)))) (q (q (q (w 0x1d92018c20b0c01 0x1a0427240378aee 0x20621b847e80a3 0x1a2a04ac6810db9) (w 0x7c3c340b38d02 0x211c52087ac816b 0xedc59a40c1803e 0x57425540e38aca)) (q (w 0x42e4ea874e8213 0x11ea08ac3390a25 0xe8c0f4411b818e 0x7ec02283ad071a) (w 0xb5416880c9095e 0x1ca4393862f0daa 0x2ab2022c1070b72 0x1b1423f412782ba))) (q (q (w 0x516352874a8287 0x5260c281890abd 0x12bc0a083cb08fd 0x66620b85a2832f) (w 0x1f220cdc3010065 0x67e3a08c1f0606 0x83a13eca3b0e9d 0x10441f183e5071e)) (q (w 0x95e1368256841f 0x201a142c3f509d9 0x2052147c5c90ada 0x2e3a017c02f0602) (w 0xa2c095429d839e 0xafe35a89168517 0xf9216dc82d0a05 0xbce29382e386fe)))))) (q (q (q (q (q (w 0x12da189c2f51665 0x12ba170c5bf05c2 0x7c49343458706 0x5c0f189f686b7) (w 0x248409e82d3007a 0x1d2c33f89170c5a 0x182c507883486bf 0x1cdc53e4377907a)) (q (w 0xfb435043798d16 0x7c3b643a387e2 0x245a1d4c2eb074f 0x27da1dec33b13fa) (w 0x73400a81ff04ea 0x3cc18d809901e2 0x8b439e4099827e 0x73618c83170452))) (q (q (w 0x9d61fe84010cd9 0x29021e4c48d0791 0x26418b43d782ae 0xf660ae87928133) (w 0x157a1f6c01f0e95 0x21ec3e5427d84fa 0x214a1f8c0a708fa 0x7c02843f3855a)) (q (w 0x2114138835a87fb 0x224c083884e84e3 0x6742c189cc86b7 0x107612782a08823) (w 0x108e065897b08f9 0xc7c191855910c1 0x126e00f89ba88b7 0x14bc182883b055a)))) (q (q (q (w 0x24c45044a3917e 0x22cc1a983e5082a 0x288445f82ad0946 0xc1441d801f00ea) (w 0x102e20583c28947 0xe3c06289cf1129 0x102c1f183c30f2a 0x7c03a8a210946)) (q (w 0xc0442883051076 0x7d2205c3090fae 0x89402782090ac6 0x168c1a989230413) (w 0x278c1f183e50b4a 0x102c45d84170476 0x102e03a83050602 0x100c48244a38066))) (q (q (w 0x288424788a10c22 0x2892254c4a30ee2 0x22fc118882309aa 0x288425187710952) (w 0x22545b7847e8947 0x1cb460680d701ea 0xc14184883b0fae 0x12a61f283331442)) (q (w 0x128c44388510066 0x182448e890112fe 0x12ee15587948957 0x138e30082070acd) (w 0xc1441d80d711a5 0x2282272c05f1046 0xfa41fa8ba916ce 0x1edc300856d0b2a))))) (q (q (q (q (w 0x1a043b6871705ca 0x146600f8a2110ee 0x16541f484e50955 0x1c5c17286010ada) (w 0x1f5c51086810eda 0x12ae28c801f0d0a 0x12ac44384a30a31 0x105447a88a08947)) (q (w 0x1d444384a907d2 0x102e34287d70816 0xb2430f82670e35 0x40c25d831705ce) (w 0x288440288ab10ca 0x1a0434586850fae 0xb9c0ca44a9803e 0x27d431182d10957))) (q (q (w 0x4f406680d300ce 0x1824317891d1242 0x102c43b84a9003e 0x245c36e891d0d8a) (w 0x22ac43286810c12 0x1a143eb8a21100a 0x1dc4182883b003e 0x8bc118822b1046)) (q (w 0x822205c8510946 0x6641f183e5005a 0xc1411d807517ee 0x2934494402d882e) (w 0x22ec01680328333 0x8dc09e42098816 0x34c15382a905d2 0x234c028876d123a)))) (q (q (q (w 0x1aa2028c01f0c12 0x12dc33484b908a6 0x4f4443889501ea 0x247405d80d71252) (w 0x1f5c510860911a6 0x187a251c01f0d0a 0x4dc13382d105ce 0x1c6c0e08b368953)) (q (w 0x18bc4fa84a91242 0x1db2254c01f0c12 0x2b3c254822905d2 0x18c00f86810d16) (w 0x22ac43284a300c2 0x1a143eb8a21100a 0x34c0e0813c8947 0x187c30488d3123a))) (q (q (w 0xc6c18b822905ce 0x1f5c40288ab10ca 0x7c5108acf0d0a 0x2cc182883b0976) (w 0xc1441d84a300be 0x1dc400f88510066 0x3d450a40b38412 0xe7c0f7856a8413)) (q (w 0x12ee172882c8947 0x2e6a272c5771509 0x139419883b7167a 0x284428085770ad2) (w 0x1c642a086ec89cb 0x1404272857706da 0xdc071436d9422 0x1c642bb8b270a02)))))))) (q (q (q (q (q (q (q (w 0xab43ce40378c42 0x20b41728037117e 0xdb410a8af50a5a 0xc1441d801f1442) (w 0x12a201bc0331176 0xba4154806700d2 0x1a2c18c831b00a2 0x1dc2028c01f0d02)) (q (w 0x182448e89310dbe 0x1f5c0288227003e 0x22ac4028a210d0a 0xedc63f436d90ca) (w 0x3d408388950972 0x1f5c028822706da 0x22ac4028a210d0a 0x296c46c436d90ca))) (q (q (w 0x24742348ab7112a 0x1f5c41d801f0c12 0xc5a272ca210d0a 0x70c0e58295058e) (w 0x27441984519803e 0x22ec1b684e50a3f 0xc1441d8051044e 0x288434287d71046)) (q (w 0xdc43288ab100a 0x214405988770816 0x2ce06289ce806f 0x235a1b6c39b1199) (w 0xcf2205c2ab018a 0x276a19ec2ab02ba 0x177c53944e587d2 0x1d4443445218bee)))) (q (q (q (w 0x21ac43b887310e2 0x226c0af878e8a47 0x271c44d452b8fa2 0x25fc5b7847a8a6f) (w 0x2da453845499202 0x20619d80808acf 0x22422bac3b70ea5 0x7c48b4599949e)) (q (w 0xcd22dfc9fd0b37 0x310c10642f785ee 0xaec2ec8c348bbf 0x17e6182883c8bb3) (w 0x11b44e8841f0931 0x11f22fecc35157e 0xedc1f246138196 0x1d41f2462b87ce))) (q (q (w 0x19d621784788c6f 0x1fc1aa838f07cd 0x1a6611d85a486ab 0x32322a5c54b0b49) (w 0x1a96278846d157a 0x1e42354c2ab0f21 0x112c2e246c382ba 0x17542e046c78bb6)) (q (w 0x1b4e1978aa68da3 0x62a142c6110509 0x18441fd418b9366 0x102e0ae840a87f7) (w 0x193a307c60f1571 0x141c14e464f830a 0x108e1578422853b 0x1802376c15f1355))))) (q (q (q (q (w 0xc8405146ef8b02 0xfc623983f08147 0x24a37ac32118e1 0x61403840938c2a) (w 0xc6600f831880e3 0x27120dcc60b0371 0x123c1e446118c22 0x52e50f814a8793)) (q (w 0xf8a30aca010f81 0x12e2041c8cd0106 0x2ada382cb191606 0x197420c84691812) (w 0x2ec09f441989e2 0x3ae07581248cbb 0x38c2d181dd0b3d 0x20ba092ca5d0af2))) (q (q (w 0x214a0eec789018a 0x23f2384c7810572 0x41c420470b855e 0xd12387c7c710d6) (w 0x2cc4234711820e 0x1f3444588310f16 0x58c1fb894a8e4b 0x228c46a832882c7)) (q (w 0x1f62194c99f113e 0xfcc41347298c2a 0x20e415688bc87e7 0x1cf6261840c8e57) (w 0x23ea092c1251675 0x184445e474b8572 0x2941088b208ea7 0x210405987848ecb)))) (q (q (q (w 0x1dc63e3886b1056 0x1dee3ea82310ead 0x2523caca430279 0x17c48d4095803e) (w 0x1ede2ee87da8f3b 0x15aa3ebc33b08f1 0x13a3eec565186e 0x12342a848058826)) (q (w 0x20d4065878e900f 0x213a40ac7d708f6 0x8e42a5481f87ea 0xa0c54685c48a97) (w 0x2d0419845dd8bba 0x17762ee880b1722 0x193a405ca550ed9 0xb44167804103f2))) (q (q (w 0x1e64175873e9077 0x210e37783308e7f 0x299a428cb6914d1 0x1dec3b648659502) (w 0x20dc50688b88edb 0x3ec5f487a290d3 0x291a07dcbd3108a 0xbac3d348778b06)) (q (w 0x7c600879690fb 0x2226630882e910f 0x1db244ac2391899 0xfe45a3476d803e) (w 0x228663b851287f3 0x1d4e43c87531145 0x1dd2459c00715f5 0xecc2ac48bb8572)))))) (q (q (q (q (q (w 0x71428a43ab8756 0x15fc27141d183a2 0x2c9c1dd8abe89c7 0x272c24e8b908a2b) (w 0x150448588770a52 0x1b043778331069a 0x213427a884a869b 0x15065828836893b)) (q (w 0xcc22bfc4491811 0x182243bc96914b2 0xda423348bf803e 0x119e35a83d486d3) (w 0x92463c07f0065 0x18b42cd402588a2 0x257419848cd8282 0x112c48a48d78e86))) (q (q (w 0x23ee08384ae8897 0x21fa085c10b0b2d 0x141444688ab16e2 0x1d443e9487f8a16) (w 0x2d3a455c7d10f96 0x1f62491c917120a 0x11ea493c79702ba 0x280c652492f8d8a)) (q (w 0xe7c02785689283 0xe7e1558774809f 0x5324a1c5150785 0x14924a8cb9d1722) (w 0x167417149539776 0xb8e1a98745148a 0x53c5fc802b0cd1 0x18ac198402b948a)))) (q (q (q (w 0x16760628796829f 0x15ec2d1821703e1 0x102461e83910af2 0x170c22a8c108af7) (w 0x2b422e1c5d50da2 0x1e40c8845501b6 0x4b203ccc8700fa 0x29203ec2651822)) (q (w 0xd4c0a740db8b86 0x53e1f48a4a825b 0x6140c48b550ff9 0x209418487d88b87) (w 0x4ec03181c0904b 0x16416f4063827e 0x2da420d8865010e 0x1b3411b405989e2))) (q (q (w 0xde1808036810f 0x1a82046c08d01e5 0x103448284bf07de 0x8de48b894d09d6) (w 0x1a2c16fc01f0d01 0x248404f84ae92ab 0x245e48b86d50202 0xa5a1d9c3b30ae5)) (q (w 0x19ec06289210592 0xdc41145738c12 0xa661578298806f 0x65e21c80cf032d) (w 0x1c6a21cc3670539 0x7c49087870592 0x255e15c80089047 0x256600f85e90f0d))))) (q (q (q (q (w 0x2aea4adc15b1431 0x12dc21784b906fa 0x13c11089a892bb 0x15f430089d70ad2) (w 0x1e14534839107c6 0x17ec240808e8ad3 0x29a448985c90b82 0x1e4c27f848914ee)) (q (w 0x123c3cb8785196a 0x1fec588408f8f1e 0x29dc305874f121a 0x123c3cb84890f0a) (w 0x13d4653879309b2 0x12343c7808f006e 0x1e443c28a69091e 0x24418389ac811f))) (q (q (w 0x322447b837f0436 0x140c22e8c83148a 0x321c1a9848f0b52 0x29dc047895f071e) (w 0x24653487850912 0xe3c6438b511911 0x122453b808f12be 0x2b4210dca690f0a)) (q (w 0x13c42dd81510cba 0x43403c87770bf6 0x123c304891d0436 0x321c02f83b906a6) (w 0x122453b808f12be 0x24401b8a690f0a 0x1e1453b8569003e 0x270425e40798912)))) (q (q (q (w 0xc1425e89ba811f 0x14bc30580330f2e 0x2463c7848f0f2e 0x1e4c20f8579100d) (w 0x1224534848f0122 0x54425e89728123 0xb640f884f1060a 0xb9407184e30732)) (q (w 0x13f42e485651322 0x24e42be86010792 0xf04048848917ba 0x29a4247879700f2) (w 0xbdc0044091891a 0x12f447e85c90bfe 0x1e5c181801f05fe 0x1144351410d891e))) (q (q (w 0x1bec382421b8b92 0x86c01b42f7891e 0x1dfc25e824f11fa 0x1e5c0df8033060a) (w 0x1d5210dc6090c5e 0x1604428879307f2 0xbac30087750ada 0x1a0438b821b05ca)) (q (w 0x1e0403c8a69091e 0x7c17b80f5021a 0x12f4182877c821b 0x1dda10dc7970012) (w 0x194044831509be 0x1b041e8875505ca 0x54427883e90836 0x1d3c34986b30436))))))) (q (q (q (q (q (q (w 0xe0c244848f0c12 0x1e4403c810d0f12 0x1e1a03cc01f0122 0x17244894089897a) (w 0x43620980e28123 0x2dd210dc2bf15f1 0x7c04442bf8e62 0xbde32782d28113)) (q (w 0x2fda18ac99507d9 0x2b9401b437f8476 0x12fc260866c8733 0x1e2c5e68b8887f3) (w 0x296052803688bb 0xda246cb9f006d 0x2de40a244d992e2 0x20aa0a2c24f083a))) (q (q (w 0x21e226fc75d00ca 0x20e22b4c77300ca 0x13b22ddc7930196 0x2df420c45c18c1a) (w 0x182606280788833 0x168a2e3c5c7006d 0x35c017460b883e 0x19764a380368c1b)) (q (w 0x2a24304c60917c9 0x209407c87b88d03 0x1a6c60d821a8d47 0x79c5058663067e) (w 0x2404378838304fa 0x22cc01b41e7803e 0xcfe2ce883c8437 0x1ca42cec77b07f9)))) (q (q (q (w 0x152e2a580328cc7 0x42a382c0cb08b9 0x161c3ab410b803e 0x5c40b087768b0f) (w 0x4040cb41718b0e 0x93c153883a8203 0x264401b41978396 0x114622880368b0f)) (q (w 0xda12ec25d006d 0x13f401b45c58b8a 0x140e2d4850289fb 0x13b218dc01f0635) (w 0x7c27444ed803e 0x17562ea803689d3 0x17ba2edc5db006d 0x7c2f845ef803e))) (q (q (w 0x17ae00f85ea8be3 0xda2f6c01f0bd9 0x115c01b444f889e 0x115622a803688af) (w 0x16422cac01f0b29 0x7c2c94591803e 0x175e2eb80368b27 0xc5a130c261006d)) (q (w 0x7c2cb4317803e 0x1cc600f88d28b2f 0x28aa280c5a90a01 0x7c4fc47578b52) (w 0x1df600f8ac08ef7 0x264a206c01f0819 0x7c38e4787803e 0x1c6e00f871a8e3b))))) (q (q (q (q (w 0x1d323fdcb21006d 0x7c576474d803e 0x20ee59c8036900f 0x1b22459c01f15a9) (w 0x1b4c01b46c9803e 0x234e2d48b9a8da7 0xda489cb1d006d 0x7c47e48ed91da)) (q (w 0x240600f890091fb 0xa823a7c01f0e9d 0x7c49042a1803e 0x251e5de80369243) (w 0xda1d2c5a90749 0x16a428b44318862 0x1c7e38f80368a2f 0x2c622d3c5a90b4d))) (q (q (w 0x16a4224495f8b52 0x1c1e38380368893 0x1b323a1c743006d 0x25dc01b46cd803e) (w 0x241600f890492cf 0x2762070c0e1006d 0x7c318496b803e 0x98e00f82628c63)) (q (w 0xda499c01f1265 0x2f0401b4971931e 0x252e00f894a92ef 0xda273c4e7006d) (w 0x1fdc01b497b97c2 0x6fe00f81be8fef 0xda4c0c01f1801 0x2abc01b46fb8df6)))) (q (q (q (w 0x116622c8036930b 0x2b0a29ec53d006d 0x309401b498f8b52 0x2ae00f80aa9323) (w 0x315a401c01f1005 0x7c2664993803e 0x259600f8964899b 0x2b3a242c01f0909)) (q (w 0x7c4bc4999803e 0x1bb600f86ec92f3 0x26c24cdc01f1769 0x7c477499f803e) (w 0xe161c2803691df 0xda4d0cc91006d 0x111c01b454f8a9e 0x268e00f89ce888f))) (q (q (w 0xda3cfc5a90f3d 0x7c08440b18162 0x1d8e00f87628213 0xda1eec3dd006d) (w 0x7c46149a99556 0x13ae00f84ea9187 0xda4d5cc75006d 0x1b4401b49ad9892)) (q (w 0x77e0ef80368da3 0x10721ebc01f07ad 0x7c1af441d803e 0x2ce00f80b286bf) (w 0x2902205c01f0815 0x7c04c49b1803e 0x73600f81cc8133 0x9f21dec01f0779)))))) (q (q (q (q (q (w 0xb8401b427d803e 0x1cf600f873c85c3 0x152216dc5a905b5 0x176401b4549803e) (w 0x148e2d485228bb3 0xda352c5a90d49 0x7c3ca46c78d8e 0x1d963b280368f2b)) (q (w 0x202a3dbc7b7006d 0x7c385480b803e 0x66600f81988e17 0x1c923b8c01f0ee1) (w 0x177401b4725803e 0x21a600f88688bbb 0xda1a6c34d006d 0x16f401b40db81b6))) (q (q (w 0x235e46b80368b7b 0x58a026c01f0099 0x16a443f4163803e 0x8de00f823690ff) (w 0xda043c01f010d 0x16a4491444b8896 0x16a42bf4923803e 0x15ce00f85728aff)) (q (w 0x245a012c025006d 0x19f401b45a9803e 0x7e00f8144806f 0xba416681f90631) (w 0xaa4153828d0c3e 0x213a0a2c62f0d26 0x325c45142cd924a 0x245e27a8b548cfb)))) (q (q (q (w 0x1e02492c2ab0169 0x16042f149b38556 0x30b22f1c6010bfe 0x212a4dbc74f09ea) (w 0x16524ddc84d04c6 0x24263ea87cd1212 0x27c24e2c52f1629 0xffc5e249c780be)) (q (w 0x103417384bf139b 0x273e1fe80b5120a 0x27564238aef0819 0x213c42386111081) (w 0x276e127871a93b3 0x278e3c988390556 0x27962e285c911f9 0x10320a0c0690281))) (q (q (w 0x12f400449ed8b1e 0x112441c49f1907a 0x241415984c5139a 0x20f405a89a5081a) (w 0xbac41487df1066 0x27ce3d0816f104e 0x27341f484a51071 0x2d44d289050562)) (q (w 0xbac41487df1066 0xa1a4fac4c502de 0xa1e2c0860117fa 0x1dfc3d089f5104d) (w 0x134a4f9c19b13e6 0xc5c39c80f901d6 0x1b94349891d0c7e 0x5bc3bf89f309d2))))) (q (q (q (q (w 0x66c41387a105d6 0x12f40b480b481d7 0x3ac418848f00f2 0x209c3d082eb0066) (w 0x5bc05a40eb8336 0x29a41e18831097a 0x66c41387a105d6 0x184441c40eb81d6)) (q (w 0x2adc23483a489a7 0xd8c2d584788c7f 0x189c2968c530bd6 0x156411381f90b4a) (w 0xb941be83190aba 0x11b423485ff0966 0x1b1416f873707d2 0xadc3a78a3b0b36))) (q (q (w 0x15022aec0090566 0xdbc4e8855905e6 0x145c198849706fa 0x1a4c51d863f0aba) (w 0x20dc28188bf0e9e 0x2ddc4af8bdf0ada 0x20a43ef8833107a 0x20bc27080eb005e)) (q (w 0x13b41f487a10986 0x29442a08a4885e7 0x145c198837d085a 0x125e2818837131e) (w 0xa9411385fd0a81 0x2d418c837d0ab2 0x2a1417284b30ada 0x28ec24b8a5308d2)))) (q (q (q (w 0x20dc16f874f0d16 0x125e075898f10ee 0x2cf441a85411611 0x18fc480879f0de2) (w 0x20e4075802f1066 0x1a7c37e882b0bce 0x20cc24b882b07de 0x12c26284c71052)) (q (w 0x13b41f4883905e6 0x12e3d084c3105e 0x1804179c2e5074d 0xdf42ac856d0b1a) (w 0xcb421685170a82 0x20dc4c785891756 0xcb63a78a3b0a06 0x273431382ef074d))) (q (q (w 0x20f404982b70566 0x314c4c78877065a 0x12c14283ff1056 0x20a43ef883309da) (w 0x130c41784c501d6 0x1e842c780950f42 0x12c4f687a08097 0x25c34282228097)) (q (w 0x20bc017859b0d8a 0x11a428b409581d6 0x153418c42858966 0x2054172875d167a) (w 0x88c415860102f6 0x27c45388baf0f3e 0x12c4465894502a2 0x20c404a828508d2))))))))) (q (q (q (q (q (q (q (q (w 0x1b1416f868b0096 0xbbe075802f0b36 0x1f8429481b71015 0x205417285f5050e) (w 0x5444ff817b022e 0x88c41586010bf6 0x124c5d7879f12fa 0xccc2cd86c514e2)) (q (w 0x11dc17784b700aa 0x20c404a8285005e 0x27c2143c0eb0096 0xbbe3bf87a102d2) (w 0x22c18c4287850e 0xf341ea82e50eba 0x20ac300815102f6 0x2ebc3cf897d0446))) (q (q (w 0x10bc1778a710926 0x1ad4362828708f2 0xbc16f859b0d16 0x20c404a828506fa) (w 0x20d2045c0eb0096 0xef42fa85bf0ba2 0x169c41585fb0a06 0xbbc5388baf0f3e)) (q (w 0x20c404a82850116 0x12e075802f0096 0x30141f0839313bd 0x17c26f898f0942) (w 0x1f042df87310666 0xbc025856714e2 0x1abc3ae815b091e 0x12c3e0848f0ace)))) (q (q (q (w 0x3d4093408b8efe 0x25c217882f096e 0x166c31686c50236 0x1dfc3e0802f0d5e) (w 0x56c04589f0812b 0x12c04a88510eba 0x2402045c77f0f82 0x3ae04b809592fe)) (q (w 0xff2045c6850115 0x17a435082e916d6 0xa162e585cd12b2 0x24141f486111589) (w 0x109a143c08b1062 0x2adc19884891812 0x26a41b98451076e 0x5a60b487a085df))) (q (q (w 0x1dfa18cc1b91069 0xe1418c416982d2 0x12f423486d31072 0x4e4432808b107a) (w 0x20c45b4856700ee 0x5a43bf815102ea 0x1dc0ae87c080ef 0x14ec3ae40778efe)) (q (w 0x90c2e2407780ee 0xc5c47283768273 0x1b4c1728743097a 0x109420d88390b7a) (w 0x5a6045856700ee 0x1dc3e082231345 0x5f40b484f082eb 0x20f403b800882d3))))) (q (q (q (q (w 0xcb611883fc8633 0x203218cc4bd0631 0xbcc05243778e72 0x22c03b83858462) (w 0x5a641c81690eba 0x5a424a849303bd 0x20320b4c3190116 0xb5c13241df8602)) (q (w 0x96a132c2830bfe 0x12e407a872d0d0a 0x47c4d4802f09b6 0x265c20f8a030dae) (w 0x18041058bb90512 0x22fc48e85831076 0x16842fa8ab4823f 0xb5e2c186010416))) (q (q (w 0x5440b78419108d 0x5be3d183f3016a 0x2f24099830904b5 0xb944cf820b016a) (w 0x47c45f867b1666 0x27bc07c88248267 0x267c0198133055a 0x2ccc17d82e50512)) (q (w 0xa240b7811f05ae 0x2ccc17d82f505ca 0x1d5c55a411f85ae 0x20ec30541338342) (w 0xbec105881d0b06 0x16a099c1331666 0x2d8c40e416f82a2 0x2f5a099c13302de)))) (q (q (q (w 0x5be0ce8b27046a 0x1f0a0cec90d0e9d 0x1e8c42288471006 0x1f0a0d0c289005e) (w 0x2d212dcbfb0db6 0xbac07342d785d6 0x1ecc42680fd1362 0xa2c14940e79122)) (q (w 0x1944313872f0dfe 0x2d2145c2a70552 0x1f8c17ac28b1506 0x160c0fb85891092) (w 0x240416086f10266 0x2b6c24e43198336 0x1fb42f385830632 0xb9405a43198a02))) (q (q (w 0x160c5998adb07e6 0xede155878e8727 0xe4c18c83131095 0x267a189c1330512) (w 0x3e00787b105d6 0x22345088a390515 0xab407e818503c2 0xbac4d88a3f059e)) (q (w 0x140409981f70b12 0x22fc3178693049e 0x3c48082c10de2 0x3f608f8b630626) (w 0xab414584f50f65 0xb9410380b51422 0x3f43cd87af1666 0x240437882c1001e)))))) (q (q (q (q (q (w 0x7dc2c485010626 0x3e08f8b630266 0xe9c4f78227164d 0x192406040fd816a) (w 0x1a8c15680b48183 0x2ccc1728bfd147e 0x18bc0078b630266 0x2ff416d41f7917e)) (q (w 0x17b20b7c58302de 0xc5c34688e3142e 0x1684296885307e6 0x17b44728316840f) (w 0x82c0fb820685b7 0x5bc5998adb05ca 0x4cc2c18289001e 0x5be15682da801f))) (q (q (w 0x252c0b7867d01f9 0x2d8c099811f0512 0x168c1f485a10a5a 0x228a07ec5830822) (w 0x168429680fd02de 0x3c3b281330b06 0x2a72018c5830062 0x182a018c0310b92)) (q (w 0x160c41d86010416 0x160c541800f0062 0xa5c60c8294801f 0x20bc0cc87c08063) (w 0xdbc51940fd904e 0x4ce0ea813e823f 0x2c64b380b10df5 0x2c426c82e112ed)))) (q (q (q (w 0xfd42a8883883ab 0x20c41e1878707d2 0x13fc4d083950ac2 0xccc1a783591056) (w 0x114403b848714da 0x7de4d4837d03aa 0x1dc06f89210f81 0x12dc07a81f70176)) (q (w 0x162c2f640df88a2 0x1c0447183cd0ab2 0x26c4345868d0d62 0x20e43fd883d097a) (w 0xd7441b851b0b3e 0x2f541c783951056 0x172423688cb0662 0x1e842e2833306de))) (q (q (w 0x12340578827090e 0x37c3f089910152 0x26a425b837d00aa 0x754279845100ee) (w 0x2a62e4813880ab 0x1aba057c5770ff5 0xfa448240df80aa 0x22c41880770273)) (q (w 0x1be421984c883ab 0x20a44198835102a 0x20e460485030906 0x48c1e083f507de) (w 0xec404588310096 0x30d20fbc3c3005e 0xc6c37082a50bc2 0x140c1138953101e))))) (q (q (q (q (w 0x302455f820d0a7e 0x1dc16f868b03aa 0x82e281894e840f 0x29c3e0833315bd) (w 0xa5643b882f0dda 0x20e4201875d0416 0xf0c01781d5040e 0x25fc0fb882b0efe)) (q (w 0x20c420689051202 0xa52103c0770116 0x1dfc1e1802f03aa 0x24044bf81f71056) (w 0x22c418840d120a 0x127c011420b80ee 0x10cc23289328047 0x1a7c21b82be852b))) (q (q (w 0x82c2a082950992 0x20cc1ff84030eba 0xec402581231052 0x20c403b8905081a) (w 0x179c48082c10116 0x82e10383c3005e 0xa5426483670229 0x20e460480230a82)) (q (w 0x20ac10388350416 0x20cc1e1802f03ee 0x75402581231052 0x1dc482840d0762) (w 0x1bc44bf808b1062 0x10dc1a140239202 0xd9c1428816822b 0x126c47e81cf03fe)))) (q (q (q (w 0x1dfc25e8763182e 0x8c260868b107a 0x20bc20682df120a 0x1dc41487df1066) (w 0x22c418804b0246 0x126c1b384c883ab 0x20a441984bd0ef6 0x2404471804b0246)) (q (w 0x20c420689050762 0x127c41e80770116 0x1262011c02303aa 0x8c197832b0116) (w 0x1b8411f828683ab 0x2d8c2c0860105f2 0x20c403b83f51072 0x7de011804b0116))) (q (q (w 0x81e08881130fc1 0x23742d8827d106d 0x1d7441582d5095e 0x184033803d007e) (w 0xfb44ca867f020e 0x82e03b819900be 0x185c11b82750c69 0x30c05e820b0c4a)) (q (w 0x24140cc89a3097e 0x20a43ef8833081a 0x8c045883100ee 0x1dfc0ef88270f82) (w 0x20ac0fb84de83bf 0x3d4103813d06aa 0x1f0440680230096 0x24140ef882f03aa))))))) (q (q (q (q (q (q (w 0x18b4045883100ee 0x32142d1404b8b36 0xe3c46f41f78476 0x7dc41c86111056) (w 0x2edc1ef41f780ee 0x1d741fb882b071e 0x24141f4804b03ee 0x1dc0ea81df105e)) (q (w 0x2034011808b1062 0x20c2011c80d0612 0x12e03b882b09a6 0x27620eac2c11201) (w 0x2f2c00641df8f52 0xc5a006c2bd0576 0xfa42c841f7855a 0x82e1568092840f))) (q (q (w 0x1b3a11bc09508f5 0x5c213ac8d9020e 0x166a142c3351206 0xc0441f41438286) (w 0x24cc2e48b58850f 0x24041278b60852b 0x1b9c35387e509ea 0x13b44c5847e8577)) (q (w 0xa660658298857b 0x35c1eb88d111d1 0x10bc32e42bf82ae 0x1b14121847b05ab) (w 0xb6e065859b0e36 0xec4078836901e5 0x14b429487d081e3 0x126c0d283330a22)))) (q (q (q (w 0x1ddc15782990c26 0x166c36288bf0cf6 0x206c22d42998f92 0xfb435a8703079a) (w 0x155418f831d0b36 0x166c032846685c3 0xc7c18e83090f8a 0xb86170823b0ec2)) (q (w 0xca189c3030f89 0xf0a170c85505c2 0x32c3c14319965e 0xd0e42b89bd065f) (w 0x1c9c362832f12d9 0xc84191824f0b72 0x49c1648748869f 0x19ec3c182ab1302))) (q (q (w 0x25b43658693123a 0x20fc34287c501ae 0x17c4433435d8336 0x19144a1829d11c6) (w 0x1d8412282270452 0x1d419e840b1236 0x162419287e700be 0x1e0c15580330a1a)) (q (w 0x66c41f835d10ae 0x4a43d2424585c2 0x201c0c080f501f2 0x28c423783e9082e) (w 0x195c48c862b07ca 0x4c41a9885b048a 0xc7c062827510b2 0x215c3c1815d0642))))) (q (q (q (q (w 0xb840cd883f06ba 0x6041a08a788303 0x574062827510b2 0x20fc190831f0f06) (w 0xd7442b83530336 0xc243e2418185c2 0x6060198181048b 0x23213ac15f0f05)) (q (w 0x1acc1e7840b0556 0x256c32286470c72 0x19543b0806502b6 0xc7c18e87830c12) (w 0x8a415382f6811b 0x25ac4cc83d705d6 0x190c320867f0d16 0xc0441f80f9145a))) (q (q (w 0x442e806502aa 0x109411d86208003 0x2343d280010ec2 0x10a2000c18110c2) (w 0x85410c8575023e 0x15dc5938b3d0476 0x55625d81f6811b 0x14b4172808502dd)) (q (w 0x2162bb85a1105a 0x21410a8a270b0d 0x219c0aa868b13c2 0xc0441f8577011a) (w 0x60443083210646 0x289a042c0010782 0x212046c3210646 0x6000885b04ea)))) (q (q (q (w 0x21627e8bc311ad 0xd4c1cd89690eb1 0xd3c022885710b2 0xc841918085049e) (w 0x442a818110c2 0xc7c47d4001850e 0x75404640458642 0x60008810811b)) (q (w 0x3c30c416f8626 0x2184184816f09fa 0x15dc00087c50302 0x257a0b7c18110c2) (w 0x6062bb8c09165e 0x20fa0b7c08d02dd 0x43e2816f0606 0x5be22889148003))) (q (q (w 0x50a0eac6990ec1 0xcbc42b8321063a 0xfa40ea421590ae 0x21541ea83cd00ca) (w 0x1b54022885902de 0xc743a786b30b36 0x20fc18487c5063e 0x75629682150602)) (q (w 0xc740ea819d0a25 0x756000885f0646 0x75210ac0450489 0x20fa0eac287011a) (w 0x754408408d811a 0x8a6155878283ab 0x144c1e6814f0ab1 0x1d3c37886b31476)))))) (q (q (q (q (q (w 0xc8c18f831d1202 0x754430800110be 0x8a40bb831a829f 0x168411388bf0d26) (w 0x104c42d84170ec2 0x1bc4289852d0b3e 0x15642b6831d1202 0x2184191874f1476)) (q (w 0xc7c000885f03aa 0x1e0a000c14f10aa 0xcbc0a1414f82ba 0x216418a804482ef) (w 0xc0441f816f008b 0xc04408416f9022 0x20fc058804483ab 0xa240b784ff03aa))) (q (q (w 0x5be03f8668808b 0x11640880450489 0xc74022817710ad 0x75404640458642) (w 0xd0a022c045011b 0x2314433885b091e 0x25fc37886b31622 0xc7c18e89010e9e)) (q (w 0x217c02288550646 0x7da000c00110c6 0xc243e2814f1506 0x1fec43340459022) (w 0x28ec22d856d008a 0x11645f874f0d26 0x85442c80b10685 0x13f42cd86d50d8a)))) (q (q (q (w 0x40468301107e 0x23402282891022 0x44e088288003 0x11617280a48003) (w 0x324a046c81907d9 0x122448c414f85d6 0x6dc019417786a6 0x297446b41b78732)) (q (w 0x6ec1cc821f03ab 0x7520dbc1b709fa 0x26143ee41bb89fa 0x75c27e81bb00ae) (w 0x75e0db839911da 0x28bc0f885631745 0x6dc0da84fd05fe 0x13f40ea81d70732))) (q (q (w 0x6de2be88d6836b 0x2e82071ca7701c5 0x20ec59a832b0902 0x75627e81b5036e) (w 0x15a20ebc34915cd 0x221a0f8c13f12e6 0x1904471868b0bda 0x6c430481f10c8a)) (q (w 0x5a40be84bd0a5a 0xbf4182880f0612 0xb9416c82dd02a2 0x13c42e385c918be) (w 0x18043fd84e3147a 0x75c59a81d51272 0x20ec4a3805701c6 0x6ec0da84fd036e))))) (q (q (q (q (w 0x19c082813c80af 0x6d636b85a281c7 0x1e2c3e680c51241 0x8c40b083fc836f) (w 0x17bc2e6829c8377 0x1ef409041d58be2 0x28c23d41218972 0x7c638389ac83af)) (q (w 0x426084bf161d 0xd4c364802e842b 0x72446b421f8666 0x1fec1e9422989fa) (w 0x235c11480570afa 0x9d605d8146848b 0x1fe2143c5330bd5 0x6260c1818918d2))) (q (q (w 0xfbc071826707f1 0x166c482840d0c5a 0x2c94092429d8002 0xa5c4c3813a824b) (w 0xb664968a5e852f 0x2d20d9c5470365 0xb3408442dd859a 0xdec3c942e18faa)) (q (w 0x1f5407a859b0c5a 0x20e408887b5022e 0xa340df41179382 0xb34427892105ba) (w 0xbde08b84b685bb 0xf1c482430388ae 0x31c189c7310b7e 0x227c0b288850f26)))) (q (q (q (w 0x84c0d48622862b 0x406b87490536 0xc7629388b08427 0x22143c9815b0265) (w 0x6941ba831c8267 0x16e414d83e509ea 0x50c39186290666 0x10bc06b83ed1202)) (q (w 0xc243ea8453110a 0x45c50a8503116e 0xe3c198806d0606 0xc04427431d889a) (w 0xc1441c831f849e 0x12e4181805f063a 0xc7425c4321822e 0xc7c181431d822e))) (q (q (w 0x4ca036c06d063a 0x1d43b78321085e 0xc1441c80d700da 0x114c44283090faa) (w 0xb82036c2f70066 0x13d445b4133951e 0x1dbc032833c85c3 0x93c43a894502fa)) (q (w 0x20e43c981331072 0x213c03681171382 0x4ce3ea83030336 0x4cc3ea831510e9) (w 0x114c17b413380da 0x2212099c3070266 0x4cc4f185bb1452 0xc0c0cd884f022e)))))))) (q (q (q (q (q (q (q (w 0x4ce4288884822f 0x1c2c3a6842f0151 0x159c44288bd0236 0x56c362876f10a2) (w 0x66c42780b30b36 0x1a143ea81171126 0x11b42e2411b8f26 0x9842788a77089e)) (q (w 0x268a17bc11b1072 0xc0e4288885018e 0xc0c3b780650331 0xbdc43a82ff109e) (w 0x1f540ae81171126 0x1e4c08d88390d0a 0xbde17281088237 0x213c1ad85730211))) (q (q (w 0x270441c82ab0336 0x45c08d81510f26 0x1f5208dc6850faa 0x25e443a430387b2) (w 0x56c53484f1080e 0x1dbc4e088390c12 0xc1e34287d50f26 0x29dc07a80b90251)) (q (w 0x24742788b93080e 0x25c03286cb10ea 0x56c183888502e6 0x45c449800b0ede) (w 0x1f5430487930236 0x2e64e088390d0a 0x1a143ea860901d5 0x224c08d89c11072)))) (q (q (q (w 0x2e605c8133022e 0x213c1ad824f052d 0x1e4c155819b0253 0x20e430480b902a2) (w 0x1a143ea811b1382 0x182449040b9822e 0x2e945aa411b9072 0x270408d41338706)) (q (w 0x45c3ea8c4f02a6 0x25ea05cc6850172 0x46e2a789710a3a 0x54e22a82610cb9) (w 0x3740a9844700dd 0x1be05c826108aa 0x1cd42f883650429 0x22a445e82b90bde))) (q (q (w 0x1b74274864511c6 0x59444281270c82 0x2f2c08d82a281bb 0x19743b28971015a) (w 0xbfc42786cd01ba 0x221409386410d16 0x9840b2879300de 0x1a143ea81171126)) (q (w 0xb52037c0b9113e 0x213c16888e70486 0x17540528b8b05ca 0x25fc321867f123e) (w 0x190436e84e90c8a 0x2b6442889f0e5a 0x17bc274826f0429 0x19041b188e30dba))))) (q (q (q (q (w 0x2bc44038ae30c8a 0x1cac0b280d70e5a 0x37645e88391152 0x13a413783670429) (w 0x238c36e85ef0be2 0x201c14b86450c82 0x184202411b8276 0x1a6c13386bb01c6)) (q (w 0x49e00084bf07f2 0x227c45e88130235 0x22a408b88930172 0x1bc41c86850faa) (w 0x1bc45e883909ae 0x227c34287d504aa 0xbdc05240b98172 0x20e405c81538f26))) (q (q (w 0x1be34287d500de 0xa05cc0010c39 0x431140038002 0x5ce000862482b7) (w 0x19b210ac0010991 0x435042558002 0x9be000865284c3 0x186a151c0010c2d)) (q (w 0x435c42d58002 0x99e000826685ef 0x23ba0e0c0010381 0x403842ff8002) (w 0xc1e000835e80e3 0x262184c0010951 0x402840998002 0xc5600083a280a3)))) (q (q (q (w 0x273218ec0010c69 0x4043431f8002 0x18e0008062810f 0xfe20f3c00103cd) (w 0x44e743218002 0x600080f08647 0xca072c00b01c9 0x2b4422a86ab00f6)) (q (w 0x1ec35540f1828e 0x23f4054871a864b 0xb1616287408153 0x3ea016c3010059) (w 0x56439e40fb8262 0xcae07c848482b3 0x20c51e81bd0c01 0x44c18084b3088a))) (q (q (w 0xe7452f89c100a6 0xe7425c807b000a 0x29dc23484b2837b 0xc061ce807b07c6) (w 0xcbe06b893b0e59 0x88c15e89830f99 0x1d1c19984b3085e 0xe7403d83e307d2)) (q (w 0x44c08c833501ea 0x27040de802f0602 0x1ee019839d0972 0x64403d8c2f1915) (w 0x2c5208cc7bd00f6 0x13c2bd419d833a 0x24ba027c4090af2 0x1c2c38d859b0b5e)))))) (q (q (q (q (q (w 0x28a0dec2af0196 0x17ba051c3630762 0x1e0215ec2ad17e6 0xe1c611430182ba) (w 0x2dc124827a867b 0x193417382b30b9e 0x6ac32d82d504de 0xa8c05f8792816f)) (q (w 0x22a442782e70c3e 0x10416840bf9002 0xa344904249859e 0xb04145426f837e) (w 0xff427a82e9121a 0x13541d3874f1202 0x9ee40088a9116e 0xa3615580c50251))) (q (q (w 0x193a168c1470e81 0x6641748341807a 0xaa412781bf083a 0xa343c94343854e) (w 0x79428c8308851b 0x10740cc868b0cf6 0x22c413d82df117e 0xd3e45b88011152)) (q (w 0x13b400a81050001 0x3cc09d891b09d2 0x57c31d862d129a 0xa8c30f4001818a) (w 0x30c41cd8118802b 0x4ee0b287c281e7 0x57e19d84670b35 0x20e20f7c1ef0741)))) (q (q (q (w 0x31414b435d965a 0x1e14157c2af06bf 0xda601e831c86cb 0x21e4415824f06c9) (w 0xabe12782ae86cb 0xdbe51f893f03ed 0x178a1bac0b30f09 0xdd4420438785f2)) (q (w 0xf441d6894a86eb 0xe4e2cd86b507d6 0x97a11fc23f18c5 0xc5a12fc13d00d2) (w 0x9de2e982b104ee 0x248409e812704bd 0x18b41f583ef07ea 0x8ca093c59b0daa))) (q (q (w 0x19ac17382e90386 0x211a12fc1f709aa 0x21440b8413b8276 0xac63428689066a) (w 0x44622981110969 0x1f0a1cccaa10661 0x276a0abc7a302ae 0x187a1cec99f061e)) (q (w 0x1d401943a1845e 0x312c0b087288747 0x1e143088792875b 0x1fea1e6c2b113ba) (w 0xd5c2d643cf8afa 0x268a002c0051852 0x1a417b4357853a 0x2414267849a87a7))))) (q (q (q (q (w 0x17fc17281f687ab 0x23cc37285c90d26 0x6c13143d989da 0xc9c1c543df8032) (w 0x104021827c864f 0xe2e3df80328083 0x2621f0c097112d 0x18f404c43eb8076)) (q (w 0x1b940818693123a 0x4921fcc4ed100e 0x238c4c9440789fa 0x236408386450236) (w 0x25fc15e847a8237 0x75a15ec8e30c52 0xd8c00d803b0762 0x2484398840d0d8a))) (q (q (w 0x248c445859b0b7e 0x75e07587f1111a 0x241443787e90145 0xec00d8313081a) (w 0x1b1423d89210e62 0x1a2c1f5401b8b36 0x1cc44e4863b0c5a 0x20bc2cd82df1242)) (q (w 0x11f2051c7f1111a 0xef4362886d0036 0xc4c44d401b8b36 0x26200dc01b10e2) (w 0x18f41558aad020a 0x1f8c4248693123a 0x25c63e86cb104e 0x1a2c04c4105818e)))) (q (q (q (w 0x25bc081863b0c5a 0x93c5e482970cf2 0x223441788450556 0x26606381050fe2) (w 0xd8c08a866f0641 0x103448286c5014e 0xaac16d40a78b36 0x6c5e385be820b)) (q (w 0x4f4021815e822b 0xfbc3eb86f500ce 0x24744bf86b306d6 0x1d3c206890501aa) (w 0xcec1de88bf1202 0x57e0ad865e8087 0x10dc4224321835a 0x23ac445436b849e))) (q (q (w 0x2a1c3ad813c87d7 0x166c36a862d12ca 0x65e186819687df 0xba40e6440b9792) (w 0x3540ad82a3032a 0x1a4c48e860f027e 0x170407f81030dca 0x137c3ae83f70e3a)) (q (w 0xfde41587df1066 0xf864bf82bd07c1 0xf8444b868d02a9 0xb1616280d718fa) (w 0x1b6a1f0cb2515ad 0x104629685f111fe 0xa21bfc53f06fd 0x35c189402981ae))))))) (q (w 0x35c20580508627 0x226443688471062 0x19ec1f6867f0fea 0x24c3ea441b917e) (w 0x212c7d90e52 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,8701401337294232373236341236031513),(1,1805962143481282566),(2,70730683825116388485349511),(4,8120631328),(6,75264155630656302309892268),(7,16174653495),(8,810742502202146832),(10,247603725516224686323537100806),(13,69521499696975553566597142),(15,8080196385067437056042),(17,12214755382),(18,986406525491798130),(19,102265050841121),(20,93695994163116321102151711),(21,69823804979453883109982376),(22,132505044115601),(23,14362787926),(24,93702598165047054264844328),(25,174),(26,16711647413),(27,71032915262005098922950770),(32,58830448975883),(33,2332732150294759437663192710643743),(34,16711041085),(35,8596691698436079353873),(37,1080987069697146934),(38,70730425516595134570651674),(39,1085496716705767610),(40,247611886318976968973818789919),(42,986406528108871734),(43,1058472921126355058),(44,72544183266517527542603921),(45,136905372737696),(46,123709286514833),(49,963203790936997240536834424849),(54,1080984320984899696),(55,1080944732324888602),(56,277331515976455218006417620998),(57,936862535436583047),(59,12214255649),(60,15101255704),(61,14698537099),(62,56221766033153742198685836),(64,103367400792108542871592982),(65,1067469673812541582),(66,1085496718316396658),(67,435578046205519662110949182453532078579718),(68,136351656149024),(69,123707272880182),(70,63228495937586),(71,2031673),(72,134698295500903),(73,544997683828817952),(74,343),(75,1540294300586926102),(76,539798078894170684730969939993),(77,1630361895557636173),(81,65893172189181681028243478),(82,16711647346),(83,284757040333823350210137014304),(84,7748177509188844838934),(85,9150404802557564420126),(86,338961118836927814842548535442753462722586),(87,136905372819570),(88,8338914727845095194738),(89,3357573164031870754841),(90,4026990624),(91,38091735754146744303198525659444054403482143244294),(92,1787947744971800582),(95,39880612679050762345827399152898752518),(96,792356586808438597562869219360),(100,12765561280206010277919),(109,9187496480433126162546),(110,41210936098281901279164774912171958298),(111,8080493622092751953943),(112,986400482003206258),(113,10551947481160811274251),(114,819742003734601862),(115,4746623645332425819207001845456928),(116,12987016787981905813536),(117,63228026216470),(118,8670987648569691291822),(119,13872496542763753201720),(120,594281042256097556076757401712),(121,129207314809039),(125,981886983817388059),(126,65893320177534707198853134),(128,856757880895007686586643243027),(130,1121458985216958489),(132,270246216292581401),(133,62129386946608),(134,72846488553454371031695569),(136,986406529451401363),(138,69521499697014589920378902),(139,131956093378672),(140,1058466322848497798),(141,20106885871129541728826450433118822422),(142,1117025214175502509),(143,15503794342),(144,8080583733674698309770),(146,1085496717980942542),(147,156546506101198065766588267816342144671770),(148,39881261899389527615064919489227513878),(149,891425031574052344718489354278),(150,8523364152535823220878),(151,132506251952273),(153,901329760518984575620118863948),(154,1085496717980950733),(156,14026547232),(157,1008908581716049953),(158,1288047087694594062),(159,1288047087694561294),(160,10551893411576601034759),(161,47834259308566),(162,71952335094390630085134960507564015639),(163,1040449725315334286),(164,199018785882147),(165,616567892931486964182477848774),(166,1121528813870399654),(167,1414162721943052317),(169,75264487221637980572868634),(170,11807001703885046210592),(171,837756402578964513),(172,53332421107741),(173,1823976541990764550),(175,1328580582980009990),(177,436899746691670033),(179,1008919576832491553),(180,123707273224246),(181,123155906789409),(182,1053965468711075873),(183,968387731083411591),(184,10604380193),(185,1841990940500246534),(186,7896026205547395506230),(187,1040455223410811022),(192,8892389116448459055219),(195,203417369329699),(196,1612415116274950179),(197,128657559011467),(198,1085496712611577990),(199,98416089710726),(200,124804368777350),(201,1008926173902356513),(202,14905419600110310195234),(203,777461105199692869254003482673),(204,409860003831472142),(205,187),(206,517972787999858726),(207,14362001441),(208,554663031953063580395096195127),(209,194621209362531),(213,1324087979945549830),(214,1324114368224616454),(216,1058472916629209118),(217,1121523315238051975),(218,1085497266796888209),(219,8264852966543253045274),(220,66528037625912),(221,62126165319697),(222,544998782669348889),(223,32989308665882),(224,14351832620417824284678),(227,129207314391179),(228,129207784661197),(230,960738189015586722443776229393),(232,1612345298024603689),(234,62476170258213150600646983293805625378),(235,554663031952743785780568383510),(237,15101034656),(238,981884780364947479),(239,1080987069697179706),(243,1193230081073897613502191620003070664092303370),(244,1342130966025822218),(245,1085496717980590253),(246,1058466322915647630),(247,1062978719373975691),(248,1121520566660677746),(249,70730646913613845308473515),(250,1053944578930204810),(251,1441218405239021600),(258,98967926169768),(259,1657439569421631592),(260,129207314800667),(261,544997683828809760),(262,1121528813870252205),(263,8523382166934332252302),(265,421969577030705656456758333513648002187274),(266,30226576990133590396829724),(267,71335294263840300300902575),(269,8486470661086043594866),(271,8523328116590299766815),(273,117659959279639),(276,129208120205426),(281,277328793864097631546246447120),(283,5839142934),(286,1121528809910419486),(287,1085494517749325969),(290,15772475506),(292,1414163272303001611),(298,1747451636638908488),(299,2312442301262406305528384630046738),(300,1013423729169260689),(301,767579045237236939775961128998),(302,99517816004722),(303,435612939698086789559169020407340656230416),(304,1837523629186318408),(305,517972787932479526),(306,134152633868434),(307,14351814606019314769930),(311,18136064266755552825303066),(312,96722109187342873920225336),(314,1040449725315268631),(315,112441907680863969712799769),(316,132507057684680),(317,4868357695575536308212293714706464),(318,58830449360938),(320,123616354679162591376637986),(321,1482931),(322,123708950954017),(323,1693419988130259017),(325,4126125166018348756271647798104106132606124066),(326,594277112176858300195044327455),(327,931042139757982528365619109949),(329,112443752355270242096021554),(330,8855491109851293827154),(331,16926990841650492131721238),(332,963857189796503582),(334,2028481148238765635681188743208983),(335,134156526633169),(336,32438948806682),(337,1751918947952836614),(343,299616248301339463385859964953),(344,1761313),(346,12765628834750780792858),(349,4746653355892999837050313785360439),(350,15532703508846111809558),(351,3209999211993493659677),(352,3449203),(353,1040449725517127703),(354,41210956511944584929612326592980451359),(358,1080966175620202557),(360,8523328109441327415382),(362,1769933346462318598),(363,32439351377949),(364,579425761895389517357620773002),(365,9186992006897391296537),(366,594267439663483196602566565914),(367,413),(368,8855491060922825105507),(369,72846304045475188767637681),(375,986406529921564786),(376,247606446115881701997610811420),(377,12683968544),(378,33801217517914162091059664019925704617703873200160),(379,15089702383366206349318),(383,36574212409954727766007840),(384,102258473967647),(385,131951999451169),(387,145657469609199642671983077534381105168402),(388,136122750940485778154724214206602305159174),(393,3579060206901634793503),(394,15053052125886106181711),(395,175925887434784),(396,1121528813870309583),(397,175925618933792),(398,23575307942155871548686342),(399,279804675603033005058632851490),(400,30829084315358019092299782),(401,279804675603064518161664852000),(402,72543186917134474973069424),(403,12175256455500754657290),(404,931005871798895180185370263648),(405,270248416054075421),(406,62126165327889),(407,26297162157928485549760538),(410,10604478497),(414,13355924648407215857675),(415,1116992771199328279),(416,32040223802813787805122575),(417,19109802622441665846501988808920391706),(418,12765628834200420999194),(421,132505782575305),(422,8892371093253655068786),(423,21925134060230659347520825251581982248843505516550),(424,86867257516055),(426,8080642292017880490119),(427,2028481148238765653707132259008543),(429,8855419042361449373723),(430,8855274924974552252467),(431,16926990841650492131721241),(432,16712040629),(434,5030547668012167736727966079770650),(436,23575640055607891937320966),(437,65893319875754501448589363),(438,1058466322848489614),(439,36574249064727902658232346),(440,1049465171377447046),(442,62266542308819273186017311),(443,12214255646),(444,15201202598604196544537),(445,10551785325185745502233),(447,9187564043225038971025),(450,1121458986961600529),(451,132504574402717),(453,136904701427881),(454,12175328513094859710474),(457,436892599731879950),(459,128657893703713),(460,968390482211733654),(462,4243016879569996300310),(463,85765732622364),(464,117269973917168241633230882),(465,13892722831),(466,70730241085246973819846771),(467,4026925088),(468,32438814507037),(469,1630361895557537869),(470,9150404802563201769505),(471,1639371844329496620),(473,269902968788146322503121567778),(475,126450682765367),(478,56630687948822),(479,1085482420772519966),(481,16711868620),(484,129207717552343),(486,72543814286609954158092312),(487,136904969920626),(488,1504246261309063182),(489,123615579906890551015989263),(490,8892123343589384585248),(491,1441184320109928477),(492,4464548958985790087200),(494,1053962723623813234),(495,517972787932028935),(496,8892389084009711517726),(501,8265123232001669980187),(502,416),(503,1282437144757820672137991676139454007936696326),(504,103371201177208933120139334),(505,1116994974383554617),(507,280422913200723994464937966074979424665631),(508,16617317539131242631017347138132844566),(509,15200626076826045120544),(510,3758489632),(515,8892389116448660373618),(517,6369444173131509922946491580030998),(518,6510313504),(520,70424393622564383637299238),(524,132506252435616),(525,37222562518924701667596430007632920607),(526,517946396431958042),(527,132506252378321),(528,16712007861),(529,36574249186331140179812377),(530,74962256073004389526405150),(534,1121523315976560841),(536,136903896260722),(540,277330306866190676790396420130),(543,12470404365078758055954),(544,12470512451469814947858),(545,16175161545),(548,136355616759923),(549,1058466323251191922),(552,120410953375858),(556,8338910223695174844530),(558,15032655896),(568,503637843795665278203456558679590902759458),(570,113257818472505),(572,188022327492678),(577,9187564043226314358990),(578,32989308600346),(582,120407060537458),(589,8121024568),(590,8634112156672665083962),(593,1058470171138973835),(594,136905372598477),(597,122105197404644304371384354),(598,1558296054712582170),(599,1558295504352788506),(605,16175161405),(606,16644489273),(614,436899193714614294),(616,12987052816778052313120),(617,8855256863844382195744),(618,66524144861216),(620,1017933926738837618),(622,15032655903),(623,7600878292668978028559),(625,15772434605),(626,1040445322906624081),(627,124256962101362),(628,193520556802080),(629,12986944727088460570656),(630,193520556703776),(635,194620672491619),(636,10884029392041627942946),(637,1053921485226065969),(638,129208120270962),(639,15705358563),(640,15436898419),(641,15705333875),(650,1121528813870227632),(652,792375319070627035314632597536),(655,132505379897520),(656,1121523864255914168),(657,7505070978810781986970028349177906),(661,1035951070201561121),(667,8634112177563386011744),(670,1121525515335155826),(672,8634112154473641828406),(674,1121523315976626377),(676,120406858719254),(677,136905372598441),(681,15772262588),(683,950361788171845811),(691,136904298438801),(692,9150512881256066441231),(703,136355617005683),(712,1657386792527921232),(713,1657386792527921200),(714,1657386792527724592),(715,1657386792259289136),(716,916146359274931756155043266610),(717,428),(718,8855148803290304872478),(723,1058466323318284403),(724,409868250168680467),(734,14295728242),(736,1585333595798110240),(737,1630431714076123171),(738,134154512908402),(739,124258908258418),(746,16712114290),(747,136905641074802),(748,9187564043223428407410),(749,16443416690),(750,918844286690459762),(751,1121528813870391469),(754,9663946783),(758,1693419988130267192),(761,8855419053355559501905),(764,136351186878518),(771,927828394321231905),(772,123698749366295),(774,963870379506655255),(775,1441218403963764753),(776,62128917176352),(778,819742001720664094),(783,14315123789751604543522),(784,132506923434160),(787,15089887040847405711394),(788,3449143),(790,3514655),(791,3547451),(792,69823804902845401987997718),(795,936862535235526801),(804,1117015865104793657),(805,968387732626915470),(806,14499591230488700059682),(807,32040223802813787805122570),(808,14794739135668052885538),(812,3186983),(814,136903291977842),(816,1751932143837470730),(817,74962256073004392680521758),(819,8855364996965891448886),(820,968387729405624455),(821,1396182408629731366),(824,120410617798861),(826,188030649032774),(827,1085495068646301872),(829,3547447),(831,3416379),(832,72846082441320582454108183),(834,159),(835,247606446115877198397983440924),(836,15033679905),(839,1085494517279613073),(841,3547457),(842,3219787),(843,8523382168583599734931),(846,3285353),(850,1103505618462048371),(852,128649974456375),(853,1080944184179867760),(858,3514703),(864,1712316),(865,128649974259743),(866,3514711),(867,120410818887794),(868,47833453879327),(872,136904365981810),(873,131957100552306),(874,3514715),(875,132505379938449),(877,11437499272096421175334),(879,132504909906065),(881,1116972981198831736),(887,16174915772),(888,3449191),(889,1085497266528444559),(893,120410952908914),(897,3416427),(898,1008854148978057239),(900,136351924568121),(903,8043708259925788049435),(904,104576031409769848825667615),(906,130307833077937),(908,132506923376816),(909,30790016974870),(911,9187564036628237844594),(912,1117021357562339383),(913,3416435),(914,67707889516604968001077280),(916,1116992773749678110),(917,1117024661197946937),(918,10551929453568162258970),(920,17594266599438),(925,12765561280205473407007),(927,94906506713487256041439262),(928,14362820694),(930,1044962122311327951),(932,11437373169657520209951),(933,36574175471427284195606553),(936,111829881547431942942285874),(937,9150666047629634240544),(946,16711524466),(950,8855148803290573307934),(952,65894058065325255209631776),(958,3579060207452397240342),(970,3579028655864109285390),(974,10552181678238582693913),(980,123157785034785),(987,12147990642),(990,14698496147),(1003,1540287703248683087),(1005,16376045725),(1008,819735405792378934),(1013,927840490828922958),(1015,1040455773166362759),(1017,981883686357368922),(1019,8338874179505261527154),(1021,16712040562),(1023,16376537293),(1026,1085491219147350155),(1027,3579028655864109285398),(1031,1044962122311000233),(1039,8855274878243026100282),(1040,1117015863494377505),(1041,2176968032515577339926),(1042,16643981342),(1046,16175161532),(1057,132505379864764),(1064,123709487816849),(1076,96723216208173269390852128),(1083,129207314800844),(1085,8043744286519219970071),(1086,927827290380279867),(1087,1666451723256750181),(1088,4665484102188652763256395961466894),(1089,792729753094307879),(1092,8043618185727237677083),(1098,1085496718316134569),(1104,59485062437019639940397353020015870024),(1109,7505070978810781734718419558088734),(1113,3579082731498653351962),(1117,85770027606044),(1119,432),(1120,1639370194860736556),(1121,1072108970797892674968132771862),(1123,13892706439),(1124,196819561537571),(1126,17044175241230),(1127,1855549573440340000),(1129,136355281272947),(1130,9150621011627119288416),(1132,10551947470165694996502),(1133,708176663915671796788658708502),(1135,932357836364963985),(1136,1585329197751205905),(1139,1540278906819895327),(1140,10551803340134145040406),(1144,28723388447),(1146,193520556703775),(1147,132506252402848),(1148,8486484160886587252763),(1150,8121122872),(1152,420),(1153,123708950945937),(1154,6510215200),(1155,7302553858654636807934968194465862),(1156,911196412728069753011326812190),(1157,1085494518957662409),(1159,7018293135022669957784852675117087),(1160,74962293209726507833467080),(1161,124259244089458),(1163,109412029908202684592807978),(1166,3547423),(1168,17594266632214),(1170,32989040082969),(1171,136350046027809),(1172,10551947470165694996494),(1173,10551974509357457203214),(1176,10551893412126692425745),(1177,63779392733266),(1178,114363102478471),(1179,1013423728900579470),(1180,16376488141),(1182,10551929453568162258958),(1184,614091105900292572029103235270),(1185,1121528813870309552),(1188,132506923581642),(1189,53332488618016),(1190,3514721),(1192,9187564043223227007144),(1194,321),(1195,8120434713),(1198,7505387888133931411227947395670043),(1199,16644931699),(1200,66526963695648),(1201,120410416455834),(1202,436899196801646618),(1207,3383607),(1208,136904365719666),(1210,2629943),(1212,355801964828868625),(1213,136904768422002),(1214,1013430326910402720),(1220,16376275149),(1222,1121528813870252237),(1223,986405980031524979),(1225,25233924197),(1226,3416411),(1228,1441182120080048145),(1229,931005871798895159290219675704),(1230,8892371089404894494864),(1231,517946946456313882),(1233,409860003831472150),(1234,53330273763357),(1235,1085494517078286505),(1237,8043744285425212391538),(1239,986406529585987784),(1240,1441184320109936669),(1241,102258474164279),(1242,1035930179346415677),(1243,517973337956999210),(1244,13208413754460270542886),(1245,70730646787462470421659686),(1247,136904298848416),(1248,183),(1249,8633787858466026315806),(1250,108203325485551235583762470),(1251,113812741693455),(1252,119852807692343),(1253,132505111175335),(1257,8855446075509857976462),(1258,8265123232005696733216),(1259,15772237997),(1260,8855446074959296151584),(1261,517946396499173398),(1262,123157516910649),(1263,8634058125027579117706),(1266,945853786403782712),(1267,986406530055766216),(1268,1585329197751197713),(1269,968387732895285383),(1271,1116992773615460380),(1277,16643465271),(1281,132505379938511),(1284,1058466322848465038),(1288,132506923581610),(1289,86445058993852977741291542),(1290,129207314800794),(1293,1998909),(1295,16376537323),(1297,1121528813870391501),(1302,10551803340134145040398),(1306,1540213),(1310,1933493),(1311,11585073225236054728730),(1314,1040455773166624934),(1320,1121528814205796553),(1323,1950076232918024206),(1326,129207784546474),(1330,1085485721589465289),(1332,15101255884),(1333,851282596235452572),(1336,16711950540),(1341,1504317179809054790),(1343,7600896314770914394139),(1344,15101141152),(1346,1933525),(1348,1085462078800461854),(1349,16174686377),(1351,8855274911783164182555),(1352,1008923428546789520),(1354,117661570228358),(1357,129207314784410),(1361,13577312604388730871887),(1369,837768498281513018),(1370,1999021),(1371,1053962723422486732),(1373,7505387856700126030729720984199195),(1375,1121528813870252208),(1380,837701420219359255),(1384,1040449725517127830),(1390,129207784562893),(1393,26296202859679909463449626),(1396,9150670554528199868616),(1397,8892375602350840471697),(1399,8265123232005697019962),(1401,13577348635934797389872),(1402,132506923630768),(1403,30225285546889652440727562),(1407,1085497817022742734),(1413,837765741850910743),(1414,53330340937759),(1416,13208413754460270772294),(1419,1765440743427858438),(1421,1040455772629491847),(1425,129207314825421),(1428,1121528264315805900),(1429,134152902312092),(1432,284753715308032908034016804895),(1442,1121523315976298665),(1446,120410281820299),(1449,8634058125577939419334),(1451,14698496027),(1452,134156526633164),(1457,16174653597),(1460,123708816728209),(1465,86865244250142),(1468,14697521179),(1470,132506252337312),(1480,124806650757288),(1482,136905037021384),(1484,134156593750204),(1486,98967590600871),(1491,1044962120432017577),(1493,1121528264315732168),(1494,15839436988),(1503,1040445326933483655),(1505,1085496717980852429),(1508,11437499272096421175318),(1511,98967590625448),(1514,130306826453197),(1517,15034138829),(1521,8265123242997524987979),(1526,15089945614031377539106),(1527,13208413748962376736809),(1530,1035883993079472151),(1533,11437373169657520111647),(1540,16175161548),(1541,103915124400186),(1542,86441553801713007995387935),(1546,126454441230369),(1552,8670956117324985655441),(1557,252569993078367505851036745734),(1561,9187527987483609186358),(1562,1121530463808970936),(1565,129206509478058),(1571,792729752825872427),(1578,792729752825061391),(1585,1085494517749383337),(1587,1693419987324903479),(1589,1117005969499996217),(1590,12765628834200420605963),(1597,1085496717980680366),(1598,34759975013187609233186838),(1601,9150666051479267893455),(1603,1040449725651345550),(1604,596757829619378413292138127536),(1617,16644497528),(1631,113254932422687)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2404126 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20aa213c0d718f9 0x20cc06b87df0086 0x1844458404381ae 0x10c08a442990e2) (w 0x4540218428888b 0x29e05388308087 0x21fc05380d701d5 0x29e01783ed0e46)) (q (w 0x21ec41881590f41 0x3ec3a0892101ae 0x225c15682be822b 0x20f215fc82f0f56) (w 0x10a641a883305fe 0x20f20dac23b0369 0xfde3a0882707ee 0xc206fc0d701bd))) (q (q (w 0x264c456444789f2 0x1e840ac882e889b 0x252c1e284ac82b3 0x1ebc12f87b8878b) (w 0x2bbc261824f0f36 0x22fc33d8693078a 0x1eac175836e889f 0x5642278845112e)) (q (w 0x4f449883050182 0xcc4ca862d0d26 0x16241f6859b117e 0x113e07d813102d6) (w 0x1eca0acc1591061 0x12fc26184410e22 0xc1e286bd15de 0x170c09e80e30182)))) (q (q (q (w 0x2654381862d0d26 0x22fc06b80d3019a 0x5ac49083ed0b36 0xe0ac80fb0262) (w 0x1eac34982eb03ed 0xc45f8845112e 0x4c40b58159048a 0xf52001c9c1089e)) (q (w 0x214c1fe8159844e 0x5ae1f5810707e6 0x22545b18a3d1721 0x209a1eac577024a) (w 0x20f2227c849053a 0x229a22ac8ad053a 0x115e38685050266 0x13ac0118267053a))) (q (q (w 0x166c31680e3129a 0x97a22dc5c31242 0x211c4518831049e 0xf542e1845b1132) (w 0xf042c4816b1262 0x166c31683ed0e06 0xc1445f867b0d26 0x7fc0ea445b8006)) (q (w 0x14415684d103ee 0x222c4228897105e 0xc1422d87f1111a 0x166c4a685890a1a) (w 0xb7c39b88bf0d26 0x1c441ea816c88b7 0x67c0c9813b086e 0xc1e0845b0562))))) (q (q (q (q (w 0xcc09883ed132a 0xf5622788468007 0x9541c185a90545 0x18b40718833106e) (w 0x99c22b444f8b36 0x12fc268844f06ae 0x253427583c508aa 0x1a449080e30b86)) (q (w 0xf162cd862d027a 0x1a3c17285bd1085 0x228c418876903ee 0x248449883d5078a) (w 0x26542c4830502d6 0x22fc349859b0c5a 0x101c1f687030b86 0x137401983c10006))) (q (q (w 0x135415681588007 0x225c4e0882f02d7 0xc44581310326 0x101e18288268007) (w 0x21443a0444f82aa 0x25e404b875f08ab 0x182450944578c12 0x18b4182882708ae)) (q (w 0xc019859b0d8a 0x116e304802288af 0xc4d18033060a 0x4bc2f2445788ae) (w 0xc22b812f82a2 0x1b7c51e8a6a88af 0x29a44ce858110a2 0xc14244834d09de)))) (q (q (q (w 0x176c28f446791ee 0x89c17286ef0bfe 0xc1441384d503ee 0xcc42988bf0d26) (w 0x12f41eb445788ae 0x11be0b4846d8f42 0x268c01983050c12 0xc45f869308ae)) (q (w 0x1e22001c003025e 0x774411445782ba 0xcc182882f055a 0xc422889708ae) (w 0x9d602f82748007 0xba40e181e50611 0x135420e86db01a6 0x31ac4d1819906de))) (q (q (w 0x1c3c43c88731056 0x4c443787e91082 0x6da22bc8bf0cf6 0xfa40dbc90507d6) (w 0x29c17180231912 0xb8e281850d0262 0x22c10f844916a5 0x15fc22b82e30826)) (q (w 0x662171c0031382 0x18c213ac9a304ea 0x209c42983531592 0x26604c878088ef) (w 0x73430782e90955 0x2e4223dc2a302b6 0x1d0223ecb630f6e 0xb9406b85bd069a)))))) (q (q (q (q (q (w 0x20ac63580b51046 0xc42082e31382 0x11fe2a18ba6869b 0x12065b187b71565) (w 0x22cc266842f0585 0x120407d8aef0f46 0xd4c233884708fe 0x17742c08a3c8587)) (q (w 0x269c00784771722 0xb0c185882707e6 0xb8c09883530696 0xfa41ec42c3869a) (w 0x8e433b85a5108e 0x209c42984810a86 0x119e0bf8b7c87b3 0xfcc01683d90342))) (q (q (w 0xb0c4e0830b104e 0x6861a682e30262 0x1b042ee82111509 0x3222108c4091406) (w 0x269c10883e5043a 0x2161a9834b010a 0x26ac0c6825d09cd 0x22540f584a31636)) (q (w 0x1bca0c6c08509fa 0x7ae5a983e50b02 0x452108c23918c5 0xc2c042802d08ce) (w 0xb8c1a681311382 0xe1c5b189aa843b 0x7ac1a48211043a 0x4c4185818d010a)))) (q (q (q (w 0x7ae171834d1382 0x1a0c2e286c50ce9 0x124169800b00fa 0x8940f081f500a6) (w 0x6bc4d3833307b6 0x17ec4d582e50e2a 0x4541c38b630b7a 0x104c2078a030bb6)) (q (w 0x1d040d0810703d6 0x4c4185818d010a 0x2e171834d1382 0x268a024c1090f09) (w 0xde43c4405381ae 0x21ac0c082c480fb 0x270441788450006 0x69420841158016))) (q (q (w 0x7520c0ca450e8a 0x222c63385c106ce 0x63644b82ad0fe2 0xba40c6841300f9) (w 0x1a2c39b81f70636 0x1d2433c896f129a 0x45428181810e82 0xc43585890a1a)) (q (w 0x20bc1278897055a 0x1f600588451382 0xccc1f4877d1115 0x269c11c8c630cee) (w 0xafc3db87f30a86 0xc2c042874110f6 0xc4358131001e 0x2c4e0882f108a))))) (q (q (q (q (w 0x2df4344400b80fa 0x4c40018cbf02a2 0x184444540038016 0x1f643588930017) (w 0xf411782670c3d 0x6644d182e905ce 0x93c0df82a100a2 0x22b4404883d117a)) (q (w 0xa3441c4085820e 0x18440c6c003022b 0x27044ec810706ca 0x8bc18441a18006) (w 0x34c0cc84d500ce 0x93c1b7829705d2 0x1fd444c88a3113e 0x68443688310c92))) (q (q (w 0x270400189d9020e 0x76a03ec00300fa 0x115450941a182fa 0x1b143af8609012e) (w 0x213c2cd81bb0c5a 0x268a04bc82707e6 0x1f44e0809708b6 0x7745e4407d8006)) (q (w 0x19ec4e0882f055a 0x1f44228897117e 0x25e20188ce80fb 0x6be3b981a10f71) (w 0x211a0c6c9c10319 0x75642983f30126 0xf0428680a704ea 0x29e0c689c100fa)))) (q (q (q (w 0x224c445820b105d 0x270400180a7112e 0xcbc48180fa814f 0x5dc1998741086e) (w 0x1d7c20a807507ca 0x209c1f980330376 0x1f44e080a7031a 0x1d04606808a831b)) (q (w 0x66448e805f02ee 0x270403e818d117e 0x6ec449418d814e 0xccc211878883b7) (w 0x1d40bb89370e82 0xab401981db0ece 0x6344228897105e 0xc03e89c1014e))) (q (q (w 0x29e098892680fb 0x5743c081070739 0x636158819f01ae 0x211444b82ad13b5) (w 0x270403b80d7031a 0x1f603e82b1033e 0x17c06b81770e81 0x20e20c6c1991346)) (q (w 0x227c4e081db86ae 0x22a4400884f10ea 0x20e20f5c0031126 0x7ac4e089a30c12) (w 0x7ae001884f1126 0xe82108c611108d 0xff413382e905ce 0x22643248831016a))))))) (q (q (q (q (q (q (w 0x268c03386110fea 0x7ac4e082110332 0x87663580928423 0x2704108887910da) (w 0x2c435421183d6 0x1d9a005c1eb0422 0x34c0af42118342 0x16a412b871b0062)) (q (w 0x7dc1c1822b045e 0x209c1f9884d09aa 0x19ec349884910a6 0x170c45f891d01c6) (w 0x20da018c3ed0e06 0x35c237415f8c12 0x11840b986bf0882 0xe0c38882b50b52))) (q (q (w 0x6644d1806902be 0x38c2e18031020e 0x1b5445f891d0d26 0xc61f687030b36) (w 0x6ec13882e50421 0x225c41782ad03ee 0x270445f86930262 0x1dc20afc00b03d6)) (q (w 0x15c4e0815f0062 0x143409881eb0016 0x39416c400b80fa 0x1603a8005028e) (w 0x912018c1d5109d 0x24c41840e580fa 0x1d0412b874882bf 0x1d41be81770b52)))) (q (q (q (w 0x8ac117875f04b2 0x2d40dd80330cf6 0x213c0ea88bf09aa 0x1f8c429882707e6) (w 0x2c03e80031092 0x1fc07841eb9382 0x1408d89d30176 0x227c45e813106a6)) (q (w 0x1d02078c0331072 0x227c39580f101ba 0x2704005807d0006 0x3760f5810701ca) (w 0x17c05d80d705a1 0x3c641e81991346 0xcc00281bb0ed1 0x4c41a984bd0126))) (q (q (w 0x9841408306800b 0x259425f83ff019e 0x20dc20689051346 0xacc15b88330fbe) (w 0x46e08382ad0c92 0x1d0408d805302bd 0x2c06e80f1000a 0x160f580e51382)) (q (w 0x662029c07f0649 0xc1a06ec17700be 0x1e844d182eb019e 0x20cc3ef8169106e) (w 0x41c15682b3056e 0x5a416b87a08237 0x1d0408d818d02ef 0x7ac00280f101ba))))) (q (q (q (q (w 0x164e0800b01ca 0x21ec3b38075028d 0x208c0dd80330176 0x225c449882f055a) (w 0x2c4e08005108a 0x2e18080058006 0x11640d28007006d 0x1c6c33d824317f6)) (q (w 0x15c27e8649117e 0x67c03b80d700fa 0x26a01bc0050562 0x1ba436c84cb0346) (w 0x19c0ad817308c2 0x40446681410e22 0xfac3fa816d009a 0xcd409181670276))) (q (q (w 0x24740cf807701ae 0x166c36a86c5117e 0xac409883ed0e06 0x10bc12189e480af) (w 0xeb42b487110e36 0x166c36a81310c0e 0x1dc06b8107119a 0x17203ac2b1033e)) (q (w 0x89c62340dd8da6 0x1b0c06e807481e3 0x54428680570016 0x5944e0803700fa) (w 0x5743c48003000a 0x13cc2e3400b800a 0x7941c4842f04fa 0x166c36a831d18da)))) (q (q (q (w 0x90c1268bfb0032 0x233445f871b0cf6 0xfac3fa864902da 0x594098813b0326) (w 0x67c03b80d702c2 0x3742f240378562 0x3941e0803702a2 0x1f4002800b1382)) (q (w 0x11ac25b40038006 0x112438c8331143e 0x7a40ad8664800b 0x213c4e081d48017) (w 0x2d202bc57f006f 0x1c8c0cb847105ce 0xfb4115822f0c5e 0x22f41278051117e))) (q (q (w 0x1d64568809107a 0xbdc37584f70119 0x71c21786ab0026 0x4c407a8a8f096e) (w 0x4e08b88010aaa 0x20e400982af0f25 0x155403a800306ba 0x15fc4e086110a1a)) (q (w 0x11d4049401380ae 0x15fc009887910ea 0xb9c11784468027 0x7dc028807d85d2) (w 0x27044188649049e 0xb7c45f868b0cf6 0x1fd444c88a310da 0x15fc02b8013113e)))))) (q (q (q (q (q (w 0x184442740138a1a 0x19c034830880af 0x144398822b045e 0x4e0098244811b) (w 0xe6c0198bbf0231 0x39606b82bc81bb 0x4e00180dd0025 0x214a080c57711a5)) (q (w 0x4a03ac87900ea 0x2208cc0030792 0xab4411411b87e6 0x46c045814181ae) (w 0x143403a81190e82 0x4c2aa89c10afe 0x1d611480028027 0x4e00180dd0026))) (q (q (w 0x12f44ed408b8602 0x270403b80d70116 0x1d400982b1033e 0x11244f38ab68027) (w 0x4c00185031216 0x17fc172808880eb 0x112455b83a508d6 0x4c00189c100ea)) (q (w 0xb9c0e1844680eb 0x13540fb86db05d2 0x22a441c872b06ba 0x18a416f868b1002) (w 0x142455140899202 0x1844044408b8a0e 0x93c03e41198a1a 0x31ac4158b0d0636)))) (q (q (q (w 0x1a2c08c886f0fd2 0x224480862905be 0x1f40fb41198a1a 0x192426a824f00fb) (w 0x4643fa88991062 0x18a43a989d90112 0x270416f89010d16 0x4c4344850d00ea)) (q (w 0x23a4033826680eb 0x22610a8255145a 0x2c6c05d86970dc5 0x150c0d2802b0536) (w 0x20f403d8745148a 0x4660f182ce8057 0x64154830905d2 0x1cb449e87490206))) (q (q (w 0x18bc01587410052 0x22fc127862d0c52 0x270441e859b1202 0x22b440488531172) (w 0xae00985030006 0x126c0ff85cd0871 0x241426a81f711fa 0x1f8c423882707e6)) (q (w 0xab40c0415d8a1a 0x39401141658046 0x240428181650e82 0x22fc34989c102ba) (w 0x1d400985890056 0xccc21984788057 0xffc22683e5042a 0x241427483fb07d2))))) (q (q (q (q (w 0x1b1416f87370dba 0x3d42a4415d8b36 0x59e06b872d02cb 0x5b62cd862d107a) (w 0x117c18f89a502b9 0x1cdc226849f041e 0x1d741d1890505be 0x20e40af80970566)) (q (w 0xb7c48080e50fbe 0x1924127874881cb 0xc40b680e51062 0x1d0448086291382) (w 0x140c001802b1906 0x4c434480750026 0xbac13783d68057 0x1d616f868b01f2))) (q (q (w 0x114457f82ef0b45 0x202402880e5844e 0x3820aec879115a 0x15a4019868f0dbe) (w 0x1d04396893d01ea 0x144316822702ba 0x22b401580030b36 0x214c09888211012)) (q (w 0x1d4c43c89c1107a 0x11f2070c1311042 0x20f20aec30b134e 0x94272415f80ea) (w 0x123407a86e3100e 0x2b4405d807b096e 0x59c3a0402588a2 0x1ee42cd80250c5a)))) (q (q (q (w 0x270441e80e102be 0x4c441088531146 0x1362012c0030056 0x12340c5818f0322) (w 0x1b7c55b40e188a2 0x39607284d482bf 0x2c4070835902b9 0x396072805482bb)) (q (w 0xcc209fc0d3027d 0xfdc11d868f0dbe 0xf7400482ad0566 0x9400989c101ca) (w 0x4c418580030056 0x5743a040e59382 0x208c03a80d70f5a 0x39442388310c92))) (q (q (w 0xac00980030262 0x57601b80e59382 0xd6404980e105b9 0x2ec37d848701ea) (w 0x15415684511046 0x1d040a0804a8127 0xac001815d0126 0x4c07289c1004a)) (q (w 0x56c279833c8127 0x1c0c17381950162 0x8bc06980cd0e82 0x5041f680b50456) (w 0x192444f8051011a 0x1fd444c886d1062 0x394049889d108e 0x9401580130006)))))))) (q (q (q (q (q (q (q (w 0x2482049c4dd1382 0x2ec05440e182ca 0x15422882ad15a2 0x1d0411180e08153) (w 0xc01581310152 0x13744e08093004a 0xc2c11d815e804b 0x1cc41e989208057)) (q (w 0x34c06681728127 0xa7c27840938126 0x544054c4190d4a 0x576304808c81cb) (w 0x270408dc11b10a5 0x596304882282bf 0x1a2c236807513de 0x12f40b2416785be))) (q (q (w 0x940af816702d2 0x27418341659382 0x28418e416784d6 0x3940b240a18076) (w 0x3960018013004a 0x166c21786c511cd 0x39409786d312fa 0x544158819f00ee)) (q (w 0x2704001802502ca 0x243c42340038026 0x222a012c8451082 0x2704413404d809a) (w 0x20ac44483c481cb 0x3944e0882f1062 0x166c1f686d50e06 0x16240018501024a)))) (q (q (q (w 0x5b6175832a82cb 0xb9425b80f50909 0x40450f860108d6 0x31ec50881e1080e) (w 0x59400185010aee 0xadc16583068203 0xb942b68b0d136e 0x92c2e485ff0bf6)) (q (w 0x10bc2dc85b304a6 0x1f7c41b8541156e 0x20d44188833107a 0x240416080e51382) (w 0xc0b284490202 0x214c4aa815481cb 0x172400f410181ca 0x4940f08101143e))) (q (q (w 0x39400185011422 0x1eac3d78356803f 0x107403a887d030a 0x3ec01280c1147e) (w 0x1b5416f868b0512 0x9645f862f0b36 0x2fbc38d81f90d0d 0xf5426a81f7122e)) (q (w 0x21341f9884b093a 0x21243f1884110a6 0xb7c3458289108a 0xfb438189010de2) (w 0x9601281230006 0x166c36a81070789 0x58c1c980888183 0x97c26885cb00ca))))) (q (q (q (q (w 0x223444b888f0b32 0x1a2c14480c10fe2 0x166c31682df0dba 0x93c48082c10c52) (w 0x22622b886a80cb 0x2264451893104bd 0x22403283eb0fea 0x1a2c1448025049e)) (q (w 0x18a42cd862d05be 0xc1f687031202 0x196144811a804b 0x7dc39084f51169) (w 0x17242ff82e5016a 0x2adc21785b90b6e 0x240416082df0d16 0x942248065049e))) (q (q (w 0x162400180e5003e 0x14045e18c08803f 0x1352032c01f0006 0x270441383f302b2) (w 0x26ba060c853108e 0x16a403840e594ca 0x66400b827d0ab2 0x4e41f140719346)) (q (w 0x17c381807106fa 0x66427a83ed12ca 0x225c45a88b9020e 0x1c2080c5890006) (w 0x46e2ac873b076a 0x14cc0d5865904a9 0x117c13185130c1e 0x105c50183330ed2)))) (q (q (q (w 0xdf41c083e307ce 0x5c37887030236 0xfb436a869300be 0x22fc0cc89a31202) (w 0x2264451889b0b36 0x162429b888b113a 0xf8c1f489608237 0x2594381807106fa)) (q (w 0x150407e805f07da 0x27044178889106e 0xc098811b0202 0x304032801f0b12) (w 0x17c623803280e3 0x5ac080411b883a 0x3040388065003e 0xc24307831c8203))) (q (q (w 0x3340f181e50d16 0x268c20e82df07be 0x2264451889b0332 0x222c1f5889d0fea) (w 0xf0400180710202 0x1c60608065003e 0x1ab41998327120d 0xa8c05c83e70dee)) (q (w 0x354067805f007e 0x1d045ab8921027a 0xf042c4837d01ca 0x18b440488ad093e) (w 0x2e648086f10b36 0x78c2b682f51079 0x2e413e85591946 0xfb437882c10e06)))))) (q (q (q (q (q (w 0x22d445c84f51202 0x162400188ad1012 0x270441b40b98892 0x15642b6895e81cb) (w 0x39607289c10a82 0x24d43de89c10fc1 0x3941be890507d2 0xab400440e580f6)) (q (w 0xfb438180e50203 0x30403880b90006 0x2572072c01f00ca 0x220c019415981ea) (w 0x135436d81f5044e 0x27044188649001e 0x1c0c0ac813d00be 0xfb431686290582))) (q (q (w 0x14dc44e859b1202 0x1c403d80b901ca 0xc00f80650182 0x20f201bc037003f) (w 0xc1402540659382 0x21e2038c01f0066 0x187a042c897010a 0x1c3c1ad81c10116)) (q (w 0x315420e40b98262 0x740e180b9027a 0xb9c17481a50306 0x7dc33582271046) (w 0xcc04284d5055a 0x7c0388289049e 0x18b416f87170d16 0x1c648086290b36)))) (q (q (q (w 0x17340fc85190c9d 0x20c4194841d09aa 0x21b40718033060a 0x222c1f588991146) (w 0x1cdc345801f00e2 0x18a42cd862d05be 0xfba038c0031202 0xba40054085819e)) (q (w 0x10744cf80cd007a 0x66400b89c1107a 0x202444b88db020e 0x2e62cd862d0262) (w 0x16c42d782871141 0x1cec25782a1097e 0xb7c39b803f007a 0x2404378859b0daa))) (q (q (w 0x18cc34a838c8183 0x30418e806b0b52 0x259404b8017010a 0x20e429781991346) (w 0x20cc3ef882f1112 0x1ae00182df106a 0x41c0e0888d0c3d 0x21408d813c810b)) (q (w 0x6940c1801d0386 0x89c41182e705d2 0x135415681f70cd6 0x2e44e0806b049e) (w 0x166c31682df0d16 0x761e089010c52 0x1734115822f0681 0x20c419484d5083a))))) (q (q (q (q (w 0x228c44f81991382 0x7444583eb1132 0xc16f873700e2 0x7601b8555003e) (w 0x99c0e080670279 0x34c05a82e70c3e 0x2340cb822b045e 0xcc182883d00a2)) (q (w 0x214c40488ad10f2 0x18bc2cd862d117a 0x10742fc4037917e 0xe6c2b58b5703c2) (w 0x1404429803701da 0x1d2c3c040378aaa 0x213c425884107ea 0xc00f801d006e))) (q (q (w 0x1d7c1f48c2080d7 0xb7c38b80970b22 0x3b41cd85650ada 0x213c425852f00d6) (w 0x7c00e80370a02 0x40c05f406b8006 0xba406981a71262 0x7dc41186db04be)) (q (w 0x270441c872b06ba 0x21d440088a91162 0x166c31682df0d16 0x1c600189010c52) (w 0x8bc06982e71855 0x2340fb866b0456 0x1fe441a824f09aa 0xb7c3458871114a)))) (q (q (q (w 0x87205cc9010c52 0x1c401983050c22 0x1ac00f801d006e 0x19d43a040718006) (w 0x28244f584b30666 0x1ec03680530d56 0xc1407640c18736 0x82420e40cf8a02)) (q (w 0xfa407940e5906a 0x39429780f38b22 0x15b40f080c1019e 0x3b41cd85650ad6) (w 0x166c38b86c500e2 0xdc280806b05be 0x1ae001801f003a 0x2fb42b683150b21))) (q (q (w 0x17342e582e50c06 0xca426a81f70b92 0x21b401983051062 0x226c29788990fea) (w 0x7c44f801d006e 0xb7c39b87170d16 0x3ca038c00300d6 0x1c41cd85650ada)) (q (w 0x227c16f852f0e2e 0x140401b806b1136 0x7600e801f0006 0x7400f80251071) (w 0x744e080890c22 0xc744cc8308804b 0x33420e81e303ca 0x20f4083819901a6))))))) (q (q (q (q (q (q (w 0x202444b88b911b6 0xb7c3458131115a 0xc7201bc59b0c5a 0xf9c01c837d0b52) (w 0x1ae02f83c113be 0x3f458883df0666 0x20d43ef882f0a82 0x24043788131106e)) (q (w 0xc401b8115012e 0xb7c01283c11382 0x82c00f8003003a 0x27040188037022a) (w 0x7c00e80250782 0xa8c21a8254804b 0x1c4419b809b0b52 0x21b40268be3067a))) (q (q (w 0x2274445859b0daa 0x6ea01bc8990fea 0xcc03583050c92 0x27141998021006e) (w 0x226c44f8b110332 0x227442387f51146 0x9429b888b07d6 0xfb438189010de2)) (q (w 0x96001801f003a 0xcf406982e9017d 0x13d441180b517de 0x22c445b872b1072) (w 0x1c0c48086f110ea 0x2da01bc00307da 0x26c115822f0042 0x3a40858b11067a)))) (q (q (q (w 0x15044e284d107ea 0x1b7441b882b1066 0x14bc464870305be 0x2e410589010de2) (w 0x27044ec8753006e 0xc00f801d07da 0x12cc1c78b58806f 0x16d42dc85c9085e)) (q (w 0x22e441e84f5049e 0x13648082c1116a 0x93c26a82ad00f9 0x22c445287f9106a) (w 0x240431482df0d16 0x2ec334874080d7 0xcc411874900fe 0x1cac1ae88390d56))) (q (q (w 0x1ec480862900da 0x4e431b803280db 0x1d742a08b110666 0x1bc403582df012e) (w 0x1b410580031202 0xdc4e08031009a 0x94001801f003a 0x165c078855e8063)) (q (w 0x21b41e383cb0066 0xde02f82df0e2e 0x192c418872d0e81 0x17c01b8033060a) (w 0x4f419981a50176 0x2c444e288d51242 0x228c44d889f02b2 0xc429b889d108e))))) (q (q (q (q (w 0x1bc41608703004a 0x166c48083ed0c5a 0x76001801f003a 0x9f200fc1c10c3d) (w 0xa4c163855b075e 0xba431387130e66 0x9648082c105ce 0x3d408384b7112d)) (q (w 0x10bc129824b060e 0x202445689330b6a 0x156a018c9010582 0x67201bc1e30402) (w 0x940e7804d8386 0x1b627a80b507fa 0x22e41f68703011e 0x202445685890afe))) (q (q (w 0x1c64298003116a 0x1dcc3a080c700c5 0x187c0be8a690f2e 0x164c1f4853109e2) (w 0x18042b6857d0b2a 0xb9c174830d0f72 0x202445682e505d6 0x65c032407d90a6)) (q (w 0x214c456807d074e 0x166c31682df0e2e 0x1962aa88bf0c5e 0x6ec4d882e5035d) (w 0x1a2c4298065016a 0xfc0ad406585be 0x248409e827d002e 0xa4c12982c9058e)))) (q (q (q (w 0xba431381950e66 0xb042cd862d05ce 0x2d5c44b403f9202 0xc1c55d80c906fa) (w 0x9dc12985af08ca 0x2fb439987970526 0xfc1d3803104e6 0x1a2c40488ad03a2)) (q (w 0x1bc42cd86d505be 0xc627a89010582 0x2d41fe822f007d 0x19445c84f50062) (w 0x1c445e83ed0e06 0x22b440488b510a6 0x113a018c01d0006 0x432032c2df0d16))) (q (q (w 0x89c07a8621000a 0x7842bb83a7090a 0x19441682e51422 0x74001850118f6) (w 0x196030813c800b 0x30c05e808702b6 0x65430f823300c6 0x1c63048bc880c7)) (q (w 0x7d2002c0050061 0x25e44618a7f100a 0x2fbc304837b0466 0x1e8c1768305104e) (w 0x18b445f85890262 0x212448086f10b36 0xff40ff87810fc6 0x9b438d407d8e12)))))) (q (q (q (q (q (w 0x209c5f7860905e2 0x47403e8123060a 0x1f8c42489010de2 0xff40ff849d1096) (w 0x2d203ec0330e12 0xc403e807f8e12 0x1f60018005003a 0xae401983050efd)) (q (w 0x14d40264087855a 0x1e6c3d7877500c6 0x5a2026c7b30f62 0x1c40268089860a) (w 0x18b416f868b0b12 0xff448086290b36 0xb9c17480870066 0x14018801d05d6))) (q (q (w 0xc1a026c07d0006 0x1de407c814f04a6 0x18bc45d87910f1a 0xadc15c82b3117e) (w 0x22400e4087816a 0x1340fb80870066 0xc416f868b00fa 0x80c1d94005800a)) (q (w 0xadc1868af30b2e 0x266a026c52f0566 0x1fc1728709146a 0xc16f8737000a) (w 0x1de4026878e80fb 0x155415c87930f1a 0x1fe4ab878e809b 0x22a43c9853500c5)))) (q (q (q (w 0x172407785ed1002 0x1cdc345807f0bfe 0xb942cd862d05be 0x1341fe82e905ce) (w 0x28b2026c2df0e2e 0x166c316816d0682 0x13c42b6820680ff 0x1fc45d817d12be)) (q (w 0x14bc118822b0eaa 0x1c5c3c9878d0f1e 0xadc15c82b305be 0x155402680b5074e) (w 0x7400180050062 0x244302404d80fa 0x1e4c3c78af30ada 0xb7c38b82b9061a))) (q (q (w 0x8458b408785ca 0x13d432685130043 0x1ebc297822f138a 0xb344da87b30f36) (w 0x1660be80588113 0x1643b7822d00c5 0x18e40088a90f26 0x6ec0dc80590ed5)) (q (w 0x1a2c038808900c6 0x18a42cd862d05be 0xbac17289010de2 0x21c1fe82e905ce) (w 0x19340108b1080c7 0x1e3c27a89c5006e 0x1e443c9878d0ef2 0x7dc15982b9056e))))) (q (q (q (q (w 0x13403180b5074e 0x14018801d00fa 0x240437882df0d16 0x1600183ed0e06) (w 0x6fc04e824b060d 0xa3c2ff401d9242 0x2222010c2e50c02 0x69c33540319382)) (q (w 0xb9c16480d3010a 0xab40fb882303fe 0x1a2c08387f109aa 0xc4480862905be) (w 0xc60838897111e 0x57a026c17d00b9 0x20f2018c0030062 0x1b14019830511ce))) (q (q (w 0x1bec21787410b36 0x220202ec0f5096e 0x208c16486fb026e 0x4c441a82ad03ee) (w 0x18e16f868b01ea 0x154058815509fd 0xce40e6840480e3 0x187c3eb847905d2)) (q (w 0x1f7c0e0842f0d6e 0x35415982b7096e 0x2422683b101ae 0x1d0448284e90a92) (w 0x3d44e0806300e2 0xb7c39b86dd0d16 0x18e2c4859b0d8a 0x1e84038c0d71045)))) (q (q (q (w 0x1c4418407d93de 0x239c0b440858c92 0xcc182807d010a 0x12dc21784510e82) (w 0x3d4002800300c6 0x1742cd86c501f2 0x18e002803102be 0xcc18284290e55)) (q (w 0xd8c10a846511fa 0x35c25b842f08f2 0x13a422685490762 0x127c37d8741120a) (w 0xb7c39b86dd01f2 0x57c02e859b0d8a 0xc002803101ea 0x5040b4406380c6))) (q (q (w 0x1d044e0807d010a 0x3e403184b708a2 0xc407a815f00ba 0x2c2c0194031800a) (w 0x2ba202ec0311242 0x244c5018941068e 0x8ac184406389fe 0x19e0288067045e)) (q (w 0x6ec03082670289 0x1e5a03ec921117e 0x225c4e0883d0166 0x176c0da408580ba) (w 0x55450f830b09be 0x20aa043c1310aee 0x4044178837068a 0x21c27f87f7085e))))))))) (q (q (q (q (q (q (q (q (w 0x1b5416f868b0436 0x166c316813d0176 0x248409882231242 0x21e00180051382) (w 0x18c027c04f1811 0x186030847a80c7 0x248404380630445 0x1400181311382)) (q (w 0x22a40ed889280c7 0xbfa043c6111002 0x21c43a887110de 0x20e4304889e810f) (w 0x23e23788308113 0x1c5c04480210f1d 0x7dc49080c50e6e 0x1a2c04782df0d16))) (q (q (w 0xc4e0808705be 0x1740428063000a 0x18418e40218062 0x1bc35580cd0072) (w 0xf0440088a91072 0x2fd441a4039802e 0xe40b7803280c3 0x141417f40398176)) (q (w 0x192c19980611622 0x2ec02f89010de2 0x21403180050072 0x1a2c490802100ba) (w 0x166c316813d05be 0x21e01880031382 0x1d0439684291071 0x2140318005010e)))) (q (q (q (w 0x27042cd862d0062 0x18449040878006 0x20c425e817680c3 0xc7401e82a08113) (w 0x224066807d0522 0xccc4dc8b110a0a 0x17c05d83c10c96 0xe429788c9002e)) (q (w 0x1a2c2cd862d027a 0x2404378892105be 0x2484043822300c2 0x4c403180211382) (w 0x17401880050006 0x2eb41cc4021810a 0x12cc17283950ac2 0x15405881f709fe))) (q (q (w 0x4c419f822308a2 0xb7c34580050042 0xc4e089210176 0x8626e80058062) (w 0xc00281311829 0xe605380048063 0xfa40dc83110b2d 0xc0c297815109e2)) (q (w 0x4bc16f87170262 0x1401080310072 0x860168032800b 0x2bd411384bb074d) (w 0xc6002853f005b 0xd845ce82350065 0xf0c28a858103a6 0x90201cc005029a))))) (q (q (q (q (w 0x83455f89cb0432 0x140c01c848280bb 0x1772018c0050062 0x263402e81d9023e) (w 0x14fc4bd820d157e 0x17ec1b982788073 0x1762ea80391522 0xc2a030c0050062)) (q (w 0x8fc11d89510bb2 0xc4098820d157e 0x2a52031c061000a 0x52c0068265000e) (w 0x14fc2fb8ab50cba 0x1b5c2eb848b08d2 0x14018806100c6 0x360db8022800f))) (q (q (w 0x21d440088a9024d 0xdd2018c5f306b6 0xc62f9803107ea 0x1c01889c10ccd) (w 0x66400b80668063 0x227c4e08831011a 0x1fd444c886d1116 0xc60038031108e)) (q (w 0x18604582df0e2d 0xc44e081310019 0xc6117831a801b 0x122031c81f1081) (w 0x54c1fa80a505ca 0x199c2f98063020e 0xb94084878a8093 0x18e1f58831014a)))) (q (q (q (w 0x270403180491209 0xc615480308093 0x122031c069027d 0x1e0028007001a) (w 0x4cc0fe86610e19 0x1c0c27580e30ab2 0xfb436e862d04fa 0x213416f859b0706)) (q (w 0x72024c841093a 0x1c0c03681d1004a 0x24041f684f50de2 0x21c443787e910e6) (w 0xfa034c0050bce 0xf3c1e1408589ea 0x2262808124810f 0x22e04486110229))) (q (q (w 0xb9c174803d0029 0xc451f841d019a 0x21bc43a87e91056 0x66408380170116) (w 0x18bc16f868b1346 0x2412045c089117e 0x10c3a0408f8be6 0x2764045808e8087)) (q (w 0x2264e080070112 0x22e04480af0009 0x12a02bc0571081 0x21c3a089a301ae) (w 0x224045808f00ae 0x211202bc9c1000a 0xa72024c5890092 0xb9c39982930a0a)))))) (q (q (q (q (q (w 0x170c1278a3f0126 0x268c034802301c6 0x166c31685e7020e 0x22fc31789010582) (w 0x162400283ed0e06 0x28c3c440698092 0x20bc239843f019a 0x1d0421d82128113)) (q (w 0x24c23186bf0112 0xcf401b85990b72 0x2244028824f09ea 0x1fc4446886b105e) (w 0x18a40248069111e 0xfb438189010582 0xd3c03080668093 0x8c2e18a3f05d2))) (q (q (w 0x5c08388bf0c5e 0x28fa028c1991346 0x20ac4398031010a 0x21c443788750fd2) (w 0x1a2c2f3810700a2 0x23c45f862f05be 0xfb4381804913b2 0x15c4e08007000a)) (q (w 0x7c427f80da8093 0x1402b804909fe 0x270439289c1000e 0x140c24140498262) (w 0x1faa028c53f005a 0x15e01a86010b0a 0x2d62030c1131699 0x8644a1406797b6)))) (q (q (q (w 0xc2c0168503029a 0x14400281310a7e 0xdc145402d800a 0x1292028c4f500da) (w 0x1b741e188f507d2 0xc4c011406985be 0x4c42228870810b 0xb40348741010a)) (q (w 0x2764016c0051382 0x6440d98b9080d3 0x10bc59183c2810b 0x22627985030b72) (w 0x1aaa045c1c90785 0x184408b87b500c2 0x1d43f785451756 0x2404160824f0112))) (q (q (w 0xbec02b40618066 0x2d142a287eb1756 0x15c2f087da80af 0x22c03087a70066) (w 0x8c03a824f0112 0x270403489010582 0x15e0028049005a 0x60c0e280190641)) (q (w 0x77c014882301fe 0x35c49e872d0076 0x240431686290096 0x143402b87410b36) (w 0xf32025c02d1382 0x18a40c186db0556 0x22c00240579202 0x146028827a80c3))))) (q (q (q (q (w 0x184445888a9116e 0xb0437885e700c2 0x14041f687031202 0x2f542fd4061800a) (w 0x16e42e4842f16b2 0x21cc27a80898b6a 0x15c03088710116 0xb40118069049e)) (q (w 0x270402489010582 0x10c002804b0a02 0xb44e081310096 0x10c21880488087) (w 0x1a3c38f404b800a 0xc2c057805d0056 0x10c02489c10262 0x134c415402b800a))) (q (q (w 0x15c06b80e080af 0x12402587410056 0x37c1de402b9382 0x20d441580550e82) (w 0x7140c183208097 0x15e2b3875e80ab 0x2f2407f80550535 0x271c4824055849e)) (q (w 0x24a43c0405d8e62 0x1d040a3805f03ba 0x18605d80d7018a 0x182034c48b0259) (w 0x23e2cd87310c5a 0x41c37281dd14ad 0x2b2048c79509da 0x6f43c0409386b6)))) (q (q (q (w 0x13c4540842a812f 0xf40fd800a8137 0x267c20e80cd030a 0x112c198400b802e) (w 0xccc325401786da 0x3dc032409d9376 0x2114040884080cb 0x1f5204ac0951096)) (q (w 0x1a2051c7c70c22 0x155c36840a78922 0x244460440ad92e2 0x25c42940b18886) (w 0x2ce1108032812f 0xca05bc8df0065 0x85c01940b984b2 0x3064618032817b))) (q (q (w 0xca061caeb0065 0x203c01940c5968a 0x3261aa8032818f 0xca067c37f0065) (w 0x225401940d583de 0xce029803281b7 0x1f62029c2b1033d 0x1f5206fc2b10532)) (q (w 0xa24071c7290372 0x39600287d90fa2 0xb7c345868902a9 0x1a1400287d901ca) (w 0x1f542bb80b081cb 0xa2439487d10372 0x2c6342800501ca 0x2c605880051049))))))) (q (q (q (q (q (q (w 0xf0a005c00b0279 0x3a628080e595ba 0x24f43a481a90141 0x212c42781bb0e5a) (w 0x22fc33d891d0f86 0xd445e440a18306 0x19ec12d80a101db 0x75a050c3c1117e)) (q (w 0x1cb406b80f5142a 0x22fc48e87c301df 0xba078c289005e 0xfc2077c28901de) (w 0xfa41d1850f03da 0x230427689090b26 0x189c39787130526 0xfec1d382e90ca2))) (q (q (w 0x1f343e887d5032e 0x93c07787bb0f9e 0x28415482a701e2 0x155414480e9005e) (w 0xfb4391867f0bce 0x247416f87170dba 0x2c42cd86c5117e 0x3a602280b48143)) (q (w 0xccc50a805d07d5 0x1cb406b86c901ea 0xaac3bb88bf123a 0x284043802f01d2) (w 0x211a050c0b10512 0x122074c7c30086 0x3c605885010116 0x1f32079c6110f8d)))) (q (q (q (w 0x28407880a38146 0x3de021841a81e3 0xa24078802f0146 0x6a078c0a10aaa) (w 0x21c01780a301ae 0x2c414480a101e2 0x16d200dc6850d12 0x1172050c50b0a0a)) (q (w 0x14c4bd82a505b6 0x2c456e8a7081e3 0x6a07ec5010036 0x50a07fc0b1091e) (w 0x35c396809516f2 0x210419d88bf123a 0x1a143e141019096 0xbc07e81010213))) (q (q (w 0x3b207ec28901fe 0x7a076c8bf0cf6 0xa439680190306 0xba43bb801f927a) (w 0xaac1538197074e 0x18bc33d891d01da 0xb0412780a1117e 0x3b607682a91202)) (q (w 0x3fc01780fd0d0a 0xcd207ec5550512 0x3fe538817116d2 0x2c407e810b8d0a) (w 0x24e453840fd8036 0x6c05880fd0baa 0x187c0e0800a8037 0x208c0ff82e701a6))))) (q (q (q (q (w 0x22fc48e8b0d07fa 0x93c48082c10142 0x1e0415581ba8017 0x1e0207ec9030ebe) (w 0x58402b410d924a 0x26fa02bc7c302ae 0x824396411382f2 0x13e027801a822b)) (q (w 0x10241c880bd0b45 0xaac1af40bd8af2 0x211c01687c28237 0xb942f08b98805b) (w 0x1c641678a8b040a 0x15dc5088b9503c2 0x22fc317811d826a 0x2c4016824f0a02))) (q (q (w 0x494344801b009e 0xb6280804f0036 0x2e541be8a7b14a1 0x47e09a85771292) (w 0x6c05786850059 0x25d43a4402d8162 0x4740924123862e 0xcec08f8124823b)) (q (w 0x212c420848f005e 0xb4027801b0512 0x2c42cd86b50a02 0xb4127811c805b) (w 0x13c05888bf0c5e 0x2c4057801b0a02 0x10943e6401b8036 0x6c0098289005b)))) (q (q (q (w 0x6843cc404f8d0a 0x2ac2ce82e505d6 0xa243ec86150f86 0x13c342801b0026) (w 0x70c0c18446809f 0xff436d82e905ce 0x28445f867b016a 0x2be12789010582)) (q (w 0xb5432682e90491 0x173412d81ad0cb6 0x19ec06c80d10a72 0x1c6c24d88fd0cfe) (w 0x14c12783ed117e 0x1f3c3dd82890c2a 0x1f643ea80b18f86 0x13c00d80130a1a))) (q (q (w 0x36c1f0404f8d0a 0x13c00d8013001e 0x1a140d8404f8d0a 0x4e027801b0026) (w 0x23c407b862d0229 0xbc027c5550512 0xa24009808b01a3 0x3de05787c281b3)) (q (w 0x36600d850d01b2 0x39600980e50085 0x4565598b310fe5 0x11c204cc099005d) (w 0x1a2c44687f10062 0x25bc17481070e46 0x2f240918ae30ce6 0x4541348099049e)))))) (q (q (q (q (q (w 0x39401780d70252 0x179c28685550512 0x138c00d8013018a 0x6c28680d901ee) (w 0xbc027877681b3 0x13e14480130116 0x23c4006862d01dd 0x109c04c40ef8036)) (q (w 0xa24072802f1392 0x364155804f0eee 0x2661e18012809f 0x48408889d70109) (w 0x15f41ca80d5147a 0x216009801b0132 0x13c042828901a1 0x2dcc28680ae809f))) (q (q (w 0x6c02780998f86 0x23c02f80a6809f 0x4c00d8289001a 0x6c04c804f01de) (w 0x23443b886c801b 0x22c0e4802f01ae 0x1fd442380130512 0x374436404f9132)) (q (w 0x21401780d7011a 0x211c144801b009e 0x227c3e688990fea 0x46c3c5404f801a) (w 0x13c423824f07d6 0x2542006c00d0f9a 0x3c2bb80db06c2 0x1a1400d8013001a)))) (q (q (q (w 0x13e3428688801b 0xb042da836b1265 0x13c006408b9202 0x28f40628bce801b) (w 0x138c538857d14ba 0x28f42be8a70811f 0x21408782fc8133 0x29c42d38a9b0aa6)) (q (w 0x6c0068099011e 0xe5453840858026 0x4c006808513ae 0x4c538800c810b) (w 0x4c247800c8133 0x13cc045802e81a3 0x15f42fd85c9010a 0x6c009808f0132))) (q (q (w 0x36068800d0512 0x9a042c13b01d1 0x4a013c0570226 0x34144801b0a7a) (w 0xa24002802c801b 0xb044e180888027 0x3241e1401b9202 0x22e33883c2805b)) (q (w 0x3421784530575 0x1ec009802d0116 0x3041538af6805b 0x9f42ac81e10ae2) (w 0x3d401d84b906fa 0xc406b893d0e5a 0x1274426884f0f86 0x247416f868b1092))))) (q (q (q (q (w 0x341f68703117e 0x1ee144802d005e 0x1482039c8c700e5 0x17c15283e506e2) (w 0xa24017893d0e92 0x22c00d87d08117 0x2ca4198837300e6 0x22fc33d891d131e)) (q (w 0x93c0168013001a 0x14dc044401b80f6 0x240416080a30086 0x6c0068085049e) (w 0x1e0415580008037 0x21142cd88490fc6 0x600d88470f86 0x2c44881070685))) (q (q (w 0xb0412780a10ffa 0x41c4e4402d9202 0x13d401f801d016a 0xb0412780a10bce) (w 0xb7c34580311202 0x334069836880e7 0x2364495841d00fa 0x2474039888f11f2)) (q (w 0xb0412780a1117e 0x1a2c018802d1202 0x107203dc00d05be 0x61c0a487f1094e) (w 0xc4016807b030a 0x240416082df0d16 0xb600683ed0e06 0xd6c036830d133d)))) (q (q (q (w 0x200445888b704f6 0x93c05083ed0e06 0x1ee00689010582 0x1fd444d80731139) (w 0x3403d83c1005a 0x2dcc191402d8bce 0x1f343ea87cb0f76 0x28400d8013005a)) (q (w 0x24041608001049e 0x402480a28003 0x22d2000c6890036 0xedc057401b80d6) (w 0x52035c4f5005b 0x6a404f822b05ce 0x2f241fe80b50306 0x28445f867b0db6))) (q (q (w 0xc448082c1049e 0x22c203dc2df0d16 0x1c0c378880100a2 0xb0412780a107da) (w 0x1a1400040519202 0x258c21782948003 0x17c04e407d896e 0x4f401780bb0522)) (q (w 0x2474144872d1242 0x424042c00d117e 0x1274044807d01ea 0x1f600689010582) (w 0x404045c48f005d 0x23e14487c3000a 0x1e043af82ab0659 0x2a403e808f02f6)))))))) (q (q (q (q (w 0x1f64278001001a 0x1f4c00280ed0115 0x1a14000800d0512 0x21ca035c06b011f) (w 0x22c204cc7d302ba 0x1ac044409d85c2 0x93c00689010582 0x1d44045406b80fa)) (q (w 0x21407e80fa80fb 0xb04144800500fa 0x34426884b1202 0x1ac0848845109e) (w 0xbcc30240858002 0x79c01e83d10b1a 0x16d4231843d0b92 0xb042cd86b50b72))) (q (q (w 0x15c42b689171202 0x1c0c1c185590ade 0x118418a408987da 0xf415a84af07a2) (w 0x91c57b86270082 0xe0c2ac85710112 0x1ad40428841122e 0xfb4381859b0daa)) (q (w 0x127442588490fc6 0xc40358845109a 0x3416f868b109e 0x1cfa020c08f007b) (w 0x1433187cb1206 0x1cc02840858512 0x179c03e87f10f96 0x1a140168041010a)))) (q (q (q (w 0xb0445f862f0512 0x1ac000800d1202 0x22da020c03d049e 0x1f62039c7fd0132) (w 0x1f6144800501c6 0x22ac06b81890119 0x1bc4144802f0a46 0x2404160824f0142)) (q (w 0xa2403e801a810b 0x123c042805080fb 0x284039807d0bce 0x10448082c1049e) (w 0x34000806b007a 0x13ec172805880e7 0x1c8443480b501ce 0x3416f868b0512))) (q (w 0x204065879080b3 0x224402c848f005e 0x1b141448873115e 0x6e202cc00d0b36) (w 0x19443978293055a 0xb7c34580310142 0x93c48082c109ea 0x3ec2e905ce))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,8855473106452665491511),(1,136354945515551),(2,16644522015),(3,69823731205987837665345567),(4,8120631328),(5,19109802615004354093543310238412963871),(6,15772106807),(7,16174653495),(8,810742502202146832),(9,74962256262170971132583968),(10,247603725516224686323537100806),(11,8670956116775028244594),(13,614090803521047486367787343904),(14,19109822904841900322993826641530314778),(15,3457004807909685036328169793717562286308327455),(16,16174932113),(17,12214755382),(18,492748808054210104164257477494990757494818),(19,9187491972435451265057),(20,93695994163116321102151711),(21,69823731151933641047932959),(22,8486020243942594240544),(23,14362787926),(24,1441214006856851488),(25,1080977719821459568),(26,16711647413),(27,13355924648405873598509),(28,9187564043225105825906),(30,72544035516884413378388000),(31,163354645944955315847611964280853858877471),(32,72544035611499042041159712),(33,67707446794710361238143007),(34,16711041085),(35,8596691698436079353873),(36,8265123243002826063903),(37,569518614360795155363147464735),(38,123709286490257),(39,1835041),(40,39881586526883420767112379733343920160),(41,704545),(42,51509917566327511716459643920892116998),(43,9187491960888700125217),(44,326709292113061706201482295700377219555360),(45,136905372737696),(46,7637843812570435411990),(48,47524586625733611894778371926730727447),(49,10551893424771143294983),(50,10551681742394315907083),(51,1099010266179043542),(52,9187518998432672448654),(53,72544035665542237569605664),(54,492748808054210104164368166965532556541984),(55,1080944732324888602),(56,3209999211993493667871),(57,72544035516908056703590432),(58,265742616732360733),(59,12214255649),(60,15101255704),(61,2332756910001722875032166165905418),(62,2332756911211386573418592244875296),(63,2150183023828508639873210566041629),(65,1067469673812541582),(67,136904970002546),(70,2292159897098957734867316498489366),(72,539796866832246936191050702862),(73,338961118836927814845204875627904517799967),(74,569518312129340214870402351126),(75,9150422793318386057271),(77,8855450578560132317328),(78,8855491124144945102947),(80,203417369485362),(82,16711647346),(83,1121523315238363278),(84,1053966022560972915),(85,9150404802557564420126),(86,9187496464489939107954),(87,4243210536554540228640),(88,3772919411905874182463379271327774),(89,1400975),(90,4026990624),(91,113813212446865),(92,123708951314577),(94,132506923425997),(95,39880612679050762345827399152898752518),(96,130872492118500487259742230),(97,1085495068646342801),(98,136904701657257),(99,127558852821161),(103,1121528813870243985),(111,1116979572697735198),(112,986336149297684502),(116,67707446794734001946312736),(117,63228026216470),(120,9187523506973859831841),(121,7600770189238376595486),(127,136904298446881),(128,4665464296355363529243393165361183),(130,1121458985216958489),(132,12482723870),(133,16711950369),(134,837702519932510240),(139,131956093378672),(140,11585037196439035723821),(149,891425031574052344718489354278),(179,1193225991038563485151610531389329626622017559),(180,123707273224246),(182,32438411845661),(186,7896026205547395506230),(205,187),(223,32989308665882),(234,74961665795221624543723552),(249,70730646913613845308473515),(251,1441218405239021600),(262,1121528813870252205),(271,8523328116590299766815),(273,117659959279639),(281,277328793864097631546246447120),(283,5839142934),(286,1121528809910419486),(298,1747451636638908488),(306,134152633868434),(307,14351814606019314769930),(317,4868357695575536308212293714706464),(321,1482931),(322,123708950954017),(325,4126125166018348756271647798104106132606124066),(329,112443752355270242096021554),(352,3449203),(367,413),(385,131951999451169),(396,1121528813870309583),(397,175925618933792),(410,10604478497),(414,13355924648407215857675),(429,8855419042361449373723),(443,12214255646),(450,1121458986961600529),(453,136904701427881),(459,128657893703713),(463,85765732622364),(465,13892722831),(467,4026925088),(468,32438814507037),(469,1630361895557537869),(475,126450682765367),(479,1085482420772519966),(481,16711868620),(487,136904969920626),(502,416),(508,16617317539131242631017347138132844566),(510,3758489632),(517,6369444173131509922946491580030998),(518,6510313504),(527,132506252378321),(528,16712007861),(534,1121523315976560841),(536,136903896260722),(590,8634112156672665083962),(594,136905372598477),(639,15705358563),(641,15705333875),(657,7505070978810781986970028349177906),(661,1035951070201561121),(670,1121525515335155826),(674,1121523315976626377),(677,136905372598441),(746,16712114290),(748,9187564043223428407410),(751,1121528813870391469),(774,963870379506655255),(791,3547451),(814,136903291977842),(817,74962256073004392680521758),(821,1396182408629731366),(829,3547447),(832,72846082441320582454108183),(834,159),(836,15033679905),(846,3285353),(852,128649974456375),(867,120410818887794),(868,47833453879327),(873,131957100552306),(877,11437499272096421175334),(888,3449191),(897,3416427),(898,1008854148978057239),(909,30790016974870),(916,1116992773749678110),(918,10551929453568162258970),(932,11437373169657520209951),(936,111829881547431942942285874),(946,16711524466),(950,8855148803290573307934),(974,10552181678238582693913),(980,123157785034785),(987,12147990642),(1021,16712040562),(1023,16376537293),(1041,2176968032515577339926),(1042,16643981342),(1083,129207314800844),(1109,7505070978810781734718419558088734),(1119,432),(1136,1585329197751205905),(1150,8121122872),(1152,420),(1154,6510215200),(1163,109412029908202684592807978),(1166,3547423),(1168,17594266632214),(1176,10551893412126692425745),(1182,10551929453568162258958),(1185,1121528813870309552),(1190,3514721),(1192,9187564043223227007144),(1208,136904365719666),(1213,136904768422002),(1220,16376275149),(1223,986405980031524979),(1241,102258474164279),(1245,70730646787462470421659686),(1247,136904298848416),(1248,183),(1252,119852807692343),(1258,8265123232005696733216),(1262,123157516910649),(1268,1585329197751197713),(1277,16643465271),(1293,1998909),(1297,1121528813870391501),(1336,16711950540),(1348,1085462078800461854),(1369,837768498281513018),(1429,134152902312092),(1452,134156526633164),(1480,124806650757288),(1493,1121528264315732168),(1508,11437499272096421175318),(1527,13208413748962376736809),(1540,16175161548),(1541,103915124400186),(1561,9187527987483609186358),(1562,1121530463808970936),(1565,129206509478058),(1603,1040449725651345550)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2404126 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x6143f889170fd1 0x1a2c0fb88248103 0x6c040807d05be 0x6e1f687030512) (w 0x1d4419e89c900f5 0x16e4247802f0a46 0x2404160828909ea 0xb412783ed0e06)) (q (w 0xf402080590036 0x4c4006800100d6 0x6a405f401b80e6 0x7dc335833d1792) (w 0x27401b8bef055a 0x22dc13d887500a2 0xb7c345801b1162 0x240437888bf0cf6))) (q (q (w 0x93c00683ed0e06 0x25a00dc041007a 0x12013c053004e 0x93c34288ab01fe) (w 0x5440548053004e 0x9e00689010582 0xcec3a882911375 0x213442280951082)) (q (w 0x22aa016c00d1096 0xb0402980050d0a 0x42c127800d1202 0xb040548027005a) (w 0x544000800d1202 0x152000c01b00a6 0x24f439681030032 0x42200cc02901ae)))) (q (q (q (w 0x1e0200dc0010006 0x1f0c07480690f3a 0x211c45f891d0002 0x3428185450d0a) (w 0x2eaa013c01b0002 0x10b40758845131e 0x1f0c07480d7005b 0xbc000800d0a06)) (q (w 0x6c01386850512 0x9c247801a804f 0xb6281802c804f 0x944123822b0029) (w 0x1e04155874907fa 0xec016884100c6 0x406b893d0e5a 0x1f8c45f867b123a))) (q (q (w 0x1a2c42780311092 0xa24017800d05be 0x5600d80270212 0x6e28689fb015d) (w 0x1e4c1d188e10ea9 0x9e2a2806913ba 0x1ddc15580430f15 0xb7c36e8289004e)) (q (w 0x140c28680af0556 0x400a801b001a 0xbc00c87768037 0x2474144801b004f) (w 0x2bc15588bf0cf6 0x1a1400080150a1a 0xa2403c80268037 0xaac45f867b123a))))) (q (q (q (q (w 0x143400a80af0036 0x1a2400ac6850002 0xc05887d88037 0x143400d80ff0606) (w 0x634280150002 0x1ea43e180570009 0x2b413f80348007 0x4144801592e2)) (q (w 0x175450d810c8037 0x4144884f03aa 0xb60028108804f 0x123c01781050f01) (w 0x9c0008289005a 0x9c3428002804f 0x4e34280128007 0x2d642fd83b9016d))) (q (q (w 0x4e0278012804f 0x182016c3b90105 0x1c4411802f0862 0x13fc00180010512) (w 0x22fc48e800d0036 0xbe44f480108063 0x25ec052854705f6 0xb7c36e8031054a)) (q (w 0x3400d84ff0002 0x1a444a689e88023 0x9c00840378636 0x46000800d0baa) (w 0xc03a839f0061 0x6c27f802b0022 0x1da2008c013001a 0x42ea8027070a)))) (q (q (q (w 0xc60088013001a 0x21b4218860d0119 0x1fd444c8031000e 0x13fc00182890022) (w 0x4c000800d0036 0x46022876c800f 0x4407985d5004d 0x1a1400387cd0d0a)) (q (w 0x1e0098001001a 0x321c1ad806f0065 0x1a143ea848b0862 0x2d64363802c8023) (w 0x45c13280330ff6 0x4404940278baa 0x1a143ea889f0056 0x3400d84ff000e))) (q (q (w 0xac01380010026 0x1c34287d5113e 0x4c006801b09fe 0x1a1434482890002) (w 0x1341758798800f 0x1434286630156 0x3400086d30006 0x1b22001c0070512)) (q (w 0x1db45c8838b0666 0x13fc342817d0f6e 0x8da008c2e50eca 0x2cac141865d085e) (w 0x2941dd84f10022 0x29c401782230bf6 0x6c2ea8685091e 0x400682890006)))))) (q (q (q (q (q (w 0x1c0858003800e 0x26c2e489888023 0x13447e828509e2 0x54419a87290fb2) (w 0x3400086d30006 0x4400280070512 0x243ec40018d0a 0x1a1400282890e52)) (q (w 0x1434280de8007 0x302c01a40038006 0x24141f4854b1566 0x211c0008003001e) (w 0x87c06b805c800f 0x1f0c0158319005e 0x211c00180010512 0x38401740098d0a))) (q (q (w 0x129412a83c304ce 0xfa41d58401098a 0x2754482840d00ca 0x127407480210ebe) (w 0x213442487e30512 0x1e8c0008847001a 0x1c0c45f891d000e 0x1a143e1800307da)) (q (w 0x3414484ff002a 0x8f2003c0090006 0x2c44e40098d0a 0x2bc0c181a700da) (w 0x1c0c45f867b0db6 0xb0412780a107da 0x2a24354800b9202 0xc2f38007001e)))) (q (q (q (w 0x4600680010b12 0xfc009c1190515 0x1bc445f862f09ea 0x2404160824f0142) (w 0xedc005401b8552 0x179c003800f1512 0x3400085890006 0x1cbc34e812a8043)) (q (w 0x13d400d82930306 0xa9c15480110042 0x16240068a890016 0xb0437885e7001e) (w 0x93c00180011202 0x94009400b800e 0x1bc445f862f09ea 0x93c05083ed0e06))) (q (q (w 0x4615489010582 0x13fc00a86850015 0x2e001800d0512 0x178436d82a51869) (w 0x3142928951034a 0x4e29f800f0a06 0xff401782271285 0x1a141528a8900e2)) (q (w 0x2c29f801312f6 0x179c007800d0512 0x400388bf0cf6 0x10844a840078006) (w 0x3c0068503018e 0x2e00080030a7e 0x40406b81f30181 0xbc45f800f001a))))) (q (q (q (q (w 0x40018007091e 0x400780090512 0x1a02009c9b30006 0x179c000800f0d0a) (w 0x22fc33d8bc9000e 0xe9a00dc0130006 0x60c00882e90816 0xa406b8019003e)) (q (w 0x22fc317867b123a 0x2404160824f0142 0xbc00482a9054e 0x3c2c48289091e) (w 0x4c00d80070002 0x13fc00a80030bce 0x26001800d0512 0x1c0048a2314e1))) (q (q (w 0x1ea4003c0030002 0x93c382871a8013 0x3e00380530012 0x1a140c280110a55) (w 0x93c007830f059e 0x162445f862f0012 0xe5c00185e70002 0xa004c007001a)) (q (w 0x5400380090216 0xc006828909fe 0x3c2005c00b0013 0x2c2ea87ff14e2) (w 0xc00380090a7e 0x27043e040018002 0x1e00280038002 0x401140098d0a)))) (q (q (q (w 0x20ba006c9c10017 0x21c1e7801702ea 0x3400a84ff104e 0x242007c0090002) (w 0x1d7461d840310ee 0x3c02f83a30166 0x24006801509fe 0x1f044188839104e)) (q (w 0x3e34289c10002 0x462ea80a700cd 0xdc152804712f5 0x441d1875d0462) (w 0x3429e88311072 0xddc0008009001e 0x1da004c9c10002 0x4004800f9382))) (q (q (w 0x8bc135807e8013 0xe9c0df80b503f2 0x4607c82eb02da 0x20e441988270aaa) (w 0x400481690f42 0x72009c00106ee 0x1f7c41383a7045e 0x5fa00bc0011066)) (q (w 0x1fec5d583b90172 0x3e400b8495137e 0xbac41c87c1000a 0x209c00481690f42) (w 0x1a140008013106e 0x26000800f1382 0x4e00480bd1811 0x13fc002800b0029))))))) (q (q (q (q (w 0x4e00083770026 0xa943bf822307f1 0x209c01c897b07d2 0x30cc00588330fbe) (w 0xc64067850d0b12 0x2400087c1000a 0x104c01c40158026 0x1406780151062)) (q (w 0x4c00080090f82 0x3c4e086850016 0x10c41840058002 0x270400280010f82) (w 0x124015804a8013 0x1400087c11062 0x2634280091382 0x6fc05a822f02cd))) (q (q (w 0x3e417583a91242 0x5a43e087a10022 0x209c3ef88331072 0x1a144e080090002) (w 0x12a004c001001e 0x270402488310086 0x8ca005c0050002 0x7e40e5826b1262)) (q (w 0x2d41d381bf123a 0x3e417588bf02da 0x1f7c419882b0f42 0x16240028001104e) (w 0x2c00081690012 0x20c2001c0031382 0x14000802b1382 0x17640b440058006)))) (q (q (w 0x30c2a5817f12a2 0x16c2ef853f0002 0x1c0048493083e 0x60018005001a) (w 0x2411e83bf0419 0x600080070006 0x40a8805b0d11 0x66c3428009000e)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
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
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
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
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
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
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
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
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h23 h32 h55 h59 h61 h76 h95 h96 h97 h108 h110 h114 h126
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u44 := (R u108 Z2223 108)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2404126 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z4009,(R u1 Z14 1),(R u1 Z14 1)⟩,(R u18 Z1089 18),Z2029,(R (R u126 (R (R Z3227 u110 110) u125 125) 126) u128 128)⟩,⟨⟨Z346,Z4118,Z346,Z346⟩,(R u82 Z1322 82),(R u108 Z2198 108),Z3593⟩,⟨Z631,(R u127 (R u95 Z1594 95) 127),(R (R Z2538 u97 97) u114 114),Z3801⟩,⟨(R (R Z828 u76 76) u96 96),Z1860,(R u126 Z2793 126),(R Z3924 u76 76)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4030 u23 23),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u95 Z1169 95),Z2055,Z3324⟩,⟨⟨(R u1 Z423 1),Z4138,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u95 Z1379 95),Z2281,Z3641⟩,⟨Z665,(R u34 (R u1 Z1668 1) 34),Z2636,Z3833⟩,⟨(R u82 Z910 82),Z1898,(R (R Z2907 u119 119) u128 128),Z3944⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4053,(R u1 Z211 1),(R u1 Z211 1)⟩,(R Z1229 u96 96),Z2088,Z3460⟩,⟨Z516,(R (R Z1445 u76 76) u96 96),Z2331,Z3716⟩,⟨(R Z750 u31 31),Z1768,Z2679,Z3866⟩,⟨Z970,Z1958,(R (R Z2959 u123 123) u125 125),Z3964⟩⟩,⟨⟨⟨Z302,Z4093,Z302,Z302⟩,Z1277,(R u34 Z2122 34),Z3517⟩,⟨Z557,(R u95 Z1485 95),Z2435,Z3762⟩,⟨(R u32 Z785 32),Z1799,Z2732,Z3904⟩,⟨Z1023,(R Z2006 u111 111),(R u126 Z3004 126),Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4013,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1109 82),Z2040,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨Z361,Z4122,Z361,Z361⟩,Z1341,(R u108 Z2250 108),Z3613⟩,⟨Z637,(R u127 (R u95 Z1599 95) 127),(R u34 (R u18 Z2560 18) 34),Z3808⟩,⟨(R u18 (R u1 Z840 1) 18),Z1872,Z2859,(R Z3930 u76 76)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4036,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u32 Z1196 32),Z2059,Z3333⟩,⟨⟨(R u65 Z443 65),Z4145,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u32 Z1399 32),(R Z2297 u61 61),Z3654⟩,⟨(R Z719 u110 110),(R u34 (R Z1729 u2 2) 34),(R (R Z2645 u119 119) u123 123),Z3841⟩,⟨Z937,Z1905,Z2912,Z3950⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4057,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1241,Z2094,Z3465⟩,⟨Z521,Z1453,(R Z2354 u62 62),Z3722⟩,⟨(R u95 Z758 95),Z1778,Z2690,Z3881⟩,⟨(R u18 Z974 18),Z1969,Z2965,Z3970⟩⟩,⟨⟨⟨Z318,Z4103,Z318,Z318⟩,Z1288,(R u108 (R u98 Z2145 98) 108),Z3546⟩,⟨(R Z563 u76 76),(R u32 Z1502 32),(R Z2458 u44 44),Z3773⟩,⟨(R u32 Z789 32),(R u34 Z1812 34),(R (R Z2750 u119 119) u125 125),Z3909⟩,⟨(R Z1046 u23 23),Z2011,Z3086,Z3993⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z4020 u23 23),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z1120 82),Z2044,(R u63 Z3272 63)⟩,⟨⟨Z387,Z4128,Z387,Z387⟩,Z1355,(R u108 Z2257 108),Z3618⟩,⟨Z651,(R u32 Z1623 32),Z2604,Z3816⟩,⟨(R u82 (R u65 Z866 65) 82),Z1881,(R Z2880 u55 55),(R Z3935 u76 76)⟩⟩,⟨⟨⟨Z173,Z4041,Z173,Z173⟩,(R u32 Z1202 32),Z2065,Z3341⟩,⟨⟨(R u65 Z450 65),Z4154,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u32 Z1406 32),Z2320,Z3680⟩,⟨Z724,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2654,Z3848⟩,⟨Z952,(R u34 Z1916 34),Z2932,Z3955⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4062,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1251,Z2102,Z3491⟩,⟨Z528,(R (R Z1470 u31 31) u61 61),(R u63 Z2390 63),Z3737⟩,⟨Z777,Z1782,(R Z2697 u114 114),Z3885⟩,⟨(R u18 Z985 18),(R Z1982 u55 55),(R Z2990 u62 62),Z3975⟩⟩,⟨⟨⟨Z333,Z4108,Z333,Z333⟩,(R u18 Z1299 18),(R u98 Z2163 98),Z3572⟩,⟨(R Z588 u44 44),(R Z1525 u62 62),(R (R (R Z2485 u110 110) u111 111) u128 128),Z3787⟩,⟨(R u32 Z794 32),(R u98 Z1828 98),Z2757,Z3915⟩,⟨Z1070,Z2017,(R (R Z3096 u44 44) u59 59),Z3997⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z4025 u23 23),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u95 Z1160 95),Z2051,Z3318⟩,⟨⟨(R u1 Z411 1),Z4133,(R u1 Z411 1),(R u1 Z411 1)⟩,(R (R Z1366 u31 31) u59 59),(R u108 (R Z2271 u76 76) 108),Z3633⟩,⟨Z659,(R u32 (R Z1630 u31 31) 32),(R (R Z2620 u55 55) u59 59),Z3828⟩,⟨(R u82 Z902 82),Z1888,Z2897,Z3940⟩⟩,⟨⟨⟨Z194,Z4046,Z194,Z194⟩,Z1215,Z2077,Z3434⟩,⟨⟨Z492,Z4160,Z492,Z492⟩,(R u32 Z1413 32),(R (R (R Z2326 u110 110) u111 111) u125 125),Z3690⟩,⟨(R Z745 u31 31),Z1754,Z2665,Z3860⟩,⟨Z963,(R u98 Z1937 98),(R (R Z2938 u59 59) u61 61),Z3959⟩⟩,⟨⟨⟨Z287,Z4083,Z287,Z287⟩,Z1265,(R Z2112 u97 97),Z3498⟩,⟨Z532,(R u95 Z1475 95),(R u63 Z2398 63),Z3749⟩,⟨Z781,Z1792,(R (R Z2721 u55 55) u61 61),Z3899⟩,⟨(R u82 Z1007 82),Z1988,Z2995,Z3979⟩⟩,⟨⟨⟨Z341,Z4112,Z341,Z341⟩,(R u18 Z1308 18),(R (R Z2191 u44 44) u59 59),Z3578⟩,⟨Z621,(R u126 Z1545 126),Z2512,Z3794⟩,⟨Z807,(R u108 (R u98 Z1840 98) 108),Z2782,(R Z3920 u76 76)⟩,⟨(R u18 Z1077 18),Z2021,(R u126 Z3221 126),Z4005⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4010,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z1094 18),Z2031,(R u126 (R (R Z3228 u110 110) u125 125) 126)⟩,⟨⟨Z347,Z4119,Z347,Z347⟩,(R u82 Z1323 82),(R u108 Z2200 108),Z3595⟩,⟨Z632,(R u127 (R u95 Z1595 95) 127),(R (R Z2539 u97 97) u114 114),Z3803⟩,⟨(R u18 (R u1 Z833 1) 18),Z1866,(R u126 Z2794 126),(R Z3926 u76 76)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4031 u23 23),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u95 Z1172 95),Z2056,Z3325⟩,⟨⟨(R u1 Z424 1),Z4139,(R u1 Z424 1),(R u1 Z424 1)⟩,(R Z1391 u123 123),Z2283,Z3642⟩,⟨Z671,(R u34 (R u1 Z1669 1) 34),(R (R Z2641 u119 119) u123 123),Z3835⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R Z1900 u97 97),(R (R Z2909 u119 119) u128 128),Z3945⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4054,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1235,Z2089,Z3462⟩,⟨Z517,(R (R Z1446 u76 76) u96 96),Z2333,Z3718⟩,⟨Z752,Z1769,Z2680,Z3868⟩,⟨(R u18 Z971 18),Z1959,(R (R Z2960 u123 123) u125 125),Z3965⟩⟩,⟨⟨⟨Z305,Z4095,Z305,Z305⟩,Z1280,(R u34 Z2125 34),Z3521⟩,⟨Z558,(R u95 Z1487 95),Z2449,Z3763⟩,⟨Z786,(R u34 Z1800 34),Z2736,Z3906⟩,⟨Z1032,(R (R Z2008 u111 111) u119 119),(R u126 Z3010 126),Z3985⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4014,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1113 82),Z2041,(R u63 Z3269 63)⟩,⟨⟨Z363,Z4124,Z363,Z363⟩,Z1343,(R u108 Z2252 108),Z3614⟩,⟨Z638,(R (R u95 Z1600 95) u96 96),(R u34 (R u18 Z2561 18) 34),Z3809⟩,⟨(R u82 (R u65 Z859 65) 82),Z1874,Z2871,(R Z3931 u76 76)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4038,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u32 Z1197 32),Z2060,Z3335⟩,⟨⟨(R u65 Z446 65),Z4147,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u32 Z1400 32),(R Z2299 u61 61),Z3663⟩,⟨(R Z720 u110 110),(R u98 Z1735 98),(R (R Z2646 u119 119) u123 123),Z3842⟩,⟨(R Z938 u23 23),(R u34 Z1906 34),Z2920,Z3951⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4059,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1242,Z2096,Z3467⟩,⟨Z522,Z1464,(R Z2355 u62 62),Z3724⟩,⟨(R u95 Z764 95),Z1779,Z2691,Z3882⟩,⟨(R u18 Z981 18),Z1971,Z2968,Z3971⟩⟩,⟨⟨⟨(R Z323 u23 23),Z4104,(R Z323 u23 23),(R Z323 u23 23)⟩,(R u18 Z1290 18),(R u98 Z2151 98),Z3553⟩,⟨Z568,(R u32 Z1503 32),Z2459,Z3774⟩,⟨Z790,(R Z1824 u44 44),(R (R Z2752 u119 119) u125 125),Z3912⟩,⟨Z1053,Z2013,(R (R Z3092 u44 44) u59 59),Z3994⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4022 u23 23),Z88,Z88⟩,(R u82 Z1121 82),Z2045,(R u63 (R u32 Z3273 32) 63)⟩,⟨⟨Z388,Z4129,Z388,Z388⟩,(R Z1362 u31 31),(R u108 Z2261 108),Z3619⟩,⟨Z653,(R u32 (R Z1627 u31 31) 32),(R (R Z2615 u55 55) u59 59),Z3817⟩,⟨(R u18 Z891 18),Z1882,(R Z2881 u55 55),(R Z3936 u76 76)⟩⟩,⟨⟨⟨Z174,Z4042,Z174,Z174⟩,(R Z1205 u23 23),Z2067,Z3384⟩,⟨⟨(R u65 Z452 65),Z4155,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u32 Z1407 32),(R (R (R Z2323 u110 110) u111 111) u125 125),Z3684⟩,⟨Z725,Z1746,Z2655,Z3849⟩,⟨Z953,(R u34 Z1917 34),(R (R Z2933 u59 59) u61 61),Z3956⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4063,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1254,Z2103,Z3493⟩,⟨Z529,(R (R Z1471 u31 31) u61 61),(R u63 Z2392 63),Z3738⟩,⟨Z778,Z1789,(R Z2699 u114 114),Z3886⟩,⟨(R u82 Z997 82),(R Z1983 u55 55),(R Z2991 u62 62),Z3976⟩⟩,⟨⟨⟨Z335,Z4109,Z335,Z335⟩,(R u18 Z1303 18),Z2170,Z3574⟩,⟨(R Z590 u44 44),(R u126 Z1533 126),Z2488,Z3789⟩,⟨Z795,(R u108 (R u98 Z1836 98) 108),(R Z2778 u62 62),Z3916⟩,⟨Z1071,Z2018,(R Z3097 u44 44),Z3998⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z4026 u23 23),(R u1 Z101 1),(R u1 Z101 1)⟩,Z1161,Z2052,Z3319⟩,⟨⟨(R u1 Z417 1),Z4135,(R u1 Z417 1),(R u1 Z417 1)⟩,(R (R Z1367 u31 31) u59 59),(R u108 (R Z2273 u76 76) 108),Z3635⟩,⟨Z660,(R u32 (R Z1631 u31 31) 32),Z2623,Z3829⟩,⟨(R u82 Z903 82),Z1892,Z2901,Z3941⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4047,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1218,Z2080,Z3437⟩,⟨⟨Z512,Z4162,Z512,Z512⟩,Z1424,(R (R Z2327 u110 110) u125 125),Z3691⟩,⟨(R Z747 u31 31),Z1763,Z2670,Z3861⟩,⟨Z964,(R u98 Z1943 98),Z2946,Z3961⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4085,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1268,(R Z2114 u97 97),Z3500⟩,⟨Z551,(R u95 Z1476 95),(R u63 Z2399 63),Z3756⟩,⟨Z782,(R Z1794 u97 97),(R (R Z2722 u55 55) u61 61),(R Z3900 u23 23)⟩,⟨(R u82 Z1008 82),Z1991,(R u126 Z2997 126),(R Z3981 u23 23)⟩⟩,⟨⟨⟨Z342,Z4114,Z342,Z342⟩,Z1311,(R (R Z2193 u44 44) u59 59),Z3579⟩,⟨Z622,(R u126 Z1546 126),Z2513,Z3797⟩,⟨Z812,(R u98 Z1841 98),Z2783,(R Z3921 u76 76)⟩,⟨(R u18 Z1081 18),Z2025,(R (R u126 (R (R Z3224 u110 110) u125 125) 126) u128 128),Z4006⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4011,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1103 82),Z2034,(R (R u126 (R Z3229 u110 110) 126) u128 128)⟩,⟨⟨Z353,Z4120,Z353,Z353⟩,(R u82 Z1325 82),(R u108 Z2205 108),Z3596⟩,⟨Z633,(R u127 (R u95 Z1597 95) 127),(R u34 (R u18 Z2551 18) 34),Z3805⟩,⟨(R u18 (R u1 Z836 1) 18),Z1867,(R u126 Z2799 126),(R Z3928 u76 76)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4032 u23 23),(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z1178 u119 119),Z2057,Z3327⟩,⟨⟨(R u65 Z440 65),Z4141,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1394,Z2285,Z3644⟩,⟨Z694,(R u34 Z1714 34),(R (R Z2642 u119 119) u123 123),Z3837⟩,⟨Z917,(R Z1901 u97 97),(R (R Z2910 u119 119) u128 128),Z3947⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4055,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1236,Z2091,Z3463⟩,⟨Z518,Z1447,Z2342,Z3719⟩,⟨(R u95 Z753 95),Z1770,Z2681,Z3875⟩,⟨(R u18 Z972 18),Z1962,(R (R Z2961 u123 123) u125 125),Z3967⟩⟩,⟨⟨⟨Z309,Z4097,Z309,Z309⟩,Z1282,(R u34 Z2134 34),Z3524⟩,⟨(R Z559 u76 76),Z1500,Z2450,Z3764⟩,⟨(R u32 Z787 32),(R u34 Z1802 34),(R (R Z2747 u119 119) u125 125),Z3907⟩,⟨Z1043,(R (R Z2009 u111 111) u119 119),(R Z3015 u114 114),Z3986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4017 u23 23),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1115 82),Z2042,(R u63 Z3270 63)⟩,⟨⟨Z372,Z4125,Z372,Z372⟩,Z1344,(R u108 Z2254 108),Z3616⟩,⟨Z645,(R u32 Z1617 32),Z2594,Z3810⟩,⟨(R u82 (R u65 Z862 65) 82),Z1875,Z2875,(R Z3932 u76 76)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4039,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u32 Z1199 32),Z2063,Z3337⟩,⟨⟨(R u65 Z447 65),Z4149,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u32 Z1401 32),(R Z2300 u61 61),Z3665⟩,⟨(R Z722 u110 110),(R u98 Z1736 98),Z2647,Z3845⟩,⟨(R Z940 u23 23),(R u34 Z1910 34),Z2921,Z3952⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4060,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1247,Z2097,Z3488⟩,⟨Z524,(R Z1468 u31 31),(R u63 Z2385 63),Z3733⟩,⟨(R u95 Z767 95),Z1780,Z2692,Z3883⟩,⟨(R u18 Z982 18),(R Z1979 u55 55),Z2969,Z3972⟩⟩,⟨⟨⟨Z330,Z4105,Z330,Z330⟩,(R u18 Z1293 18),(R u108 (R u98 Z2157 98) 108),Z3559⟩,⟨Z571,(R u32 Z1512 32),(R Z2460 u44 44),Z3784⟩,⟨(R u32 Z791 32),(R u98 Z1826 98),Z2753,Z3913⟩,⟨Z1059,Z2014,(R Z3093 u59 59),Z3995⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z4023 u23 23),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u95 Z1157 95),Z2046,(R u63 (R u32 Z3274 32) 63)⟩,⟨⟨Z402,Z4130,Z402,Z402⟩,(R (R Z1363 u31 31) u59 59),(R u108 Z2266 108),Z3620⟩,⟨Z654,(R u32 (R Z1628 u31 31) 32),(R (R Z2616 u55 55) u59 59),Z3823⟩,⟨(R u18 (R Z900 u2 2) 18),Z1886,(R Z2883 u55 55),(R Z3937 u76 76)⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u76 76),Z4044,(R (R Z189 u66 66) u76 76),(R (R Z189 u66 66) u76 76)⟩,Z1212,Z2070,Z3385⟩,⟨⟨Z455,Z4156,Z455,Z455⟩,(R u32 Z1411 32),(R (R Z2324 u110 110) u111 111),Z3686⟩,⟨Z729,Z1751,Z2656,Z3854⟩,⟨Z961,(R u34 Z1922 34),(R (R Z2934 u59 59) u61 61),Z3957⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4079,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1259,Z2106,Z3495⟩,⟨Z530,(R (R Z1473 u31 31) u61 61),(R u63 Z2394 63),Z3739⟩,⟨Z779,Z1790,Z2700,(R Z3895 u76 76)⟩,⟨(R u82 Z998 82),(R Z1984 u55 55),(R u126 Z2992 126),Z3977⟩⟩,⟨⟨⟨Z336,Z4110,Z336,Z336⟩,(R u18 Z1305 18),Z2183,Z3575⟩,⟨Z618,(R u126 Z1535 126),Z2499,Z3791⟩,⟨(R u32 Z796 32),(R u98 Z1837 98),(R Z2779 u62 62),(R Z3918 u76 76)⟩,⟨Z1074,Z2019,(R u108 Z3111 108),Z3999⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R Z4028 u23 23),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u95 Z1163 95),Z2053,Z3321⟩,⟨⟨(R u1 Z420 1),Z4136,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u95 Z1368 95),(R u108 (R Z2275 u76 76) 108),Z3637⟩,⟨Z663,(R u34 (R u1 Z1663 1) 34),Z2624,Z3830⟩,⟨(R u82 Z906 82),Z1893,Z2904,Z3942⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4048,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1224,Z2083,Z3439⟩,⟨⟨Z513,Z4163,Z513,Z513⟩,Z1429,(R (R Z2328 u111 111) u125 125),Z3703⟩,⟨(R Z748 u31 31),Z1764,Z2673,Z3862⟩,⟨Z967,(R u98 Z1950 98),Z2947,Z3962⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4087,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1271,(R Z2115 u97 97),Z3503⟩,⟨Z554,Z1478,(R u63 Z2401 63),Z3758⟩,⟨(R u32 Z783 32),(R Z1795 u97 97),(R (R Z2724 u55 55) u61 61),Z3901⟩,⟨(R u82 Z1009 82),Z1997,(R u126 Z2998 126),(R Z3982 u23 23)⟩⟩,⟨⟨⟨Z344,Z4115,Z344,Z344⟩,(R u82 Z1316 82),(R (R Z2195 u44 44) u59 59),Z3589⟩,⟨Z628,(R Z1547 u96 96),Z2525,Z3799⟩,⟨Z818,Z1852,(R u126 Z2787 126),(R (R Z3922 u23 23) u76 76)⟩,⟨(R u18 Z1083 18),Z2026,(R (R u126 (R Z3225 u125 125) 126) u128 128),Z4007⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4012,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1107 82),Z2039,(R u63 Z3235 63)⟩,⟨⟨Z359,Z4121,Z359,Z359⟩,(R u82 Z1332 82),(R (R Z2222 u111 111) u123 123),Z3602⟩,⟨Z634,(R u127 (R u95 Z1598 95) 127),(R u34 (R u18 Z2557 18) 34),Z3806⟩,⟨(R u18 (R u1 Z838 1) 18),Z1868,(R Z2802 u114 114),(R Z3929 u76 76)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4034,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1182,Z2058,Z3328⟩,⟨⟨(R u65 Z441 65),Z4143,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u32 Z1395 32),Z2294,Z3649⟩,⟨Z700,(R u34 Z1719 34),(R Z2643 u119 119),Z3840⟩,⟨Z926,(R Z1903 u97 97),(R Z2911 u128 128),Z3949⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4056,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1239,Z2093,Z3464⟩,⟨Z519,Z1452,Z2344,Z3721⟩,⟨(R u95 Z756 95),Z1777,Z2682,Z3880⟩,⟨(R u18 Z973 18),Z1965,(R (R Z2964 u123 123) u125 125),Z3969⟩⟩,⟨⟨⟨Z315,Z4099,Z315,Z315⟩,Z1286,(R u34 Z2135 34),Z3525⟩,⟨(R Z561 u76 76),(R u32 Z1501 32),(R Z2456 u44 44),Z3765⟩,⟨Z788,(R u34 Z1811 34),(R (R Z2748 u119 119) u125 125),Z3908⟩,⟨(R Z1044 u23 23),(R (R Z2010 u111 111) u119 119),Z3071,Z3989⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4018 u23 23),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1119 82),Z2043,(R u63 (R u32 Z3271 32) 63)⟩,⟨⟨Z383,Z4127,Z383,Z383⟩,Z1349,(R u108 Z2255 108),Z3617⟩,⟨Z648,(R u32 Z1618 32),Z2597,Z3813⟩,⟨(R u82 (R u65 Z864 65) 82),Z1880,Z2878,(R Z3934 u76 76)⟩⟩,⟨⟨⟨Z139,Z4040,Z139,Z139⟩,(R u32 Z1200 32),Z2064,Z3339⟩,⟨⟨(R u65 Z449 65),Z4153,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1404,(R Z2302 u61 61),Z3670⟩,⟨(R Z723 u110 110),(R u98 Z1739 98),Z2652,Z3847⟩,⟨Z950,(R u34 Z1911 34),Z2922,Z3953⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4061,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1248,Z2100,Z3489⟩,⟨Z525,(R (R Z1469 u31 31) u61 61),(R u63 Z2388 63),Z3735⟩,⟨(R Z772 u111 111),Z1781,(R Z2696 u114 114),Z3884⟩,⟨(R u18 Z983 18),Z1980,Z2981,Z3973⟩⟩,⟨⟨⟨Z331,Z4106,Z331,Z331⟩,(R u18 Z1297 18),(R u108 (R u98 Z2158 98) 108),Z3564⟩,⟨Z586,(R u32 Z1514 32),(R u108 Z2479 108),Z3786⟩,⟨(R u32 Z793 32),(R u108 (R u98 Z1827 98) 108),Z2756,Z3914⟩,⟨Z1065,Z2016,(R (R Z3094 u44 44) u59 59),Z3996⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z4024 u23 23),(R u1 Z99 1),(R u1 Z99 1)⟩,Z1158,Z2047,Z3317⟩,⟨⟨Z403,Z4131,Z403,Z403⟩,(R (R Z1364 u31 31) u59 59),(R u108 Z2270 108),Z3632⟩,⟨Z657,(R u32 (R Z1629 u31 31) 32),(R (R Z2619 u55 55) u59 59),Z3826⟩,⟨(R u82 Z901 82),Z1887,(R Z2884 u55 55),(R Z3938 u76 76)⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u76 76),Z4045,(R (R Z191 u66 66) u76 76),(R (R Z191 u66 66) u76 76)⟩,Z1214,Z2076,Z3432⟩,⟨⟨Z469,Z4158,Z469,Z469⟩,(R u32 Z1412 32),(R (R (R Z2325 u110 110) u111 111) u125 125),Z3689⟩,⟨Z735,Z1752,Z2664,Z3858⟩,⟨Z962,(R u98 Z1932 98),(R (R Z2935 u59 59) u61 61),Z3958⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4081,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1260,Z2109,Z3496⟩,⟨Z531,(R u95 Z1474 95),(R u63 Z2396 63),Z3745⟩,⟨(R u32 Z780 32),Z1791,Z2707,Z3897⟩,⟨(R u82 Z1000 82),Z1985,Z2994,Z3978⟩⟩,⟨⟨⟨Z340,Z4111,Z340,Z340⟩,(R u18 Z1306 18),Z2185,Z3577⟩,⟨Z620,(R u126 Z1536 126),Z2511,Z3793⟩,⟨(R u32 Z797 32),(R u108 (R u98 Z1839 98) 108),(R u126 Z2781 126),(R Z3919 u76 76)⟩,⟨Z1076,Z2020,(R (R Z3119 u123 123) u128 128),Z4000⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R Z4029 u23 23),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u95 Z1166 95),Z2054,Z3323⟩,⟨⟨(R u1 Z421 1),Z4137,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u95 Z1372 95),Z2276,Z3639⟩,⟨Z664,(R u34 (R u1 Z1666 1) 34),Z2630,Z3831⟩,⟨(R u82 Z907 82),Z1894,(R (R Z2906 u119 119) u128 128),(R Z3943 u23 23)⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4051,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1227,Z2086,Z3458⟩,⟨⟨Z515,Z4165,Z515,Z515⟩,(R (R Z1443 u76 76) u96 96),Z2330,Z3706⟩,⟨(R Z749 u31 31),Z1765,Z2678,Z3864⟩,⟨Z969,(R Z1955 u110 110),Z2948,(R Z3963 u23 23)⟩⟩,⟨⟨⟨Z300,Z4091,Z300,Z300⟩,Z1274,Z2117,Z3505⟩,⟨Z556,(R u95 Z1484 95),(R u63 Z2402 63),Z3760⟩,⟨Z784,(R Z1796 u97 97),(R (R Z2726 u55 55) u61 61),Z3902⟩,⟨Z1021,(R (R Z2005 u111 111) u119 119),(R u126 Z3003 126),Z3983⟩⟩,⟨⟨⟨Z345,Z4116,Z345,Z345⟩,(R u82 Z1319 82),(R Z2196 u59 59),Z3591⟩,⟨Z630,(R u127 (R u95 Z1592 95) 127),(R (R Z2537 u97 97) u114 114),Z3800⟩,⟨(R (R Z824 u76 76) u96 96),Z1854,(R u126 Z2788 126),(R Z3923 u76 76)⟩,⟨(R u18 Z1087 18),Z2028,(R (R u126 (R (R Z3226 u110 110) u125 125) 126) u128 128),Z4008⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
