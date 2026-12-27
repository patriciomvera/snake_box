import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2451688 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 119857371365406) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 123705863905425) (lf 15638012041) (lf 1941613)) (node (node (lf 87420906365067) (lf 827459) (lf 87420906365067) (lf 87420906365067)) (lf 3288703019) (lf 6241820693) (lf 2056379)) (node (lf 47832447049751) (lf 1107986125593821334) (lf 9150593986187843240136) (lf 3408183)) (node (lf 14832378011) (lf 139100906021037) (lf 123710025212113) (lf 3285391))) (node (node (node (lf 4765048839) (lf 14362001443) (lf 4765048839) (lf 4765048839)) (lf 1417379) (lf 14027432139) (lf 1900752)) (node (node (lf 114909770817679) (lf 126458199326806) (lf 114909770817679) (lf 114909770817679)) (lf 1392806) (lf 1540279456911474710) (lf 2023647)) (node (lf 118209782210711) (lf 136901614297269) (lf 122610245001371) (lf 3522881)) (node (lf 10551681742394114621454) (lf 106115557171361) (lf 958565) (lf 3219847))) (node (node (node (lf 900812294652502150) (lf 117659958689846) (lf 900812294652502150) (lf 900812294652502150)) (lf 127004935774343) (lf 5302181903) (lf 139104664330421)) (node (node (lf 14161191059) (lf 16643981413) (lf 14161191059) (lf 14161191059)) (lf 102816619585683) (lf 53332287348821) (lf 3178765)) (node (lf 6789122479188201341064) (lf 9150418326558640242840) (lf 12839492374438441812044) (lf 3342675)) (node (lf 999887088878043286) (lf 1876173) (lf 128108608413863) (lf 9664315408))) (node (node (node (lf 13624369291) (lf 126456320278586) (lf 13624369291) (lf 13624369291)) (lf 15637749927) (lf 6107603027) (lf 1693419988130136120)) (node (lf 14295670933) (lf 12685058197) (lf 123709622509781) (lf 3522847)) (node (lf 12550660251) (lf 1126003273486385306) (lf 16980353229) (lf 3375457)) (node (lf 10805829777) (lf 1646665) (lf 16712016073) (lf 10201186328)))) (node (node (node (node (lf 1204363) (lf 126454441230366) (lf 1204363) (lf 1204363)) (lf 319523) (lf 50033081278475) (lf 1941677)) (node (node (lf 10671497359) (lf 14362001486) (lf 10671497359) (lf 10671497359)) (lf 4094042157) (lf 16443416787) (lf 1711436585663037500)) (node (lf 118207768879251) (lf 35737953558569) (lf 9150593986187843141784) (lf 3359035)) (node (lf 14832377997) (lf 12953559213) (lf 123709622460577) (lf 3391859))) (node (node (node (lf 10134610055) (lf 15033172003) (lf 10134610055) (lf 10134610055)) (lf 1876137) (lf 15906513101) (lf 203417436569650)) (node (node (lf 936836693155233932) (lf 14630559834) (lf 936836693155233932) (lf 936836693155233932)) (lf 11409866894) (lf 135804250415315) (lf 3195139)) (node (lf 7896026205551422750854) (lf 101717107875993) (lf 9224371956933029609626) (lf 3227973)) (node (lf 1288046537603203086) (lf 12953551008) (lf 2007269) (lf 3441021))) (node (node (node (lf 5033287691) (lf 15369420854) (lf 5033287691) (lf 5033287691)) (lf 127005875298439) (lf 53331750412361) (lf 1135041811574325428)) (node (node (lf 12013756563) (lf 136354877866086) (lf 12013756563) (lf 12013756563)) (lf 1482805) (lf 66526963769431) (lf 3195157)) (node (lf 7969822190145161576584) (lf 1414163272303001642) (lf 15101305051) (lf 3490135)) (node (lf 1318945) (lf 47834058006599) (lf 1108013067185963206) (lf 9664503824))) (node (node (node (lf 9731940491) (lf 12885540928) (lf 9731940491) (lf 9731940491)) (lf 1044936279962468488) (lf 120410953392339) (lf 136905641238713)) (node (lf 30238247673875) (lf 11437233557518980268054) (lf 136904298930391) (lf 3309861)) (node (lf 12550627467) (lf 35738222026797) (lf 15101321375) (lf 3514795)) (node (lf 106113677910169) (lf 5436416009) (lf 16846266595) (lf 15369175064)))) (node (node (node (node (lf 1105927) (lf 12215148598) (lf 1105927) (lf 1105927)) (lf 1368227) (lf 14698504331) (lf 16980484269)) (node (node (lf 1187857) (lf 1876046) (lf 1187857) (lf 1187857)) (lf 11611234445) (lf 14564368533) (lf 139104664527037)) (node (lf 100615582834823) (lf 66524279136281) (lf 51133398212635) (lf 3506491)) (node (lf 846764701211852940) (lf 16980091053) (lf 1013431976446263456) (lf 3252619))) (node (node (node (lf 13355901063) (lf 16643981347) (lf 13355901063) (lf 13355901063)) (lf 1026919682631073954) (lf 15906480269) (lf 8389599349)) (node (node (lf 3422724115) (lf 138553095848026) (lf 3422724115) (lf 3422724115)) (lf 1466419) (lf 122609976533143) (lf 3326211)) (node (lf 84628054252200188107210760) (lf 136902151184565) (lf 53332555817045) (lf 3342663)) (node (lf 122606352326807) (lf 680003) (lf 7047274567) (lf 83572547584016))) (node (node (node (lf 9597722763) (lf 105565599039546) (lf 9597722763) (lf 9597722763)) (lf 3825541159) (lf 14027432081) (lf 16577781975)) (node (lf 1243039680132456466) (lf 4094074901) (lf 66526426882073) (lf 3490073)) (node (lf 32437673615371) (lf 103916399648939) (lf 14832853197) (lf 3359067)) (node (lf 35736342749201) (lf 47834057990151) (lf 1108012517094375590) (lf 138548129792016))) (node (node (node (lf 13758734477) (lf 15369502784) (lf 13758734477) (lf 13758734477)) (lf 11611234443) (lf 117661972979858) (lf 1121531563521933496)) (node (lf 30238247673863) (lf 1396146124410372118) (lf 136903762043033) (lf 3309863)) (node (lf 120407194820755) (lf 68723839311917) (lf 1008928926708973726) (lf 3309923)) (node (lf 123708011454623) (lf 14564270279) (lf 15906463915) (lf 10603487262)))) (node (node (node (node (lf 2617368583) (lf 12886237248) (lf 2617368583) (lf 2617368583)) (lf 368675) (lf 6241787981) (lf 15839592656)) (node (node (lf 79724190736521) (lf 119861129461846) (lf 79724190736521) (lf 79724190736521)) (lf 15906218125) (lf 1761367) (lf 1139548160517701820)) (node (lf 118208171532435) (lf 66524816023593) (lf 1558295504352788506) (lf 3408193)) (node (lf 990895282450497676) (lf 1441187618913452080) (lf 126459139874978) (lf 3449251))) (node (node (node (lf 110511187370119) (lf 102266795671606) (lf 110511187370119) (lf 110511187370119)) (lf 11342766215) (lf 44535523106831) (lf 68727597867061)) (node (node (lf 5570453523) (lf 136354475212896) (lf 5570453523) (lf 5570453523)) (lf 92484965266054652776169490) (lf 9076770979996205891734) (lf 3514795)) (node (lf 101715094446217) (lf 136902151184537) (lf 68725718605901) (lf 3457359)) (node (lf 122606218076303) (lf 1679561) (lf 128108608643271) (lf 100065222246416))) (node (node (node (lf 10403045515) (lf 119859250413626) (lf 10403045515) (lf 10403045515)) (lf 7046832169) (lf 15101206673) (lf 2039929)) (node (lf 117110136283283) (lf 16443154611) (lf 66526963769417) (lf 3408159)) (node (lf 50031738707979) (lf 138001260044443) (lf 139103322218701) (lf 3539291)) (node (lf 53328528744465) (lf 118210990497927) (lf 15638257865) (lf 100065759117336))) (node (node (node (lf 43432789811215) (lf 639043) (lf 43432789811215) (lf 43432789811215)) (lf 1532075) (lf 5973385299) (lf 2072827)) (node (lf 47830836371475) (lf 828762948696850582) (lf 136904298930377) (lf 3211569)) (node (lf 120409073868947) (lf 139101174472891) (lf 1585320401323032608) (lf 3309929)) (node (lf 12953329809) (lf 15638077641) (lf 137454793015466) (lf 105563719991326))))) (node (node (node (node (node (lf 1138823) (lf 123155906297886) (lf 1138823) (lf 1138823)) (lf 123708011454617) (lf 8560262142083443769480) (lf 1639370194458083372)) (node (node (lf 9731956875) (lf 15435874371) (lf 9731956875) (lf 9731956875)) (lf 4094009387) (lf 7852433429) (lf 16846119099)) (node (lf 47832446984199) (lf 1515577) (lf 8265118743802991411352) (lf 3424567)) (node (lf 10403094669) (lf 16980091067) (lf 123710025179345) (lf 3309935))) (node (node (node (lf 9597689991) (lf 14362632278) (lf 9597689991) (lf 9597689991)) (lf 1482915) (lf 14832738507) (lf 15839592656)) (node (node (lf 114909770817677) (lf 136353804124246) (lf 114909770817677) (lf 114909770817677)) (lf 11409866894) (lf 1540279456911376406) (lf 16779231454)) (node (lf 118209782145159) (lf 106115288719529) (lf 9224371956933029675210) (lf 3547567)) (node (lf 1288047087694594070) (lf 106115490054304) (lf 1876195) (lf 3375485))) (node (node (node (lf 1138699) (lf 119858981978166) (lf 1138699) (lf 1138699)) (lf 12282290311) (lf 12322785372643846045710) (lf 1135043461982748884)) (node (node (lf 10403111059) (lf 16644874360) (lf 10403111059) (lf 10403111059)) (lf 837769598330101922) (lf 66526426882133) (lf 3244303)) (node (lf 7969714099905612644488) (lf 9150449853405299277976) (lf 123709890978005) (lf 3359063)) (node (lf 999887088878043278) (lf 1876181) (lf 135805190037671) (lf 117657408552976))) (node (node (node (lf 13624500363) (lf 136351925076026) (lf 13624500363) (lf 13624500363)) (lf 12416524425) (lf 6107619411) (lf 1693419987324829752)) (node (lf 954862087250813074) (lf 16443220149) (lf 136903762043093) (lf 3178789)) (node (lf 14698143899) (lf 1126002723126591642) (lf 9298167940976811344076) (lf 3408225)) (node (lf 12953329823) (lf 5436416071) (lf 16712016041) (lf 117657945423896)))) (node (node (node (node (lf 1335435) (lf 136350046027806) (lf 1335435) (lf 1335435)) (lf 352291) (lf 12175202411205714526218) (lf 16980484301)) (node (node (lf 10671480971) (lf 14630469710) (lf 10671480971) (lf 10671480971)) (lf 7315267629) (lf 14295916693) (lf 1711436585662906428)) (node (lf 87421443301511) (lf 35737953558553) (lf 9150593986187708924056) (lf 3391803)) (node (lf 14832607393) (lf 139101174472877) (lf 1013431976714764496) (lf 3424627))) (node (node (node (lf 11208351879) (lf 15033720928) (lf 11208351879) (lf 11208351879)) (lf 1482925) (lf 14027432077) (lf 203417436438578)) (node (node (lf 936836693155233928) (lf 15369715802) (lf 936836693155233928) (lf 936836693155233928)) (lf 35737416605713) (lf 119311441748119) (lf 3227907)) (node (lf 1253401) (lf 136901614297257) (lf 9224362949183415074970) (lf 3260741)) (node (lf 88521357615255) (lf 12953518240) (lf 1892455) (lf 3506557))) (node (node (node (lf 2885902347) (lf 126456051843126) (lf 2885902347) (lf 2885902347)) (lf 8486322021408760414342) (lf 53331750412305) (lf 16712130791)) (node (node (lf 14161240211) (lf 138553901154406) (lf 14161240211) (lf 14161240211)) (lf 7852171315) (lf 53332287348761) (lf 3277077)) (node (lf 7969822190145161560200) (lf 1414163272303001626) (lf 139103053766869) (lf 3539287)) (node (lf 18144022437905) (lf 43435608825863) (lf 1108013067185963174) (lf 15369109520))) (node (node (node (lf 13758472331) (lf 117660629778496) (lf 13758472331) (lf 13758472331)) (lf 1400875) (lf 118211795902611) (lf 136905641107641)) (node (lf 47830433718291) (lf 1396146674501828646) (lf 123709622509721) (lf 3326245)) (node (lf 14698111115) (lf 68723839311931) (lf 14967070935) (lf 3539297)) (node (lf 123705863954585) (lf 7047159881) (lf 15906660555) (lf 126454038577176)))) (node (node (node (node (lf 1006706695) (lf 12482723875) (lf 1006706695) (lf 1006706695)) (lf 1400995) (lf 119860459298954) (lf 843855)) (node (node (lf 44533509398543) (lf 15435874382) (lf 44533509398543) (lf 44533509398543)) (lf 15906218155) (lf 16443482325) (lf 1139548161054703836)) (node (lf 118207768879239) (lf 35737953542169) (lf 1558296054712647754) (lf 3522875)) (node (lf 990879889287708812) (lf 9298023808194401697964) (lf 1013430876934635680) (lf 3375481))) (node (node (node (lf 13356032135) (lf 16644333688) (lf 13356032135) (lf 13356032135)) (lf 1368103) (lf 8707854109071898132620) (lf 8121131093)) (node (node (lf 5570207763) (lf 15033213024) (lf 5570207763) (lf 5570207763)) (lf 3691421747) (lf 9076798002144061571270) (lf 3350935)) (node (lf 84122774184073) (lf 136901614280857) (lf 53332555817037) (lf 3162443)) (node (lf 122606352326799) (lf 811075) (lf 7047274535) (lf 86871082516496))) (node (node (node (lf 10403029131) (lf 12482797626) (lf 10403029131) (lf 10403029131)) (lf 7046766631) (lf 15101206729) (lf 16577781943)) (node (lf 10268876947) (lf 12416622771) (lf 66526963769429) (lf 3522841)) (node (lf 50029859659787) (lf 138001394393267) (lf 16980353243) (lf 3391835)) (node (lf 53328528793617) (lf 56630687883271) (lf 1908841) (lf 86871619387416))) (node (node (node (lf 918828891648401546) (lf 126456722931776) (lf 918828891648401546) (lf 918828891648401546)) (lf 1417387) (lf 119860996235410) (lf 1121531563521802424)) (node (lf 47830433718279) (lf 101717107957927) (lf 136904298930389) (lf 3244331)) (node (lf 102815008776331) (lf 106115557187765) (lf 1843297) (lf 3342691)) (node (lf 10805780625) (lf 15638012103) (lf 16846184619) (lf 10940039198)))) (node (node (node (node (lf 4764852231) (lf 1335363) (lf 4764852231) (lf 4764852231)) (lf 368681) (lf 7315529805) (lf 1933544)) (node (node (lf 114908697059469) (lf 123159664394326) (lf 114908697059469) (lf 114908697059469)) (lf 1062952877763674252) (lf 48934106587159) (lf 1139544861982818492)) (node (lf 118209782145171) (lf 66524816023577) (lf 122610379350219) (lf 3440961)) (node (lf 990895282853150860) (lf 1441187618913452064) (lf 827491) (lf 3506553))) (node (node (node (lf 92919001391241) (lf 105565330604086) (lf 92919001391241) (lf 92919001391241)) (lf 15503532199) (lf 5436465167) (lf 139104933028053)) (node (node (lf 10134659219) (lf 138553498501216) (lf 10134659219) (lf 10134659219)) (lf 102816619602099) (lf 9076798002144061472918) (lf 3547567)) (node (lf 119307280490633) (lf 136901614182553) (lf 68725987057749) (lf 3539279)) (node (lf 122606218043535) (lf 1745097) (lf 128108608643239) (lf 102264245534736))) (node (node (node (lf 11476787339) (lf 123157785346106) (lf 11476787339) (lf 11476787339)) (lf 7046897705) (lf 1008921229187940496) (lf 66528305946681)) (node (lf 12147957909) (lf 12685090997) (lf 66526963769369) (lf 3440927)) (node (lf 10404369013426299748362) (lf 846779546229620890) (lf 15101305037) (lf 3178845)) (node (lf 53330676293657) (lf 127008023044231) (lf 15638257833) (lf 102264782405656))) (node (node (node (lf 43432789794827) (lf 14362001475) (lf 43432789794827) (lf 43432789794827)) (lf 1400971) (lf 6241820755) (lf 16980599003)) (node (lf 47832446984211) (lf 1107986675685277862) (lf 123709622395033) (lf 3309873)) (node (lf 120409073868939) (lf 12685107381) (lf 1585320401054597152) (lf 3244397)) (node (lf 15100813457) (lf 14027399305) (lf 129757540335786) (lf 10603749406))))) (node (node (node (node (node (lf 1204359) (lf 10604027934) (lf 1204359) (lf 1204359)) (lf 123708011454609) (lf 1663051) (lf 2072813)) (node (node (lf 87420906365063) (lf 16643981379) (lf 87420906365063) (lf 87420906365063)) (lf 3020251149) (lf 14564368595) (lf 2072701)) (node (lf 87421443301523) (lf 35737953558581) (lf 9150593986187843240088) (lf 3506487)) (node (lf 14832328853) (lf 12953559221) (lf 123710025113761) (lf 3482023))) (node (node (node (lf 10134560903) (lf 14630469667) (lf 10134560903) (lf 10134560903)) (lf 1417385) (lf 15906480331) (lf 7852417075)) (node (node (lf 720655664502898824) (lf 138552827412566) (lf 720655664502898824) (lf 720655664502898824)) (lf 1392782) (lf 1540278906820018198) (lf 3162371)) (node (lf 7895918115861830975622) (lf 106115288719513) (lf 8191345281055680184474) (lf 3178821)) (node (lf 1288047087694594062) (lf 12953551032) (lf 1908965) (lf 3391869))) (node (node (node (lf 1812062219) (lf 123157516910646) (lf 1812062219) (lf 1812062219)) (lf 15503646887) (lf 1712209) (lf 1135043461982748852)) (node (node (lf 12013723795) (lf 16912449637) (lf 12013723795) (lf 12013723795)) (lf 819754100241744018) (lf 48934106603545) (lf 3457297)) (node (lf 7969822190145161576596) (lf 1531963) (lf 123709890977997) (lf 3408215)) (node (lf 999887088878010510) (lf 125358554317000) (lf 127008828350631) (lf 119856431841296))) (node (node (node (lf 7453250302387237781643) (lf 138550948364346) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 15637881001) (lf 5839151123) (lf 136905775456473)) (node (lf 1237015) (lf 16443154581) (lf 119311441764505) (lf 3195173)) (node (lf 12550627475) (lf 1548349) (lf 15101321435) (lf 3440993)) (node (lf 15100813471) (lf 5973352521) (lf 15638012073) (lf 119856968712216)))) (node (node (node (node (lf 1335443) (lf 138549069316126) (lf 1335443) (lf 1335443)) (lf 417827) (lf 14698520779) (lf 16980484269)) (node (node (lf 10671480967) (lf 15033172046) (lf 10671480967) (lf 10671480967)) (lf 7315365933) (lf 14832836821) (lf 1711436585126035516)) (node (lf 100615985504407) (lf 66524816023607) (lf 1794139) (lf 3440955)) (node (lf 12684796045) (lf 16980123837) (lf 1013431976714764448) (lf 3506547))) (node (node (node (lf 13355835527) (lf 15435874339) (lf 13355835527) (lf 13355835527)) (lf 1876141) (lf 15906611405) (lf 203416228479026)) (node (node (lf 936836693155217544) (lf 126458467762266) (lf 936836693155217544) (lf 936836693155217544)) (lf 35737416572945) (lf 122610110881991) (lf 3260675)) (node (lf 31338296188951) (lf 136901614297241) (lf 9224371956382669815962) (lf 3293509)) (node (lf 88521357615247) (lf 581699) (lf 7047274595) (lf 3539325))) (node (node (node (lf 5033385995) (lf 136351656640566) (lf 5033385995) (lf 5033385995)) (lf 1384489) (lf 15101206733) (lf 16712130775)) (node (node (lf 14161436819) (lf 138555109113976) (lf 14161436819) (lf 14161436819)) (lf 4094107701) (lf 66526426882121) (lf 3375385)) (node (lf 1269787) (lf 1414163272302936090) (lf 14832853205) (lf 3211609)) (node (lf 35736342749209) (lf 56630687899719) (lf 1044962122311188646) (lf 126453501706256))) (node (node (node (lf 11611021453) (lf 119859653066816) (lf 11611021453) (lf 11611021453)) (lf 1342096881098178570) (lf 120410819158163) (lf 136904835801273)) (node (lf 30238650343447) (lf 1396146674501828630) (lf 136903762043081) (lf 3162407)) (node (lf 14698373275) (lf 68723570860077) (lf 14967070879) (lf 3162467)) (node (lf 106113677910161) (lf 7047028745) (lf 15906660523) (lf 136349643374616)))) (node (node (node (node (lf 2617319431) (lf 12483584058) (lf 2617319431) (lf 2617319431)) (lf 1466531) (lf 5436448843) (lf 24562679886)) (node (node (lf 44533509398537) (lf 16643981390) (lf 44533509398537) (lf 44533509398537)) (lf 12684992653) (lf 16443416725) (lf 1139548161054703804)) (node (lf 118209782161559) (lf 66524816023605) (lf 1558296054712647706) (lf 3350935)) (node (lf 990895282853200020) (lf 1581121) (lf 1859683) (lf 3408249))) (node (node (node (lf 9740205152083120300038) (lf 16912449571) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 10847144904496058220550) (lf 5436465227) (lf 8121131061)) (node (node (lf 1812127763) (lf 15369764960) (lf 1812127763) (lf 1812127763)) (lf 3959873587) (lf 8191327264458147414166) (lf 3416479)) (node (lf 101715094462613) (lf 106115288604825) (lf 68725987057755) (lf 3342667)) (node (lf 87421577519247) (lf 630857) (lf 6913024071) (lf 9663963152))) (node (node (node (lf 11476770955) (lf 12482887738) (lf 11476770955) (lf 11476770955)) (lf 3825606697) (lf 123709085524113) (lf 16577650871)) (node (lf 99516071190675) (lf 12685058227) (lf 53332287332377) (lf 3244315)) (node (lf 50031738740763) (lf 103916399583387) (lf 139103322218709) (lf 3440987)) (node (lf 53330676293663) (lf 98531217785703672605851654) (lf 13282128667113555558440) (lf 10200834072))) (node (node (node (lf 1171471) (lf 136352327729216) (lf 1171471) (lf 1171471)) (lf 12550774955) (lf 119861130453138) (lf 1121531562716496056)) (node (lf 47832447000599) (lf 101717107957911) (lf 123709622493337) (lf 3309867)) (node (lf 120407194820747) (lf 106115557187757) (lf 1585320401323098192) (lf 3178857)) (node (lf 12953329817) (lf 13490512009) (lf 15235375275) (lf 100066161770526)))) (node (node (node (node (lf 2617434119) (lf 639011) (lf 2617434119) (lf 2617434119)) (lf 10773348927599370633250) (lf 7315628109) (lf 15839592656)) (node (node (lf 88520417992841) (lf 14362124374) (lf 88520417992841) (lf 88520417992841)) (lf 11476983951) (lf 47834326425623) (lf 2056439)) (node (lf 100615985488007) (lf 106115288719541) (lf 122610379350171) (lf 3473729)) (node (lf 1302559) (lf 1441187618913386528) (lf 860261) (lf 3539321))) (node (node (node (lf 110511187435657) (lf 12214362166) (lf 110511187435657) (lf 110511187435657)) (lf 100616656707719) (lf 5302214727) (lf 139104933028021)) (node (node (lf 10403094675) (lf 15435874405) (lf 10403094675) (lf 10403094675)) (lf 100617462112403) (lf 9076798001593970114710) (lf 3383707)) (node (lf 119309428007061) (lf 7084382990303170461848) (lf 68725987057741) (lf 3162451)) (node (lf 720663361889681550) (lf 1876169) (lf 135805324288199) (lf 105562780467216))) (node (node (node (lf 13624270987) (lf 12483076154) (lf 13624270987) (lf 13624270987)) (lf 12416524455) (lf 1728595) (lf 1693419988130267224)) (node (lf 14295441557) (lf 12416622741) (lf 66526426767385) (lf 3473695)) (node (lf 10671579283) (lf 1126003273486450858) (lf 16980386013) (lf 3244381)) (node (lf 53330676293649) (lf 117661167575174) (lf 136904835915977) (lf 105563317338136))) (node (node (node (lf 43432789794823) (lf 14630469699) (lf 43432789794823) (lf 43432789794823)) (lf 12550758539) (lf 6241853525) (lf 16980598971)) (node (lf 30238650327047) (lf 1107986675685277846) (lf 136904298930329) (lf 3277107)) (node (lf 8043618172539877081226) (lf 139100906021045) (lf 12986944727638820388896) (lf 3309933)) (node (lf 15101075617) (lf 15638143177) (lf 137454792818858) (lf 10603839518))))) (node (node (node (node (node (lf 1335431) (lf 15369224222) (lf 1335431) (lf 1335431)) (lf 1335331) (lf 50033081294923) (lf 1941709)) (node (node (lf 9731956871) (lf 16912449603) (lf 9731956871) (lf 9731956871)) (lf 7315234859) (lf 14832804051) (lf 1711436585663037532)) (node (lf 100615582834835) (lf 66524279136309) (lf 9150562459341049888920) (lf 3522871)) (node (lf 14832328845) (lf 139101174472885) (lf 123709890896033) (lf 3359091))) (node (node (node (lf 11208302727) (lf 14631067738) (lf 11208302727) (lf 11208302727)) (lf 1482921) (lf 14832771277) (lf 203417436569682)) (node (node (lf 7674566190327676371080) (lf 123159932829786) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1360014) (lf 119311441748167) (lf 3187075)) (node (lf 7896026202252887867526) (lf 136902151184567) (lf 9224371956933029675162) (lf 3195205)) (node (lf 1288047087694561294) (lf 106115490054304) (lf 1941733) (lf 3416479))) (node (node (node (lf 2885804043) (lf 12214640694) (lf 2885804043) (lf 2885804043)) (lf 15503515783) (lf 53331750412365) (lf 1117027413064843444)) (node (node (lf 14161207443) (lf 16913309820) (lf 14161207443) (lf 14161207443)) (lf 837768498751226002) (lf 53332287348809) (lf 3178773)) (node (lf 7969822186296669536392) (lf 33539064487963) (lf 139103322218715) (lf 3424599)) (node (lf 999886538786652302) (lf 1630279) (lf 135805189808295) (lf 123154966773776))) (node (node (node (lf 1207006484530044938) (lf 12885450816) (lf 1207006484530044938) (lf 1207006484530044938)) (lf 15637749897) (lf 102157552558725185994768402) (lf 136905641238745)) (node (lf 17044108140563) (lf 1499191) (lf 123709622509769) (lf 3227941)) (node (lf 14698111123) (lf 35738222026805) (lf 15101321431) (lf 3490145)) (node (lf 88521357598865) (lf 7047094345) (lf 9150634525732254580904) (lf 123155503644696)))) (node (node (node (node (lf 89070240874630) (lf 12214255651) (lf 89070240874630) (lf 89070240874630)) (lf 811043) (lf 120410282221707) (lf 16980484301)) (node (node (lf 711647915559436422) (lf 827470) (lf 711647915559436422) (lf 711647915559436422)) (lf 12684992683) (lf 16443449557) (lf 139104664527069)) (node (lf 118208171548823) (lf 66524279136297) (lf 51133398278171) (lf 3473723)) (node (lf 14832279693) (lf 16980091061) (lf 1013431976714698912) (lf 3539315))) (node (node (node (lf 11208417415) (lf 15436374118) (lf 11208417415) (lf 11208417415)) (lf 1876149) (lf 14832738445) (lf 2007157)) (node (node (lf 1812111379) (lf 136354072559706) (lf 1812111379) (lf 1812111379)) (lf 1369121227708629008) (lf 122609976631495) (lf 3293443)) (node (lf 84628054252200188107210772) (lf 106115288703129) (lf 1810525) (lf 3342661)) (node (lf 122606352326811) (lf 614467) (lf 57731273482279) (lf 3383707))) (node (node (node (lf 5033517067) (lf 138550679928886) (lf 5033517067) (lf 5033517067)) (lf 3288670247) (lf 123709085556881) (lf 16712130743)) (node (lf 7748434236364146507923) (lf 7852204085) (lf 48934106505241) (lf 3424537)) (node (lf 32437673615379) (lf 1414162721943142426) (lf 139103053766861) (lf 3293529)) (node (lf 53328528793625) (lf 56630687948871) (lf 1108013067185733798) (lf 136349106503696))) (node (node (node (lf 13758505101) (lf 123158187999296) (lf 13758505101) (lf 13758505101)) (lf 12550774955) (lf 120410953375891) (lf 1121531563521933528)) (node (lf 47830836387863) (lf 1396146674501730326) (lf 119311441666201) (lf 3211559)) (node (lf 102815008776339) (lf 68723839311925) (lf 14967038111) (lf 3195235)) (node (lf 123705863954577) (lf 14027399367) (lf 16846266539) (lf 138548666662936)))) (node (node (node (node (lf 4764803079) (lf 12885426211) (lf 4764803079) (lf 4764803079)) (lf 1859747) (lf 6241755211) (lf 15906709713)) (node (node (lf 82209907429036952849072140) (lf 16912449614) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 15906349229) (lf 9003002018649834406036) (lf 1139548161054572732)) (node (lf 100615985488019) (lf 35737953443865) (lf 1558296054712582170) (lf 3375425)) (node (lf 990895282853200012) (lf 35738222010417) (lf 13060754226330580041762) (lf 3424633))) (node (node (node (lf 84122371432583) (lf 16912769148) (lf 84122371432583) (lf 84122371432583)) (lf 12282306727) (lf 5436465223) (lf 68727597867093)) (node (node (lf 5570256915) (lf 126458870415456) (lf 5570256915) (lf 5570256915)) (lf 3691405331) (lf 9076798002144061571222) (lf 3449251)) (node (lf 101715094462601) (lf 136902151184553) (lf 68725718605909) (lf 3359055)) (node (lf 122606218076311) (lf 11953940565911115726914) (lf 135805324288227) (lf 10939924496))) (node (node (node (lf 13624254603) (lf 117660227125306) (lf 13624254603) (lf 13624254603)) (lf 3288670217) (lf 14027399313) (lf 1117028512710705334)) (node (lf 117108257235091) (lf 12148170901) (lf 66526426865689) (lf 3359007)) (node (lf 50031738707987) (lf 138001260109995) (lf 15101305045) (lf 3490139)) (node (lf 35736342700049) (lf 127008023060679) (lf 16712016103) (lf 10939990040))) (node (node (node (lf 17043571204103) (lf 138551351017536) (lf 17043571204103) (lf 17043571204103)) (lf 12550758539) (lf 1744981) (lf 1121530463204868280)) (node (lf 30238650327059) (lf 100617327796375) (lf 136903762026649) (lf 3326251)) (node (lf 120409073901723) (lf 12953559227) (lf 1585320401323098144) (lf 3211625)) (node (lf 15100813465) (lf 14564335817) (lf 137454793015498) (lf 102265185058846)))) (node (node (node (node (lf 4764917767) (lf 1335374) (lf 4764917767) (lf 4764917767)) (lf 1384611) (lf 6241755149) (lf 1933520)) (node (node (lf 114908697059465) (lf 15369683030) (lf 114908697059465) (lf 114908697059465)) (lf 11409866894) (lf 1540279456911474758) (lf 2056415)) (node (lf 118208171532423) (lf 101717107974297) (lf 121510733373595) (lf 3506497)) (node (lf 17044242358287) (lf 1441187618644951072) (lf 893029) (lf 3187075))) (node (node (node (lf 900812294115631238) (lf 12214452278) (lf 900812294115631238) (lf 900812294115631238)) (lf 127005875314855) (lf 5302214671) (lf 136905641074869)) (node (node (lf 12013707411) (lf 15436914790) (lf 12013707411) (lf 12013707411)) (lf 102816485367955) (lf 1777753) (lf 3260681)) (node (lf 119309428007049) (lf 9150449853405433594024) (lf 12839366271999406669900) (lf 3277139)) (node (lf 8191075032088930599054) (lf 1745101) (lf 135805324288167) (lf 9664225296))) (node (node (node (lf 11476885643) (lf 15369453626) (lf 11476885643) (lf 11476885643)) (lf 11342766217) (lf 5839167571) (lf 1693419988130267192)) (node (lf 117110136316053) (lf 16443187381) (lf 103972048106303450790821912) (lf 3490079)) (node (lf 10671579275) (lf 1126003273486450842) (lf 16980353237) (lf 3318163)) (node (lf 10805829785) (lf 126457260597382) (lf 136904835915945) (lf 10201096216))) (node (node (node (lf 9961593089371192508422) (lf 15033172035) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 1417261) (lf 7852466261) (lf 2056411)) (node (lf 47830836371463) (lf 1107986675685179542) (lf 136903761928345) (lf 3359031)) (node (lf 12684894363) (lf 12685107373) (lf 123710025212121) (lf 3342701)) (node (lf 106113677861009) (lf 14564270217) (lf 137454121730218) (lf 117658348077086))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1b5a467c3f70789 0x234638b86d78f5e 0x136c3f548d38346 0x235e0aa81a291ab) (w 0x22bc405886303aa 0x1c8635d872091b3 0x235445b48db873e 0x1ae438f48d59192)) (q (w 0x1e5a46ec6df073e 0x238638d88df8f32 0xf12471c15510b5 0x1e643b248e589de) (w 0x15ec474c79711cf 0x7542bd48eb8cc2 0x23be36b876091db 0x1ebc3c948f1834e))) (q (q (w 0x23d63d7876091e7 0x1d84384c7af0e11 0x23ce47986fe91ef 0x233a47cc30305f9) (w 0x1aec37048fb8842 0x23f613c82a88dc3 0x23fe088824305fd 0x1fda480c10111ad)) (q (w 0x39417e490384f2 0x241e08984ba920b 0x754484c1550349 0x7540e887c69217) (w 0x7be0f781c4921b 0xbaa487c121038d 0x17042f34911861a 0xdac1cc491387e6)))) (q (q (q (w 0x1884214861a8733 0x245e0138040922b 0x17f248cc3ef07bd 0x182448dc2a500ba) (w 0x3b40d3491d84e6 0x1c2438b491f839e 0xdac1cd83491243 0x181430c492383aa)) (q (w 0x163c24288fa924b 0x159429485270b1a 0x1d743c8872891f7 0x172a29fc53f076e) (w 0x13c433a4927848a 0x24ae30285f69253 0x24b61ce88d1034d 0x24be3d287a70ec5))) (q (q (w 0x24c61c1867d06bd 0x712499c6510d45 0x208c0074935821e 0x3a49cc08b126f) (w 0x24f6408893b8116 0x1e8a49dc8371275 0xe34406493f8d7a 0x1da43b349418ff2)) (q (w 0x15e44a2c71f1287 0x1ce63c28738928f 0x1c0a4a4c4530b21 0x23bc2bc47038d6e) (w 0x1e943d387189297 0x59c0b5800e929b 0x1d463d78750929f 0x1ae438849518ec2))))) (q (q (q (q (w 0x25563d3870a92a7 0x254c3ab49578db2 0x20544a7885892a7 0x209e413800e929f) (w 0x253c0b6816502d2 0x256641b800e929f 0x3a40cc819001d 0x2054007482b9056)) (q (w 0x256e0ae815f102b 0x1bac1db86b30e5d 0x15642aa83c492bb 0x257e1c583a88aab) (w 0xa82472c4e511c9 0x25141ce4961848a 0x25963d786fe92c7 0x19824b3c8f305dd))) (q (q (w 0x195417e496991c2 0x25b635c870492d7 0x25be2d385a90d25 0x1b6c4b8c7990e8d) (w 0x1d0a4bac4a312e7 0x25de3c987438f5e 0xbc24bcc7030db5 0x4a24bdc6df12da)) (q (w 0x2044007497d8186 0x210418688a292ff 0x914180498190d6 0x26162a783c49307) (w 0x21324c3c2b505e1 0x262642288410992 0x1e924c5c7430ec1 0x1ae436f498d8f4e)))) (q (q (q (w 0x263e27886728dbf 0x2114437830d1171 0x1ae43b385789323 0x227c41182308d73) (w 0x208e39283b68ecf 0x264e2d385a90d29 0x20de46388370461 0x1ace10e86b30dd5)) (q (w 0x70a375c0c70a4d 0x4140e048c78116 0xe924cbc16f132b 0x17c1ae499986ea) (w 0x265c007499b86be 0x71a408c8391022 0x854180499782ee 0x9e4150499d8422))) (q (q (w 0x268604581c6933f 0x268e34082790bf9 0xd2c4d2c9550e01 0xd2a4d4c2f1134f) (w 0x19ec35149ab856a 0x26be0b881c0935b 0x155239bc7af0e6d 0x1e9c3a949b188a6)) (q (w 0x6864bc81a09367 0x26c640389b11019 0x1b224dac5d71195 0x118c28a46c98f42) (w 0x1b7639c86dc936f 0x173a4dcc5d71141 0x69a4ddc23b0bb6 0x9142e749bd92ea)))))) (q (q (q (q (q (w 0x270612282a8937f 0x270e40486130ff9 0x69a4e2c4631159 0x175c4e149c791ba) (w 0x19544ce800e9393 0x21a43098872933b 0x222430988a09397 0x207e40f800e939b)) (q (w 0x12da4e7c2770549 0x274e27289d188d6 0x187c30d83f90bcd 0x275e11b82a693ab) (w 0x27662d285a90ce1 0x276e08382c105f9 0x27761fb83fd0c41 0x277e14782970bf9))) (q (q (w 0xd024f0c6310cc1 0x27824f1c2250456 0x1c2c1a449e18f26 0x1e2e3cc878a8e17) (w 0x16c05249e58e1a 0x1ebc3c349e780aa 0x27a60ef81c08f5f 0x8ac19f49eb821e)) (q (w 0x18c434549ed844a 0x1e9635a87a513df 0x1a2c4f8c94d0735 0x1e243d3870093e7) (w 0x1e1e49f878693eb 0x23a42be493f8d16 0x27de13284028afb 0x1e5c34586b70f51)))) (q (q (q (w 0xb4c16d835e8d6f 0x27e64c687948f2f 0x1e8a4fdc65f0d0e 0x24841a549fd92ca) (w 0x1e7c35249ff8736 0x87400086e31403 0x18ce31986609407 0x202a502c4db0cc1)) (q (w 0x1e9c3c44a078c62 0x28263d787928f13 0x2284318864b1145 0xffc01f4a0b914a) (w 0x232432888a2941b 0x192c32688a0941f 0x281c4064a0f941e 0x284615882f8940f))) (q (q (w 0x1a9635386a50001 0xbc2353c6310c55 0x198a509c349134a 0xbb250ac2ef11e6) (w 0x1af437f8a17856a 0x1af61b5839b0e2e 0x2866185830d0fd9 0x1c4a50dc2b5069d)) (q (w 0x193444a46bb8d76 0xc4450247139112 0x15f626d857d140b 0x287610b85a30b31) (w 0x17fa50fc7090f45 0x17e2510c05f00c2 0xfe422d4a238c02 0x17fa512c61b0c3e))))) (q (q (q (q (w 0x17e2513c05b00ba 0x9ac1544a298c0a 0x28b601982a69457 0x1a5a517c2790549) (w 0xbaa518c62f06ca 0x18143494a33934a 0x28de18687f8946b 0x28e6327864d1081)) (q (w 0x166251dc2b50c59 0x152c4c24a3d8ca6 0x28fe2478646930b 0xc4407681a105d9) (w 0x29060bc85268343 0x290e34c82e30d25 0x1f8a522c28f0549 0xb9c4c0831103d2))) (q (q (w 0x29262448470948f 0x1862525c3230749 0x180430c4a4d8bb2 0x29462498698949f) (w 0x1c9439ec79f0e79 0x2956317866094a7 0x225a399c79f0e65 0x174c3314a578c62)) (q (w 0xc4443a4a598c42 0x12dc1f883de94b7 0x15141e24a5d897a 0x259e4b3865e94bf) (w 0x298601780330979 0x1c2a531c48d0789 0x1ad6380826b0d6a 0x1c2e27084e70789)))) (q (q (q (w 0xf12532c1e50b1d 0x8941a14a6789f2 0x19d416f864894d3 0x150c52f4a6b8cde) (w 0x29b6268866094bf 0xac41b14a6f8c62 0x24fe49f862a94e3 0x3a539c27b0551)) (q (w 0xb6c1d447d78fae 0x28043924a758756 0x3a392c3b70002 0x32c239421f843e) (w 0x29de22983c49403 0x29e633785a914d5 0x163253dc0810385 0x87253ec591084e))) (q (q (w 0xfdc2c6495d92ba 0x123c3494a7f8b1e 0x2a0e1f883dc9503 0x14a24b1c9630aed) (w 0x241a542c54f081a 0x994339490791ca 0x23bc2bb4a878cde 0x14b421185269513)) (q (w 0x2a3607781a29517 0x1b62547c2bd05f9 0x255c0d247a78f4e 0x2a461b581d10696) (w 0x1c922ccc6510b31 0x173a549c4070812 0xd3254ac3f907de 0x25e40d34a9792ae))))))) (q (q (q (q (q (q (w 0x25a41cd4a9985da 0x211422c87b892d3 0x210254dc1db03ae 0x15b42b7884308c6) (w 0x2a7e2eb8620953b 0x2a86251898b0af5 0x235c3a9c7a70ea5 0x19c23d3c1550a2e)) (q (w 0x13d41e24aa38c96 0x174c3104aa589f6 0x2aa618d8a58954f 0x29da533c4f314cd) (w 0x9c41184a77889a 0x2aae123823b001e 0x2ab616c82e306b9 0x694557c8ef0af5))) (q (q (w 0x2ace03c844b1563 0x2ad61e284690825 0x15da55bc5350a2d 0x1e3255cc51512a2) (w 0x2aee3ab86270ed2 0x1cd255ec263007d 0x420586b10e2a 0x2b0630585f6957f)) (q (w 0x70a561c1e70389 0x7241cd4ac582c6 0x25b64b68748958f 0x68c4bcc97905d9) (w 0x1d1c47385769593 0x12844b981a68e8f 0x2b2e55781a291cf 0x25d608089750345)))) (q (q (q (w 0x2b3611f85db0b95 0xe9a567c4490af5 0x1cbc1db4ad1871a 0x1bfe47a86fe8e5f) (w 0xe6c47ac94d0d19 0x19ba4a6c36b03b6 0x24bc3434ad38c2e 0x1da43a44ad58aea)) (q (w 0x1c1e39187068e93 0x2b5e2598031096d 0x12ca56cc70705e1 0x69256dcad707be) (w 0x15da477c57911de 0x13a42c54add897e 0x2b8608081a295bf 0x1d94571c9710941))) (q (q (w 0x2b9e06382fc95cb 0x19d2574c4050bfd 0x2bae2ef85cb04ba 0xeda576c23f0b95) (w 0xcc1ee47298e52 0x19ba577c5c90b96 0x55428b4af18bae 0x1cb639683b695e7)) (q (w 0x187a57ac8e90cb9 0x13a456d4af788a2 0x294e52983b695f3 0xbb23abc7690ead) (w 0x37424b4afb8202 0x17dc031841295fb 0x23841cd40638bf2 0x2bfe20285f691c3))))) (q (q (q (q (w 0x1642580c3650749 0xd7a581c58f091a 0x174c32e4b0586ee 0x287e50f868a960f) (w 0x25a2584c5d70c31 0x1e40d24b0b8636 0xbf401782fa961b 0x245e12f8916961f)) (q (w 0x190a163c215058d 0x16a432346438b52 0x19262d486488c8f 0x92a162c2150589) (w 0x1694489424b8422 0x19162d486449227 0x179a161c2150585 0x194c4df45e78b4a))) (q (q (w 0x28fe2d48a3e937f 0x166251ec2171479 0x192c5784599842e 0x2b7e2b38ade95e3) (w 0x1752136c20b04d9 0xebc20545d58b3a 0xae610682b88817 0x119a301c59f0c05)) (q (w 0x82411a44678762 0xf561d683d4846b 0x274a2cbc20f0b2d 0x19e454249d38212) (w 0x2c460458a72950b 0x2baa523ca471145 0x84c5554aeb8c96 0x2afe1d78abe9557)))) (q (q (q (w 0x2549c3af1525 0x1ac400046af8d5e 0x1aa635480008d63 0x2355c6ab0001) (w 0x1b8c10e40018d5a 0x1b8e372821c8d5b 0x872372c6e70439 0x1c9c1db421d8dd2)) (q (w 0xede39583b68dcf 0x1b3a30ac7830c29 0x1e1436246cf8f32 0x1b463b486d08d8b) (w 0x1db2369c7230da5 0x1e7c37646e98f3e 0x1c8e3d0876e8ddb 0x1b8a354c7a10d51))) (q (q (w 0x1e8437346e38f42 0x1aae3c886aa8dcf 0x1ca2372c7910dc9 0x1e0435f47278f22) (w 0x63c080008d7f 0x1d3a1dbc781076d 0x1d7c35747298ebe 0x1cae3af872c8d5f)) (q (w 0x1ac237bc7150ded 0x84400746b18e2a 0x88e111800e8423 0x3a10bc217001d) (w 0x84c0074207840e 0x85610a800e8427 0x3a110c221001d 0x1fcc00747159036)))))) (q (q (q (q (q (w 0x1d3e417800e8e5b 0x3a3afc833001d 0x1c118400f8f6e 0x2e0058230800f) (w 0x165a006c00d0461 0x244a118c59b0766 0x74c559459784c2 0x1334261872a8ed3)) (q (w 0x2c00382148987 0x1db6216861e899b 0x1dbe33089770941 0x1ac23c0c16106bd) (w 0x1e0e0d380ff01f2 0x1c923c2c3710d65 0x85a3c8c3d10792 0xea23ccc11d022e))) (q (q (w 0xc6c1cd479f8712 0xb8407147a186d6 0x7040c981970176 0x1ede358877281c7) (w 0x156c22781fb0b1d 0x206e15888f88fe7 0x20be36d84d115c5 0x1a1a419c3031601)) (q (w 0x3d43b748f98c02 0x244e32586a28edf 0x2b22559c4890d2d 0xe0c34b4ae3856a) (w 0x20be077882e9603 0x842589c0f50941 0xac44824b158056 0x1dbe188876e920b)))) (q (q (q (w 0x239a35bc6b70cc1 0x2c5e26880ef0396 0x18a58cc7890c4d 0x28c43304b1b8c0a) (w 0x1d0c39087930736 0x194c3514b1d8e96 0x180c395877c963f 0x1b8c3bb85d48efb)) (q (w 0x1ede3db82309643 0x1982591c0850389 0x2a32592c2ed0c4a 0x237c5544b278396) (w 0x7ac49a4b298db6 0x2cae1b58968926b 0x18ec3494b2d8636 0x2cc62eb8aee965f))) (q (q (w 0x19ca599c6090c35 0x2cd634583030c5e 0x191a59bc469096d 0xac41af4b3985c6) (w 0x2cf63c587549677 0x187a55dcabb0a25 0x2ce434c4b3f8c0e 0x108c2fb4b398d26)) (q (w 0x2d0e21b85749683 0x26cc4b88763093e 0x262c24f4b458eaa 0x144c21a843d0aea) (w 0x15bc3514b45968a 0x96e12d85d4968f 0x12da5a4c4631689 0xf125a5c56f021e))))) (q (q (q (q (w 0x1a645a6c55f0ac2 0x2d462ca862c969f 0x2ce4540c48d1501 0x2d560ed839a96a7) (w 0x31c2394b578636 0x180a5acc4bb0966 0x17642e4477b8ef6 0x293a5adc3d70ca2)) (q (w 0x293e32e86870ba6 0xea25aec6810d45 0x8c43144b5f871a 0x187c1fc861a96c3) (w 0x2d961eb85ce96c7 0x96e32e825b0cc1 0x119a5b3c6051671 0x2da631486270172))) (q (q (w 0x2dae303840d0bed 0x2db633f856b0d45 0xe140054b6f8ca2 0x2dce0fc83aa96e3) (w 0x19445bac67f0d45 0x2de6497857696ef 0x2dee1cd89450aed 0x9a2529ca5316d1)) (q (w 0x17b42e44b7d8076 0x2e06378823496ff 0x2e0e2e883f30b95 0x12ea572cae50aed) (w 0xb125c2c65107b6 0xd8c1b08b8785aa 0x2e2e4a581a29713 0x2e361fb83fd1249)))) (q (q (q (w 0x11c25c7c16906c1 0xbf25c8c5290196 0x29dc2c74b938192 0x2e5e1e7849e972b) (w 0x159c5ca84e10b19 0xeec1f78b589733 0x19441eb8b589737 0x17643104b9d8776)) (q (w 0x263446f8a4e973f 0x18c2ec8a1c949f 0x2e8633c8605124a 0xf125d1c56d0d45) (w 0x2a8a5d2c5510a9a 0xe6c34583030c5e 0x1dac3b18721131a 0x2e9e54f84450af2))) (q (q (w 0x1bce37286f304d9 0xe925d3c5d7174d 0xb4c1634ba9864e 0x9245d5c30105fe) (w 0x19ca5d7c11d175b 0x3e42524bb1897e 0x19fc5b54bb388ca 0x13b427183c496d7)) (q (w 0x2ede33f8912976b 0x2ee62e483f115dd 0x2eee27f84f70789 0x29aa5dec3390755) (w 0x192c5788bbf8926 0x109c4674bc18bae 0x178453548cf891a 0x181c30c4a6b8776)))))))) (q (q (q (q (q (q (q (w 0x2e465c885229787 0xe6a305c60b0789 0xdac1ce4bc586d6 0x2b062068ac0978f) (w 0xe0630683810d31 0x2f2631e837d0d2d 0xd741b080c90589 0x73c0778aa09797)) (q (w 0x2f3e2e985c8979b 0x1a8431f83210ce5 0xdec15d835e97a3 0x2f56171864897a7) (w 0x2f5e30683910d31 0x19e44894bd98cf2 0x2f762f1861a97b7 0xec0a44bdf8c0a))) (q (q (w 0x2f8e2e9892497c3 0x2a0a5f2c6790d45 0x118c5cb4be78062 0x2fa653b8bc2972f) (w 0x187a5f5c7510a25 0xdac5d34bed888a 0x2fc607681a297df 0xf125f9c9430af5)) (q (w 0xcb43394bf5884e 0x2fe603680a497ef 0xf125fdc6110d29 0xed41ea4bfd8c0e) (w 0x2d43588abf0e62 0x144c28a801f009a 0x257200fc4a1093e 0x1b8c37c43b5849e)))) (q (q (q (w 0x12241e243d5855e 0x208c399840a8df3 0x1cce2658b128e63 0x19ec4c28b2f0789) (w 0x2cbe31786769627 0x7a5ffcba50a51 0x19e451a401f88c6 0x1d8c52787649803)) (q (w 0xac44b54a4f8aee 0x24bc3454c038c52 0x35e06b80ce980b 0xbb2603c8e90aed) (w 0x4040d34c098c4a 0x303619383a69817 0x18145c68a810789 0x236e46d876a981f))) (q (q (w 0x30461dc83bf0a01 0x186a609c1e30751 0x1d4c0d44c158bb6 0x7a60bc1550a2e) (w 0x15dc3b087430ea2 0xae637e82b8803f 0x149a37ec4c90af5 0x191424b4c1988da)) (q (w 0x307624284729837 0x1e3260fcaf50af5 0x183c59c4c218e92 0xcec33a4b39877e) (w 0x1282611c64b0bbe 0x5740df4c2588c6 0x30a6231849e984f 0x239a615c63112d1))))) (q (q (q (q (w 0x702616c0ef08c6 0x11cc25a4c2f822e 0x30ce4a9834c9863 0xf1261ac63d0ce5) (w 0x233c3374c378926 0x3b454c4c398d26 0xf1421686189877 0x30fe2eb85c8987b)) (q (w 0x19d2620c0cd08e1 0x199c30c4c43866e 0x2f52622c60f0d26 0x311e33983a70926) (w 0x1e962bb87a50ec5 0x3126338848f0c91 0x1a1a625c64f0d45 0x4340e24c4d96f2))) (q (q (w 0x31463278674989f 0x314e01780c70421 0x7a62ac1e10f71 0x236c2bd4c578a6a) (w 0x31660ae897e91b7 0x213262dc4eb0975 0x43c3ec4c5d8636 0x318613c836298bf)) (q (w 0x84a631c05f0425 0x136c62f4c65805e 0x317e2b9884d1312 0x3162633c26b0549) (w 0x23d45e34c5982be 0x31a6318884c91eb 0x2dee26d831b16f5 0x31ae0a781510d61)))) (q (q (q (w 0x31b618a836f0735 0xdbc1cd82cf0d15 0x156c2ab83c4859f 0xd9c189839a98df) (w 0x265e35089968627 0x31c61b082d506c5 0x31ce4258613107d 0x2124006800b12fd)) (q (w 0x31de318862698eb 0x293e3188535149d 0xcd463cc00718e9 0xe1430f83ab052e) (w 0x7543ec883b0752 0x31ee0e48849039e 0x2a7441f8b451081 0x293c63d87f50ade))) (q (q (w 0x16545e74a4f8a6a 0x1e4c54ec6270cba 0x12843a287430f12 0x212c55287d901de) (w 0x1fd42318613167e 0x159c2b48841107e 0x21343188a4f108a 0x293e35084bf1092)) (q (w 0x184c5e7c5d71095 0x13cc533883f17d2 0x2ed263fc84918fb 0x212c42085d71786) (w 0x12fc42486131692 0x2f0e4228535107e 0x212a527ca4f18fe 0x31fe41f8613153e)))))) (q (q (q (q (q (w 0x18a441c85f114e1 0x8c40a8852b0c3e 0x6943748783029a 0x112421d88230e5e) (w 0x250c2bb857b0a7a 0x1e4c3cd86e10f5e 0x18842e9865d0f3a 0x18c423b848d090a)) (q (w 0x31ec63f884d0a02 0x211442087f50c26 0x15942b5856d107e 0x203c41e8a4f1086) (w 0x1a7c4ee84bf108e 0x28745a08a348dd3 0x187a527c5d70cce 0x1ba44278a718c0a))) (q (q (w 0x18145278c0e8dd3 0x19943514a4f924a 0x2d2441f46658c32 0x21144208c7b8a6a) (w 0x19943038a67176a 0x12fc4248a4f109e 0x2a9c32e46658dd2 0x1a1c527c7a911be)) (q (w 0x2a9e31884bf0a6a 0x30b463fc079107d 0x7ec0f287b90fea 0x163c3ec88410392) (w 0x2a9c4228aa50e16 0x18141e2884f091a 0x12fc42486010c0e 0x2a9e30f86e913ba)))) (q (q (q (w 0x19963328c81909a 0x2a9c42684e91785 0x2a9e3328679109e 0x2f0e33c8c7b109d) (w 0x21245e18c7d1089 0x2a9c4208665097e 0x16fc15046659902 0x121429185f10d46)) (q (w 0x181c34383c50a5e 0x1e544c6861f0c02 0x12fc42486310cba 0x184c425867f13ba) (w 0x261459c4aa78ba6 0x18825e1c67f181e 0x2f0c42786e9154e 0x277433288430cb2))) (q (q (w 0x212c489884d1092 0x210c33f883f0c26 0xa9a332c6e90cca 0x12a435146e9810e) (w 0x12a633f85231722 0x78c2858bef1075 0x724340883903be 0x5344ee81c10d46)) (q (w 0x184c42586510a2a 0x11745a288410956 0x12ae25f88450a6a 0x192553c1550ed1) (w 0x24f44bf8bc384f6 0x12f408f811918b2 0x12ac5a488410ca2 0x14d42ba87610ea2))))) (q (q (q (q (w 0x2a9c3fa842b088a 0x233c1df84a91086 0x10844d188391092 0x1ee422688450852) (w 0x212c25f866508a2 0x244c59c44ab8c26 0x233c255884f0cf2 0x1994309884b1092)) (q (w 0x210c55387f48957 0x175c280856b0ade 0x268c41c84ab0c36 0x108422687b9108a) (w 0x12fc1df84510852 0x184c425866513ba 0x23b453a883a8957 0x1e6c3fa8c751286))) (q (q (w 0x197404480870142 0x176c2dd8631054e 0x11142fb861b0ba6 0x2dfa4d1c6131096) (w 0x212c13989a30c2e 0x59c29549a38c26 0x2b545bfc5351086 0x20c043897f0c62)) (q (w 0x268c2fe82a50c02 0x2dfc5f749a3888a 0x25fc3fa81d51072 0x20c044883b06ba) (w 0xa9419882db05a6 0x91c30485ed18ea 0x17242e7861b0476 0x268c42685d71546)))) (q (q (q (w 0x28d4422845b109e 0x12fc34f86a10b06 0x184c4258665119e 0x12ac1e28485091e) (w 0x21024d1c84913ba 0xdac4f74ad59692 0x1a8c3288ad496ff 0x184c42584bf0a6a)) (q (w 0xf142478a35109e 0x199446789dd0956 0xeac41d4ad59092 0x1984181831b18eb) (w 0x58458687f498f7 0x65441c86e1029a 0x19841b2836b0f3a 0x31f654d831b12d2))) (q (q (w 0x186c15085ed0b99 0xd04640c5db0476 0x20ec1d483ab070a 0x1f643dc863118fa) (w 0x2a942c48459109a 0x210c56a884509e6 0x12fc51a8523109e 0x184c4258665119e)) (q (w 0xf14242848f0922 0x268c42489dd0956 0x16242bd88449347 0x1e6c1d489430392) (w 0xc0c1a0866105b6 0x2b564268445097e 0x211429a8c050af5 0xe940e4858906ca))))))) (q (q (q (q (q (q (w 0x21343188ad50756 0x186a56ac445097e 0x301634e85c90bd2 0x21045a4c5351691) (w 0x212455288e5108a 0x2a6c5964c7d897e 0x21343188ad51076 0x301254dc7d9097e)) (q (w 0x26ec63e8a9b0bae 0x19fc42788391086 0x268c34e86790d02 0x12ac309884b0cca) (w 0x2b560b3897e9347 0x186c2f585cd048e 0x21c56a4b2d8822 0x1a8c59685bf054e))) (q (q (w 0x212c29384110cfe 0x2c1a56ac67f0c26 0x213430d8b078c62 0x1f6415284f70be2) (w 0x12fc0d28a8d00ea 0x11040cf8aa0965b 0x21343188a9c980b 0x3bc24e87d909ee)) (q (w 0x2cb460281a70886 0x1b8439b87af11be 0x15ec3b587610eca 0x15ac42086a1080a) (w 0x116c56a856d0fea 0x19fc51a884f108a 0x268c309884b091e 0x277425583c5090a)))) (q (q (q (w 0x19942228849119e 0xe2463c449d897e 0x75441d8195070a 0x26ec3fa849d0392) (w 0x2b5435085210ada 0x1214248884508b6 0xf14309884b1346 0x199446789dd0956)) (q (w 0x234153449d9092 0x5c44bf8a9d848e 0x1b6c46f8c7a95ab 0x18c456a87f5164e) (w 0x21043ec87b9029a 0x162422c8527109a 0x1594279870b154a 0x104451a884f093a))) (q (q (w 0x199446784bf0cfe 0x121424786131096 0x21244ee84ab078a 0x9ec152449d9346) (w 0x1274209805d0b13 0xd8224ec9a30956 0x199634084ab84f2 0xa9a24ec49d107d)) (q (w 0x1d0c61449a38b76 0x2b5629a85750ec2 0x1a5a593c7491851 0x14d42ba4b2d85aa) (w 0x1f643d0883a980b 0xc6c33047a1909a 0x320e16d814098f7 0x148a520c6831481))))) (q (q (q (q (w 0x26f2642c5290196 0x2fa453349bd81de 0x175c48a4be989e6 0x20fc309884b190f) (w 0xf740168a2c9913 0x21246448bb5145b 0x28b2644c49d13ba 0x198418d87d911ca)) (q (w 0x213424e84bf0c62 0x23a442489dd1912 0x300442784bf11da 0x21241e2848d091e) (w 0xea2474c9dd088a 0x15ec1b28c8b8392 0x1e6c4c689430d12 0x24bc3444c8d8f2a))) (q (q (w 0xe940e483650af6 0x323433083030756 0x23a441d861b0c02 0x322442684bf0c62) (w 0x12342478c01109e 0x18842228849078a 0x8ec2e548e993ba 0x17a463e8a9b191b)) (q (w 0x19fc30d88391086 0x184c425869d0d02 0x123c600884f1912 0x21244ee83c5091a) (w 0x12b45774c7d907e 0xa9c2e385c50d46 0x31f447487f50112 0x12744ee862108b6)))) (q (q (q (w 0x15cc41f86131096 0x19fc54d88428b8f 0x20e447284ad0d46 0xa8404382791506) (w 0x213c644849d054e 0xf14246848f1802 0x15cc22d884913ba 0x12742e085bd13ba)) (q (w 0x184c42585c70bb6 0x17bc35148e9907e 0xdac6154a9b8c3e 0x2a0c2568a9a98fb) (w 0x23a415382a1005a 0x12742e385bd0b82 0x16f641f86131096 0x213c602863115e9))) (q (q (w 0x16e442185f70cf2 0x213430d84a90ba6 0x21244678421088a 0x15cc60884ad167e) (w 0x16f41df8607093a 0x20fc309884b1912 0x113459f44a9897e 0x28b2256c4a9108a)) (q (w 0x277442484ad0e16 0x12762548845093a 0x584254c1e50385 0x254428944ad8ad2) (w 0x5bc4bf45bd8aee 0x109420945c782e6 0x1422474c5ff0bf2 0x31e2282c5050776)))))) (q (q (q (q (q (w 0xcd41d545099092 0x28b619783a692a3 0x19444c44a9b870a 0x28e44264af58c96) (w 0x142251cc4db0996 0x66a63cc389070a 0x92a644c197017a 0x8ec1504c8f84c2)) (q (w 0xd84064835c9923 0x65414a80729927 0x1d0c6124c958326 0xcd42844c978ec2) (w 0x1224323432f865e 0x19ec4c285269933 0x2efe5df866e9937 0x285264ec2b50c51))) (q (q (w 0x17242e885d30466 0x328611289d4993f 0x116a504ca090c4d 0x19fc2934ca38842) (w 0x12ea652c3c5091a 0x47c4154ca7983a 0x32ae06282149953 0x14b4294848717e9)) (q (w 0x26be08c89ae97eb 0x2e22656c46f14b9 0x2a2c6524caf84ee 0x329612282fe9517) (w 0x32c610982110551 0x1f92659c2b505d5 0x47c0e24cb583b6 0x32e6519834a996f)))) (q (q (q (w 0x1f5a65dc1190381 0x70a65ec7e30232 0x329c25e4cbf82ea 0x330e4f2862a9983) (w 0x230a662c2b50c55 0x28742fd4cc793b2 0x1960c480649993 0x6261fe83f30975)) (q (w 0x332e015802d0ba1 0x2a2a666c68306c1 0x2a2e25e84b707ae 0x333e08e8117126d) (w 0x3346294848708e1 0x49e0018009024d 0x14b263dc4d118f5 0x4746554cd199a2))) (q (q (w 0x1a22669c2ff05f6 0x2acc64d4cd593f2 0x172a2a5c3bb0a96 0x136c35b4ab38bae) (w 0x27745fe46b78c62 0x335e16a82c697fb 0x17fa66cc15f0385 0x1282212c5f9084a)) (q (w 0x74c3de4cdb8202 0x17e266ec86f0ff2 0x40454c4cdf8c12 0x2c003881499c3) (w 0x2340e24ce390be 0x2652673c10b19cb 0x8441504ce982e2 0x2c0038ceb8426))))) (q (q (q (q (w 0xa8402c8b1499db 0x346714b15854a 0xd6e162835a99c7 0x2c52677c17306c1) (w 0x346764cf19926 0x33c6678836099db 0x2c3964cf384de 0x201c0068807000e)) (q (w 0x1a54249864699eb 0x335432f44938d32 0x2c006881899ab 0x206267bc871000e) (w 0x2341114cf9811a 0x22c67c4cfb8116 0x9c4046821299f3 0x1982138c2a1054e))) (q (q (w 0xbcc19f4c07980e 0xf7267ec25d05a6 0x1ae43cd4b839706 0x340616d835c99ff) (w 0x2c8a681c25d0541 0xf1c2e84d0583ce 0x294652886469a0f 0xc02684c0390285)) (q (w 0x18342fc4d0b8192 0xd82306c67904e6 0x3402686c26f148a 0x29443224d0185a6) (w 0x8b430489d494a3 0xf7c1dd84729a1f 0x1f9260ecc1d0976 0x1882688c8af09b6)))) (q (q (q (w 0x3341634d1394ee 0x345e16983009a2b 0x186a68cc2431755 0x9741254d1b8c0a) (w 0x347615282a1011a 0x66a68fc15d1975 0x34862ad858f0856 0x32ee2b7816f1975)) (q (w 0x234044808b001d 0x29840198ca69a47 0x329e04681c694c3 0x349e2b78d25823e) (w 0x26722bec6310af9 0x90c1804d298242 0x1a044744d2b8caa 0x34be29a8ab89a5b))) (q (q (w 0x3302666c1771999 0x18c43e84d31805a 0x330634e8cc09a67 0x1dd23a3c7471849) (w 0xd6415447758dda 0x30440a243598d46 0x65421780729a6b 0x9e4696442f8322)) (q (w 0x34de13c85fe9a5b 0xdd41b98d0319d9 0xef42d28aee9a73 0x340a69ec5a31a77) (w 0xcdc1d54d3f84f2 0x27863a189e09a83 0x198429784bf0b19 0x351612382a69a87))))))))) (q (q (q (q (q (q (q (q (w 0x1cb26a3c2390dd1 0xf126a4c0870106 0xa9a227c44f08aa 0x32ac6a5c029005e) (w 0x1a8417f82fb1a9b 0x337e1398cde9a9f 0x5ac2944d51943a 0xefc22d4d538822)) (q (w 0x355e01e81429aab 0x2e7e1dd8a77173d 0x290a62dc56718b5 0x175c30d4d598c0a) (w 0x35763088b629ab7 0x2d3a6afc5bb0541 0x18444038d5d0722 0x35862f186209abb))) (q (q (w 0x31426b1ca770b15 0x181434a4d658656 0x19dc34e82db1acf 0x30026b4c63d0cde) (w 0x35a42f08807169a 0x35a65ef8cf50c7a 0x187a333c6671801 0x233c24683c50c1e)) (q (w 0x35a440385e10cce 0x115c1e246679a36 0x2be62b38af89ad3 0x35ae0b686830a4d) (w 0x11cc5ac800507bd 0x35be29a88009adb 0x1dba6b8c5df0b95 0x17641e2476f89a2)))) (q (q (q (w 0xe4434d4d738c0e 0x13443ed4d75969a 0x13443ec4d7790c6 0x13443f34d79909a) (w 0x132c45c4d7b8992 0x1f8a6becd7b0fda 0x1f4a6bfc89b09b6 0xc8c1d54d8189b6)) (q (w 0x45c6858c2e9b07 0x16341fc8c369a17 0x30de2b4859114fa 0x146268ac2d91a29) (w 0x35fc4514d8588c6 0x132c4444d879afa 0xb6417d4d898fc2 0x36364ce89369b17))) (q (q (w 0x2b6a6c7c7870d11 0xa826c8c4b307e6 0x12242394d9380b6 0xbec06282c69b2b) (w 0x9144ea4d9785fe 0x89414782970542 0x366e1fd803e9b33 0x36761c4838519e9)) (q (w 0xa9a48dc27b1235 0x10c40394d939b26 0x6540cd869900a6 0xee455289489b3f) (w 0xcdc1988cf49b43 0x19c42478bfc9b47 0x30843164bfd8cea 0xa9a6d2c463184a))))) (q (q (q (q (w 0xa741b14da784c2 0xbf4350869d038e 0x273a6d4c1170582 0x9dc65549cf8116) (w 0x1cd26d5c35f06c2 0xfd401f47358dee 0x1ecc0ee880287eb 0x152447d490d921a)) (q (w 0x36be38585909b5b 0x52a012c025007d 0x19041e24db181b6 0x414085897e9b67) (w 0x28f62d18a3c9b6b 0x2f222ccc5a30b31 0x4846674bc98cfa 0x243e2b7890e999f))) (q (q (w 0x3372197c325065d 0x7d454d490d921a 0x33760ff89509537 0x35fa57ac65315e9) (w 0x4346da4d7b9af6 0x24d62b789349aff 0xe02560c67f1581 0x15b456243818cf2)) (q (w 0x26be2b789ae958b 0x3412266c00d0999 0x15b46744d058216 0x36d613982a499d3) (w 0x34aa6acc6791ab1 0xfdc5cd4d2b8246 0x29ae1de8a6a9737 0x35ca660c69f1981)))) (q (q (q (w 0x193457c4d738b4e 0x303e33c8c0e95f3 0x2f325d7c005175d 0xebc3984bcd8996) (w 0x152e1e1854a8e63 0x343a61bc5a5186d 0x8b46ba4d0f844a 0x33063418cc09aeb)) (q (w 0x32825d7c653175d 0x246574ca1845a 0x152e33d854a995f 0x2dea5d0c3b91741) (w 0x15ac5454b7b83b6 0x1aac361807e9517 0x1b0e42f8ce280ff 0x149a42fc9e11851))) (q (q (w 0x112c3e849e18a5e 0xc741d24ce3912e 0x2a3a6dccced1b6f 0x10842094dbb822e) (w 0xf042d380629b7b 0x186a6e0c5a31b7f 0x232a6e1c5a50b4e 0x32826e2c897079e)) (q (w 0x328614b828f12c2 0x371e122823713a9 0x140148cd705f1 0x37260ae8c2e99af) (w 0x326e5c05f1629 0x2e4c6174dbb9b76 0x22c66c4b93822e 0xa9402f81bc99b3)))))) (q (q (q (q (q (w 0x4340e04dcd8116 0x2b460f18ad09b9f 0x374666982430421 0xbe26e9c2e30ce1) (w 0x2240f742c7858e 0x19c416c82fc83df 0x194c6524dd58c9e 0x375e6ce83a6994b)) (q (w 0x1d7a6ecc00d1961 0x230c003800b001a 0x2e0e5c185d09187 0x376e4538c251135) (w 0x33c26eec6311149 0x23a6efc68104f2 0x37861538d930052 0x33b26f1c2730541))) (q (q (w 0x25aa6f2c37506e6 0x17b430d4de7822a 0x124e33e84929bd3 0x2fea6f5c4630c4d) (w 0x1c2a528c61114a2 0x3410b4bfb8ab6 0x37b62d180070016 0x8426f7c2bb0999)) (q (w 0x12243244df1801a 0x37ce19b83a48c93 0x21026fac0ef1849 0x7241d54d799af2) (w 0x37e604382a89bef 0xbc11e8def05f9 0x37ee02c872c847b 0x298a6fec6810bf1)))) (q (q (q (w 0x37fe25b84bd07e2 0x3092700c36506b9 0x34045e54e0389a2 0xac01482fe9c0b) (w 0xfe41fb86749c0f 0xd8c02c8a4487f3 0x382e12182a89c13 0xbf2704ce0906b9)) (q (w 0xa46fd4e0d8186 0x25ae08d896a9bf7 0x194c707c24505f5 0xbfc11f8dee9c23) (w 0x27ba709c65305fa 0x5e458a47878f0e 0x385e13c8c909c2b 0xc4426880f51429))) (q (q (w 0x38660908ca4942b 0x30fa70dc2451705 0x363c3144c3f8d3a 0x34046818dec9b1f) (w 0xc841958dec9c3b 0x38862b583dc9c3f 0x32f624c811f1979 0x1fa4005800d0fad)) (q (w 0xd3a711c7e9000e 0x148c0a6845d1986 0x8dc17f4cc38a52 0x324a712c6a10652) (w 0x1c1094e2784de 0x15ac4454e29801a 0x2c003881e9c57 0xa82716c891001a))))) (q (q (q (q (w 0xaf417d42398472 0x28a633c8a289c5f 0xf12718c78b0db5 0xe341d24e3388a2) (w 0x169c3088cec9c6b 0x38de71a83370662 0x38e6337863b1a25 0xcc471dcdc319d9)) (q (w 0x38fe71a8e3d866e 0x3906110824b1b25 0x390e119826b0541 0x186c3348b631ae9) (w 0x19a671b8e3f1c6a 0x35d63f18c3b1081 0x38d608080ed0fc5 0x2c00680071055))) (q (q (w 0x65402980729c6f 0x5545f84e3f8336 0x1fdc077885697e3 0x3bc4204e458fb6) (w 0x1f1a723ce350fb2 0x3a724c1cb039e 0x22d471b4e4b8016 0x34003874e9c6f)) (q (w 0x30b2726c8bf0016 0x7b41d44e4f89a2 0x394601481c083db 0x394e18581cd0735) (w 0xd241a5804b04d9 0x42408982129cab 0x383e3508e0e9caf 0x6540c8806f0ac5)))) (q (q (q (w 0x396e1f585d49cb3 0x1a2a662c4631989 0x26341a5862b0a1e 0x180a287c9550f12) (w 0x107413686f70efe 0xd24345804b050e 0x1ebc35d87a30696 0xdac3148d8f0f1e)) (q (w 0x19cc61b86748c07 0x1bde34e81eb09fa 0x1a2c2bb862f1761 0xfec04f803e8eff) (w 0x70405e81431763 0x2f634f8105038a 0x30de2d485a50cdd 0x39761ae82f30541))) (q (q (w 0x397e199833b1c59 0xa92730cd9319a5 0x8ac5344e638112 0x3996619851694d3) (w 0x2b8a733c19d0ae1 0x1caa571c8411c8e 0x18c43444e698a76 0x1e161b787849cd7)) (q (w 0x339c736c15f126d 0x39b673681c29cdf 0x39c629e853b0e5d 0x2b3a739c4110bfd) (w 0x14f47344acf89b2 0x92408882fe9cd3 0x12b604484ac9ceb 0x8d273bc2bf06bd))))))) (q (q (q (q (q (q (w 0x32cc00e8e550436 0x1c244b28a17056a 0x395600e82348437 0xc1e18783070d65) (w 0x24da187c2771c11 0x1a40c84e0982ca 0x26560ae89949cf3 0x70a64ecddd1939)) (q (w 0x55444c4e7b8112 0x39fe51385889cfb 0x2f0a717ce2f1b2d 0x5ac208808300d2) (w 0x332e6658b829787 0xd22740c15f14f5 0x1ebc5294e8393ca 0x134c26c85350a7a))) (q (q (w 0xe6c61589f30e2e 0x3a160a886a494a7 0x2cfa551c5d71545 0x12fc5dd88ed088a) (w 0x227c49189810ce6 0x394c3f187111286 0xdac1a487090e2e 0x1df2743c84110d6)) (q (w 0x14dc29c828b07d6 0xe6434486610cbe 0x228c4c08ddd13de 0x15944e688991546) (w 0x21ec3518e871136 0x1c3446f8685113a 0xd2438487a30e2e 0x21ac1b58841056a)))) (q (q (q (w 0x37746a189ee9d13 0x350e34288a31302 0x2732745c4fd0ce5 0x21ac49189811226) (w 0x8ec6b84e8d8d42 0x1b96372877a9ae3 0x1a24345828b0a7a 0x1e8c743839d0c5e)) (q (w 0xc0c18483050e2e 0xad41a489230e12 0x2104410889d03aa 0x1dee135886b06d6) (w 0x197c2ca85d30b95 0x228c1198c9d1bba 0x3a2418183331966 0x1e2c38188df0d0a))) (q (q (w 0x1c5c72987e30e1a 0xdac15a83490e12 0x350a743c84110d6 0x2b1e4358981158e) (w 0x172c45185951939 0x8ec74482650676 0x1f8c386878b0d0a 0xd2438487171ca6)) (q (w 0x2104435836b056a 0x350c74387669a87 0xefc4dc86429a87 0x1a8c2b28aef00c6) (w 0x1dc439583e10b56 0x8c423d8601083a 0x18ac344868b0b2a 0x16ac6a1862f0c52))))) (q (q (q (q (w 0x1c243c587a3139a 0x226c15a83490e1a 0x210444e887b0ef6 0x1ffc435836b0d0a) (w 0x2b1a321c27304d6 0x21ac1b589cd0c96 0x3a3444d477b8d42 0x237c38b87a30ef6)) (q (w 0xad41a4870d0e12 0x21ac1b588410c86 0x190e42b826b0ffe 0x1dca3bdc4590c41) (w 0x327400e823118d6 0x1ebc4888a170696 0x208443d89650e12 0x2b1e15a836b0d0a))) (q (q (w 0x11f41f5841d0ef9 0x197c4f786890516 0x1e4c3d183990cc2 0x26046ee8ac70e2e) (w 0x1a1444e887b1146 0x2b1e420886b06d6 0x1d04233c4670c59 0x3dc2e58c6b0b2a)) (q (w 0x285c1a58233003a 0x259438487af05d6 0xe6c29d85350e2e 0xad41b581d5174e) (w 0x16543014d438bae 0x2bc4535862f15de 0x175c6a1889b17d2 0x1a14410889f10f6)))) (q (q (q (w 0x1bd410d4603856a 0x86e02586af0de2 0x17f2301c6031399 0x22646a1c607081a) (w 0x2e9c33a85351776 0xdac0ea889f0bae 0x13f44dc86749d0f 0xc2c3f18e871136)) (q (w 0x16ac56386030606 0x1ffc420886b139a 0x16ac3258ac68c07 0x180e3ff8603139a) (w 0x16442c68557089d 0x3a1e3f98aa5158f 0x190c3014e898f86 0x3a2444d460390ae))) (q (q (w 0x227c0e481d503a2 0x285c1cd8e470c87 0x1c3438487030e2e 0x190c3f14e899082) (w 0x19fc44c4643839a 0x3a241a581551d1b 0x1a7c42082b506d6 0x2732744c86b0ffe)) (q (w 0x1d415285ef1ab6 0xd2c38886df1212 0xdac33f889902aa 0xad43ff869f0c86) (w 0x21ac42b8e891302 0x12a2301c6031082 0x7410d44a9829a 0x32cc1a58349016a)))))) (q (q (q (q (q (w 0x1c5c4b28709142e 0x2e9a10dc2b50736 0x15a444c889b0a6a 0x86c4c089130ada) (w 0xdac420882110f6 0x1752744c5ab10d6 0xfac00e82350eea 0x198450b8cb3049e)) (q (w 0x1e5438083990cbe 0x165451147758e32 0xd2464e868904d6 0x1dd44aa8789131a) (w 0x1a143518a0f1416 0x1dd62d582b506d6 0x1c343cac7031965 0x9ac15383490466))) (q (q (w 0x7743e18e630112 0xdac3ba85691136 0x321c5dd4775856a 0x192c3f189b90cea) (w 0x1dd418189810616 0x227c4e685ab1d12 0x1f8a3bac86b1082 0x1f0c49b81d7132a)) (q (w 0x724044808d0116 0x288e02f89369417 0x6f264ecce70fc5 0x285a744c10502ba) (w 0x1dd442b49a7934e 0x352c51147758c06 0x1f8a511c0c3054a 0x70c06181d71cde)))) (q (q (q (w 0x39be50581c9038a 0x222410dc6130435 0xdac747c82110f6 0x14d45d389cc9d23) (w 0x226c33f836b1132 0x260418587e30dee 0x21044358e910606 0xc2c64e89368def)) (q (w 0x1c0c1548a1700be 0xd2c4d4870d0466 0x70c072814d0186 0x1bdc0e48a0b038a) (w 0x180c3ba869f056a 0x215c420886b06d6 0x1bde1c487668c07 0x235c72381f50751))) (q (q (w 0xd3403a8c668eeb 0xcd43b349a9834a 0x319e1d483ab0712 0x23ea64ec075054d) (w 0x227c0a6854903fa 0x7d454d8c6691f7 0x3a4612e876698cf 0x26a637086bb1351)) (q (w 0x10fc0248415157d 0x2adc2bc80f701fa 0x1d5c4a188d71212 0x5541a587110dbe) (w 0xf943984e938a6a 0x13c21a841508c2 0x2adc28a85770af2 0x25544d98761069e))))) (q (q (q (q (w 0xd943ba86d90dae 0x208444e85351d26 0x1dd60aa8841056a 0x235c749cc671c8d) (w 0xad41a587110dbe 0x3a5642b81551082 0xd9474bc1fd0751 0x215c3ba889b1d2a)) (q (w 0xd2472189869d33 0x1b6436d89550e06 0x9ac1198a129d37 0x1d4509c2a5054e) (w 0x1f8c7238e9b123e 0x210415a8c671082 0x1b7c74981a29d37 0x226c47d834b0e22))) (q (q (w 0x215c42082b51d36 0x222247dce991132 0xc0c3e18d7500f2 0xea41d28c6703f2) (w 0xd9442b8841056a 0x1bda47dc7ff11f6 0x3a5474646f7870a 0xe9a6bac8fb0ffe)) (q (w 0x2b8c44d830303fa 0x3a3463381550eea 0x215c3ff8d7506ca 0x1f8a3bac60311f6) (w 0x35d60e788fb98ce 0x391c68186b5142d 0x210415a8c670dee 0xc0c1d4836510ae)))) (q (q (q (w 0x1dd40e487ff0756 0x9cc3b346b58c06 0xa5c6ad8d1c8eeb 0x1dd63b387750682) (w 0x1734746c3ef07b9 0x99460a86210bda 0x27343ba825d1a06 0x29147484775811a)) (q (w 0x29d46338775054e 0x180c0f183a90756 0x15a444d46038d6a 0x1dd61f786208d6b) (w 0x1d9a748c0fd0d49 0x346a749c38f0722 0x2d8c5a64e958bb6 0x3a6644f86050d32))) (q (q (w 0x3a6e20083fb0c41 0x4a274ecaa50b19 0x9c506412981a6 0xb6c17081450282) (w 0x3a7e5b18984804f 0x28aa647c02b191d 0xf40554a2b80ea 0x1bb637686ac9d43)) (q (w 0x3a64749869117b9 0x18146ad4e998cf2 0x273410d89811d47 0x2294410887b1112) (w 0x215c420886b0c06 0x180c30288a48437 0x3a9e29985789d4b 0x229475286790d31)))))))) (q (q (q (q (q (q (q (w 0x86e10d83650c06 0x215a752cbbb0ce9 0x149a754c841056a 0x10543924eab8aca) (w 0x3f40248ead88f2 0x14542bb857901ee 0x250c46b890915e6 0xd2c38886df0eae)) (q (w 0x22641f0889b02aa 0x21ec2a98b4d0aba 0x1ffc410889f113a 0x3ab2757c8410a5e) (w 0x15e407b80fd008e 0xd3c57985150aee 0x1d444a181a3034a 0x1c5c38f86d70e12))) (q (q (w 0x254c5794ead82aa 0x1a940238049069e 0x68c0d280f701fa 0x118426f4eb182aa) (w 0x26cc3b085150aee 0x1ca475886d90dae 0xc3418486ad043a 0x2104410889d10f6)) (q (w 0x21ac0aa83e10256 0x7cc22b8ea08e53 0x1d435682ad0f86 0x227443d81a51d62) (w 0x9b2750c1551042 0x11e420a872b0dea 0x14542bb8579009e 0x26cc3b0834f15e6)))) (q (q (q (w 0x3a8436c86d712aa 0x5547568729073e 0x157444c83e11136 0xda41b38553169a) (w 0x227c44e887b1d5e 0x1ffc43588411042 0x11e41da47298a5e 0x1454174857706d2)) (q (w 0x394c189839f082a 0x2e2c4d987030ec2 0x1b6436d86d71d5a 0x226c0aa88d70f4e) (w 0x2d342ae889907c2 0x227c44e887b0aa6 0x391c185852f1042 0x3aa410d87290fc6))) (q (q (w 0x180c452884110ae 0x1d9a174c7ff10d6 0x27345ec8d591d2a 0xed630188a50aba) (w 0x1ffc17481d51136 0x181434c42e990d6 0x28d2394c69f08f3 0x3a3c4c086791d32)) (q (w 0x215c301886b114a 0x41449c47a79082 0x1632410c1c10386 0x39ba279cb9509e6) (w 0x39b235ac1dd0d6a 0x273249cce8919ce 0x6f40af8937048e 0x3a241538a1301ca))))) (q (q (q (q (w 0x12a407289a69427 0x76c44d856903de 0xad450987e30616 0x72435a87c30112) (w 0xba442088570f4e 0x57449b44a990d6 0x339c49c88210116 0x229439487a783be)) (q (w 0x18bc60047298c06 0x71451181c29043 0x76c44d85691273 0x1f0c04487290fc6) (w 0xd9410d81c90d6a 0x86e174886b0952 0x16342c784f5089d 0x32cc721834885d3))) (q (q (w 0x259438482b50953 0x269e1cd87298e2e 0xe7438b87091355 0x288e3028b629427) (w 0x180c452889f169a 0x10c40cd421b8436 0xb7c16e869b1c7e 0x10c61c38ad103c6)) (q (w 0x1a5c33d8e7d15c5 0x346a34dc30305be 0x1a6c3b38a3584ca 0xe3463383a513c6) (w 0x35d430188a510ae 0x197a34dc21b1136 0x7b42184ae399fe 0x2542218c22b070e)))) (q (q (q (w 0xe3410d4b8b83d2 0xd0267fc603114a 0xea41d281e9146a 0x1a6c3ff843119fe) (w 0xed410d8603114a 0x235c2a98898876b 0x361c2bb876b0dc2 0x319c44d852f1c8e)) (q (w 0x180c45288571aea 0x10c644d83b50436 0x237c33185d31a35 0x291c6c385770eca) (w 0xe341d481c903d2 0x210444d84310ffe 0x228c10d8603114a 0xed42ae83b50a5e))) (q (q (w 0x22943348603114a 0x2bc20f4c21b0c06 0x1a24476862f097e 0x356c3108601088a) (w 0x356a10dc8a11372 0x228444f89b917fa 0xf121dac659141e 0x10c630f89dd085a)) (q (w 0x3a12301c6e11211 0x3dc748469b829e 0x26e626c85749083 0xc4450288f3142d) (w 0x33fe19883a6948f 0x25226bac5350d15 0x156c5334e6d94ce 0x18a2737c58f0b22)))))) (q (q (q (q (q (w 0x1dc410e82310c6a 0x3a1622c8a709cfb 0x10c2747ce470ffd 0x15542c64431891a) (w 0x1dc42d682309d23 0x136446f8e690cbe 0x27cc6158a530e36 0x30aa529c1d50736)) (q (w 0x226c3f18d8703b6 0x2247444e999146 0x1ad412287c31756 0x14d44f989cd0392) (w 0x1e9c350856d1132 0x294c3ff81e9021a 0x227442b889b06d6 0xdac6ee8e9910f6))) (q (q (w 0x1ad64518857114a 0x5544f789a90f59 0x26a60ea836b0a6a 0x2734529c65316e9) (w 0x228c42b89a91132 0x363a74cc1e91136 0x9ec2ca85fd0c02 0xac465584111706)) (q (w 0x9146528e0f0222 0x1a7c3508899139a 0x226c0f48e991352 0x26a6451885706d6) (w 0x7a40868ca51399 0x1f8c6ee89a90ffe 0x228c35a83030636 0xcac3b346b5914a)))) (q (q (q (w 0x9cc2fe49a98642 0x1b9c3a684de9d33 0x1b9e2288d6889bf 0x27323a6c15f1ba1) (w 0x250c10d8d698b56 0x226c38c871f131a 0x35a41da421b86d6 0xdac10d839b0606)) (q (w 0x86e35a8857114a 0x33221dace690ef1 0x356c30f8b631946 0x35a613986091cc6) (w 0x36ec67d85891ba1 0x26a473082370ece 0x1ad4327889f1ad2 0x86e10d87ff03d2))) (q (q (w 0x35a603a826b1381 0x3532730c06d0151 0x91465282fb1b26 0x86e10d886a9a9b) (w 0x224744874d0379 0x1f8c3e1832d021a 0x7540ed81dd0ffe 0x1ad4327821b0392)) (q (w 0x86e44d886b03d2 0x5544848d690699 0x1d9c6508a508d6b 0x1a4a3a6c31f0652) (w 0x1114475862f1d3e 0x1d346c38e670c3e 0x227c33c8be50c0a 0xc0c45181e91136))))) (q (q (q (q (w 0x24141a546938ffe 0x1c5c36b870911ae 0x353a3a6c155073a 0x2f943028dc71236) (w 0x24160f4889f0cf2 0x194c4e646938d26 0x1a4e0f486931943 0xa8234ac2db0d29)) (q (w 0x1a526b4c2731b8e 0x35a43b3869585be 0x35a644f86790c0a 0x35a26a7cd931a9d) (w 0x241648281e9146a 0x2d8c6d380891945 0x17dc5388d1b13aa 0x194c34e889f0c0a))) (q (q (w 0x1a4c48281e9147a 0x2dac58946938436 0x178c7498b4e920b 0x19e43028d1b16c6) (w 0x86e10d8693113e 0x3002349c107126d 0x9945764d698a5e 0x115c5264aed8ca6)) (q (w 0x176422b86209ccf 0x3a8606d81949d27 0xa9a566c6531599 0x57c49b8ea98486) (w 0x4340448e89037a 0x177427f8c509d5b 0x3ab43e14eaf865a 0x76c0ee87ff0fc6)))) (q (q (q (w 0x7a410d81c903aa 0x365a10dc86b1136 0xb6c17d4ead846e 0x2c446674eb185aa) (w 0x1ad415887ff0602 0x91432988570a1e 0x1c2436b871903d2 0x1594529450f8e2e)) (q (w 0xe6c1818d4c9d67 0x226275ac65306d6 0x22947598ddd0a1e 0x273475a81e91146) (w 0x215c452836b0436 0x186a287c1e910d6 0x141384eb784ca 0x1ad44d483dd0ffe))) (q (q (w 0x1b5c3848a6b18a2 0x1c5c44c8be9137e 0x91475a8eb30bae 0xdac10d889f139a) (w 0x193c4358857114a 0x1a8a138c1e90a1e 0x7a413886791942 0x1ad612282a68a1f)) (q (w 0x2f924d4c5e50789 0x1ad44e649bf8c9e 0x7a436b890900ea 0x2732650c8571132) (w 0xe6c18181e91a9a 0x1ffc4358ca10e2e 0x1a8410d85650ad2 0x157423c4ca18a1e))))))) (q (q (q (q (q (q (w 0x32841b282710436 0x1632138c50f0d3e 0x804174447994ce 0x724505893885d3) (w 0x21ac13886430ffe 0x155c53b8e6e8a1f 0x4fc6a685e69273 0x1bc31080ad04ce)) (q (w 0x227c27e8aa509f6 0x1f8c35081c903d2 0x7443e18459039a 0x9c443585690ffe) (w 0x3a4c4e6413f8436 0x164c2ab855b078a 0x7443e18459027e 0x227c28785690ffe))) (q (q (w 0x21ac13881c90436 0x86e5fe861a827f 0x22ba138c30d0735 0x1ff2287c8cd0a6a) (w 0x118c31545e78896 0x2ff603c88949417 0x2e3a650c2431a9d 0x3ace34f8b8f84ee)) (q (w 0xc0247fc6a111fd 0x34003800b0422 0x56a75ac6a11bde 0xd820adc6ab0daa) (w 0x1dfa355c2970526 0x1d8436c898d0d42 0xec425246d58dae 0x8cc153477f875a)))) (q (q (q (w 0xab41cf4eb980ea 0x2b8275ec3091d77 0x86a4bcc10112f2 0x9e46fc4ebf8bc6) (w 0x3b0611988fc9bf3 0x2a82761c2971ab5 0x3b161e484c70892 0x15da763c0751815)) (q (w 0x100401f4ec98992 0x2bbc30988be8803 0x168c1de85a51122 0x3afe3508ebe8b47) (w 0x173a4cdc69f1335 0x112c4454ecb8bbe 0x3b362bb857b0a6a 0x19c424683fd0a05))) (q (q (w 0x14d43a343fd8ce6 0x3b4613782a49d9f 0x317650c8c5d0fb1 0x296e50c8a5b0fb9) (w 0x126472380f50fa5 0x2c3e3508b0e9da7 0x19ca714c00b1c51 0x3b56350863d0666)) (q (w 0x187a76bc6a1186d 0xc7c75a4ed98c22 0x3b6e35082fd0652 0x17e276ec9731815) (w 0x3b7e34f8ded1c52 0x17f22f2c5e50c41 0x84417d4ee18822 0x3b96003800b1dc7))))) (q (q (q (q (w 0x3b9e3e885350f89 0x2032355c69f0d55 0x37bc76d4d6f9ade 0x26ac4f28cc49db7) (w 0x3ba62eb88ac93cb 0x3bae2d0859d0cb9 0x19d256ec53515b9 0x4044214eed8bae)) (q (w 0xccc6f64eef9132 0x2b6656c874a9de3 0x38225e9c69f17a5 0x1b40cb4e0982d2) (w 0x1aac13a85f89de7 0x34c11046ab8d3e 0xc5431c89688443 0x3bde3c28e709deb))) (q (q (w 0x392e003800d1c95 0x133277cc6d71815 0x140be4efb85b2 0x55441c4efd8006) (w 0x3c0603781929dff 0x19d2779c3911de5 0xfc0a54f038bc6 0x153406e81929e0b)) (q (w 0x3c2606d81409e0f 0x3b9635084cd1dc9 0x3c2e06d838f0329 0xbfa771c2151dc5) (w 0x1a40524f0d84be 0x2f861948be09e1f 0x1a84132825d0b95 0x1ff42b6888a9e23)))) (q (q (q (w 0x3c563508cca9e27 0x210a474c69f11d1 0x1cb278bc7f50ada 0x11244dc4f19820e) (w 0x1a8419d8f029373 0x2bde3038af69e07 0x3c6e18684c90cc5 0x3c761bf837b19e9)) (q (w 0x64a78fcded11d1 0xdec7164f21919e 0x3c961bd87669e47 0x15b4714800b1e3d) (w 0x20fc18688949e3f 0x3ca606e814a9e4f 0x1b0a795c3050d65 0x18b2796c391071e))) (q (q (w 0x1654797c2b508c6 0x1c243d189ee9e63 0x29662228a589e67 0xa561c982950325) (w 0x32e279ac6a1131d 0x5643574cb9856a 0xca478681489e6f 0x3ce614b85f89e1b)) (q (w 0x341a79bc1571e6d 0x1b840d44d078466 0x289a79ec78f1e77 0xf345d94f3f943a) (w 0x14c42998731157e 0x1cc623185150a32 0x186a55fc60f1611 0x5a440c4bb3852e)))))) (q (q (q (q (q (w 0x3d0e1c58a509e83 0xe2e1c583871bd9 0x3b92516c3731459 0x7fc1d54ee5801a) (w 0x23a46df8e289e8b 0x1a5a6dfcded0d3e 0x73c3ee43fd87fa 0x76c3e94f4783aa)) (q (w 0x1c4134f4983aa 0x22527a5c00d0016 0x218a7a6c7e109b6 0x3d2a7a7c8af02aa) (w 0x136c4314f4b9156 0x1f3c26d87b09ea3 0x15dc2bc8f4d0896 0x3d561908c349ea7))) (q (q (w 0x3d5e3f181d90f85 0x282a725c7cb1c95 0x14d444b4a0b8c5e 0x1fbc26d88cc9eb3) (w 0x3d467a887da9eb7 0x3442715ce2b1111 0x3d762b98d870ad6 0x15ec2bb853519c5)) (q (w 0x3d4c29a8f5a9ebf 0x18242fe4f619ebe 0x3d960fc8d409ec7 0x3d9e0e981d90fa5) (w 0x3d9c3d981cf0f61 0x3da626587ea9ecf 0x2a2629a8a8911ad 0x3d2a7b5ccc70999)))) (q (q (q (w 0x222a7b6c389070a 0xea2544c8551512 0x8ac7a14f6f83f2 0x30944b988d69e87) (w 0x3dce51e8b5c9ee3 0x232c416888318ad 0x152c6204c57915a 0x5b42a98d6b06be)) (q (w 0x3444766454b8cfa 0x3d4c7b08ee71162 0x225c7a68a889883 0x21940aa88b09513) (w 0x3b360fc879e9ad7 0x2dc26dbc3851b6d 0x1c6f84b718712 0xfc42854df18016))) (q (q (w 0x2a3a1f8c4b7097a 0x132c42b44bd820e 0x20465f450b8fb6 0x3b8c1248cd2951f) (w 0x3b9e08e8b22997f 0x1025d9cbb30751 0x10605280a907f6 0x2ec27a9c15f0381)) (q (w 0x6d46fd4bb18046 0x32f60878cbc836b 0x3cb26fdc2e71da5 0xef45cf4ed38706) (w 0x24a63268928973f 0x3d0a744c1df1d11 0x7847404f2d8cd2 0x2a3e2b68a8e9d03))))) (q (q (q (q (w 0x335a6eac3211ba9 0x89c0134cd78056 0x27566e189d4804f 0x36a2528c22b14a1) (w 0x167c3be4da982de 0x2f600280bc8efb 0x3a1a372c59f0dc9 0x19445454e8783e6)) (q (w 0x152e1c1854a9517 0x86a720c2251c81 0x30c0da421b9b86 0x7be2b481ee836b) (w 0x3682493c653124d 0x194c6a64da1877a 0x10c66e184309a9b 0x355275fc2291d7d))) (q (q (w 0x45c1094d558776 0x194c65f4f43823a 0xeb4614887a997f 0x3dd610a83629ec3) (w 0x2f927bbc2931c51 0x7643ed4f798ca6 0x184c4464f7b8f76 0x3dfe14383489efb)) (q (w 0x2d727c0c4d10f61 0x3a044154f838c9e 0x164458185069f0b 0x3e1e6bb88569607) (w 0x2e527c4caa50b21 0x21ea27ac58d09ea 0x8445c14b958efe 0x3e2e003800b001a)))) (q (q (q (w 0x151c2c74f8d9bda 0x3df67be88b69f1f 0x216a7c8c2c10429 0xae242bc8570992) (w 0x13443f540018002 0x31409242b99142 0x370c3048cec9f27 0x292c1d2831d13aa)) (q (w 0xa9c2f98cca9497 0x194c58f82450542 0x332e1bb8a4b9496 0x23a7cac613112d) (w 0x8dc4eb8d9319ae 0x78c1c2838919da 0xe846658dc303f2 0x3a6c01f43a19496))) (q (q (w 0x1e430987cc807f 0x360c53a8e3a9497 0x8b46cc83a89997 0xe861d08e9b9996) (w 0x3e5e45d84c91149 0x22b27ccc1cb0f9d 0x89c7564f9b8a6a 0x3e761c483a49d5b)) (q (w 0xeaa7cfc3231a99 0x2e7c1e24325864a 0x150e2a18545173f 0xe847d0c65516b9) (w 0x3e567ca88ca9f47 0x33b27d2c3231d59 0x27546e186091b6e 0xe8432a8fa31f4a)))))))))) (q (q (q (q (q (q (w 0xc741398cec8743 0x9141508f9f1a9a 0xd2218ecdc30742 0x38da1d0c36504d6) (w 0x3e7e3b388c30992 0x36aa42bc85710c5 0x3e8e17e81250186 0x1027d3c0830b11)) (q (w 0x1fe2148c2a50522 0x1ef27d4cf471e92 0x36a417c4fab83b2 0x348a17cc2c1022e) (w 0x1f5a6d4ccf903ba 0x7846174fad83b6 0x4346d481c49f5f 0x4546c64fb18392))) (q (q (w 0x2b0e0448ac29b1b 0x2de629a8b791ae9 0x3ece18080cd1755 0x3d0273cc1f31cf1) (w 0x4543494f4182ca 0x3c660868f188d27 0x14a422e852f15c9 0x3eac3ee4ae58a5a)) (q (w 0x7246e78a7b1f57 0x34c0f981409f6b 0x6541c7800c9f6f 0xec01e8b4d1de6) (w 0x3c640e04fb981a6 0x12da78cc7d70e5a 0x12fc264813f0caa 0x5c4667899c9f77)))) (q (q (q (w 0x30c34987d6933b 0x3ef613d8e72999f 0x6426c6cd8d0fad 0xb041b14fbf83e6) (w 0x4ac1a142c184f2 0x3634771821f0446 0x1ff26c6c4990caa 0x149a7e0c86903aa)) (q (w 0x7544044fc38aa6 0x76c78c4fc590e6 0x51450681409e33 0x3f1e0ea872c941b) (w 0x20627a0cf4102ca 0x3ec47d64fc79f8e 0xec7db4fad9032 0x3f26045890e9f63))) (q (q (w 0x3f2e0b781730ebd 0x18b27e6c1df1b9d 0xa92106c20d041e 0x1a047e7c27d144e) (w 0x184c4454fd1943a 0x20c1524fd3915a 0x3f5e23185bc9fab 0x1a0416082791ee9)) (q (w 0x29727e8cfd11eeb 0xc6475d4c1d983a 0x20740aa87309d77 0x1f32398c61310aa) (w 0x1cc44308c57154e 0x3944d089c301fe 0x1d4446f8eeb184a 0x3d7c3b087650e86))))) (q (q (q (q (w 0x1cc6021813f0992 0x2a243708a4b034d 0x2a267af89c30ed6 0x2a2446a86131e99) (w 0x3f2460e80e5022a 0x28a47ea87310caa 0x15cc18e8a1d04f6 0x2de2398c0091fa2)) (q (w 0x2a2631888d586d6 0x2a244ac4c579196 0x19727afc819102a 0x237c6148fc98b62) (w 0x15dc3b087650e86 0x218443286310a6a 0x23544344fd98992 0x2356309889714ae))) (q (q (w 0xc7409f8fd90992 0x315c4394fdb9fa2 0x4fc7ec84c91fb6 0x104a62bcfd1063a) (w 0x19e430285f71672 0x3f6c2978fd69fb7 0x19e430285f7080a 0xc7409f84c918ae)) (q (w 0x315e50e87311fa2 0x19842d683031805 0x1d943d788df0cba 0x14d431885770ec2) (w 0x232a601c86110ca 0x263446a887316fe 0x46c60185770ec6 0x235646a88ca9faf)))) (q (q (q (w 0xc746018fd70a6a 0x19547e88be50236 0x315c18e87311b1a 0x1b0c304861c9807) (w 0x24667a88919063e 0x18c47ebc36b13e5 0x21a444b8fdd8a6a 0x3f744654fdf8606)) (q (w 0xc747ef861310e6 0x165c48c8be50606 0x3347d9896b046e 0x300c25f8fbb0976) (w 0x315c32a8d8d0236 0x165e3988fd1063a 0x3f4a398c2370541 0x18c449f45978b2e))) (q (q (w 0x3dd413c8e729233 0x24fe2cb8683143a 0x14a4300852f1899 0x184c4344c038bee) (w 0x315e22587ba989b 0x39ce430861310a9 0x1d0c46f8fc9093d 0x5127e4c7170e36)) (q (w 0x27743e08fd183e6 0x1acc7e48bc70556 0x4fc1e283e11ce2 0x11bc063846d0182) (w 0x224440e87e1103e 0x1174309888f10f2 0x8c4504825a8183 0xf8473487710ef2)))))) (q (w 0x22fc3a7846d078a 0x11740608883117a 0x39cc1b587a50c62 0xc5418c831b13c2) (w 0xdac3d28c2b0606 0x18c460184111ce6 0x3e544e58a1d16d6 0x183))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1338782651207984607975840436797446),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(15,16949624567797705129479679322957824032),(18,900812294585450633),(19,57128423450335020332531856),(31,92368641532038),(32,50780788066544879878111366),(49,1126029664383090892),(50,66800604784014498236317835),(63,193138594659002634868287946758),(94,621511189427015803494387097747),(96,23021438694208205376070274277377479761764211687456),(107,64383048328715367900954771),(113,549711876184927797274559578252),(147,963870386017198219),(148,64684246675878355022291078),(159,117660630597718),(173,222849156487367540645478612998),(196,9076847545038497456278),(208,299598114081900267279946555406),(218,85222285762590),(244,117660227911766),(246,106115489849489),(247,123705729663121),(259,80273610948643),(262,24830951459),(264,91819019944070),(265,94018043199622),(266,98416089710726),(267,124804368777350),(269,136905708339384),(270,14905419600110310195234),(271,92918531571846),(272,779206858174972038),(273,99515601338502),(280,23757373539),(282,1324114368224616454),(284,11409891463),(286,609135415000036175628993880199),(293,1035927981128999046),(301,113652309244507546731610184),(310,163830185680906),(312,11806461178467179749408),(328,52292240525000991210324102),(330,5111711971772919562686223011233940),(348,8486466127797655748697),(352,1126002723462004883),(353,102266796671155),(354,100067639189650),(355,56221839838157080735432850),(359,114859759342597481028821024),(372,8412728729588269785233),(380,842274297670262931),(387,123617129618052973334986786),(391,1126002723126616203),(393,11806208973589042167833),(398,136354341593271),(402,106115154313369),(407,869296444452053046),(428,9076797986197854183566),(429,56826413423925238221193362),(448,139102986395821),(453,1139535513248047272),(460,11806479192865622130736),(464,1414234198319259698),(474,109110167356652005697847362),(475,14794739153262386675778),(490,30225064172449968842620944),(504,5030646715912979893412611723821206),(506,896308694488260742),(508,1121531561172869304),(510,42041906585667374903234593635350020248),(512,1049431081818857606),(517,1486230763086635018),(530,137454121754794),(535,56825859922509540004855946),(536,14832836816),(551,1026944424327389329),(563,916177786918906049288787607570),(572,75264044999740254395662496),(585,9335169523759611076788),(590,14564114486),(596,94912114091322507130232882),(597,137451571470490),(598,123707608785041),(606,9076626847213997465747),(609,122408203798455938494070850),(614,1026919683100868776),(623,2434136767347830231678982132613144),(633,9187505493132355272864),(634,8412728729588269842585),(642,1117015867454570648),(644,819754099772031030),(645,7896044216647773003834),(647,9298276025712023183453),(671,247617025508246573941046968386),(673,1040456873349456091),(677,1139532766214013115),(682,1139536065151606984),(702,309521583406471136706843377689),(708,1163403),(715,41210733373252502596295325077430083616),(716,16577749207),(721,16510656726),(734,29319845736440270149992480),(739,6899902026121131114550),(746,1621353597059530792),(754,13960290473),(755,711622072874549265),(769,15975290227836303171598),(773,1139541013155184840),(774,16980394157),(778,27112816718),(793,1693419986251063352),(801,8191318186330660544543),(802,138555110105268),(803,136355885252788),(804,138554908500148),(818,12617998490),(819,1139547606466412574),(820,16980582593),(841,6752197464743073595478),(842,1139548160517415093),(845,117570471193471488694116358),(850,14351864145614343323654),(851,1666400589724663858),(852,14499438098204019736582),(853,1017936123883004058),(854,14315123789751604543522),(855,14942159955973048975366),(856,15089733908562725388294),(857,15089887040847405711394),(858,15503646862),(859,37783396411922744837865497),(860,1932097572630560800),(861,3547451),(862,37781330205429911982964758),(863,3285257),(865,837768498281513018),(866,3481873),(868,3219733),(871,3449113),(872,3514649),(873,3547417),(874,5821668117791996939387748397580320),(875,3383583),(878,2744607),(879,3514655),(880,3547423),(881,14499591230488700059682),(882,4021732510230617849890),(883,125358554357905),(884,11141259399),(885,75566055071195375340806291),(886,10884029392041627942946),(889,30225064149931420949954570),(891,963876435814318166),(892,1103507267192979656),(894,12987052816778589241376),(895,2892087),(897,3449143),(899,3547447),(900,3383611),(901,1026944424662982860),(905,135797739798606),(906,80273610948675),(912,3547457),(913,3219811),(914,2028448957264014187361744988487686),(915,14647165200672710262850),(916,1445688469694644279),(917,14942313105852063088706),(918,711649014735487006),(919,15052993570294320398402),(920,12282314921),(921,12618009843415447429145),(922,2711851),(923,3383631),(924,3481935),(926,3187027),(929,3383639),(931,29319845736440270485192726),(932,3514711),(934,40877493286866794838342464823359701023),(935,1035908187906162790),(936,3383643),(937,2842911),(939,3514715),(943,1116972981198831736),(947,963869287847886934),(948,3579064710499651502097),(950,14832763085),(951,4464634531228745654297),(954,15570903239),(957,15571099793),(958,4021768552223655608364),(959,188022327369750),(960,1126003273486450847),(961,8296213655892576140887563882840074),(962,123617277192009961460531234),(963,1670904189352116284),(964,3416435),(965,3449203),(968,16617114724944771795730637837180223498),(970,1896047882474545190),(971,1126002723596443802),(972,1022417731398590602),(975,12953428128),(976,6490985149463174725240367836741664),(978,37783396411922746716946464),(979,999916775691984982),(983,3383667),(987,30831261152755906758393862),(1003,684627416971264024),(1017,123709957972113),(1032,4503145590547870250863577975439414),(1034,837749804301860922),(1036,864771402066083904),(1037,1107986123713880115),(1039,80273610948686),(1040,16980344949),(1041,14315123807345938333762),(1043,981864992377716826),(1045,1008886590141939808),(1047,10588976081698453446681),(1049,12952510521),(1051,1135006073687965820),(1056,117570471175457090184601610),(1067,9150593984536695742522),(1071,37783396384898949862441016),(1121,1116991675178483832),(1123,999887088878043275),(1127,125359158403281),(1128,2629919),(1129,1445673074652561430),(1130,41875347296840146131210474367557787680),(1131,10551947470165694996502),(1132,5801383230797183359292692140400662),(1133,29319698112935438443741216),(1134,1292568830941724704),(1135,3449209),(1136,1697892797673570336),(1137,8264979067335235330075),(1138,1026940026482163865),(1139,26599578134303431016497166),(1140,1017936125963354250),(1141,36574286124865180886564896),(1142,12986944725439260139551),(1143,29319845686869884500393998),(1144,1589788262728384526),(1145,3088695),(1146,309517654212968340240143351840),(1147,2892091),(1148,1711498158918238300),(1149,117660696887320),(1150,12550717582),(1151,1004403884255551623),(1152,86441553801713007995387935),(1153,94018847850526),(1154,76473745632148874210271432),(1155,609135416291447883923727786119),(1156,10551947470165694996494),(1157,86441775180659589822799886),(1158,1008911880251637793),(1159,968374535870169230),(1160,11437526296992653131814),(1161,137455665471710),(1162,1900749),(1163,109962371203209),(1164,4612231004565338030130),(1165,16779149451),(1166,16778633355),(1167,10551974489564368805902),(1168,2629947),(1169,309514328670813196232205615135),(1170,16980443344),(1171,127558852821175),(1172,1121523864993988761),(1173,139104999981258),(1174,19647258394216945615552526),(1175,3121505),(1176,139100771729562),(1177,137454457438423),(1178,1013428124329910414),(1179,963850593868234838),(1180,9187505493132355281056),(1181,9297875165764312416380),(1182,6715330995444975190070),(1183,41210733373243133421193311701326110752),(1184,851267199313641502),(1185,3514721),(1186,2892097),(1187,1445708812874547232),(1188,1013431976446206112),(1189,1292586425543950368),(1190,309517654397557380915957006361),(1191,85221144477754),(1192,106114214789273),(1193,2842939),(1194,3416379),(1195,2580767),(1196,1134987379708313724),(1197,837756952268292154),(1198,2028448957264014187371642338213922),(1199,139101174341792),(1200,15503646890),(1201,29319845722916825407553568),(1202,3383607),(1203,36574286156372784414244886),(1204,36574286084320138514333728),(1205,968375087236792467),(1206,2810167),(1207,139105000005852),(1208,3449175),(1209,2810143),(1210,26599578080272879938953242),(1211,3088727),(1212,26296202859679909463449626),(1213,1292563332980850710),(1214,7896026205551691227270),(1215,819735405792378934),(1216,9150548936445525671993),(1217,1108012514208530582),(1218,1139536064883155144),(1219,1396148323769171990),(1220,9150593984536427307062),(1221,2892119),(1222,3416445),(1223,9187586568370538348697),(1224,9150593972441799458873),(1225,139105000005820),(1226,999887088878035091),(1227,9113677963545921372302),(1228,106115422945453),(1229,1004406083547447435),(1230,542282723722025335263817941078),(1231,1532070),(1232,999886538786652299),(1233,128108608643214),(1234,2580791),(1235,2398346977999235506208),(1236,1049464071731642537),(1237,1414163272303042586),(1238,139104731513051),(1239,986406526632845459),(1240,8302030243596516425758),(1241,3416411),(1242,1135044010932404326),(1243,1558296054712688666),(1244,12987052816778924777545),(1245,135255433986217),(1246,26599578080260235488075790),(1247,139104932839607),(1248,127005875323022),(1249,15436333086),(1250,1035947767908458579),(1251,19647110820264355939139598),(1252,136904835317790),(1253,15436611648),(1254,15436791894),(1255,12550660235),(1256,74357129233564152592777363),(1257,9076798001594171072659),(1258,136355281420456),(1259,12282306702),(1260,136905708314808),(1261,9076640358562769608851),(1262,1777865),(1263,137452511010989),(1265,1116994424628682904),(1266,35062206468091818094813210),(1267,770203506942501000),(1268,999886538786676886),(1269,999917325447807129),(1270,1116998273120780461),(1271,1711436585998450748),(1272,1715907196183052320),(1273,37783211921949166198521888),(1274,3039543),(1275,65289669010057027776749704),(1276,3121529),(1277,37783396497499936804012088),(1278,3121463),(1279,19647258443769736931311642),(1280,119860996235419),(1281,2028404384168011861222355525255174),(1282,13872496542762679066649),(1283,1135043456143368222),(1285,1666466558409105458),(1286,455612715245090992391564951686),(1287,135797739929686),(1288,828762947891413043),(1289,19647258443769187041280026),(1290,4464580488031405129753),(1291,1396148323836420118),(1292,1116976274834137143),(1293,1414162722278686746),(1294,1884387),(1295,1418702609883824188),(1296,137454121345163),(1297,2072777),(1298,129757406134416),(1299,137454121246859),(1300,16980394154),(1301,11140423695),(1302,869297544567718041),(1303,1532046),(1304,1139548159443116093),(1305,1418664672638681126),(1306,16980058281),(1307,7084261359569871495198),(1308,9113511280876987007001),(1309,1666385743700254775),(1310,16577749175),(1311,136355885293748),(1312,8191345281055680061587),(1313,1139548160517701813),(1314,12684992654),(1315,36574286124849236289986582),(1316,134704537428114),(1317,1035907084434268175),(1318,129757875929289),(1319,1715985815358570584),(1320,1139548161322746029),(1321,127008492970167),(1322,1693488158186602552),(1323,138546586230862),(1324,1693419986251030584),(1325,1116998270905163831),(1326,74357424408490929508499590),(1327,1026944424931451080),(1328,609133602755144489046102917255),(1329,1026942225639637192),(1330,1013431976714698911),(1331,1121521666642092236),(1332,1116998273120706712),(1333,1135044011805573321),(1334,13872496542762007986201),(1335,13872514559909296537625),(1336,2072784),(1337,11141234827),(1338,12953493664),(1339,125359426797777),(1340,9298280544712330510548),(1341,8191075032088930558091),(1342,1013431976446238880),(1343,1013431976714641568),(1344,1139548160517677269),(1345,119311374540934),(1346,1139532766213939354),(1347,1121531563521802409),(1348,309521583406466637505933828128),(1349,619039843521474586425945178262),(1350,10551929440923711389721),(1351,986376289995858059),(1352,309504657042854804172140847118),(1353,2028466290842674116885172300431366),(1354,1108012515953549478),(1355,1292566082363932698),(1356,16926990841650492131688462),(1357,12953493657),(1358,15503450247),(1359,16711999696),(1360,29319698144468883111936022),(1361,136905574113464),(1362,1026944424662892697),(1363,29319808829436374502596625),(1364,13872888358678435471385),(1365,8523422681736376803474),(1366,1126034609567867050),(1367,1292586425275514912),(1368,29319698112917294823981070),(1369,1121531562649469094),(1370,68916704768357243251392650),(1371,12765709902292852490266),(1372,29319845736440270149648410),(1373,4280086028447740739658),(1374,900821639964467334),(1375,1139547610426245325),(1376,139103389311181),(1377,999886538719543441),(1378,120407261962382),(1379,8412728729588001407121),(1380,16926990841650492131721238),(1381,29319698112917294823981078),(1382,127008761110697),(1383,12987052816778052313120),(1384,139101174431903),(1385,9187586568372015005905),(1386,37782510941183411804045382),(1387,9076798002144061571207),(1388,1544764912113598486),(1389,74357424408491479600349384),(1390,12987485177736650776608),(1391,1121520017039089872),(1392,10551929453568162258970),(1393,299616552193190517850000261152),(1394,41542878105489425341999258353432526870),(1395,9076748444953826705555),(1396,137454121467979),(1397,1121523315976634537),(1398,1040455771153162409),(1399,9076843046387410714824),(1400,136905574113496),(1401,12765561280205473407007),(1402,1112516116586635318),(1403,1679505),(1404,9187514500331140169928),(1405,11437373169657520209951),(1406,9003002018649834406041),(1407,137454793015371),(1408,1139548161054572731),(1409,614086269754220192650973413528),(1410,1126006022265520282),(1411,1693481561385541720),(1412,136905037242576),(1413,36574286084320138514137113),(1414,10551893412126692425745),(1415,1004403884255756423),(1416,11141374091),(1417,76473745632148873740386504),(1418,11409776786),(1419,36573216146123571549315086),(1420,229255959822418),(1421,1139548159846596812),(1422,6957492967278382196123699555794976),(1423,137454457438391),(1424,259998239548003133278107533346),(1425,8191075032088662122631),(1426,931024605758134528723592339478),(1427,1932094273827299398),(1428,10589367913558135283737),(1429,309521584107429388863228280864),(1430,9335178535359059763379),(1431,1121523865061097589),(1432,9187586561224451211464),(1433,1900717),(1434,940909694565930950099722534969),(1435,74357129247075501365436566),(1436,1139548161323008205),(1437,1126003273486254131),(1438,3039579),(1439,1704141),(1440,1126029664383115469),(1441,12986944727638820380743),(1442,29319845736440270485602383),(1443,137455464013983),(1444,4612122917624928198735),(1445,9076770979996205572249),(1446,139103523545288),(1447,9335178530961550278844),(1448,203424885522482),(1449,9335178537559157080281),(1450,11806353092076122865689),(1451,11806461196059701379097),(1452,74357129242571901738057926),(1453,127008761372873),(1454,16510599355),(1455,16980123808),(1456,1666526483470663730),(1457,1933513),(1458,9076843046386672410790),(1459,1139548161323008212),(1460,111838108835818465202454612),(1461,15168397517),(1462,16510574807),(1463,15503941847),(1464,1026926830597505163),(1465,12953518225),(1466,16510599387),(1467,127008492970199),(1468,37783211944481459865616416),(1469,4464548965583463874585),(1470,8560118005452541993105),(1471,14020088512499308568635),(1472,1819510327235371014),(1473,9076838540038198575238),(1474,8523395679932774531207),(1475,103916064104594),(1476,9224214310052061986962),(1477,106114214781081),(1478,16980320457),(1479,137451571470475),(1480,75566055071195379367837898),(1481,74357129089431368774181011),(1482,188030850195478),(1483,12618036867212637823055),(1484,1026944424864309408),(1485,9076798003243573190857),(1486,8523395681032353800393),(1487,1040456873349382348),(1488,139102852350153),(1489,137455464046751),(1490,125359158419656),(1491,616563959642325039907743432736),(1492,136902151209143),(1493,9076635854412245549202),(1494,74357461139831894129655943),(1495,1040433780786192519),(1496,114910240563337),(1497,127556302250144),(1498,1121521666105204940),(1499,136904701624539),(1500,9076843046387410739414),(1501,1121521666105114777),(1502,136902150979737),(1503,76171514222283412347789528),(1504,9298280536465724907736),(1505,14698029195),(1506,11806479192865622130720),(1507,11806479192865622065184),(1508,1139547609687875765),(1509,9224218816401273946282),(1510,3579060207452397232153),(1511,1121524412534538294),(1512,9187482970185811812533),(1513,1004405533523222682),(1514,138554908508349),(1515,139104999932077),(1516,16980345005),(1517,139104932913374),(1518,16712040617),(1519,16980582569),(1520,65288746528717261354746001),(1521,16980246633),(1522,16980558046),(1523,119311374540951),(1524,1121523865866739929),(1525,1860037229746470986),(1526,1933393),(1527,616563959642325039907743424544),(1528,86441553675610017862246425),(1529,1932097572362125344),(1530,619038936605748943270478151834),(1531,9187586568370605449369),(1532,779210706197266568),(1533,1026944424931434711),(1534,1116958680366063631),(1535,75566276441131462331793562),(1536,16980541660),(1538,12987070831177367224400),(1539,36574286124867380446691360),(1540,11437508292489815449622),(1541,10551929453568162258958),(1542,1121502422705299616),(1543,139103523512524),(1544,1117015867454570701),(1545,12953551007),(1546,15839584425),(1547,27808651491856696255627278),(1548,75566055071195379300253843),(1549,623996741318188052621787824276),(1550,609136020754371208081289920646),(1551,36574286156395326617550880),(1552,3039575),(1553,1121523315305160857),(1554,1540281106246066198),(1555,8191075032088662139022),(1556,1540281106246066246),(1557,37783396371375504784556064),(1558,27506309415020548453507086),(1559,8191178615430451511443),(1560,549711271869839669669164925074),(1561,1562782060006162458),(1562,9335174032858675609781),(1563,136905708314840),(1564,5132068675008224475499102383931601),(1565,16926990841650492131713038),(1566,8560316192426536075464),(1567,1130540411171651782),(1568,871585959134110364018242494496),(1569,9187586561773535764649),(1570,76473782584179418134610125),(1571,623997044508896167758241661088),(1572,76171514222283411609288884),(1573,137455665397943),(1574,12885745728),(1575,8191178615430451503246),(1576,1121523865061097655),(1577,116009685147786),(1578,819743653538218000),(1579,6862837367098044964922),(1580,819742553758810166),(1581,9076811512392046551190),(1582,1116992773347090489),(1583,74960116147105199498666038),(1584,137451504287898),(1585,94018647244934),(1586,770207355635908746),(1587,117660697436246),(1588,1116992771535577142),(1589,123615100291544634567647238),(1590,11806479223652350337056),(1591,125359426871496),(1592,1126002723327918234),(1593,15436529718),(1594,828762397732241462),(1595,1666400589724794962),(1596,869298644146520118),(1597,13872496542762008059929),(1598,37783396371375504717447200),(1599,819684821075894287),(1600,15503769769),(1601,57128423418805974448898184),(1602,9224371956933029609619),(1603,16711999693),(1604,990895282853142668),(1605,12953550881),(1606,1108013067185963177),(1607,1049465169229701263),(1608,15503540393),(1609,1126003273486385299),(1610,66498447071047290813808778),(1611,1589820702147141654),(1612,136355885244596),(1613,76472970805842434749694106),(1614,1359887),(1615,4990044759108075033841701747089430),(1616,122607896027271),(1617,1008921229120831632),(1618,127005942538390),(1619,999886538786652295),(1620,67707778714526292569571424),(1621,98416425255046),(1622,609136020754375711680917299334),(1623,1126002723394896011),(1624,80273879416966),(1625,1396148323836420134),(1626,8043465016613079097377),(1627,8191322730618527268999),(1628,2213875032013177929754),(1629,968376734960574611),(1630,968361341193633816),(1631,8523224525001234464906),(1632,9261233907786281304210),(1633,5071152112789360977328657788190762),(1634,13651113082135461191735),(1635,135255299653752),(1636,129757808771242),(1637,106115154411680),(1638,986391685037899935),(1639,55314075418151553732362264),(1640,75566055066689030155616402),(1641,9076626847212990881930),(1642,37783396497499936803749944),(1643,6973707030560253272199),(1644,122056529404043),(1645,12617969311018801094687),(1646,106114214731921),(1647,16779067565),(1648,26296202859679909463449614),(1649,1134986279256858705),(1650,999887088878010503),(1651,999887088878035079),(1652,986376289995923603),(1653,9799024774),(1654,125356406571176),(1655,9224218816400468467851),(1656,137451571470506),(1657,137451571470509),(1658,810742502202261534),(1659,864790096045736000),(1660,864778549428609088),(1661,99516473819279),(1662,1116998273120755879),(1663,1121502422705283232),(1664,1126002723596443818),(1665,12416532649),(1666,999886538719502471),(1667,1108012517093335079),(1668,65289410570967669760229511),(1669,74357129084918423297974419),(1670,1126002722790916238),(1671,16644882605),(1672,9150566928848098377817),(1673,127558651486420),(1674,134704335896755),(1675,9076631350813624942742),(1676,9076635854411171774599),(1677,2072808),(1678,1035929631335989407),(1679,999917325514956947),(1680,8302034744999134101652),(1681,87420973473808),(1682,999917325447807111),(1683,118208171556999),(1684,7932924197847889428614),(1685,118209782366343),(1686,124259445203082),(1687,37782510941183411468107802),(1688,609133602755144479699985621127),(1689,1134986279055695888),(1690,5030592243528309458705257524805780),(1691,137454121730235),(1692,8412584596256037740714),(1693,1108012517295931606),(1694,135255434240214),(1695,12550873257),(1696,136902151053472),(1697,137453651992746),(1698,15503310983),(1699,11342585991),(1700,711649015205322782),(1701,1237127),(1702,15503655095),(1703,122607896027302),(1704,16779100333),(1705,1126021967399051403),(1706,123159598211216),(1707,65289410570967669760229521),(1708,16980345013),(1709,16712040679),(1710,1139548156289335326),(1711,128108608643242),(1712,16711811241),(1713,8412728729588270301396),(1714,1121523865061089449),(1715,139105000128700),(1716,16980541533),(1717,9298140900131283918875),(1718,4990042282019808941141265215021256),(1719,9298140884736309698590),(1720,1121531562649469097),(1721,130307766149332),(1722,14020088509750865256508),(1723,9150422813659485626426),(1724,9150548930945954291766),(1725,1008923974476701785),(1726,1117015863091470423),(1727,716156463526002742),(1728,5829855740962542395422),(1729,106115154387104),(1730,1558295504688332826),(1731,1117015867252736089),(1732,963853889651286094),(1733,9076901567341157327014),(1734,74961333780850447507079302),(1735,4612208495364367941682),(1736,74357535124988017478656210),(1737,1360011),(1738,134704805863570),(1739,9076635854963142459558),(1740,1117018064598524077),(1741,941344690761965702),(1742,869298643206914078),(1743,626473225859542497153262977168),(1744,1013431975439237273),(1745,9187347845151808798750),(1746,3615971714397513334806),(1747,15637749902),(1748,7084265876919165919265),(1749,9224218816399394660486),(1750,9224398981279572557978),(1751,68917073752784360993030304),(1752,7969822201690503454856),(1753,9335156008563756302517),(1754,1417358),(1755,12953510069),(1756,8412584595706013384872),(1757,609135414889351201539526746259),(1758,119860794843274),(1759,8228229740560817389706),(1760,16779092186),(1761,229),(1762,1135033558256771143),(1763,1117022465262280871),(1764,999899733328912531),(1765,10403070091),(1766,87971601760395),(1767,8191178615430451511449),(1768,9076626847212521013386),(1769,9187586561771723751605),(1770,1121523862846480534),(1771,7121271967153038540830),(1772,68915413320611902811881606),(1773,103371422700298189270614038),(1774,1135024761962668118),(1775,1540283),(1776,91270069543056),(1777,1417382),(1778,1026926830597660840),(1779,968375087236792473),(1780,15571116203),(1781,1666395640378908759),(1782,124806650757288),(1783,8412557571359201657000),(1784,1026919682631073959),(1785,136902151209129),(1786,12617982822367774367769),(1787,12953518113),(1788,102815478456455),(1789,711652309847171095),(1790,129757540212906),(1791,609135416291474911569611686038),(1792,1126002723126591549),(1793,12618117932005862875158),(1794,9224218816401475289258),(1795,1107986675684991111),(1796,963873134997454934),(1797,100616723611783),(1798,9076626847213796155539),(1799,1040454121818611890),(1800,127005942538418),(1801,69823878640316744065187990),(1802,120409073991835),(1803,15503679657),(1804,1040449723772100767),(1805,9076838540038198714502),(1806,9224394456786942656682),(1807,1121521114201645228),(1808,1004423126850265222),(1809,810742502202212376),(1810,1004403333560213654),(1811,1126003273486409875),(1812,1026919682631098536),(1813,122601586999374),(1814,98967590600782),(1815,9076635854963142344851),(1816,3039519),(1817,1026937277300408465),(1818,963853886832238615),(1819,1008905284121591904),(1820,76473745677187069641498840),(1821,12081004712),(1822,136902151184556),(1823,66498447197157976790171792),(1824,1035927981464371334),(1825,352295),(1826,7896044219949998620695),(1827,963870386016215063),(1828,1008885483583037465),(1829,810742502202146832),(1830,1035926881885814886),(1831,36573363742594709521113102),(1832,8191075032088930541703),(1833,11806208974138932191257),(1834,1324114368224616471),(1835,968367938397724810),(1836,5111721883152100232447106214953105),(1837,1621353597059670056),(1838,9224218816401475297450),(1839,1121498023584800846),(1840,936843840987472014),(1841,11409809553),(1842,27808651491857247890653210),(1843,129757875871889),(1844,122408351372412926619615298),(1845,1711436585998581820),(1846,75264044999740253321896096),(1847,9187505493132355174560),(1848,123315045737123898500644930),(1849,15436562490),(1850,9076838516946373910663),(1851,9224218816401206624403),(1852,6936669410179979288715),(1853,999887088878043281),(1854,8195009592078115662199137635729442),(1855,16779067531),(1856,122056462180491),(1857,1670868451063119914),(1858,16980385937),(1859,1026944424998019217),(1860,87421443268750),(1861,9187586568371209437337),(1862,117661771554950),(1863,7896026205551489368087),(1864,76472970819354883301900448),(1865,15503794321),(1866,16980435113),(1867,15101075644),(1868,137454792818861),(1869,136352395354272),(1870,68917073752787109503303833),(1871,1139540463399444699),(1872,8117414168678689357977),(1873,16980582631),(1874,75264709114055402792091801),(1875,12986944727088527679520),(1876,12282085511),(1877,9224385467731911786650),(1878,1107987775264055465),(1879,1121523314298642585),(1880,1107989424464371878),(1881,122608164495499),(1882,564568062428483462197262221462),(1883,15839207593),(1884,319503),(1885,11806461178465904492561),(1886,11806208971389213605905),(1887,136904164442281),(1888,12550520871),(1889,136904701354157),(1890,3579060206902842753046),(1891,10552181672741024563231),(1892,12987052816778924843040),(1893,9187586561222571794598),(1894,12953428113),(1895,37782510941183411803652118),(1896,12550774926),(1897,139100905865274),(1898,9335174020214291865753),(1899,136904567415000),(1900,16980246701),(1901,564568062428483457798947152022),(1902,12654858277971051143182),(1903,8707890146113576337576),(1904,1126029663912935563),(1905,9076626847211648532614),(1906,68916999794653686249390248),(1907,8191178615430451437703),(1908,1121524414950457434),(1909,206716307021912),(1910,1121531562649387192),(1911,8043744286519219970071),(1912,9187500967539139477657),(1913,9335043388333549109393),(1914,37783396371375504784531488),(1915,20771215915288153484462613428554760226),(1916,15237402448290388369422),(1917,1103507265045233832),(1918,981886983952621703),(1919,6863008500583537827867),(1920,8117490718327079862417),(1921,1121518917258649753),(1922,4381495706021261492624337325392006),(1923,8080633258976679764108),(1924,6789217058628868161672),(1925,9335043392731595620505),(1926,74356907723991188050747542),(1927,720655664502890632),(1928,1040455773703315625),(1929,122601586933790),(1930,8523413698179507732623),(1931,1004402778501988382),(1932,302201151161763801753320811776132677640222),(1933,113643491624268673533354039),(1934,851283145185804318),(1935,8412719699296049758367),(1936,68916778546302146290286732),(1937,851283145454321742),(1938,7896057746693142413398),(1939,1116992768381034553),(1940,7969952807728964640904),(1941,1012665177679264895597375979554),(1942,139104999710893),(1943,13651032017342168522807),(1944,13651612981694099316791),(1945,1418702610219368508),(1946,9187577549626411516057),(1947,122407096840672632358789126),(1948,1126024164341555370),(1949,1950075682826665998),(1950,1670852505929695246),(1951,137454389682315),(1952,475425498197522270584937652257),(1953,824252750724522122),(1954,106115221364881),(1955,864774697848676383),(1956,711652310518341665),(1957,981883686357368922),(1958,1116976276981882958),(1959,9150566947541339070491),(1960,9150422813660022513722),(1961,999887088878010507),(1962,9335174032858675601589),(1963,7895891089862395871265),(1964,1134960438653182030),(1965,9298275989428407902297),(1966,9150589446846235230297),(1967,343036531101094515635598374660476389490720),(1968,1540348726412509251),(1969,137452510879914),(1970,136902151053457),(1971,711652313672720417),(1972,8486186877131357364311),(1973,74355727118865170120900728),(1974,981890834323800154),(1975,12953550993),(1976,27506309415035391927640086),(1977,124809469452471),(1978,842273745968119942),(1979,1067478468093370536),(1980,139103724880055),(1981,6862873421734660751393),(1982,15436873824),(1983,11585046203638290464813),(1984,5608458783280471924752),(1985,136904097358007),(1986,67708036968940575657082976),(1987,9150548933144977547322),(1988,68917073752780512433537177),(1989,609136323207223068872374845608),(1990,74357461329000122922926248),(1991,9335065933273680707744),(1992,842273747645841542),(1993,7896012694752607789190),(1994,16913318012),(1995,9298167937122211668057),(1996,9150233644879191466009),(1997,8486484127351483146333),(1998,12953518253),(1999,74961665921321318558793817),(2000,122060220620983),(2001,340323245022710026786766466266583658594438),(2002,1107991623688970409),(2003,1187979),(2004,864778000075071521),(2005,7084234350619175419937),(2006,4503170356299979389727996321210401),(2007,8191178614880360095889),(2008,6789163011584847667345),(2009,9076748446053338235030),(2010,4503170356299979425757340612689953),(2011,6789090952341340954760),(2012,626466574553772195014092398729),(2013,4503214924862473048370571058618457),(2014,137454121869451),(2015,6936669410179979288716),(2016,864777996383928353),(2017,9335178523264364986522),(2018,8486367051903113371681),(2019,58034269170230913495998497),(2021,9150427321111833264248),(2022,999899733261762713),(2023,137454121607307),(2024,7969822186296669536401),(2025,15436824666),(2026,11409694859),(2027,37783211921949166131413024),(2028,5111736728757807382806452729495584),(2029,9335169518264200675466)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2451688,get4 s2451688 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2451688 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x30218cc0cd15cd 0xc742cb893f0cfe 0xf8633f8fbc8183 0x132409f865516e9) (w 0x24fc2cb831d0182 0x24fe16c8b2c8183 0x149c6008d591931 0x154c2cb80c10cf6)) (q (w 0x372a060c5970182 0x278606085978012 0x209a504c05f0549 0x118c6974ae79ebe) (w 0x209c4ac8937165b 0x1a04510814d02ca 0x13247044c03943a 0x5b40608fa11806))) (q (q (w 0x2cb443b4c038182 0x2cb454488d4965b 0x3f4c09f814d1fb2 0x2356060831d1806) (w 0x30c46a865514b9 0x300c4f08ae70196 0x363246ac0c1063a 0x4fc6678fbb0196)) (q (w 0x278446a84c909b6 0x235660180c1063a 0x27863a78613103d 0x287433f8a2102ce) (w 0x18a46ac0c111aa 0x28842fb8fdb0846 0x287406086790c0a 0x5d44ce4a8991aa)))) (q (q (q (w 0x59c109499d8932 0x2a2433d8a291442 0x3060608a1d11aa 0x23560ee81db0f61) (w 0x7247da810d14f6 0x270c0ea89ca94f7 0x29ec78c88189513 0x7240ce8c2f0382)) (q (w 0x2b9e0b48f4094f7 0x3f12596c67b1f85 0xc740608a7b189a 0x300c0ea89c29807) (w 0x29ee18e80c114f6 0x2a240af815d1f59 0x306060831d14f6 0x29ee40381d510e1))) (q (q (w 0x3c1c054803d1c65 0x3f54034808313ce 0x225430988c89807 0xe6c40d834a985f) (w 0x30ba40dc71f0e22 0xa45d54c4d8182 0x7343f04c998056 0x34be33d8b38999f)) (q (w 0xd8a698c0051a61 0x1ebc3534d8d84ee 0x30660b88c189b97 0x3b8c180810d0685) (w 0x88c10f8211042a 0x16942d38618842b 0x195408d8cac8c33 0xfce1f983de995b))))) (q (q (q (q (w 0x1a22719c46f1481 0xc0c50b49f193e2 0x3d063288be49e33 0x2c8a747cdfb1d1d) (w 0x8c45b44b23823e 0x3d7e0878ac296d3 0x12d27d0c4d10fc1 0x75c0074fad87b2)) (q (w 0x3ef60f5858c9f6b 0x175c31f833d0ce9 0x1632575caf115d6 0x26944d54fc383e2) (w 0x29d41a049a5942e 0x3f6652d883a9f93 0x3f6e01680290975 0x1f427eec1550a29))) (q (q (w 0x1d4c7ee4fdf80f2 0x3f6c1ef4fe191ae 0x3f8e090890f0976 0x3d9c3f38e491005) (w 0x3f067e0888c9c93 0x1f027f2c1d510d9 0x3f9e446886903ba 0x3fa63e281dd10d9)) (q (w 0x33fa7f2cfe51001 0x32d44364cff870a 0x3fae03c891e996b 0x3fb663781e51291) (w 0x3fbe72980ed11a5 0x3fc61dc83bb0ac5 0x23543f381d70f8d 0x3fce7f288a691ab)))) (q (q (q (w 0x22b23b6c4270ed9 0x30cc7ee4ff58c26 0x3dbc3dc4c3382aa 0x29d471b4ff798f2) (w 0x1e7c67f8e369ff3 0x178c6b24ffb9a82 0x3ffe1968de69ffb 0x337666e8a9b106d)) (q (w 0x1642800c4550b21 0x1f02801c4550402 0x401643487fd03a2 0x50a483c3d9120d) (w 0x1ab2803c0d30212 0x20c7e34315862a 0x23547d5886ea013 0x402e4ab834e9f57))) (q (q (w 0x2e12800c2052001 0x15bc7af500d8226 0x403e12386e89ebf 0x16424f5c56f13d5) (w 0x59410b501189d6 0x3b2e11d8ecaa027 0x40561ed82470ba1 0x33c2809c1692025)) (q (w 0x2b6a80bc39b06ca 0x202a80cc487091a 0x1fd280dc8b903aa 0x2d3a80ec84503aa) (w 0x40864c9901f8c0a 0x35b656d90191ad9 0x2e7280cca571129 0xd2a811cc6f17f6)))))) (q (q (q (q (q (w 0x10d44774f339e66 0x10ec2bc48ef887e 0x1d443708761034a 0x145e47785170eb2) (w 0xc04695811b0425 0xac44ff48ef8caa 0x91465283010606 0x37bc68082fc93ff)) (q (w 0xbfa75ac69f1d6a 0x3ad675a82371a06 0x299a705c0291c15 0x297c6b64c45988a) (w 0x31242f18c429adb 0x19a411385e3066e 0x391c74787f49887 0x25ce4b984a49c8f))) (q (q (w 0x222441f8ce10ff9 0x40960fe879e9d1f 0x18a125c02b0495 0xa92813c44d0c2e) (w 0x69a647c2a1191e 0x2c6436c502980f2 0x34c60148d309633 0x2bc477682df0c91)) (q (w 0x40ae03481928c93 0xcf2811c5492045 0x113455f502d85be 0x40be4688bc4957f) (w 0x362c33950319212 0x10c42c850338642 0x84415e896aa06b 0x274608d89d092d7)))) (q (q (q (w 0x19d433985e10df1 0x3a9e2238ea68df3 0x2a8a656c56b1959 0x4926c5c3211b16) (w 0x1c9281bc0030012 0x1c9205bc47b016e 0x65a23dc481015e 0xca45be4481852e)) (q (w 0x2bc2392c23f0bb6 0x18246ad4b7d8c76 0x4bc05781a2a073 0x1b9c05340af81ce) (w 0x2b2073c13301ba 0x29a81dc143119e 0x6140a1503d830e 0x1b840d341858b1a))) (q (q (w 0x8045528592a07f 0x410e612886ca083 0x1f72768c0831da1 0xbcc18750458396) (w 0xc3e32985d085e7 0x380c318897714d9 0x411e0f2886e8ba3 0x3182824c6811225)) (q (w 0x14d48234c618d02 0x12ac5c38c60a08f 0x144a826c6812097 0xc3a827c7451366) (w 0xd640e35051848a 0x47c08c881886b3 0x34b44998a1ca0a7 0x5bc0bc8570a0ab))))) (q (q (q (q (w 0x41664b981a8a0af 0x25c41788d070949 0x409a683c6a10e06 0x356c30d861f143a) (w 0x22da813c5650d3e 0x1a841e383cf0b9e 0x41764b684a2a0b7 0x38e282fcbbb1e05)) (q (w 0x160c6224e398bc6 0x1a8434f8e390afe 0x311616d86968aff 0x202a610cc210949) (w 0x26cc6c24e398cce 0x1d4e3a98518a0c3 0x418e2eb8be915e1 0x41962eb864b1771))) (q (q (w 0x2fda833c4230825 0x1c6ec4bf78c9e 0x41a66da8dd98016 0x41ae19d83331c51) (w 0x20ea836c0091929 0xd32837c7dd01ea 0x3f62146c28d050e 0x156459c4fd998ba)) (q (w 0x15740fd858ca0e3 0x15740f2858ca0e7 0x3a464a48e90a0eb 0x41de58485a914ed) (w 0x162c3478a4d0aa9 0x15542c38ba08d1f 0x192c59850798a8e 0x24163028904a0f7)))) (q (q (q (w 0x52c0a4802f0251 0xcec01d892904d2 0x2422094c5e31ffa 0x41da134c1550ea6) (w 0x356a7fecaf116fa 0x18f45ef8e2d0c22 0x261460c507795e2 0x11b424b4c19878a)) (q (w 0x18a83ec2e10446 0x3d5283fc5f70842 0x41dc50e4f558c9e 0x1a542f08676a0ef) (w 0x2f748338e2d120a 0x18142fb88911802 0x18f45ef8e2c8cef 0x337c514827b0cee))) (q (q (w 0x19ca33bc67920ee 0x7347f749059a02 0x3fbe11b8d4e97bb 0x172283bc279202d) (w 0x23f2840caef07de 0x17141f783dd005a 0x3c9e7938868a107 0x9b2842c27912c1)) (q (w 0x13c20b840b0e6a 0xd2c7ee85190506 0x1e3435d8757069e 0x13e0aa862d0f1e) (w 0xea2205c1cd1519 0x9e4680473586ee 0x1a7c1398f38a10f 0x8dc6c9808e9e73))))))) (q (q (q (q (q (q (w 0x2874696508993ae 0xbfc5f38674a117 0x33c469c83aa97cf 0x1a0483b4d3984f2) (w 0x16ec5998766a11b 0x2cce13c82a11922 0x423e04380370155 0x423c49b8e091ced)) (q (w 0x9947db4e77971e 0x36ac49b8e290076 0x2e3c6788e7719e6 0x423c7048621113e) (w 0x190c3d387fe971f 0xea44358b8f0d3e 0x25446f246438392 0x1d9c130899e8f4f))) (q (q (w 0x187c321829706f6 0xc940f446438c42 0x1e9c1d44325827e 0xa9c63281bc8f4f) (w 0x398c04489cf1d12 0x21ac0ea87ff02c2 0x190c22c889b0f4e 0xc960e4889f064a)) (q (w 0x73444d84ad0ffd 0x34fc1d544ad83b6 0x21ac321c3a91bca 0x1f8c0e4889f095a) (w 0xc9c6cc4325864a 0x7a41d483ab1996 0x72444f8325027e 0x36c40c38796864b)))) (q (q (q (w 0x61e0378aa52082 0x7747ab8c6710d5 0x12b619287c31136 0x360a3cbcc0d0639) (w 0x7243cb86f70392 0x7a41bb8c8a8def 0x72c47d46f78dee 0x1f0c37b85690ffe)) (q (w 0x13d237bc4ad064a 0x15a43cbcda118de 0x75c0e887e30ffe 0x1f0c25686f710d6) (w 0xc9644f81c9064a 0x692256c5350aed 0xdfc79246f791ba 0x227e04d8f208f4f))) (q (q (w 0x2b246ec5db0c41 0x64a47dc06f08a2 0x2ccc2fc4b8f81a6 0x2734304826f0d02) (w 0xb6c6e94c0d8456 0x9bc1ba8cf098cb 0x360e01683dc98cf 0xdce1b983750ecd)) (q (w 0x3666337902d0ce9 0x377a6d5cec319e5 0x92c1504dd3852e 0x334162424b854a) (w 0x155427d90029c13 0x9e451444fb85d2 0x2c8612c8b208aab 0xa9c2e683ef1b05))))) (q (q (q (q (w 0x17362ed823b11ba 0x2bc26c1c55503d1 0x175c2d58a0f1772 0x29ac5984e779146) (w 0x16ac50788a30cd6 0x19ac5dc8eec8cd7 0x16ac5078d831cee 0x3352335c8a30bae)) (q (w 0x33c41b283731302 0x180432c81e90ba6 0x2606840862086e7 0x3184065851f1481) (w 0x289c16a89370826 0x28bc4cf8cf10056 0x1a0413c84250bfe 0x1d9c1b989810d42))) (q (q (w 0x337c13c85f91922 0xae45281e90d02 0xaa1b9c1f70f2d 0x27346c1866b1bba) (w 0x89c3d38cf08057 0x9e450e8b330d02 0x124a015c1e90056 0x7a6113860517be)) (q (w 0x33b228fc311180d 0x3312335c37f06f6 0x40466d8a170cb6 0x1e2c4b887590e0e) (w 0x1cba3acc4630eaa 0x2aa23b3c4c1098e 0x192c42647978f26 0xbc65547a79096)))) (q (q (q (w 0x2c8249bc8fd18c2 0x184c42549818512 0x2aa60158651144f 0x2cc62658c970af5) (w 0x1a84424849d1fd9 0x163c21581929667 0x2ccc64bc6a1192a 0x704046897f0176)) (q (w 0x1a840e188c71cf6 0xf3c3d340bb83ca 0x1e9e23184a51c06 0x14bc599c49d0b19) (w 0x1e9c3a289b30a2a 0x39408f802b08c6 0x339c42181c50fb2 0x53462c8163011a))) (q (q (w 0x79441f86a10176 0x3f6446a90768177 0x9e469c8e631076 0x2124309884b0c96) (w 0x145605d883f0d3a 0xe341818a6f109d 0x260266acc130756 0x198c189839f1d8a)) (q (w 0x20ec7ec81db16ae 0x20e4325884d19aa 0x211c30985151096 0x2ec4228a39101e) (w 0x1d0c3c9874b0e42 0x145641f87d90f4e 0x1e9e2bd844b18a9 0x2606612898b0392)))))) (q (q (q (q (q (w 0x14bc34b836516a9 0x213c549862f0a26 0x3ac537863314da 0x203c42387d91fb2) (w 0x20ec42684630d3a 0xf4432581e303be 0x2e5c614884b0792 0x1c843a1875111be)) (q (w 0x26043b587610eca 0x289a3d3c1c90f4e 0x20fc3d3898195ea 0x20fa3d3c0bb108a) (w 0x149a4c0c0bb1302 0x31845c380cd0316 0x1a7435081770956 0xc0c1d2883a8957))) (q (q (w 0x27bc475836506d6 0x326a4c5c84d18d2 0x14bc4c5884f1446 0x1a7435088490a4e) (w 0x2bd62bd8763131a 0x213c5428a231831 0x1a84424852f1316 0x15ec3b1898d0d3a)) (q (w 0x23449e80bb108a 0x2d5634e8b66950b 0x31a44c583b504b5 0x11b45428b55109e) (w 0xf240e3808d127a 0x1174250849f01ca 0x1a8441e884715ea 0x237c3b1898d0e86)))) (q (q (q (w 0x12ac41c884d0eca 0x1d84309884b0c96 0x211422581c90af6 0x210c4c0883f0176) (w 0x35144bf43b58f4e 0xed40ba81ad02e2 0x210c41f86131096 0x32bc49b41ad8f4e)) (q (w 0xed634e8177132e 0x25fa0d6c1ad18a9 0x2a3c0e280c31a96 0x12ae35080891cf6) (w 0x2bd404680c71279 0x192c0b18ac50382 0x112c35086131096 0x20fc0d684ab0f72))) (q (q (w 0x2b123d3c0bb108a 0x1f646748ce7127a 0x211435081d9126f 0x28e449b493d8176) (w 0x12ac3dc893d0f4e 0x6b405d88450d42 0x12ae62c81c08177 0x31644638d7f0381)) (q (w 0x1e9e0d686a119ce 0x7140e0808d18b1 0x210c3d3851501ca 0x2ee0d686a10176) (w 0x7043d3ccab18c1 0x6b435085c7118e 0x210a49bc0bb1072 0x7141da80e50a2a))))) (q (q (q (q (w 0x6b43508937011a 0x231a1dac0bb1072 0xed467388110b8e 0x1a840d680bb1072) (w 0x6b60468cb68177 0x2ee41f80bb1551 0x4c14482d11405 0xe7c057812f04ae)) (q (w 0xc52144c1a70262 0xe741cd82ab055a 0x13a43268d6c85a3 0x260a18ac56715be) (w 0xa241cd43b58ca6 0x1456469839a8513 0x31422e3c26f0541 0x118c41748119892))) (q (q (w 0x234e1b58e64905f 0x24de6148463209d 0x30a42518eef1001 0x218c1868850927b) (w 0x260e7a3886e9303 0x3bb2372c41d0dc9 0xe944c8498b8c96 0x95c01a49978606)) (q (w 0x95e6f28db8806b 0x266413783751cb9 0x25b450b43758d3e 0x3d44ccc4a312db) (w 0x19da51cc4d11407 0x11042514a85981e 0xe601c81469553 0x29fa56fc1f31aad)))) (q (q (q (w 0x4443494a7f83ca 0xc2c0e68c3a8d27 0x5141ff8a6295eb 0x2740a243ff8282) (w 0x5940c8409d828e 0x1e061c18780828f 0x3d2a13ec27d19dd 0x40f2531c329063e)) (q (w 0x13bc5ce41818302 0x4044b98c0a96ab 0x10c64678430970f 0xaa2408c64f1021) (w 0x3e425cbc6a306ae 0x1faa60cc2f51942 0x312640488b7039e 0x200c4c1c1cd1305))) (q (q (w 0x2e5a62acfa90fce 0x193c17a8e0705ee 0x11e217acc191f22 0x11e663787f303f6) (w 0xa825cbd04310d5 0xbd617b82f504ee 0x22d217bcd6f1005 0x29448648b594f6)) (q (w 0x178c4084a7b8392 0x160c22d4c198656 0xef41e08c370c32 0xf0448e8eb48783) (w 0xbd432782771faa 0x306426643c18d3e 0x370c6f246198576 0xe941a88731123b)))))))) (q (q (q (q (q (q (q (w 0x306613c8dfc86a3 0xc8c2668ded0b4e 0xd461ba82bb06a2 0x326e34f80c30581) (w 0x84413b859706c5 0x1a8417e82fb1936 0xd461a8869f161e 0x370c191837504ad)) (q (w 0xc8c6a7425786a2 0x1e7c6654323846e 0x38ec3508fa486a3 0x2c3e1c283a486eb) (w 0x95e12b8db706e9 0x9cc15082451a1d 0x9146f1425784ae 0x296652c857a86eb))) (q (q (w 0x277a64dc1c90f3d 0x2d8c30f80a11946 0xc9c1d582970d3e 0x2ea612b8ba9148a) (w 0x32de23185351fc1 0xc9c66383231dc9 0x2ea412b86a10cb2 0x72453a42579b6e)) (q (w 0x277453b85028647 0x2a8c4c58a9f091e 0x3d4251448f9b86 0x277653386748a07) (w 0x2ea67ee86251ae9 0x25544d9898d0696 0x14d448481550db2 0xbd617a82fe9997)))) (q (q (q (w 0x3852667cccf0ff9 0x26a4689435586aa 0x193c17a82fa9353 0x33563258d7085eb) (w 0x3dda4c7c64d131d 0x3cec3a545a78b4e 0x33c63258eca99df 0x359a689c6512029)) (q (w 0x19f43c04d398cf2 0x9f6340827c8f03 0x34da6abc56b1c65 0x4ac4c14d378d02) (w 0x12f618f84bc9307 0xb022a7c54f1a5d 0x5747d742c18d02 0x32b60028cac9a5f))) (q (q (w 0x354a6b3c56f1265 0x19544e84d538cfe 0x26560ef899493a3 0x29fa6b6c5651f1d) (w 0xee44834a7f8ad2 0x35c6114905e920f 0x40ca324c64b0c91 0x193c6c54d838c9e)) (q (w 0x36de6e98c189b17 0x2efa218cdc30861 0x264c5a74bbf986e 0xcde19b8ebe9327) (w 0x1bca58dc6791635 0x159c6d746f38416 0x2c862ce8b20969f 0x3f8a51cc3111471))))) (q (q (q (q (w 0x7cc0944c378caa 0x36be171907c8253 0x24f205bc3b1016d 0x894148493d8932) (w 0x300e0f98c028523 0x39a575c64b15d5 0x16a434740e783e6 0x2f9e3278be68d1f)) (q (w 0x17ea0c3c1f3030d 0x174664861b0b76 0x9cc1508609054a 0x36e62b490749993) (w 0x3026a1c67f1a85 0xef448340c18cb2 0x8a6114857e877b 0x30da2bfc6792041))) (q (q (w 0x19e480f49078ade 0x300e0b58c02986f 0x302a4ffc65313fd 0x86a6e9c15b008a) (w 0x42c6534ddd8bae 0x15b40b189e8994f 0x379658e84a093d3 0x36326fec4c9180d)) (q (w 0x28dc3fa4d8d82f6 0x38ce0fe858c946f 0x303a18ec2570639 0x35b433d896f089a) (w 0xc760fe831c9adb 0x23a272ec0751b69 0x29141d44e65943a 0x133409283009cef)))) (q (q (q (w 0x4960068df1000e 0x36fe6df8dc10015 0x36fa18ec31d1d35 0x9ac5744dbf8d3e) (w 0x3dac6f882fa95d3 0x193c1938659198e 0x3f7c4064e9b863a 0x3afe30988b69d6b)) (q (w 0x1434297894f0a51 0x104c2288ca2929f 0x9cc664861f0bf6 0x204474d85e10c12) (w 0x28746218b750cd2 0xc9c6a6864f04ae 0x3a6a12bc22b063a 0x381c5b983852112))) (q (q (w 0xc7419383a50c9e 0xe14714445184ae 0x95c22882a513ae 0xe943278659198e) (w 0xeac0f1831d064e 0xd4212bc31d064e 0x133212bc25703fa 0x3f3c696431d927e)) (q (w 0x5546308e72864f 0x2a1c6df4351829a 0x187c6de85fc88a3 0x17f630482731992) (w 0x187a334c37f19e5 0x210a49fc60720fe 0x66a651c7e501da 0x652663c17d00a6)))))) (q (q (q (q (q (w 0xc6c4314295852a 0x7d43cf4cc98fb6 0x222c0aa885499e7 0x9cc1254e078ffa) (w 0x3b1602c817c9d37 0x3b2e0028009011d 0x65a776c1151c49 0x406c43a4f218392)) (q (w 0x3cee51b880a9e4b 0x2c6a4c0c9811071 0xfbc22d4f47927e 0x3dae1868bc49eaf) (w 0x401a7bbc1091f6d 0x17b475b4f8f91ca 0x3ade11b87311a9e 0x6627d2c109019d))) (q (q (w 0x6527d7c0511d8a 0x3d644454cc7998e 0x3f3e0f08ee69eb3 0x23d27efca9b1c91) (w 0x7dc2c948f586d6 0x1c8e39187769fc7 0x169e2fb85a70bfd 0xad428c8953069d)) (q (w 0xac41da45f788c6 0x3fb62ca8a1d0c5a 0xc7c25e88ff1dc5 0x28cc1a750038d42) (w 0x40562f8861a9467 0x406e42581011011 0x30f624688cf1879 0x4fe09f82570055)))) (q (q (q (w 0x15dc2bd84491ce1 0xb3c14586aca03f 0xe741cd82550d1a 0x408614086f2873b) (w 0x40b61a583490096 0x40ce3e9831b1015 0x270a81ec16d1b59 0x410e1a289031922)) (q (w 0x3c7229fc41d0a7d 0x115423c4f1da086 0xb5c0c844559cde 0x11e678e8dde85af) (w 0x2fe2737c0d3028d 0x2d3a78ec087006e 0x26a23f9c7f308b2 0x116447d90410aae))) (q (q (w 0x30f45e050438076 0x18044fd4c3d8bae 0x27ee310861f0ba6 0x31ba827c4630edd) (w 0xdac3fb4807900e 0xfe42c9505f8ff2 0x287458d43f989f2 0x41d630987e089f3)) (q (w 0x13e62a3855909f1 0x50a7dec5691f79 0x168a83bc14905ba 0x1f7283ec5670d42) (w 0x1d5c40d5089a11a 0x10f433b8894a123 0x380c28c84a5097e 0x3bc33bc463184a))))) (q (q (q (q (w 0x1b6c4b886d91366 0x424e2b3813f151a 0x3d1a84ac3291d59 0x13f44c55097943a) (w 0x426e03a82a4a133 0x1e5a84ec44f2081 0x20cc4d5479789a2 0x1c0c36c8955142e)) (q (w 0x28c4662509f8db6 0x28c63c489551356 0x35647a38eb71e95 0x1a7c2b286772143) (w 0x1b644d98567027e 0x15745ec86db12e2 0x428c33b8842a147 0x26cc2b3813f0aca))) (q (q (w 0x19de36d89710db2 0x5544218bd92141 0x159434f855d0cee 0x1a5c17281948cef) (w 0x275c7798f4b071e 0x69c3e2807503f6 0x95c43681cd2052 0x53470381551086)) (q (w 0x15a42ae85650d3e 0x654706883aa143 0xb7c17283a7198e 0x1422706c38f0d2e) (w 0xc747068cf704ae 0x275c41d4e0d92de 0x2f647068b5f00ea 0x102c0d181a90392)))) (q (q (q (w 0x1a8434f86772142 0x159c09f855d0aca 0x30c0ca46778ad2 0xb7c17282fd198e) (w 0x388c18e838f0d2e 0x3bf414842e592de 0x1ec44eb82e51de6 0x6a40e481d100ea)) (q (w 0x1f743f2815511ae 0x10f4252429184ae 0x1b6c4d989710a32 0x118c14882e58db2) (w 0x1f843f287d902aa 0x1574350869f0cee 0x159c09f85650ad2 0x1e347f68f468523))) (q (q (w 0x11f421e8c288cef 0x1024352875b0a82 0x1d5c28c8fdd080e 0x55423186770e92) (w 0x1f843f287d50fbe 0x391c07f80ef01f2 0x15cc342829101ca 0x4fc2b285690d3e)) (q (w 0x3adc6df40f98ace 0x1a7c6ac8f4717ae 0x15742b280f90fea 0x3a143de40f98ad2) (w 0x1c02148c1cd0396 0x1f940aa8a171462 0x110451c88ae8cef 0xad44bc8c3b02aa))))))) (q (q (q (q (q (q (w 0x424a148c5650522 0x222c4348e07039a 0x157434f86770522 0x159c09f8dfb14b6) (w 0xa462b4856501f2 0x1f4c4058821209d 0x15742b282911002 0x15a42b3813f01f2)) (q (w 0x19de1c68e968523 0x28d419e42918522 0x25bc305475b85ce 0x157434c82910c76) (w 0xc2c436460b8d3e 0x17844ee47d58fca 0x1a843ad860b0772 0x3e434f855d12de))) (q (q (w 0xee6148863d0cee 0x2afc305ca671ff9 0x15941dc8691212e 0xa4434f855d12de) (w 0x1d6c55190968773 0x1a7c1dc8697071e 0x3e414886770aba 0x181430540f98aca)) (q (w 0x15744b78e73157e 0x3092148c0f90d3e 0x35dc4318cc9163a 0x1a7c42881cd0522) (w 0x1fdc3ed813f0aba 0x3e4722856510b2 0x3e633b85690ace 0x1cc0a1803b0019)))) (q (q (q (w 0x66c00480c30532 0xefc06e8cc7032a 0x4272148c647147e 0x25bc0cd8d9f00de) (w 0x3e40fb869f0aba 0x1a6414886968533 0x1a7c2ae896f0aca 0xa4607c81f70ad2)) (q (w 0xee641d81d10f71 0x182e43681d10f89 0x159484b8e951b7d 0xa4614883910d3e) (w 0x50c24b80c708e9 0x3bfc421467781ba 0x1a5c32082988eb7 0x1a7c115838f01b6))) (q (q (w 0x36fa14cc0f90aba 0x1a841e283f90676 0x1a64214896f0aca 0x3e40fb84fd0b26) (w 0x1a7c2ae86970c76 0x15745ec82990522 0x1a84348845087f3 0x41fc6118a1c88a3)) (q (w 0x1594228869f1b7e 0xa6414884fd0b26 0xe4407c81f70aba 0x3b4c1ae40f987f2) (w 0x1a7c4b7831d1c52 0x15745e48229068a 0x19045cf422981f2 0x3a546df837d0d2e))))) (q (q (q (q (w 0x25bc2b28b39212e 0x8a407c869f0aba 0x22bc63d87e48453 0x8a2148c89910da) (w 0x3e62ae80f90702 0x8a640584d10fa5 0xc3a14cc6531ce9 0x333c434430f8be6)) (q (w 0xa66196829886fb 0x1a7c1c0c2df1889 0x128c21b88ec87f3 0x1b5c3b086db12e2) (w 0x186c6af85f888a3 0x7743e745f98d3e 0x389476d46419172 0x259460484a08d23))) (q (q (w 0x2dac49f48ed8e86 0x25be2a78c0e927f 0x275e03a8ec110a1 0x1c1c48f88d705de) (w 0x2f8c43b49dd8dc2 0x15ec2568663088a 0x136c4ee876b0f3a 0x15cc4c18fd910ea)) (q (w 0x27763ee883b01da 0x285c00c804502b5 0x247c0d180af05de 0x1e7437086d30e0e) (w 0x249443b86310cc2 0x205c433857b088a 0x3b42b9898309b6 0xbbc50b89d69307)))) (q (q (q (w 0x3b43708707123e 0x198c2e9898293af 0x27744eb876b0f3a 0x3f6441d887509b6) (w 0xfa423d49838fba 0x424089881893af 0x287e50f834c93bb 0x318a518cc6f14c9)) (q (w 0x39ec7318ce7020a 0x19545c44a3f9586 0x18145a08b1a94cb 0x57440c4a678cf2) (w 0x99c2004aa38382 0xee61dc87f48803 0x21c43de83732089 0x1ec43e58372957f))) (q (q (w 0x2afe55f81cd03a2 0x2c7623187591fb9 0x1fe259cc6311989 0x371c15349839306) (w 0x21408581be9683 0x15b47288ac4973f 0x55428c4ac582c6 0x50a5f1c4631793)) (q (w 0x102c3f54c09890a 0x2272205c8091142 0x16842cd88a91bd6 0x3116264849e913b) (w 0x2002631c7212119 0x1bf445b460b8c16 0x37ba63dc8a11192 0x169417f830104ca)))))) (q (q (q (q (q (w 0x332612b82ff14d2 0x22bc3f68df51015 0x7344054ccf9146 0x234446b4d5f8fda) (w 0x1468c4d9f978a 0x20346b58a8c9a33 0x10b40cb4deb8fde 0x302214dc0710536)) (q (w 0x3adc76f4c098916 0x2c2e6bd8b0a9beb 0x40422e3c2430b8d 0x3e427d4d7b8ace) (w 0x1c5c24d8dca89f7 0x44468c449b8d7a 0x24be49785789b97 0x37ee0af815d0ebd))) (q (q (w 0x3a706c9451789 0x46408f8cbd03b2 0x37c46f68ab29c8b 0xe141c4800c9ca3) (w 0x2eac1ab83009ceb 0xc3c5c180050062 0x22da187c69d0be6 0xd645d743579ed2)) (q (w 0x41445c1802d0062 0x1742018c653048a 0x15a46e44e858636 0x15a40e14e9783ca) (w 0x1e7c3614eb783ca 0x347e2b78d1e9d83 0x15bc08f81e30389 0x3bf60f18d1e9db7)))) (q (q (q (w 0x69c0d180770d35 0x14bc6ac850e80ef 0x1fce0fd87f29dff 0x2c16341816d1609) (w 0x15946d08a5f09e9 0x15147368a5e89eb 0x27aa2a2c56509e6 0x40d42c74e6d82c6)) (q (w 0x3ff604585889ed3 0xbe017802911f9 0x3a92808c31105dd 0x19c2752c6a10666) (w 0x1a7c13c8d01155a 0x1a045e546718d42 0x337c2e186a29797 0x140e26885029a03))) (q (q (w 0x40d613c86811559 0xbf261bca23186d 0x17e2822c32d0c9e 0x176c6f450938c12) (w 0x199284ec5cd1922 0x175c84050a186f6 0xb4c1da5081953e 0x42960868ca4a147)) (q (w 0x302853c1f512a1 0x1732854c243048a 0x10dc4ba50ab8bda 0x42b603c903092eb) (w 0x3a42857c2471bf1 0x19e45ed9071181e 0x42c64a48c6e97b7 0x80c7c450b38862))))) (q (q (q (q (w 0x42d632b86a29f13 0x21b45cb815519dd 0x31544788ec899df 0x14b4297856510de) (w 0x387c2fa88750a56 0x39470886531706 0x914477886b04e6 0x206408380c3018e)) (q (w 0x258413d8f430ff2 0x3c52478c257076a 0x134443a89131c3e 0x33bc12b886b048a) (w 0x3844842885111e2 0x914477827301ca 0x41c3ee8f430ff2 0xed44b0827b1032))) (q (q (w 0x23bc187807504ae 0xa9c4b0827b048a 0x21ae1da8d4b048a 0x17cc2f68df5163d) (w 0xb4c13984cd15da 0x21c44358d4d0542 0xe4a435c257048a 0x374c0d148f19d86)) (q (w 0x33be340893295db 0x138453b8b3f0e15 0x41d43f54b3f8fd2 0x121c2a18b589ba7) (w 0x159c2c586510966 0x2d641eb8c6e96b3 0x374c2b387e90b16 0xac47084b59967e)))) (q (q (q (w 0xc0c7ec8a911beb 0x33bc3ed8155215a 0x7943ee87d300f2 0x159c0e485871c66) (w 0x1ec459f8dd30fc2 0x161e3f78b5908b2 0x2e6283accef0fb5 0x1fa453b85870aae)) (q (w 0x42b483a458796b2 0x38cc0f287dd0fa6 0x11643d88dd30fc2 0x16340e487ef16b2) (w 0x2f041818567167e 0x374c3f485871316 0x2ddc3f24587967e 0x3d046e985670b0e))) (q (q (w 0x2f122c3cdd30ace 0x141a59ac36b166a 0x19e43028b8d1502 0x1c1c35d84a88a0f) (w 0x352c3eb44a9856a 0x39ec04481c50186 0x268c0314a8199b2 0x37a45774b598c2e)) (q (w 0x245e48b80ab16b2 0x3a4c73182a715ee 0x1f8430987eb0112 0x1a7c350856d0ade) (w 0x36646be4a819502 0x5741094b59897e 0x5743eb507582be 0x234e29a88d2a16f))))))))) (q (q (q (q (q (q (q (q (w 0x14c629885331045 0x23543f38a811e91 0x33fc71148d58392 0x1ee2540cf651d9a) (w 0x2ff43e74c7f98fe 0xe9413c8e0497fb 0xde61bc867d04ae 0x23ac2bd88ed0ec1)) (q (w 0x1f9426888ae99ff 0x381625184a508c6 0x376e3f380f51bb5 0x151c07c8d6d1d21) (w 0x16a62d48efa9adb 0x12da77dc0ed0b0d 0x427c0d14d159a2a 0x264e5b189929e93))) (q (q (w 0x3da25b1c609204d 0x3cf479750b988b2 0x302a79ec10102aa 0x1a8425a497b92f6) (w 0x3bec71a44b98972 0x231e0ba88c69df7 0x31c41b0837f1185 0x30bc648868104f2)) (q (w 0x3b2c58a50bb84f2 0x3f2a85ec2792176 0x5943af4fcb811a 0x3f2c02c90bd010e) (w 0x32c24b4fcba176 0x2ab606c8c71155a 0xba285ec2650295 0x302a6d0cda1100e)))) (q (q (q (w 0x1d8437087431552 0x31c2554c1010ed6 0x9ec80150bf84f2 0x430e46a87dca183) (w 0x2a040e78da31bad 0x7247248c9b1eca 0x18fc7454a818ae6 0x2d8c6df4da38666)) (q (w 0x3c0c3508da30aca 0x3b5c53b4b638b06 0x2d8e5b18da38b06 0x375e2b386a11f19) (w 0x17f2569cad3204d 0xcf27c6c5650d3e 0x159c2b486a1024a 0x2a1c24a8e3e824b))) (q (q (w 0xefc7c68393024a 0x3b5c2c285811b46 0x3e43508b630b06 0x23a69fcd3f150f) (w 0x171c15282a105e6 0x49413785690d3e 0x3b5c5438d3f067a 0xea2092cb630b06)) (q (w 0x3e346df42f3851e 0x16142b281251a82 0x171e2b28dbe824b 0x492543c3751439) (w 0x32c0ca412588b2 0xb7c5694b6388ea 0x4962c186a1024a 0x160c33a8617204d))))) (q (q (q (q (w 0x38fa092c1250d42 0xb7416d819b0856 0xfec012814495a7 0x961138db101b6) (w 0x34fe3d981cd0f61 0x34fc0eb81d10fa5 0x368e83e8a769a7f 0x1fd26d8c43d20b1)) (q (w 0x1f4c16a904f1c22 0x38456980251c7e 0x42742fe8a0719ea 0x1a7c40588011386) (w 0x16042b480f90aca 0x4fc09285850b06 0x966d183bf0ace 0x125c23a80cb20d9))) (q (q (w 0x8ac0708e3f05c6 0xad45484ad3877e 0x272c4258a4b0f9a 0x184c2b383ab213a) (w 0x3b5c2fe85c69daf 0x27b276bc5650d3e 0x17443f54f8da04a 0x427433b901b185e)) (q (w 0xc0c7c68dbf04c6 0x159456986451dae 0x4942c285830b02 0x184c01281551b46) (w 0x159c09f856901f2 0x21a481781a28cef 0x38fa76bd0051e4e 0x1f841b2902501ba)))) (q (q (q (w 0x3b5c80c904f13ca 0x19dc44a883f0202 0x16042b480f902aa 0x159c09f81250b0a) (w 0x19de0128da3077e 0x17f484e8ad31e95 0x222c3098ed7915a 0x159c2b2869f0cee)) (q (w 0x368c2c285830b02 0x3cf42ca8d068cef 0x6a436d8463056a 0x22c46b5810100f2) (w 0x3e5442788970fa2 0x4fc07c85650cee 0x1b0a33bc0250ace 0x39cc2fe909d15a6))) (q (q (w 0x16142c185810d3e 0x341e6d185650ace 0x160484e8ad31b7d 0x17f42b385850b06) (w 0x3e362b2869f1b46 0xc0c5698fef1dc9 0x1f344e581d1215a 0x159434f85fd1f1a)) (q (w 0xf0c2c285830b02 0x19dc12b80251b46 0x3b5c2b386131a0e 0x16042b3869f0c26) (w 0x368c2b285850b06 0xc0c03a90308787 0x3b5e7f78237054e 0x1a7c56985fd1c59)))))) (q (q (q (q (q (w 0x159c2c285830b02 0x95c80288691dae 0x15941e1888b0ad2 0x368c0128d070cee) (w 0x37c18f8f048787 0x171c58b87ef1b96 0x1e484e85fd08c6 0x233444b87d11162)) (q (w 0x341c33b83c31f2a 0x3e42b286a10d3e 0x4fc09285850b06 0x946d183bb0ace) (w 0x17f45698e4a804b 0x184c3e68a77213a 0x159434f87c10f96 0x159c2c285830b02))) (q (q (w 0x2ab458a8c708787 0x9e42c185810d3e 0x1fac12f8f288cef 0x36fc84e8d030542) (w 0x1a7c53b85fd0cee 0x168c2c285830aca 0x97e13c85670d42 0xac58b87cb804a)) (q (w 0xf0c03c83c30ace 0x159c01584630c26 0x17f433b8dd88787 0x23247e5909d14ee) (w 0x1a7c2d186130786 0x4942b385650d42 0x9d45e543c3804a 0x427433b8f4a8b47)))) (q (q (q (w 0x184c4568a770bfa 0x159445585670d3e 0x97a1e1c0250786 0x281c827825f8c26) (w 0x3e440081251016 0xac01285690aca 0x15a41e187f50ace 0x1c5c03a8ef88787)) (q (w 0x3c9c4349017145e 0x1a7c13c8643200a 0xac01281250b0a 0x20fc2b487fd0ace) (w 0x3fba1e1c3c31122 0x38fc79186438652 0x942c2858101ba 0x224453b844d0786))) (q (q (w 0x2ab60778e848cef 0x6540b284751835 0x19dc06e822b06fe 0x21a453b8aad0fc2) (w 0x225c4458889112a 0x15942b488910ffa 0x160c2c0856701f2 0x95c01281250b0a)) (q (w 0x2d8c57e46778786 0x16041bf8a7701ba 0x159401285850b06 0x49411586450ace) (w 0x11d258bd07d01f2 0x191424b8f0d020e 0x1a8456980dd0b8e 0x16042b380f90aca))))) (q (q (q (q (w 0xf0c09285850b06 0x11d658b907d14ee 0x95c2c0c86b1395 0x249c84185ce8b07) (w 0x4942b386a11992 0x16161e18245004a 0x1f2c5568fcb145d 0xf0c2c180250b56)) (q (w 0x2ab43f54645824a 0x160c3228613185e 0x19dc23a81250786 0x233472787ee8c8b) (w 0xf0c2c18d3f0c8a 0x11d42b480f9024a 0x4232322c67700f2 0x40a43e5c6d70e2e))) (q (q (w 0xc6c4e6858501ca 0x9432288a30fc6 0xf0c33b85831a7e 0x11d42b48567024a) (w 0x1f4455687b08c8b 0x159c07c87c30f9e 0x4941e185830c8a 0x3b2c413464588ea)) (q (w 0x16146c982a71a96 0x26f41e788ad048a 0x1f143f284d100f2 0x34fc3228899115e) (w 0x159c2b284750b06 0x19dc1e181250ad2 0x29bc631879c879f 0x202c3e990331a7e)))) (q (q (q (w 0x159c3ff80f9101a 0x11d62b482570ff2 0xf3c23a812b04bd 0x49401283c30cee) (w 0x5541b5834a804b 0x97e1b5834c824b 0x97a012c4590049 0x9ac13c8e7302aa)) (q (w 0xdac61b8f9484bf 0xc1481643cf86ca 0x399223ac255056a 0x3e5436c895504be) (w 0x21cc2b380f90816 0xaf41a8819d04ae 0x184c35084bd115a 0x14d484b8f9484bf))) (q (q (w 0xd4412f8f7d0a2e 0x22b42fe8e4d057a 0x184c1218211046e 0x10ec550425f8d3e) (w 0xd4622881a70882 0x3932205c0ef0996 0x102c3f590031aa2 0x32b42b289cd1efa)) (q (w 0x95c439869f04be 0x184c1218211046e 0x3e5472e8cca84bf 0x2f944568e4d079e) (w 0x193c5ba82bd1ce6 0x41c61790451f06 0x8dc108825f0182 0x97e30988bf0486))))))) (q (q (q (q (q (q (w 0x242c1e78155152d 0x9ac13c80751ce6 0x184c45f82a1054e 0x1dac39082d0857b) (w 0x112c3b48c7b0d36 0x21c73987cd079e 0x4415082a704f2 0x312c46480c10992)) (q (w 0x22f4441882d117e 0xaf4456867f139a 0x3932008c6131efa 0x378c00890030c86) (w 0x3df420587eb04be 0x3cfa12fc613139a 0x9ec00882a90d3e 0x28741f0401184be))) (q (q (w 0xaf612f819d0ae2 0x3e54456836b1995 0x193c7398be516ea 0xaf48548c2f1f06) (w 0x9ec7ea8a4b0022 0x467be861304be 0x97e225894b2051 0xaf680c8f59180d)) (q (w 0x164a2c2cd811015 0xbea1e1c58d0786 0x89c35082df0b52 0x16942e545a98456) (w 0x169635084cd1bda 0x3ffc08a84f11a29 0x1a7c196864f131e 0x19de0468eda8c8b)))) (q (q (q (w 0x330234dc1e319b1 0x15bc35183590066 0xce046811f000a 0xc01985991a59) (w 0xce2b78d2502ee 0x34b21accf5b1175 0xcc0b7821702ee 0xb9c826859982e6)) (q (w 0x41540c58d568f87 0x1f0c649856f1976 0xf7c1f987748f87 0x9e43e143f38972) (w 0x11ac53c47758d02 0x34a44bf47c3896e 0x2ec3408b469133 0xcc3ba88990582))) (q (q (w 0x2f3c6cc40338b32 0xce4e780328583 0x5c433f846f1515 0x21bc2be87dc8b33) (w 0x24545da457d90ea 0x112c4f5857d0bae 0x411c438886910de 0x71c04487bd0382)) (q (w 0x794328856f096e 0x15f62b781c110ee 0x2bc42538c3f0d45 0x1a9c317859510ea) (w 0x1d843d7862b0c5a 0x794437844b0af2 0x1ef42be845d056a 0x71c0e08089208e))))) (q (q (q (q (w 0xcc42888770ade 0x21b40ae88690ca2 0x15f682988710b32 0x15f440c8cf91a89) (w 0x1dd60af89a08afb 0x19429448718ade 0x21a2032c67f0822 0x21b482385790896)) (q (w 0x7943de886f00ca 0x21dc2b781ab1d02 0x250c66c827b0116 0x21c407282f10e0a) (w 0xcc428856f056a 0x6ae2be8b110466 0x15bc69289a10421 0x21c60e48cd88afb))) (q (q (w 0x36ca44ccaab0549 0x8bc34c86970c1e 0xc3e122830e845f 0x65a307c8df14dd) (w 0x3bea0becc8902fa 0x76c46a48a38406 0x252e591882a917f 0x12aa4c7cb231f09)) (q (w 0x20bc54644ab9afe 0x14244af833e905f 0x15662ac8c1092bf 0x173a4d0c6010d11) (w 0x1a22120c3db0482 0x14fe31889ef0a7e 0x273e1e2842b01c5 0x1244093889f1929)))) (q (q (q (w 0x7044e783bf09c2 0x152453f858f1d6e 0x49e0f2856902c6 0x20ec7b28c7903d9) (w 0x227e0e781db0fea 0x8ec4e7c089054d 0x2a86766832e94ff 0x2b4e1c68aad874e)) (q (w 0x20ec3dc838d1edd 0x211258bc1db03b2 0x2c5e3ec8b170aba 0x2a6c19c833512bd) (w 0x7743fa883b15a2 0x211458b81c903a6 0x3a046bf43398aba 0x6f40348d7e92bf))) (q (q (w 0x22422b8181014e 0x6064248b4d007a 0x2b4680e8ad31075 0x157419c87b90302) (w 0x2b420c0c1c9162e 0xce642484fb0392 0x21462c8b8f12fd 0x26e0e1809b0102)) (q (w 0x2ac04d8d0518b1 0x20404284aa8137 0x3c2c284409b8136 0xdc01d8c591de6) (w 0x6f47878d7e8957 0x2fe428444fb8112 0x2b441fc8f0895a3 0x13ec62c81b71a8e)))))) (q (q (q (q (q (w 0xce4255809b0112 0x7b204dc1810392 0x127483941ed871a 0x20ec0ed884501f2) (w 0x7b604d87d903da 0x1fd40e68b5f1075 0x72404d87d903da 0x2a9409e8d208137)) (q (w 0x21141e183a701f2 0x72c0e9838d0fb2 0x72442487f50772 0x4f604d87b90302) (w 0x60609e838d1825 0x774422849d1b71 0x1ee409e81811076 0x12747de409b8136))) (q (q (w 0x12742c9413d908a 0x7b614b861e8303 0xba6820802505d1 0x407219cc1c90155) (w 0xe8c4bf883b173e 0x7240c6818301a6 0x407463a418d80d2 0x7240c681411afe)) (q (w 0x3ca4227418d80d2 0x2124215818d154a 0x72419c80a50392 0x204042897e831b) (w 0xce6014897e810b 0x52a1fcc0590186 0x25fa255c1c9093a 0x12ac06980290106)))) (q (q (q (w 0x12740a4418d831a 0x25fa0c6c1c9031a 0x50c0698183173e 0x1a424e81c91afe) (w 0x60c743901c8307 0x2124036832f1076 0xce40524183831a 0x30c16d839302d2)) (q (w 0x155c4f681930336 0x26c0e4884908aa 0x30c4af901c8187 0x63409a8183072a) (w 0x2941fc81908187 0x4d40e4833518f2 0x407422780ac826b 0x7244248d7f066b))) (q (q (w 0x60c09a883b0186 0x35fa19cc083031a 0x29c227901d19b2 0x4d441d80c30672) (w 0x60c0c681c91092 0x113c0e2901c8187 0x3740c18849014e 0x12740e480c30286)) (q (w 0x4d40428334826b 0x34c06e81831092 0x12740e480c30286 0x20ec550818c810b) (w 0x16c14d4085810a 0x37406983c512fe 0x7b40e488490322 0x20ec044901c80b7))))) (q (q (q (q (w 0x142406d8fbf070a 0x31e4556405b80b6 0x16c62c901d1076 0xec01b803d0392) (w 0x3a1c0428099013e 0xb6c19f405b9092 0x27e4248e868133 0x20ec80e8c590385)) (q (w 0xec01b81c918f2 0x30e04f805b010a 0x6fc0998e791afd 0x21401b81c918b2) (w 0xe9a02dc0c300b6 0x16c80e883b026e 0x21406181c9013e 0x127455081448267))) (q (q (w 0x27c02d901d1076 0xe8a099c1c90266 0x20ec09981c90272 0x27c061805b203a) (w 0x2ccc422405b810a 0x31e45c587f503a6 0x16c3dc81c9074e 0x74c74e8844810b)) (q (w 0x66c0388c130fea 0x2124042832f0712 0x1c602d87b90392 0x20ec1dc81dd0279) (w 0x1c602d87b900e2 0x774042c3731089 0x16c3dc88491076 0x52c3cf832e813f)))) (q (q (q (w 0x7241b9845b07f6 0x2124467809f00b6 0x3e22061c071084e 0x21c43fa41338ab6) (w 0x30c099884503a6 0x1ee44248071013e 0x12740a1413580b6 0x25fc0e28023026f)) (q (w 0x1fd44ca81351afe 0x30c099884503a6 0x7244248071013e 0x25fa038c05b0f72) (w 0x72403880d319ce 0x212038c1c919b2 0x212403887f503a6 0x142202dc05b0f72))) (q (q (w 0x72454d879f12a2 0x3a247d3897e80e3 0x21140ee87b90112 0x216038883b203a) (w 0x21401b810b026d 0x7743dc81c901b6 0x1c441d901d108a 0xa945558e40810b)) (q (w 0x27e6ec8f1d054e 0x3a240e48849010a 0x21140ee87b90112 0x216038883b203a) (w 0x351c15289e712fd 0x22474480850076 0x20ec0ee901d0f72 0x2160e4884500e2)))))))) (q (q (q (q (q (q (q (w 0x30e42481c92086 0x72406189510771 0x30e02d80850ad2 0x2142b480710771) (w 0x118c6d8407180b6 0x1d441c8155182e 0x2b405580e5030e 0x14bc637803d15be)) (q (w 0x212406d849d0b26 0x9441f869f0392 0x159442185690fea 0x16c04285670056) (w 0x31bc0c0413380e2 0x142403680ad007a 0x9406180710266 0x724424805b010a))) (q (q (w 0x15a4858858c80b7 0x155c4d48ff680e3 0x1ee422c85930ab6 0x21240e681cb1076) (w 0x21602d87d90392 0x212404280710fe9 0x1a8a042c49d0392 0x3c5c061c67f0176)) (q (w 0xc0c35b85351086 0xea41d5884d06ca 0x20ec3dc87f5113e 0x21140ed81d9039e) (w 0x26c42781c9010a 0x1c202dc05b0fb2 0x3a4c63740719092 0x127430985931096)))) (q (q (q (w 0x20fc01281fb1092 0x26e0fd8ac6810b 0x2164248085093a 0x1c2099c05b0f41) (w 0x213a038c49d03ca 0x262c5be8303178a 0xd9461b413580b6 0x4cc1cd884f026f)) (q (w 0x16c42481351fb2 0x2cdc42141339076 0x1b5c814890901ca 0x358c41c81330e2e) (w 0x408c3288cef1c66 0x1ee4639849d00b6 0x1c43fa808518fe 0x4d6424883f06e6))) (q (q (w 0x20e484690491fb1 0x38cc6b1883b0266 0xdcc639849d00b6 0x35e461641339092) (w 0x15742a48bc11086 0x40a436b87170266 0x1f6409a802b1c8e 0x127402d884906e6)) (q (w 0x21463f87b918e6 0x4ce03887f5107e 0x2f045268c6911f1 0x1274424852f18de) (w 0x3e4427802518e6 0xb0442641358266 0x7dc41d87d90f2e 0x1e8c09a83c303fa))))) (q (q (q (q (w 0x1a8404285ab093a 0xac639909d004a 0x20e209ac1330ace 0x2c34484814d217e) (w 0x210c6df81350dae 0x15942b3909d0bfa 0x1ee463f81330d3e 0x1fd402d883f010a)) (q (w 0x3a7a038cc7300e2 0x28a2042c611045a 0x1a64761828f143a 0x21633d8611010a) (w 0x19ec042839114a1 0x4ce2b584b2810b 0x299a09ac64110e9 0x18440428d5b143a))) (q (q (w 0x19e4528413997b2 0x197a09cc1390722 0x2254434813d91c2 0xc3409e41819e4e) (w 0xbb472a82ea827b 0x61e7ef890c8307 0x157c37385531741 0x2d7c48688b5169a)) (q (w 0x184c7e0418d8392 0x254467a41bf9f8a 0x8b67bd885a83db 0x347c7408b231031) (w 0x3914415429b8ade 0x15bc0e48edb038a 0xcbe08c8ca88583 0x336468f856f1295)))) (q (q (q (w 0x32ba19ac56f0392 0x33ec2c4433982e6 0xc0c5e243918446 0x31a43bc825a872b) (w 0x213441e88471cd2 0xe8e2b78b2284b7 0x37621d3d0af2025 0x36a441543b99b4e)) (q (w 0xb0a1e1c08b011a 0x262c73942c385aa 0xbbc15a83031302 0x6dc72c43f985e2) (w 0x30d431f82e3028a 0x19cc2b4856d01b6 0x369c744809f0d42 0x27e35086750112))) (q (q (w 0xea20dbc2f31c51 0x18c43b742f398ca 0x233451c8864889f 0x427222ac84f0fde) (w 0x29d46df44ab8ade 0x15b40f1879f0956 0x216c07a8a168957 0x4e436144fb908a)) (q (w 0xb6c16f8d388abf 0x1e4a2afca350abe 0x217c330843d17d6 0x118c43188570c62) (w 0x162642d8535027e 0x162484e83330d85 0x1f6c2af88650bfa 0x15a434f885910aa)))))) (q (q (q (q (q (w 0x157e2b783030ada 0x25c43b08b431851 0x2b522c4c7550ea2 0x16242898435087a) (w 0x3a24658458988c6 0x4d4044900f1f4e 0x40c5494135978a 0x1d4450b851301f6)) (q (w 0x230438b846312ca 0x13044c48831026a 0x15bc2c484c9098e 0x162209ac5690956) (w 0x12ac09a88750992 0xad41b58918826b 0x4d4422886f1172 0x12ac2b4831f0666))) (q (q (w 0x38da308c4630606 0x190634f85fd213a 0x9141da83750b49 0x19021bac329021a) (w 0x15a42b7856d026a 0x1a7c2fe8dbe826b 0xdd409a833b0ada 0x15bc09f83030c22)) (q (w 0x23342648b44826b 0x17f484e88370666 0xdd22d2c4630d3e 0x14d409a4375863e) (w 0xdd42b48845109e 0x18c40a689e48c23 0xb6c16e88b9032a 0x77c1b586410666)))) (q (q (q (w 0x4d4297853510de 0x15bc09f84ab0ada 0x2c9a09ac6110ad2 0xd3c2fb8711087a) (w 0x88c12382a904d6 0x14c0a6815d0372 0x23340cd81950992 0xad419982db05ba)) (q (w 0x15bc2d281df0a5e 0x14e2b685691176 0x1a7c2fe909d106d 0x184409a805305bb) (w 0x14e2b7813f0ada 0x4d633084a90f39 0xccc45784c90c62 0xdac2fe909d1e3e))) (q (q (w 0x22ac453886d1162 0x15b434f80531086 0x15bc09f83030956 0x2ce2029c3750ad2) (w 0x22646f145a58f0e 0x2fba308c0891d12 0x397c19986111fce 0x3d641b585a5112a)) (q (w 0x2234434883f112e 0xdd402988911116 0x4fc25585690ada 0x2fbc6c340538ade) (w 0x1f843f285350b12 0x430c3ee87ef0fce 0x12ac2b6856900a6 0x14e2af856f027e))))) (q (q (q (q (w 0x181451a86951b7d 0x14c2b6869f0bfa 0x9146f18cec80a7 0x7a2afc32906eb) (w 0x1a7c843401f8992 0x19060dc8a2e8c23 0xdfc6f68d3b0019 0x385c2b786a1058a)) (q (w 0x19041b083630c22 0x38a21b0c9610d3e 0xd841378ded1a76 0x15bc3508e170c22) (w 0x9d46de8f6284df 0x1a7c54f8ec304fa 0x9bc02942758ada 0x9be34f866880a7))) (q (q (w 0x2d2425f898b1b0d 0x1f8c3f287e70fde 0x18f40f48e2286c3 0x7a6350869f07fa) (w 0x9f45e58c93197d 0x191c1dd8aef0bda 0x15bc350869f0926 0x3f64844427d85b2)) (q (w 0x3943b58e130e42 0xff63f487470aee 0x1a5c18e85db04f9 0x361c3c083fd0a5e) (w 0x1fa43f3869f03d2 0xd8413787e30fca 0x14c25590c30fc2 0xe0c2b6856f0ad2)))) (q (q (q (w 0x15a42b787e106c2 0x18820f4c0530ada 0x36fa137c445136a 0x175c338827da13a) (w 0x9d62b7856d04ea 0x1a844ec81e7013d 0xc762648b48813f 0x2341b0c24711f9)) (q (w 0x104c0d98d348707 0x8ec6f889df1a1a 0x31c41b180bf133e 0x85c82b81051926) (w 0x1a7c6e082791a5a 0xe0c2b4856f0ada 0x1a7c852833904ea 0xe420f4c05303d2))) (q (q (w 0x77440c4275a01e 0x1eda19cc00f1056 0x1294797810301f6 0x102421e87490f16) (w 0xd3c2fb87110e1a 0xfa07dc2b508c6 0xfe0de8141011a 0x9ec082810b0425)) (q (w 0x3c5406a82168207 0x15bc0de803f053a 0xe0e35c878c807f 0x427413d81df007d) (w 0xfe2b780530206 0x12fc1a788f70af5 0x42c0de8145029a 0x4ac01f4103811a))))))) (q (q (q (q (q (w 0x36c0819075007f 0x7a442c82b504d6 0x4ac02990a51086 0x1f1422584ab1fd2) (w 0x15b4453819d1e26 0x17f413e41038ad2 0x15bc08183918d3e 0x3a2413a41038ada)) (q (w 0x2242b6856f0722 0x33ec06a8a0c84eb 0x40c152808d0376 0x14c13a909d0722) (w 0x3562b7856d0256 0x6bc1528a9d007d 0x9d41c880d50366 0x32c201fc56f0ada))) (q (q (w 0xad456c40d584f6 0x40e25f849d184a 0x4140dd810b01a9 0x37340698212835f) (w 0x4ac02981df028a 0x3ea13ac1af153a 0x205440f82070e2a 0x53402f815d040f)) (q (w 0x10042e743fd84d6 0x34c044829d0282 0x85c35081df1d12 0x6f414e8f151b9a) (w 0x16ac54183fd03be 0xfc2b781e9027e 0x429413a849d035e 0xfe54e812b00a6)))) (q (q (q (w 0x6be04682470551 0x10ba0f4c03f0549 0x9e115802701b6 0x22c013822119d9) (w 0x6ec50682a10372 0xf12013c0890366 0x9a0dcc501190e 0xfc0d781e91922)) (q (w 0x15bc69e812b00a6 0x2f7c53c40278d42 0x175c54f8b591aaa 0x1d2a01fc02b1b0e) (w 0x21146ed830b18c6 0x14e0158fab10de 0xdd20f4cd891119 0xc02110c6a11a7a))) (q (q (w 0x25846c982d31e86 0x88435082451a9a 0x15bc84e82758ade 0x8ec2eb8d988603) (w 0x17b46ad43758d42 0xdd415082a71e2a 0xff637f857a86eb 0xc042b7802706e9)) (q (w 0xe3c61b43758956 0x42743f781391c46 0x1a8469e87e51692 0x4dc1cd44018056) (w 0x2cc4399884f20de 0x1dac39084631692 0x112c2bd87610e86 0xa4407a88ec826f))))) (q (q (w 0x1d847ec802b1086 0x15ec09b876511be 0x4de0158fd90896 0x1d1c204c52f1bc9) (w 0x118c5a480f50fa2 0x1f143e787b90f7a 0x34f434f8401026e 0x4de7ec802b0d42)) (q (w 0x3d400f84090579 0x1f8441f889508c6 0x222c40e887910d2 0xfc1ba8fd9026e) (w 0x15b4350869f0b56 0xac2b480271f56 0x7e25583010ade 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1338782651207984607975840436797446),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(8,569520125813204011401949216799),(15,8523400183528643756129),(18,15101321425),(19,127008559587481),(21,14362787926),(23,12550594695),(24,8523413697629752058015),(25,14429937823),(26,9740205157030922625030),(28,65289410679054060817121415),(31,40878446661667034117840806790812532825),(32,50780788066544879878111366),(39,29622040257317884276391967),(41,304929226564957082901260700204588830752793),(45,12214255649),(49,1126029664383090892),(50,67103463428216661654749323),(56,15100985398),(59,7890565457472423925014783756255249),(63,193138594659002634868287946758),(66,16980336813),(76,9150449855604658192552),(77,1026944424998535313),(78,65288783350142316842197135),(79,616561545148385094716445892753),(87,708186330525489717430808944659),(91,2028471242300489109506482273075206),(93,135801901146166),(94,621511189427015803494387097747),(96,8486502173637977514081),(97,999919526014607414),(106,94018043232390),(107,64383048328715367900954771),(113,549711876184927797274559578252),(115,68914417101845885162209420),(124,16980386015),(125,16949502860957055237361636324153770010),(129,65590940738811861810855958),(146,94905288935630121780789279),(147,68917073739274659877347480),(148,9187451419146205733009),(153,9076784491345179459782),(154,36574286084317389668155447),(156,2072749),(158,36574286156377732552253472),(159,14362820694),(163,6936818032815973228684),(173,222849156487367540645478612998),(190,544759510679549847462653034634),(192,614076294640027436117242904608),(193,93702598165047054264844328),(194,557140121031123836629127708808),(195,1008905832937685025),(196,9076847545038497456278),(198,1139533865859399713),(208,299598114081900267279946555406),(213,623991603198879133623030046752),(214,999917325514956935),(215,127005002817671),(218,85222285762590),(219,8412584591307161534624),(220,69823878806968074300457160),(223,8486511185786644996129),(244,1008923974476439630),(246,58337312398979500560556062),(247,123705729663121),(259,30907512475513380810163122835003097114),(262,24830951459),(264,91819019944070),(265,94018043199622),(266,614092615507828886501460099206),(267,124804368777350),(269,136905708339384),(270,14905419600110310195234),(271,92918531571846),(272,8523400182430743036072),(273,99515601338502),(276,9150296712869919252510),(278,8264979098125117898785),(279,9335178522163578110133),(280,23757373539),(282,1324114368224616454),(284,11409891463),(286,609135415000036175628993880199),(288,9076843046386672148615),(293,126456052400296),(299,1581239),(301,62478746290120708636058139310286241846),(303,29319845682366284872990737),(308,27506087995559712257204238),(310,163830185680906),(311,1135044003617357905),(312,11806461178467179749408),(314,1040454121751380127),(318,8523400184631846666412),(324,239478555724302879372056982676053456799775627191435274),(326,1414190210337841178),(328,931005870987166365753912754266),(330,623988277804297955955711361172),(332,1121523313090437255),(333,7932964730795164049472),(348,8486466127797655748697),(350,5111781304270628213411732624179232),(352,4543792123771404407108408192352289),(353,103916332564659),(354,100067639189650),(355,56221839838157080735432850),(359,114859759342597481028821024),(360,7870367244415686452791706793541649),(363,6936791021664374833292),(366,76170850035906269853155452),(370,86743785256629311283347478),(372,8412728728487684415633),(377,9187586561771992162464),(378,1121499123901980838),(379,9298167939323516395550),(380,842274297670262931),(384,127008559784095),(387,123617129618052973334986786),(391,1130530514425798827),(393,11806208973589042167833),(394,75264118800228997047910600),(396,1108001519159402643),(398,4612231007314721300559),(401,12953493537),(402,14362001441),(403,137454121861307),(407,8265109706363072757856),(410,8265109706362669760545),(411,136904164516009),(412,67706930105748257946779681),(424,240186967199484584104573526038),(426,120409208348827),(427,8486511163792654278743),(428,9298276029012705771609),(429,56826413423925238221193362),(432,127006143529095),(441,125359426879641),(444,16980123835),(446,864778000074915873),(448,1139548159443673269),(449,1670888794243072032),(453,1139535513248047272),(456,1040454124100567220),(458,11806749441829015871520),(460,11806479192865622130736),(462,64475265903537215234865257122017591328),(464,1414234198319259698),(465,968361891486376071),(467,1040456321042964625),(474,127005875388566),(475,14794739153262386675778),(476,1049464069583896718),(478,9076798001593365766279),(480,9187482954240879911051),(481,8265006123571307733025),(487,1035953262983356475),(490,30225064172449968842620944),(496,15168397451),(504,5030646715912979893412611723821206),(505,8486475169637499846790),(506,896308694488260742),(508,767588113435582454307299311638),(510,1400672816332406816),(511,564567458592767445992035500180),(512,38385981895437601527676594925353951256),(517,29319661214943689786515481),(530,137454121754794),(536,1810649),(551,4612231001816558919705),(552,710606902247952746125117874198),(554,623996740063656299681330946118),(563,916177786918906049288787607570),(570,777456570215056156365320282161),(572,12550651934),(573,16617236399593237087901235419493253126),(576,8744747577974843457676),(583,1121523315171066008),(589,436943330768311068062866956005191537016864),(590,14564114486),(596,1950091627960139831),(597,127008559866015),(598,12987070831177367224352),(604,972895731106496662),(606,1107986125795041427),(609,122408203798455938494070850),(614,1026919683100868776),(623,2434136767347830231678982132613144),(633,9187505493132355272864),(634,1026944424796749977),(636,139103657795805),(637,767590531065842693005772259353),(641,12618117929805699014681),(642,1117015867454570648),(643,1139547059730956440),(644,819754099772031030),(645,7896044216647773003834),(647,9298276025712023183453),(650,19647258430245742634549270),(651,29319845736435318991872026),(655,299616551934913580619228512281),(664,117269494288334069109948482),(671,63140865400595676616466453327700836412),(673,1040456873349456091),(674,1121521666642108576),(677,1139532766214013115),(679,139104865706189),(682,16980394171),(684,9335169515515220246733),(687,8523422684485961285785),(702,7932852140254388469906),(703,16980181180),(704,12886401088),(705,1499200),(706,9150296712870456139806),(707,123709487775768),(708,37782510945688660766023759),(715,1269899),(716,69823878784448972960481427),(721,846779546498138285),(722,309521583221999196218746953783),(723,1126024165214027944),(724,1103504516534673574),(734,29319845736440270149992480),(739,1013432523785863336),(742,127008761364649),(744,37783396384898398025883670),(746,1621353597059530792),(754,13960290473),(755,711622072874549265),(764,129757876052138),(766,16779002029),(769,15975290227836303171598),(773,8043645194136902647841),(774,16980394157),(775,15532721526543156183065),(778,27112816718),(780,76171514141193877023252652),(793,1693419986251063352),(801,122607828803737),(802,9261387039519393898649),(803,136355885252788),(804,1135044010798940371),(818,12617998490),(819,1139547606466412574),(821,125357010673832),(824,1121523865530884277),(827,118210453299335),(839,76473598035676636861104336),(840,68916999808164484594475158),(841,824242854582894678),(842,1139548160517415093),(845,122058743996555),(850,14351864145614343323654),(851,1666400589724663858),(852,14499438098204019736582),(853,1017936123883004058),(854,14315123789751604543522),(855,14942159955973048975366),(856,15089733908562725388294),(857,15089887040847405711394),(858,15503646862),(859,37783396411922744837865497),(861,3547451),(862,37781330205429911982964758),(863,3285257),(865,837768498281513018),(866,3481873),(868,3219733),(871,3449113),(872,3514649),(873,3547417),(874,5821668117791996939387748397580320),(875,3383583),(878,2744607),(879,3514655),(880,3547423),(881,14499591230488700059682),(882,4021809071424283148322),(883,125358554357905),(884,11141259399),(885,75566055071195375340806291),(886,10884029392041627942946),(889,3689583026114675408906),(891,19647110820264355939172366),(892,75264709096034407682769080),(894,12987052816778589241376),(897,3449143),(899,3547447),(900,3383611),(901,1026944424662982860),(905,135797739798606),(906,80273610948675),(912,3547457),(913,2957667),(914,1040432130579177617),(915,14647165200672710262850),(916,1445688469694644279),(917,14942313105852063088706),(918,711649014735487006),(919,15052993570294320398402),(920,12282314921),(921,12618009843415447429145),(922,12953542816),(923,3383631),(924,3481935),(926,3187027),(929,3383639),(931,29319845736440270485192726),(932,3514711),(934,40877493286866794838342464823359701023),(935,1035908187906162790),(936,3383643),(937,1292583126337929242),(939,3514715),(940,104878779373510317423648799),(941,8043618185727237677083),(943,1116972981198831736),(947,123314123386405015691821122),(948,3579064710499651502097),(950,1810637),(951,4464634531228745654297),(954,122056462221451),(957,15571099793),(958,4021768552223655608364),(959,188022327369750),(961,8296213655892576140887563882840074),(962,123617277192009961460531234),(964,3416435),(965,3449203),(968,16617114724944771795730637837180223498),(970,1896047882474545190),(971,15201053931985456078873),(972,1022417731398590602),(975,12953428128),(978,37783396411922746716946464),(979,842257802848190598),(983,3383667),(993,5111783788617283261679381526003859),(997,1292635901755064352),(1002,8043645190834743615543),(1003,684627416971264024),(1017,1026944424998527121),(1027,1013431425616298014),(1032,9298280537012527620276),(1034,837749804301860922),(1036,864771402066083904),(1037,8681480432176133911903036615426074),(1039,80273610948686),(1040,16980344949),(1041,14315123807345938333762),(1043,981864992377716826),(1045,1008886590141939808),(1047,36573363742594709521121305),(1049,12952510521),(1051,1135006073687965820),(1056,117570471175457090184601610),(1067,9150593984536695742522),(1071,37783396384898949862441016),(1077,15503646784),(1102,203424282624101),(1105,8301904116411758010391),(1119,1008889885924794401),(1121,1116991675178483832),(1123,999919524538212491),(1127,125359158403281),(1128,2629919),(1129,309514329630111447007919161370),(1130,1008889883777048600),(1131,10551947470165694996502),(1132,5801383230797183359292692140400662),(1133,29319698112935438443741216),(1134,15503851689),(1135,3449209),(1137,8264979067335235330075),(1138,1026940026482163865),(1139,26599578134303431016497166),(1140,1017936125963354250),(1141,36574286124865180886564896),(1142,124825907809688310046449686),(1143,7932924208294927843466),(1144,76171514154707425087144116),(1145,3088695),(1146,37782916774043986778521632),(1149,112710680453256),(1150,12550717582),(1151,1004403884255551623),(1152,86441553801713007995387935),(1153,94018847850526),(1154,619045284351858229449672007850),(1155,69521204589664903401562266),(1156,10551947470165694996494),(1157,86441775180659589822799886),(1158,1008911880251637793),(1159,968374535870169230),(1160,11437526296992653131814),(1161,137455665471710),(1162,1900749),(1163,22838706389411910202352058772320649210582571032718),(1165,16779149451),(1166,106115557187752),(1167,10551974489564368805902),(1168,2629947),(1169,309514328670813196232205615135),(1170,16980443344),(1171,127558852821175),(1172,1121523864993988761),(1173,139104999981258),(1174,19647258394216945615552526),(1175,1715924790516776992),(1176,139100771729562),(1177,137454457438423),(1178,1013428124329910414),(1179,3394610785512998912070),(1180,9187505493132355281056),(1181,9297875165764312416380),(1182,103371201177208931308200006),(1183,16779067597),(1184,851267199313641502),(1185,3514721),(1186,2892097),(1187,1445708812874547232),(1188,1013431976446206112),(1190,309517654397557380915957006361),(1191,75566055066682428521947194),(1192,106114214789273),(1193,2842939),(1194,3416379),(1195,2580767),(1196,1134987379708313724),(1197,837756952268292154),(1198,2028448957264014187371642338213922),(1200,15503646890),(1201,29319845722916825407553568),(1202,3383607),(1203,36574286156372784414244886),(1204,36574286084320138514333728),(1205,64986552030363692074877062),(1206,1544767111539646486),(1207,1139547060469194969),(1208,3449175),(1209,1292580927314640918),(1210,217903744039531901117022855194),(1211,3088727),(1212,26296202859679909463449626),(1213,215418191410521430734661664782),(1214,7896026205551691227270),(1215,819735405792378934),(1216,9150449853955188408377),(1217,74960485185573317100970048),(1218,1139536064883155144),(1219,1396148323769171990),(1220,9150593984536427307062),(1221,136904701575352),(1222,3416445),(1223,554664240915659590130463809632),(1224,9150593972441799458873),(1225,139105000063164),(1226,122056462246035),(1227,9150593970242776203321),(1228,26599578080275080573018134),(1229,1004406083547447435),(1230,8080642278820653785222),(1231,1532070),(1232,1711498158918238268),(1233,128108608643214),(1234,2213875032013177831446),(1235,2398346977999235506208),(1237,1414163272303042586),(1238,139104731513051),(1239,986406526632845459),(1240,8302030243596516425758),(1241,3416411),(1242,1135044010932404326),(1243,1558296054712688666),(1244,12987052816778924777545),(1245,135255433986217),(1246,26599578080260235488075790),(1247,139104932839607),(1248,127005875323022),(1249,15436333086),(1250,1035947767908458579),(1251,19647110820264355939139598),(1252,136904835317790),(1253,15436611648),(1254,15436791894),(1255,11141374097),(1256,8191327264458348617875),(1257,9076798001594171072659),(1258,136355281420456),(1259,136128400686889749762659555718424179056646),(1261,9076640358562769608851),(1262,7932964726946336424000),(1264,126453636219014),(1265,1116994424628682904),(1266,35062206468091818094813210),(1267,770203506942501000),(1268,120407194804374),(1269,118208171557017),(1270,1116998273120780461),(1271,1711436585998450748),(1272,37783211994006760236449824),(1273,37783211921949166198521888),(1274,3039543),(1275,65289669010057027776749704),(1276,3121529),(1277,7674408551144833646648),(1278,3121463),(1279,571983612040409045366091284506),(1280,119860996235419),(1281,26599578080275080573018137),(1282,13872496542762679066649),(1283,1135043456143368222),(1284,10403037323),(1285,1666466558409105458),(1287,135797739929686),(1288,828762947891413043),(1289,19647258443769187041280026),(1290,4464580488031405129753),(1291,1396148323836420118),(1292,1116976274834137143),(1293,1414162722278686746),(1294,1884387),(1295,37783211921946417352228890),(1296,137454121345163),(1297,2072777),(1298,129757406134416),(1299,126456051654710),(1300,16980394154),(1301,11140423695),(1302,869297544567718041),(1303,1532046),(1304,8412728729587464863903),(1305,17833722122377505911652378),(1307,7084369466306188484638),(1308,4464503917492159569945),(1309,1666385743700254775),(1310,16577749175),(1311,999887088878035089),(1312,8191345281055680061587),(1313,1139548160517701813),(1314,12684992654),(1315,36574286124849236289986582),(1316,134704537428114),(1317,1035907084434268175),(1319,1715985815358570584),(1321,127008492970167),(1322,1693488158186602552),(1323,138546586230862),(1324,113652014096591921078534176),(1325,1116998270905163831),(1326,74357424408490929508499590),(1327,1026944424931451080),(1328,609133602755144489046102917255),(1329,8043613682685285965914),(1330,75566977385863471569256594),(1332,1116998273120706712),(1333,1135044011805573321),(1334,13872496542762007986201),(1335,13872514559909296537625),(1336,2072784),(1337,11141234827),(1338,12953493664),(1339,125359426797777),(1340,9298280544712330510548),(1341,67706930159790354097831969),(1342,1013431976446238880),(1343,127004935708817),(1344,9187347830307059146785),(1346,1139547610224885838),(1347,15235211437),(1348,1035933478015475745),(1349,619039843521474586425945178262),(1350,10551929440923711389721),(1351,986376289995858059),(1352,309504657042854804172140847118),(1354,1108012515953549478),(1355,1292566082363932698),(1356,16926990841650492131688462),(1357,12953493657),(1358,15503450247),(1359,16711999696),(1361,549703411785724602656039682112),(1363,29319808829436374502596625),(1364,106690950599804599530684447),(1367,1292586425275514912),(1368,29319698112917294823981070),(1369,1121531562649469094),(1370,68916704768357243251392650),(1371,12765709902292852490266),(1372,29319845736440270149648410),(1373,4280086028447740739658),(1374,900821639964467334),(1375,8302034737849354690591),(1376,139103389311181),(1377,999886538719543441),(1378,120407261962375),(1380,16926990841650492131721238),(1381,29319698112917294823981078),(1382,127008761110697),(1383,12987052816778052313120),(1387,9076798002144061571207),(1389,74357424408491479600349384),(1390,12987485177736650776608),(1391,7969898747490334834833),(1392,10551929453568162258970),(1393,299616552193190517850000261152),(1394,41542878105489425341999258353432526870),(1395,58035339135439730027274273),(1396,137454120689707),(1397,616563963369103337681707253912),(1398,3189129079498663883898924197570815714727706630),(1400,136905574113496),(1401,12765561280205473407007),(1402,2398324455051618361358),(1403,1679505),(1404,9187514500331140169928),(1405,11437373169657520209951),(1406,9003002018649834406041),(1407,137454793015371),(1408,1139548161054572731),(1409,614086269754220192650973413528),(1410,120409476784306),(1411,1693481561385541720),(1412,136905037242576),(1413,4543789635498434097596882393235481),(1414,10551893412126692425745),(1415,12953518261),(1416,11141374091),(1417,76473745632148873740386504),(1418,11409776786),(1420,157787704016978),(1421,139103389302988),(1422,36573400654127493898756127),(1423,137454457438391),(1424,31738066224962816346259490),(1426,931024605758134528723592339478),(1428,10589367913558135283737),(1429,309521584107429388863228280864),(1430,1139532766213980314),(1431,1121523865061097589),(1432,29319808824933322819051542),(1434,63144820787425168969048615455581233184),(1436,111830250545357214578073655),(1437,1126003273486254131),(1438,3039579),(1439,1013429227599626264),(1440,1117022465262280846),(1444,4612122917624928198735),(1445,9076770979996205572249),(1446,139103523545288),(1447,8412728725739174199456),(1448,203424885522482),(1449,9335178537559157080281),(1450,8523395681032286576793),(1451,11806461196059701379097),(1453,127008761372873),(1454,16510599355),(1455,16980123808),(1456,1666526483470663730),(1458,9076843046386672410790),(1459,1139548161323008212),(1460,916182631476738765572878811220),(1461,15168397517),(1462,16510574807),(1463,15503941847),(1464,1026926830597505163),(1465,12953518225),(1466,16510599387),(1467,127008492970199),(1468,37783211944481459865616416),(1469,4464548965583463874585),(1471,14020088512499308568635),(1472,1819510327235371014),(1473,9076838540038198575238),(1474,8523395679932774531207),(1475,26297162157928485549760526),(1476,9224214310052061986962),(1478,16980320457),(1479,8117288053045246189708),(1480,75566055071195379367837898),(1481,74357129089431368774181011),(1482,188030850195478),(1483,103371201321342811081539606),(1484,1026944424864309408),(1485,9076798003243573190857),(1486,8523395681032353800393),(1488,139102852350153),(1489,137455464046751),(1490,125359158419656),(1491,616563959642325039907743432736),(1492,63145347823020697107979014712485896223),(1493,9076635854412245549202),(1494,74357461139831894129655943),(1495,1040433780786192519),(1496,114910240563337),(1497,127556302250144),(1498,1121521666105204940),(1499,136904701624539),(1500,9076843046387410739414),(1501,1121521666105114777),(1502,136902150979737),(1503,9298280544712330551512),(1504,9298280536465724907736),(1505,14698029195),(1506,11806479192865622130720),(1507,11806479192865622065184),(1508,12765556771658043711519),(1510,3579060207452397232153),(1511,1121524412534538294),(1512,9187482970185811812533),(1513,1004405533523222682),(1514,138554908508349),(1515,139104999932077),(1517,9335092958170382581920),(1518,2398346975798534291481),(1520,65288746528717261354746001),(1521,12765556774406822780959),(1522,16980558046),(1523,75264192524140601371189414),(1524,1121523865866739929),(1526,1933393),(1527,616563959642325039907743424544),(1528,86441553675610017862246425),(1529,1932097572362125344),(1530,619038936605748943270478151834),(1531,1121530462130856089),(1533,1026944424931434711),(1534,1116971880478400527),(1535,75566276441131462331793562),(1536,16980541660),(1537,1026941121832558731),(1538,12987070831177367224400),(1539,36574286124867380446691360),(1540,7859263322892843270280),(1541,10551929453568162258958),(1542,117660294946902),(1543,139103523512524),(1546,15839584425),(1548,15839543483),(1550,609136020754371208081289920646),(1551,36574286156395326617550880),(1552,1670883296013762582),(1553,1121523315305160857),(1554,1540281106246066198),(1555,8191075032088662139022),(1556,1540281106246066246),(1557,37783396371375504784556064),(1559,16644882552),(1560,549711271869839669669164925074),(1561,27808651527886044909617183),(1563,16980410556),(1564,5132068675008224475499102383931601),(1565,16926990841650492131713038),(1566,9298280536465724907720),(1568,871585959134110364018242494496),(1569,136905708019881),(1570,12618117935304398225478),(1571,623997044508896167758241661088),(1572,8486511167094544711713),(1573,137455665397943),(1574,9150621010532305518689),(1575,8191178615430451503246),(1576,1121523865061097655),(1577,116009685147786),(1578,1008911880251703329),(1579,6862837367098044964922),(1580,819742553758810166),(1581,9076811512392046551190),(1582,1116992773347090489),(1583,74960116147105199498666038),(1584,12550815898),(1585,1950161447351156768),(1586,1121531562716274869),(1587,137451907014829),(1588,1116992771535577142),(1589,123615100291544634567647238),(1590,11806479223652350337056),(1591,125359426871496),(1592,1126002723327918234),(1593,15436529718),(1595,1666400589724794962),(1596,869298644146520118),(1598,37783396371375504717447200),(1599,819734300642762767),(1600,15503769769),(1601,57128423418805974448898184),(1602,9224371956933029609619),(1603,16711999693),(1604,990895282853142668),(1605,12953550881),(1606,1108013067185963177),(1607,128108541165738),(1608,15503540393),(1609,1126003273486385299),(1611,611610389601619231736155209866),(1612,9076635854410903314567),(1613,12953428001),(1614,1359887),(1615,4990044759108075033841701747089430),(1616,122607896027271),(1617,8043600154838469697559),(1618,127005942538390),(1619,999886538786676871),(1621,98416425255046),(1622,1035948325248360595),(1623,1126002723394896011),(1624,80273879416966),(1625,1396148323836420134),(1626,8043645190835213647905),(1627,309514329630169990502728065046),(1628,2213875032013177929754),(1630,968361341193633816),(1633,5071152112789360977328657788190762),(1634,13651113082135461191735),(1635,544759510679549847462653100178),(1637,309514329630048393312789061646),(1638,986391685037899935),(1639,846825948315760488369074667608),(1640,75566055066689030155616402),(1641,9076626847212990881930),(1642,136904701657257),(1643,6973707030560253272199),(1644,122056529404043),(1645,12617969311018801094687),(1646,9298028302445965353084),(1647,16779067565),(1648,26296202859679909463449614),(1649,1134986279256858705),(1650,999887088878010503),(1651,999887088878035079),(1652,986376289995923603),(1653,9799024774),(1654,125356406571176),(1655,127008492937403),(1656,136904701427881),(1657,12953428121),(1658,810742502202261534),(1659,864790096045736000),(1662,1116998273120755879),(1663,2454411749009051610380375347691542),(1664,1126026915335217319),(1665,12416532649),(1668,65289410570967669760229511),(1669,74357129084918423297974419),(1671,16644882605),(1672,9150566928848098377817),(1673,127008761372807),(1675,9076631350813624942742),(1676,1107987775196676231),(1677,2072808),(1678,1035929631335989407),(1679,118208238706835),(1681,87420973473808),(1683,118208171556999),(1685,118209782366343),(1686,124259445203082),(1687,999899733261705361),(1688,9076798003243572650119),(1689,1134986279055695888),(1691,15168258235),(1692,16980541628),(1694,135255434240214),(1695,711652313672458273),(1696,136902151053472),(1697,14698520746),(1699,11342585991),(1700,711649015205322782),(1701,1237127),(1702,15503655095),(1703,122607896027302),(1704,16779100333),(1705,122060556427403),(1706,123159598211216),(1708,16980345013),(1709,16712040679),(1710,1139548156289335326),(1711,9150296712871999447073),(1712,16711811241),(1713,8412728729588270301396),(1714,1121523865061089449),(1715,137454457381023),(1716,16980541533),(1717,9298140900131283918875),(1718,1139536065151590560),(1719,9298140884736309698590),(1720,1121518916453343385),(1721,130307766149332),(1722,14020088509750865256508),(1723,9150422813659485626426),(1724,9150548930945954291766),(1725,1013428127618302105),(1726,1117015863091470423),(1729,1121515066753458342),(1730,1558295504688332826),(1731,1117015867252736089),(1733,1121523313090666662),(1734,1126020315916681355),(1735,4612208495364367941682),(1736,74357535124988017478656210),(1737,1360011),(1738,134704805863570),(1739,9076635854963142459558),(1740,616568497062287809880083726488),(1741,941344690761965702),(1742,869298643206914078),(1743,309512515282083774287235506198),(1744,564568668182561759784185503774),(1746,3615971714397513334806),(1749,1126036811543961773),(1750,9224398981279572557978),(1751,544759813944144032382082695302),(1752,215426352729881618392866275342),(1754,1417358),(1755,15168135341),(1756,139103322177695),(1757,609135414889351201539526746259),(1759,1004422575752052904),(1761,229),(1762,1135033558256771143),(1763,1117022465262280871),(1764,999899733328912531),(1765,1107987775196700807),(1766,87971601760395),(1767,8191178615430451511449),(1768,9076626847212521013386),(1769,15436283928),(1770,1121523862846480534),(1771,69823878811474970180681896),(1772,1026919682631073934),(1773,6937138747480824195413878281789495),(1774,136905708331192),(1775,1540283),(1776,91270069543056),(1777,1417382),(1779,968375087236792473),(1780,15571116203),(1781,5801393134317497642352485331558432),(1782,124806650757288),(1783,8412557571359201657000),(1784,1026919682631073959),(1785,136902151209129),(1786,127005942538291),(1787,12953518113),(1788,102815478456455),(1789,1116980129165262968),(1790,36574286124867380379582496),(1791,609135416291474911569611686038),(1792,1126002723126591549),(1793,12618117932005862875158),(1794,103372308143979641864503318),(1795,981886983951990811),(1796,116010692018355),(1797,100616723685511),(1798,13023964301730452537376),(1799,1040454121818611890),(1800,127005942538418),(1802,120409073991835),(1803,15503679657),(1804,1040449723772100767),(1805,9076838540038198714502),(1806,9224394456786942656682),(1807,1121521114201645228),(1808,1004423126850265222),(1809,810742502202212376),(1810,1004403333560213654),(1811,1126003273486409875),(1812,1026919682631098536),(1813,122601586999374),(1814,98967590600782),(1815,9076635854963142344851),(1816,3039519),(1817,1013431976714764481),(1818,963853886832238615),(1819,1008905284121591904),(1820,1139505274328907806),(1821,12081004712),(1822,136902151184556),(1825,352295),(1827,963870386419859479),(1828,1008893188151312417),(1829,810742502202146832),(1832,75264709109551801554010280),(1833,11806208974138932191257),(1835,968367938397724810),(1837,1621353597059670056),(1839,1121498023584800846),(1840,936843840987472014),(1841,11409809553),(1843,129757875871889),(1844,122408351372412926619615298),(1845,1711436585998581820),(1846,120410952949913),(1847,6936818032816308773004),(1848,123315045737123898500644930),(1849,15436562490),(1850,1026926830597505171),(1851,106114483224718),(1853,999887088878043281),(1854,8195009592078115662199137635729442),(1855,16779067531),(1856,122056462180491),(1857,1670868451063119914),(1861,9187586568371209437337),(1862,117661771554950),(1863,529893348768457662137108791310),(1864,9335079445722031653024),(1865,15503794321),(1866,16980435113),(1867,123707340349587),(1868,137454792818861),(1869,126456052424872),(1872,8117414168678689357977),(1873,16980582631),(1874,75264192587204191636070553),(1875,12986944727088460570656),(1876,12282085511),(1877,9224385467731911786650),(1878,1107987775264055465),(1879,1121523314298642585),(1880,1107989424464371878),(1881,122608164495499),(1882,9297870661063897899023),(1883,123705729695886),(1884,319503),(1885,11806461178465904492561),(1886,11806208971389213605905),(1887,126458870366287),(1888,7121280980949899935802),(1890,8043618172539877081231),(1891,10552181672741024563231),(1892,12987052816778924843040),(1893,86871284777103),(1894,12953428113),(1895,37782510941183411803652118),(1896,102815948218507),(1897,139100905865274),(1898,9335174020214291865753),(1900,16980246701),(1901,968380033428209799),(1902,12654858277971051143182),(1903,8707890146113576337576),(1904,1126029663912935563),(1905,9076626847211648532614),(1906,68916999794653686249390248),(1907,8191178615430451437703),(1908,1121524414950457434),(1909,206716307021912),(1910,1004420926685913241),(1911,8043744286519219970071),(1912,9187500967539139477657),(1914,37783396371375504784531488),(1915,20771215915288153484462613428554760226),(1917,1013393482733314071),(1918,118210453299347),(1919,9150566944792560541789),(1920,8117490718327079862417),(1921,1121518917258649753),(1923,8080633258976679764108),(1928,1040455773703315625),(1929,122601586933790),(1932,1396217593270296598),(1933,113643491624268673533354039),(1934,779210706734162055),(1936,990895282450432033),(1938,9150593972440189042721),(1939,1116998272918601785),(1941,1012665177679264895597375979554),(1942,139104999710893),(1943,13651032017342168522807),(1944,13651612981694099316791),(1945,37783396389387154447810586),(1946,9187577549626411516057),(1947,122407096840672632358789126),(1948,124259780763821),(1949,9150449851754554531870),(1950,29622040279825436784189454),(1951,137454389682315),(1952,139103724880087),(1953,824252750724522122),(1954,106115221364881),(1955,139104999981274),(1956,58332847759922129178673174),(1957,981883686357368922),(1958,1116976276981882958),(1959,9150566947541339070491),(1960,9150422813660022513722),(1961,999887088878010507),(1962,1139547609419407541),(1963,1008921229187932304),(1964,1135026959375114318),(1965,9298275989428407902297),(1966,9150589446846235230297),(1967,118208171548817),(1968,1540348726412509251),(1970,136902151053457),(1971,711652313672720417),(1972,123709957996704),(1973,96718677800160054364004384),(1974,981890834323800154),(1975,12953550993),(1976,27506309415035391927640086),(1977,124809469452471),(1978,842273745968119942),(1979,7932928698149049081992),(1980,139103724880055),(1982,15436873824),(1983,11585046203638290464813),(1984,5608458783280471924752),(1985,136904097358007),(1987,9150548933144977547322),(1988,68917073752780512433807513),(1989,609136323207223068872374845608),(1991,68916704736807853248110728),(1992,842273747645841542),(1993,7896012694752607789190),(1994,16913318012),(1995,9298167937122211668057),(1996,9150233644879191466009),(1997,8486484127351483146333),(1998,12953518253),(1999,74961665921321318558793817),(2000,684613669787197518),(2001,340323245022710026786766466266583658594438),(2002,64987511238522682488291475),(2003,1187979),(2004,864778000075071521),(2005,1008911879848984609),(2006,67103352950441143818174599),(2007,4462669911486872341401357249536139),(2008,6789163011584847667345),(2009,9076748446053338235030),(2010,44131105699797613446176793),(2011,6789090952341340954760),(2012,626466574553772195014092398729),(2013,4503214924862473048370571058618457),(2014,1013430876934234265),(2015,6936669410179979288716),(2016,1008911880251097121),(2017,8302034753247350628511),(2018,8486367051903113371681),(2019,58034269170230913495998497),(2020,74960522092585458615976088),(2021,136351992373368),(2022,999899733261762713),(2023,999899733261688967),(2024,7969822186296669536401),(2025,15436824666),(2027,37783211921949166131413024),(2028,1116998272919207993),(2029,9076798002144061022343),(2030,12765561280206010277919),(2032,27808651527885493341773846),(2033,1013430876934635673),(2034,8043645194133748531233),(2035,1008911879311573025),(2037,86441775126610894857117713),(2038,1666456668978987090),(2039,122607896027305),(2040,1135030266232520905),(2041,8265123235304366096417),(2042,126458467663951),(2043,869294794915364880),(2044,8265010634319237218400),(2045,1121519465470885984),(2046,1302667),(2048,8302034751047320739985),(2049,1004403334365520010),(2050,864777999538044961),(2051,7969961801733610037384),(2052,475416733042563173506897158177),(2053,1292565532004139034),(2054,8523395679932774555783),(2055,15503335559),(2056,11437526291493953937430),(2057,124807120380038),(2058,15570919595),(2060,138555109056590),(2061,8486322015906839584791),(2063,8276094665860160089353458796740640),(2064,3689583028863454478346),(2065,8523422706478811422935),(2066,15101075629),(2068,10551893412126692392977),(2069,8117288053044910629003),(2072,309512515282083774287235506190),(2073,9150296712868308394014),(2074,16443203765),(2075,963857191877664907),(2076,16711999661),(2077,4624936607492623158634518515122312),(2078,9224398981279572779168),(2079,1950076232918024206),(2084,136904701624507),(2085,1126002723394896018),(2087,4464634533428104454169),(2088,127008761233591),(2089,7932964730244871307328),(2093,574471886302310373981977960519),(2094,1400667868462891030),(2095,7084387480704966434846),(2096,1878051078231638042),(2097,1121530463137857761),(2098,1121523315976642774),(2099,121510666264714),(2100,125356406538382),(2101,9187505471138766872729),(2103,7084369463005371957271),(2104,1139548161323049165),(2106,94018915754118),(2107,7969808679346279465096),(2108,1139536065151606945),(2109,1121523315976618184),(2111,1126029664383090897),(2112,1121531562649469142),(2114,15503679671),(2117,126458468458634),(2118,1441254689458290720),(2119,936836693692129415),(2120,7038605254280348607563309261258778),(2121,127008559702186),(2122,1107987775196831897),(2124,1121523315909263513),(2125,1392655),(2126,15503900841),(2127,10589300325476649353238),(2128,12550840474),(2129,1040433231030558870),(2131,12953395353),(2132,999899733798363233),(2133,1067480119642513577),(2137,1026944424998576288),(2138,9224489056021100806326),(2139,5866762756954025672728),(2140,123709957603473),(2141,136351992463480),(2142,70427898747188300177637512),(2143,137451504312474),(2144,1004403334365667481),(2145,1008911879848075288)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2451688 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d2c029870709f5 0x2114437830b1bb6 0xfc029c7e70056 0x9c2b686a1003e) (w 0x15bc18085690956 0xfe2228a9e803f 0x1f5450b908d10b1 0x1c8407a8b31172e)) (q (w 0x1d843a1876b0e0e 0x10043f041378af6 0xac24e8053026e 0x12fc2558fab0ada) (w 0x15bc00f8505007e 0x9d201fc569004e 0x141401f8d4d0656 0x15a4013856f003e))) (q (q (w 0x31641038826803f 0x37340a6816102ba 0xac2b681e1037a 0x224152826b0ade) (w 0x250c2bb8dda807f 0x403c01f40538e92 0x245a01fc01f0b56 0x1bc15382a51d26)) (q (w 0xfc0d8900f0082 0x15b434f808914fe 0x7c01386a10ade 0x10628788b8807f) (w 0xcac1908e1f1f15 0x1ad401f41379a7a 0x19aa00fc01f0112 0x333469641b19b86)))) (q (q (q (w 0x8ec04585c30362 0x19ac6ef41bd853a 0x267c11d81bd1a7a 0x81e11d82a6837b) (w 0x192c83d906514d5 0xeec2ee8a7884eb 0x6f60de8a2e853b 0xc060b881751029)) (q (w 0x2d2a0c2cbb10309 0x48c68c437589d6 0x10267e3882a8803 0x10be25089770cc5) (w 0x124e46b81550ea5 0x64a255c59118a9 0x40aa02bc05700c2 0x3e5c466406183e6))) (q (q (w 0x140646c887489f7 0x1f6a282c30b0d79 0x1462287c7f7039e 0x170e0aa89ab12a6) (w 0x1776458849310c9 0x17de42184931071 0x2f1202bc1c900ad 0x77c66c46118e42)) (q (w 0x19066e18b708c7b 0x33b2334cdc30fe5 0x13ea335cdc319e6 0x1a5e32f86630c62) (w 0x2e4235cc2651229 0xf1237fc3bf081a 0x370c47243c59b86 0x1d566e189848ea7))))) (q (q (q (q (w 0x2ad2385cdc30e15 0x370c53b47819b86 0x366e1800c8f0f 0x1a005cdc30015) (w 0x370c5e040079b86 0x1ede6e18b128f43 0x303a3f4cdc31769 0x370c5cc47f39b86)) (q (w 0x21c66e188ce9093 0x30e2448cdc31749 0x370c5dd48999b86 0x22ae6e18be8913f) (w 0x2fd245acdc31699 0x370c26648cf9b86 0x23666e18a8a899b 0x37ba470cdc31ac5))) (q (q (w 0x370c6dd48e59b86 0x23e66e18dc691ef 0x37fa11ecdc30479 0x370c76f49179b86) (w 0x252e6e18e289233 0x2ffa4a9cdc31dc9 0x370c2a1495f9b86 0x25de6e18c028a87)) (q (w 0x2fea4c2cdc314bd 0x370c63749a99b86 0x277e6e1906893b3 0x41aa506cdc320c5) (w 0x370c3734a359b86 0x29366e1903a8dcf 0x39a528cdc31bb1 0x370c17440e79b86)))) (q (q (q (w 0x297e6e18e9085d3 0x1be2533cdc320f1 0x370c1b946f99b86 0x29de6e18b4e86e7) (w 0xffa18acdc30629 0x370c54243ff9b86 0x18666e186189507 0x36b2542cdc31be1)) (q (w 0x370c3484a8b9b86 0x2a4e6e1903c8d23 0x3942550cdc31879 0x370c73a4aa59b86) (w 0x2ab66e18b409557 0x13d2518cdc31461 0x370c75244f59b86 0x15166e18544956b))) (q (q (w 0x13ca4b7cdc312dd 0x370c6eb44f39b86 0x2b466e19022958f 0x36821e7cdc3079d) (w 0x370c6b64ad39b86 0x2b666e18bda95ab 0x30da577cdc32165 0x370c49c4b139b86)) (q (w 0x2c5e6e18f889273 0x3ee22cccdc30b31 0x370c0934b239b86 0x26e6e1809a824f) (w 0xee2593cdc31f1d 0x370c0db43b99b86 0x157e6e1855e836f 0x40420dccdc30371)))))) (q (q (q (q (q (w 0xe841524b3181ea 0x275c0984b339be6 0x7b24ebc419025e 0x7b60fa8cf31536) (w 0x193c190823d05e9 0xecc63b423d8456 0x25443354b378762 0x219c3ef8b419536)) (q (w 0x2d0e0e481d5039e 0x19ae8538a9b0cd5 0x278e81c89e31f39 0x112c7f586dd0885) (w 0x1b761d783ad00f2 0x186c64885ed1e21 0x2dcc1c28e3b0bb6 0x278c36e87bf1ede))) (q (q (w 0x21e4173866b0fbe 0x32446f48c8c8dbb 0x2d1635085db13c7 0x2e520d8c1b11bbd) (w 0x1c5c43e87430ad6 0x3b45ee8e5302aa 0xdac5898886968f 0x6c44298b4706ca)) (q (w 0x2d1e36e8867168a 0x14bc2a98abb10f9 0x34e4302862f0d32 0x1a7c1d883b3075e) (w 0x21f42b5887a9577 0xebc1d68269170e 0x59c0ca4b4b8762 0x5544694b4d9122)))) (q (q (q (w 0x34c5a6887c91a7 0x7cc749871511a6 0x1efc135827b048e 0x1d403c909b054e) (w 0x2d0c43c83af1696 0x2d1c3ef86dd10ce 0x214a469cabb110e 0x36fa469c8d31bbe)) (q (w 0x17f413c837b1922 0x170c4294abb8d3e 0xec41d7850d1576 0x170e43f88d306ca) (w 0xb6c1388ddd1109 0x1d43a589df0e42 0x42740808b870efe 0x170c43e856b10f6))) (q (q (w 0x1b7443388d306ca 0x1a841d883ad1686 0x428442945c390fe 0x17f40a681551b7e) (w 0x1d144d98519213a 0x21ec43e81010efe 0x1a7c2e185670aca 0x3da22e1c3b1075e)) (q (w 0x21f236ec45903f6 0x33bc429826916ea 0x72c5c3887b0ca2 0x1f7c36e87bf00f2) (w 0xec41d783ad06e6 0x2f1442942698b86 0x19ac43346dda11a 0x1e4c50287df1ed6))))) (q (q (q (q (w 0x2cdc3c787af0e42 0x40e471e48d38c62 0x11d45e34abb9bba 0x2aec433836b178a) (w 0x22143c787210d76 0xecc15a88d30c5a 0x214c32883b11102 0x170c134887f19de)) (q (w 0x9c41b28b129103 0x22d4410813c91a7 0x2c4c51185d306ca 0x221a410c6050c36) (w 0x170c4408b4797ca 0xecc51d45c38ca2 0x28bc42988818762 0x2e1c3a280750f12))) (q (q (w 0x170c43d81010efe 0xeb4134887f1686 0x377a134c8790762 0xebc5e445c3923a) (w 0x244c4424a3b8762 0x1f7c1b9887f0992 0xeb424f877f01ea 0x9a43fd801f0762)) (q (w 0x1dfe440878d0e92 0x1fec3bf8d6710f5 0x12fc7b0477f84d2 0x21fc0f288490b1a) (w 0x21f4289852f0a6a 0x1dfc33c867f110e 0x22043c687490eae 0x1fec00f83b1075e)))) (q (q (q (w 0x15645a9477f84d2 0x2cdc44386050fe6 0x12fc24f87450f12 0x21ec44283b1075a) (w 0x24dc2a5887c8ab3 0x24cc43d83af075a 0x1a0413487fb003e 0x152e297877f10a6)) (q (w 0x1f7c43f81eb15b1 0x220600f84d10992 0x1d0c600879314a9 0xc34440849f0a96) (w 0xec41d6837910ce 0x24cc43d9049110a 0x1a0413487fb003e 0x21f22a5c77f10a6))) (q (q (w 0x7ac29784f50a26 0x127c264887f1f7a 0x1e343ef87490eae 0x152c4438b37089e) (w 0x24cc442887b0ab2 0x1dfc42986812092 0x7c1d883af075a 0x29620f5c2690ff6)) (q (w 0x127c3a187610f26 0x9a61d883ad0992 0x144e441861310f1 0xeb462241eb83d6) (w 0x53475b454b8762 0xebc51d85190ff6 0x2e3447045598762 0x151e1dd85650a8e))))))) (q (q (q (q (q (q (w 0x15d23bfc6091d31 0x2b7459a45758a5e 0x2eac53087149103 0x58c0b0815f02ba) (w 0x20f4090856f0caa 0x1844429416183d6 0xcc39d88870606 0x220c2218be51c32)) (q (w 0x1efc43c86130896 0x70403a81c903c2 0x15bc0908161121e 0x219c1d783ad0caa) (w 0x5860f5883d04ae 0x221468581c904d1 0x387c3cc83031756 0x378c5888cd3037a))) (q (q (w 0x194c00f82450062 0x7ac41e86131106 0x21fc0b0887910f6 0x1f7c1968ca482c3) (w 0x152c07284cb110a 0xeb443d8b95093e 0x6f60f5883d0762 0x9a620687810a4d)) (q (w 0x32ac2b588911aa5 0x28ec652887d0246 0x2394266885305a6 0x5843fd85d90bb6) (w 0x20f428982451bc6 0x353441e412383d6 0x221a1d6c51303d6 0xeb418186dd1a36)))) (q (q (q (w 0x5843fd81d50246 0x7ac41e825710ce 0x1d243ab81bd10fe 0x18b43c7878d0e42) (w 0x21fc1d883b30562 0x32740d341238a26 0x364c38a43ad8dc2 0x1d2c0de8d2b0236)) (q (w 0x48c1da80e5075a 0x219c0b087fb03aa 0x20f4122887f04ae 0x20f208dc51303d6) (w 0x48e28981eb210a 0x221c51d8b3d166d 0x159407c87fb10fa 0x342a0b0c11b003e))) (q (q (w 0x22c046871503ca 0x20f451d85590ff6 0x1e343ab811b03d6 0x19fc43e408b966e) (w 0x20f412286530116 0x1a8c5a3816103d6 0x194c091885302c2 0x7ac41e88850a26)) (q (w 0x7ac4df883c8117 0x362c70f88108247 0x48c5598de30bae 0x20f4122808b0c9e) (w 0x9454f412383d6 0x22c08d812302c3 0x5e4108408b8a26 0x46e12183e11eea))))) (q (q (q (q (w 0x21ba091c1ff1779 0x3efa0dec8bb06f2 0x69202ac05f00aa 0x20620f5c07b02a6) (w 0x7fe6978fcf1d02 0x2c821d7c31f1295 0xec633186610c6a 0x173a1d9c63f0789)) (q (w 0x2e1462987810bb2 0x127e3288ad707b6 0x25621f9c43107e5 0xf12289c11f0232) (w 0x11ac06b454b877a 0x158c243891681af 0x8cc03a897a8ab3 0x18461398de3054a))) (q (q (w 0x68a36ec2251d35 0x15a44004715952e 0x1f9465a81cd114e 0x72c3fc473b90da) (w 0x1e0669f87dd0f7a 0x99c0dd81b30291 0x8fc5f385ce8367 0x6ee2ef86a10656)) (q (w 0x337211fc1550e29 0x58c54542679d9a 0x22ec33487d08f33 0x1ef640681cf0396) (w 0x2dd23dfc1e1184d 0xcac75647df8ada 0xc241ec64f0ff7 0xda44ae4031803e)))) (q (q (q (w 0x3af41a48ea70592 0x1c8435d89431296 0x7743c7878d0bc6 0x27c31787cd0c56) (w 0x28d415a86730cea 0x34b4135827310c2 0x20b44648ffd11d2 0x1a8443987eb117a)) (q (w 0x15b400f8a1d08c6 0x184c045856f0056 0x132c26384c9097e 0x289c2b7802b0982) (w 0x7c7be409f803e 0x27e2b4809f0983 0x131e34f801f1aa1 0x214e35086751cbe))) (q (q (w 0x7a434f8cdf1cbd 0x15a444684c9112a 0x7c50e856f0056 0x33141b58e8290cf) (w 0x23a442a826b056a 0x20fc44b8ffd1a5a 0x7c50e856f0056 0x6cc1dc48798ada)) (q (w 0x131c43c8ed51c5a 0x214c43386730c5e 0x21a444684c9112a 0x1a8425f809f03d2) (w 0x27e2b7802b0ad2 0x15b4445801f1fe9 0xd5c450409f813e 0x1a7c5438cde8367)))))) (q (q (q (q (q (w 0x1a842af8eac86af 0x355476c43b9844e 0x356484e89190c8e 0x15942b586051802) (w 0x157e81c8e3a898f 0x3c0c7ca898b0666 0x2a7c6aa8a788c8f 0x219e265857a90a7)) (q (w 0x2a7c43dc6130fd5 0x2adc21a8c0490fb 0x34b45108cae886b 0x98417a487f8d3e) (w 0x21fa130c32b1aca 0x19ac04f4883943a 0x15bc45085890366 0x3d1c7ca85350ae6))) (q (q (w 0x22164568a1d0d3e 0x145c624866b1f89 0x14d4442880902aa 0x220c4308f471f2a) (w 0x15cc4568a1d0d3e 0x1e46045879090c3 0x22166058075145d 0x626328818916c9)) (q (w 0x7dc80382630289 0x168a0fbc0d309d6 0x73435e426386fe 0x14522d1c30b01da) (w 0x228617d88878606 0x149c37f846d0789 0x128a37fc67f1122 0x232621b843b1dba)))) (q (q (q (w 0x117421b85750a4d 0xa722bac4a10946 0x4144f4429d8d42 0x23960f08e7a91c3) (w 0x243e29a89471789 0x234613888d11815 0x19a248bc7891989 0x42425b46698ace)) (q (w 0x130e04584c2926f 0x1ac2357c08b0d5d 0x22c3c146b18116 0x1c9e04587268f07) (w 0x1caa1dbc08b076d 0x22c411472b8116 0x1cbe045872e9047 0x1aa2352c08b0d49))) (q (q (w 0x22c63546a98116 0x1df6045877c928f 0x39c24aec08b1cd1 0x22c420497b8116) (w 0x56e045815a9083 0x11ea51dc08b1e6d 0x22c144447b8116 0x137e04584de8513)) (q (w 0x1fa3b3c08b0ecd 0x22c80f407f8116 0x6045800094ab 0x2bb203bc08b00ed) (w 0x22c77b4a598116 0x14c6045853094c3 0x3ea29fc08b0a7d 0x22c4eb40fb8116))))) (q (q (q (q (w 0x275e352839c8117 0x4fa543c25718f1 0x15a47e14a97981a 0x22fe2b988be9567) (w 0x297a56bc6811c39 0x19f45804a5f81f2 0x2a963258aa48cfb 0x2db2495c6791255)) (q (w 0x74c12f4ad98c9a 0x2b763258ddc84bf 0x7fa55dc64b1575 0x95c7fb41ff84ae) (w 0x2a4e3418a9295db 0x2b42518c5691461 0x24e42794ad18ace 0x102e0e7840a9273))) (q (q (w 0x3eea131c22b04c5 0x95c10a4b0184ae 0x1a3e07c868e842b 0x4da59ac6791e8d) (w 0x247d741378c9e 0x2cf66808de2966f 0x14a44dcddb1135 0x194c5d640538932)) (q (w 0x2afe55f890c9687 0x25ce080897315c1 0x122c6048abd0289 0x10e42514abd890a) (w 0x2ca43cb81a70e86 0x10e622280ef119a 0xa64652810701a9 0x213a06ac32d1382)))) (q (q (q (w 0x69a14cc8a51552 0x354652807501ca 0x1b8414c8f95065a 0x15ac44b857b0ed6) (w 0x159445d856d101a 0x8441e08d8c81ab 0x1a8434f82f513b6 0x35214cc32d11fe)) (q (w 0x102c3f78647097e 0x22941378abb10ee 0x225c2b6880d0ad6 0x3562d585651176) (w 0x1f443f7812310ed 0x48e0e981cf03aa 0x22ec09180d51f29 0x3562b6880d0aca))) (q (q (w 0x48e13c8f030495 0x37143b582450759 0x21dc0ea8bcd10ce 0x1fbc21c80ef04ae) (w 0x21dc0ea8897114a 0x364c4ac426f84ae 0x88217ac1070222 0xed46528e2505a6)) (q (w 0x9bc7ca824505ea 0x13ec45d856d101a 0x9be2b2856b01aa 0x3c6c2dd83ad0f39) (w 0x188471085d3193e 0x11146718e93201e 0x229408084fb0d42 0x15b440681d50ad6)))))))) (q (q (q (q (q (q (q (w 0x213c18685651176 0x33fc06a88cd04de 0x233445d81d5061a 0x4042b280d509f6) (w 0x15b4406826f109e 0x33fa1e0c56b114a 0x10e6452884f0202 0x8cc3708ec7054d)) (q (w 0x174c3318a150f3a 0xc4421c84450c42 0x21dc33587ef039e 0x15b440688a50782) (w 0x35427d88cd1176 0x9bc42785650ad6 0x21dc64d8cdc81ab 0x73c0ea87d10fde))) (q (q (w 0x9be45d880d03a6 0x208a06ac0d51f29 0xbb431982b70d4a 0x1fbc2758a7c856f) (w 0x72413785670f7a 0x9be2b3826e8783 0x21dc0ea809b1175 0x1fbc3a9880d04ce)) (q (w 0x99e1e0826f0f7a 0xfec1f790071861 0x2c5c2a489d90aae 0x74c43b88bb1c66) (w 0x1d4c13387d103a2 0xf0413787bd0fde 0x362a0e9c80d0392 0x254c7ca8267848a)))) (q (q (q (w 0x20da1e0cfef06ae 0xd5c1e083210656 0xf061868b248657 0xccc339829d0765) (w 0x236a14ec64b113e 0x10e60488ce303ba 0x13ee2eb864b10a5 0x18ce35080051931)) (q (w 0x3aa2323c0051685 0x180473546338c66 0x9244cf86328f7b 0xc2b286332116) (w 0xc7b98d2c8493 0x13443f246338492 0x30bc1e790311856 0x272c7ca89c31ce6))) (q (q (w 0xb1c18183290f02 0x4fc3278257044e 0xa42429cbab0caa 0x1ea437088df1212) (w 0x18c434483730f5a 0x39cc61783cf157e 0x18047ca89cb1386 0x195459a885313aa)) (q (w 0x95c5d58a1d0c9e 0x1d41218249000a 0x18cc323808d010e 0xc0c50846338052) (w 0x255438b839b0696 0x191e0d286d90dae 0x6641c982db19ad 0x11c4524848b1802))))) (q (q (q (q (w 0xf3c323814d1d56 0x270c7398abf0a92 0x2dac6f180730cfe 0x272c0018633143a) (w 0x2d0c1218bab0caa 0x21c04680050052 0x267c12b824900ea 0xe12182a70486)) (q (w 0xa61a4804b0695 0x2bc251801714b1 0x1b4436f87490262 0x12e0768afb0e0a) (w 0xfa4009853308f5 0x4c409785770af6 0x11438286d11286 0x73c61d82ed1592))) (q (q (w 0x54c04540af81da 0x247c2bb857b0026 0x1b7c4a181310346 0x4e07681cf0da2) (w 0x54c29986251571 0x1b1c36586a5076e 0x54058848301a2 0x73c098812f07da)) (q (w 0xf9c15b40158596 0x15ec0a980190a66 0x1dac0d1891f0aee 0x5436686d30dae) (w 0x1c14502866305de 0x3b405780130f36 0xd2009c4db039e 0x1faa00ac3e9012a)))) (q (q (q (w 0x1f8201ac7cd03b2 0x278a04ac8950622 0xeac53a834104ca 0x2c630987eb0ca2) (w 0x29d431082650681 0x15942c742b78756 0x351c0468f668597 0x1e7c53a8e4a85df)) (q (w 0x1f0430980350476 0x4ac2b981c91f56 0xfc0e1434b83b2 0x272c435900f20ea) (w 0xfe04482a514ea 0x76c4e58a7f13bd 0x9745b941c38112 0xf3c3cf8e3a879f))) (q (q (w 0x76c0e4803f0386 0x7643e0403f8696 0x3a320e1c03f139e 0xbbc6918c811dfa) (w 0xadc53a82a71c76 0x184c01a8de31576 0x273c7d582570386 0x4ac2b981c9007e)) (q (w 0x17bc661403583b2 0x281c29782f70be2 0x202c35b8b45182a 0x2aac1c689410606) (w 0x3dbc5b98abb06ca 0x352413589c3056a 0xfe2b982a70542 0x270c7b7823b1b39)))))) (q (q (q (q (q (w 0x143c12b805b007e 0xd462a84791c92 0x73c0ed812b0ae6 0x340c8558c14806b) (w 0xeac53a80b10682 0x1f8430987eb1576 0x95c01a81c90cd6 0x57401381c0807f)) (q (w 0x18f20e1c00f020a 0x9c67341d9804e 0x184c3e681d90386 0x70e48681c91fce) (w 0x165479784631841 0xd40e190c285df 0x2a8a0e1c573007e 0x764013834b99ce))) (q (q (w 0x20621e7c90d0392 0xf3c085810503b2 0x24340e181dd1396 0xd42b9803f2186) (w 0x9e0138a3e8217 0x9a0e1c0891961 0xd4861810b0392 0x21c80440278ae6)) (q (w 0xbbc2208f3c83b3 0x3f1a0eec5950202 0x403c013810b1f4e 0x7543fb42ef8216) (w 0x6346ac43cf90a2 0x20340ea887687cf 0xfb618e8d1b07d3 0xcee19d889f0295)))) (q (q (q (w 0x11c62ff85c50541 0x26e434384070ef9 0x1d5c4a187a3156e 0x9ac1a787110e12) (w 0xccc792863108e2 0xad434f877f001a 0x19440a2803b13a6 0x13942358b270972)) (q (w 0x11dc1df81c90212 0x15cc4868fa901ba 0xc7479244078a6a 0x101c19281dd20f6) (w 0x1fe4435815500b6 0x2c4c1f4836d06d6 0x3f942b986131f8a 0xf3c1df80090826))) (q (q (w 0xeec0e48365169a 0x37b2203cfa901ba 0x2bc483d8cf10c7e 0x11de1df83bb113e) (w 0x423c23dc0691f8d 0x7647d481c90152 0x2a92241c573121a 0x4a657881290c7e)) (q (w 0x287a245cded0b4d 0x3e94297814d080e 0x18c416f82d3092e 0x395c109814508d6) (w 0x344c1f4826b04f6 0x3740e4892b0bfe 0x13940948f251f82 0x24340d883cf1f52))))) (q (q (q (q (w 0x14ce3bf848b0ae6 0x12e42dc8de908e1 0x11c6272810908d6 0xb6c11180550549) (w 0x3740a18145006e 0x3e9c111405589ca 0x11c40ec80550226 0x1dfc0e4848b0a66)) (q (w 0x1562b9890d1f52 0x9040ec8a73043d 0xec11d85db164e 0x3ea40e4865100aa) (w 0x1562b9890d077e 0x25f40628c610529 0x3edc24687f3020e 0x346a0a5c0dd0296))) (q (q (w 0x2a2211dc7f3217a 0x267c1c942418bb6 0xeec1128227169a 0x8941f68fe4844b) (w 0x7647e0814b04ba 0xc9411d8227010e 0x23ec06e833b1e4a 0x7247d4890d0076)) (q (w 0x2a220a5c2410ae6 0x2920a5c14b040e 0x50c0ec811308f6 0x3740a584e5164e) (w 0x24347d4803b11f6 0x120a0a5c1c90ae6 0x8962b9890d0dce 0x52c37385e50789)))) (q (q (q (w 0x24347d4803b11f6 0x19720a5c5730392 0x2aba11dc2f111e6 0x9ec77042418992) (w 0x4642cc433b8cfe 0x2c4c74a838a8727 0xe2e3fc89c3166a 0x38e21f6c5af0c51)) (q (w 0x1fd434f8d5d1042 0x3ac44c9438b8716 0x2464350869f11f2 0xe2c4e186051d2a) (w 0x15ac34f8d5d0cce 0xb4c477438b8ade 0x25841228d4d04f6 0x122e2b789c308f7))) (q (q (w 0x14ce64387e915e1 0x16143358fd70ff1 0x14cc4058a07180e 0xb6c16f8ddf0fee) (w 0x20344018d6f0606 0x15bc2b3856b0716 0x112c7a287b28b1f 0x250c13885790ff2)) (q (w 0x1eb43d585850e42 0x16664058d7516f2 0xd941d28ddf20bd 0x203450385988b5f) (w 0x16644e4821a8b33 0x122c2c787f50b5e 0x270c2fe8b4519ea 0x200c1c58d6f101a))))))) (q (q (q (q (q (q (w 0x1a8434f88010ffa 0xe2e2b3856f0ad6 0x122e43f85bb133d 0x137a2c7c6a11bb9) (w 0x15dc230841507ca 0x2fc45798fdd0af2 0x1c4436f87571286 0x20fc13582b5069e)) (q (w 0x10564478155191e 0x25aa230c69f1cfd 0x10546df8d4f1942 0x55428b821b0bc6) (w 0x17f42308d2d1ce6 0x1a7c24c858f143a 0x19641c5856b0d42 0x184c6ee88ac882b))) (q (q (w 0x15ac35084151116 0x321c3f4898a882b 0x18946198fd289bf 0x39cc1b589f31246) (w 0x23a469689cb04d6 0x3e542fe84611c7a 0xc0c34f8a1d166a 0x40e45a28aa48b1f)) (q (w 0x10542c7853305be 0x2b2220ac56b0716 0x2874193458f81da 0x166634f8b45064f) (w 0x3d647ca86131f35 0x178c5a28d1b0b5f 0x137c16f85328b8b 0x137c6ac85ae89bf)))) (q (q (q (w 0x14bc2b585c51b7e 0x15ac34f85fd082a 0x137c5a28e36882b 0x1a7c20a8f7d0bfa) (w 0x1e3a20ac5670ad6 0x17b4314909b0c06 0x265c3ca44df8b2a 0x125c1a782e30e1a)) (q (w 0x20ac47480d904d6 0x344c1e284af0466 0x2d6c2e485cb08c2 0x18c4350861b09be) (w 0x55420a88b91176 0x216c15a838b114e 0x21142978d590362 0x17f45a28dbf08f6))) (q (q (w 0x159c7be856b0d3e 0x2740d087e681b3 0xa9c16f808f00ea 0x17041ed849708c2) (w 0x15bc25884af0b72 0x159c23d88450716 0x3d2452d8ac88343 0x11ac25c80e50212)) (q (w 0xf6e15a84150716 0x344c80784df1449 0x1182257c38b0ace 0x12bc1118d930b76) (w 0xf1407081a107b6 0x22ec31880d90bb2 0x229c0aa84151172 0x6c442d82b50716))))) (q (q (q (q (w 0x11ec422852f1ab2 0x1a7c2fe8b451b7e 0x3662b38f7d0ad6 0x17e4586826b2015) (w 0x38657b86070f8e 0x1f9c0d0c3110b1d 0xad407080d90ea6 0xe2c0d8885b02aa)) (q (w 0x211445384151172 0x17f45a28dbf08f6 0x22347be856b0d3e 0x19ac43740d98ace) (w 0xf6e15a8f3306d6 0x268c1708e570139 0x1a542fc891b144a 0x181459a8d1b1626))) (q (q (w 0x1f9c3a983db1176 0x55415a80e10342 0x229c446838b0d3e 0x159c23d88450ad6) (w 0x3840d8885a81c3 0x22e45a28dbf01b2 0x1a7c2fe8f7d082a 0x329206cc5670ad6)) (q (w 0xad40d040e1a146 0x242c2228b288343 0x181455642e19562 0xc6c15e82e100ea) (w 0x21a444a87e11e9a 0x43044a542e184ae 0xa4e55682a50526 0xd941b58b13112d)))) (q (q (q (w 0x1d448586df1036 0xb8408a8eed0526 0x3643508e2b10d2 0x12642b5838b082a) (w 0x35647ca429384ae 0x22b428b852f0a6a 0x3bb42fe8dbf08f6 0xe2c06c82930c26)) (q (w 0x145a170c69f0ad6 0x28744568b350b5e 0x2d144a543db8c26 0x258423d8a69095f) (w 0xa4c17083db1a9a 0x15ac1c5841501b2 0x11ec257429384ae 0x184c2fe88ad12c2))) (q (q (w 0x1a7c14981551c0e 0x15bc2b5838b068a 0xbb421d83fc8527 0x1f947ae83111876) (w 0xb8642188af1946 0x1364269853d1045 0x1af461589f31082 0x20846b5863106d6)) (q (w 0xb8454d886d061a 0x17f415a8b451e96 0x22bc421861310c2 0x381c0a888a9104a) (w 0xff61a2869f02aa 0x12be4d5892104e1 0xd941b58b131161 0x19ac43644b1895e)))))) (q (q (q (q (q (w 0x210c15a82e10962 0x2a6c43b42e1915e 0x2d146df8d590fde 0x12c6297869f0bfa) (w 0x7ac56788410a61 0x20d446286df1286 0x390c1a744df8a6a 0x14c638287111222)) (q (w 0xd942988b1309bd 0x12c418684af1592 0x184c43082b50342 0xff417085170a6a) (w 0x15bc1c584150526 0x1422258c0d90ad6 0x213c2fe8b451ab2 0x2d146df45338d3e))) (q (q (w 0x14cc2588eff0bfa 0xb8428b852f0a6a 0xff434f861310c2 0xe2c20a80d90526) (w 0x28ca170c56f0ad6 0xa9c152823304d6 0x14c436f81a500ea 0xad444a8f2710d2)) (q (w 0x8cc17544b1907e 0x9ac1d282a10606 0x1c444d5834f06ca 0x2942175c2b50e0a) (w 0x7d46798a9b12a2 0xbac36f81a500ea 0x20fc0d087e10962 0xa4c1fe82e1112a)))) (q (q (q (w 0x10541c5856f0ad6 0x16640d8429381b2 0x34b2170c56b0363 0xb8442a43fd88c2) (w 0x147c3ed45318526 0x69a28fc8631ea2 0x15e4411843b1082 0x14ce36f89431d4e)) (q (w 0x1e6c1cf8b210cbd 0xdc42ccc5330e3e 0x219426c84d313e6 0x21444c08821180e) (w 0x204c309851f1536 0x20e4164886310ba 0x34e22ddc51702a6 0x18bc3188d6b1da6))) (q (q (w 0x218c42c85170b76 0x14d46ac88648b77 0x11ec2dd85c18a5e 0x39cc2fe8b451b7e) (w 0x1a7c29882e110b2 0x36420a838b0ad6 0x22d411740d98526 0x345c17f422f871e)) (q (w 0x2f4c43142938d42 0x2142170c14d02aa 0x269217fc86d02aa 0xd9442d830302aa) (w 0x3b41d487350756 0x31543f3825700b6 0x38da1c5c8030392 0x7244a88a751936))))) (q (q (q (q (w 0x1d4c16d8144882b 0x2d1406981091c6e 0x403c41585fd15ee 0x72434f8f7d1f4e) (w 0x3641c58415121a 0x159c2b7856b114e 0x3c943de80628a63 0x104c137829d08e2)) (q (w 0x2d14589800d078a 0x1e8c4158e9315ee 0x3df43848fa7201e 0x1054486869f1356) (w 0x229c0aa80d90716 0x159c2b788030ad6 0x2c4c45d40638a62 0x17f4031429d86d6))) (q (q (w 0x21bc34f8531053a 0x364453838b082a 0x18e2b3856f0ad6 0x15ac03181b110b5) (w 0xd5c71b40638ace 0xe2c7768f7d08f6 0x159c2b580d9114e 0x159c03188450ade)) (q (w 0xafc573835e80c7 0x140e4869f145a 0x51c0378b268363 0x252c486803b01a6) (w 0x324c71381b10752 0x3640e4856f0d3e 0x1a0a3c56700c6 0x24347e38d471e3a)))) (q (q (q (w 0x7241d481b18392 0x1d4c0378a7a853b 0x3f1c089803720ee 0xa740c38a2d03b2) (w 0x18c06c81c90ade 0x51e75981470ace 0x61e089803720ed 0x1bc1c087530289)) (q (w 0x14bc29a817d03a6 0x3f940a381c90d3e 0x277406d890d0ad6 0x159c06c80631916) (w 0x2bf41e241d98ade 0x1d4c0a28adf05be 0x654037829d8196 0x7242b5817d198e))) (q (q (w 0x277406d890d028e 0x15bc2b380d91916 0x101c3b683c486bf 0x22d4792826f1e66) (w 0x51456f8fc70666 0x24347e081c9030e 0x27747f2815501b6 0x15ac801805b056a)) (q (w 0x15bc2b38c8b079e 0x7541af81d9028e 0xd7c21880d900c6 0x76606c806303aa) (w 0x11ac084805507e5 0x1db40c385630e5a 0x72434f818d0862 0x18c64581d9121a))))))))) (q (q (q (q (q (q (q (q (w 0x419c2b7856701b2 0x42414e40558ad6 0x5f4663819500de 0x7242b580db00aa) (w 0x159c645890d028e 0x2c9a02ac56f01b2 0x1b40378e3b0076 0x1540d8890d0392)) (q (w 0x159c06c80631916 0x1e844f641d98ade 0xffc25c83df076a 0x32406580050ea6) (w 0x22d401d800d1f7e 0x34c0848a4d007a 0x51c0ec817d121a 0x1540d8856b0392))) (q (q (w 0x15bc06c80631916 0x7640be876d0ace 0x51c2b781c90ad6 0x3741e2405581b2) (w 0x6447908427007a 0x20c2cb848314f6 0x243402a800900d2 0x3640e4856f1916)) (q (w 0x243202ac56700c6 0x159c2b780d91f4e 0x51c4a88640828f 0x51e02a80d90392) (w 0x29d40bec3891c75 0x12a20ecc1c912a2 0x3ccc3d681551e76 0x3c9429a82b513de)))) (q (q (q (w 0x3cd413783cf00b6 0xb8c1c7837b1bce 0x7647f2836505aa 0x3642b5806300aa) (w 0x187a137c5670ade 0x38ec52282971762 0x9bc0d88f770076 0x1540ec890d028e)) (q (w 0x15bc06c856700c6 0x52c2fe8e3a828f 0x1540ec814705b6 0x3642b7856b0d3e) (w 0x2c43f0405580c6 0x18c54081c9039e 0x15bc02a8c5504ae 0x1f4a058c56701b2))) (q (q (w 0x18c02a80b1006a 0x1f9a02ac56f01b2 0x1544c740638b0e 0x23416040b19a3e) (w 0x2c468f815f1056 0xcba058c03f0392 0x15405881c119b2 0x38a058c03f0392)) (q (w 0x36602a84e11352 0x19dc10b82130bf5 0x1c2c51884290842 0x15434d8d1f09ce) (w 0x16442ab8786828f 0x72402a81471566 0x2bbc42440b18162 0x6c60e4814780aa))))) (q (q (q (q (w 0x17520ecc3771bbd 0x16b411883eb0e46 0x1e4c314865f0cc2 0x285c38089650f12) (w 0xc4445d8631056a 0x9347b288b916be 0x85e0ec885b00c6 0x95c7fd8fc916e5)) (q (w 0x392440180ed042e 0x95c02d81c90362 0xfe058803f00c6 0x202a031cecd1ff1) (w 0x20c10f40b19f32 0x2b421088cf1a62 0x13bc3a9806f014a 0x342210bc03b00aa))) (q (q (w 0x1982137c4ef0226 0x19ac01f4297897e 0x35d44fc8660807f 0xdd425b882b097e) (w 0x2af214ec10f00aa 0xa7423983bb1586 0x1640878055104e 0x10ac052429d8c62)) (q (w 0x1540e240ab8156 0x47e08f808d0392 0xf1400383d913ed 0x2b2003c06f00da) (w 0x2432160c1c9006e 0x72402a82c10b22 0x154255811f007e 0xb0608f803f0392)))) (q (q (q (w 0xfc0e480550955 0x63c137432f823e 0x1a0c7c59313b2 0x61c0a4814301ba) (w 0x44c0c7890d006e 0xfc0e482c1065e 0x3f1445b4007823e 0x9be1e7885a831f)) (q (w 0xdc0378087014d 0x7242758753121a 0x1e003811f007e 0x3154043c6690f01) (w 0x47c01f80070583 0xcbe4ec858c800f 0x1543c0890d09d6 0xfec08f803f0392))) (q (q (w 0x19a462a435f800e 0x47c01f835f006e 0x47c01f8086806f 0x27642398fac86bf) (w 0x15406e858d0a92 0x13ac0898143000a 0xd7e01b81c906be 0x19543268d47067d)) (q (w 0x7240898149030e 0xd7c4868c55006e 0xf120a4c03f023e 0x5247ed83bd0156) (w 0xdc089814301ba 0xfc486805518aa 0xde08f835f0392 0xdc055c4e50dcd)))))) (q (q (q (q (q (w 0x1c1af8c55121a 0x1492003c03f023e 0xde02a846f02ce 0x15401b8d530811) (w 0x100a01bc03f000e 0x3df42ec83d70dce 0xfc4868c55007a 0x1d4c2a6803f044a)) (q (w 0xdc62a88910aa2 0x1d4c56f4113807e 0x44c08480d31122 0x243462a80370aa2) (w 0x2cb40e94037807e 0x154084846f02ce 0x22ea089c03f18aa 0xf4052411f87d2))) (q (q (w 0x17420780dd078a 0x10242a9806900ae 0x1c0e48113023e 0xdc01f890d18aa) (w 0x224401e8b2680bb 0xb5414a40a58aa2 0x11bc7d280a5032a 0x724208840901a6)) (q (w 0xfc4868c55000e 0x59c20440a58d0a 0xdc02e80a502d6 0x163201bc007007e) (w 0x1542a481c909d6 0xdc01f8087006e 0x17602a81c0806f 0x4842a481270b19)))) (q (q (q (w 0x72402e810f00aa 0x32f44f4405d82c6 0x20ac40c81db2186 0x7244d78007007e) (w 0x3eaa052c03700ba 0x29473681c9151e 0xde01b805d007e 0x414a02ec0551585)) (q (w 0x17401f810f117e 0x17445f829a80bb 0x3a0419a803f0392 0x72468f405d80aa) (w 0x3d4c01f80070672 0x3eac08781c900aa 0x276202ec05d007e 0x154385858d1736))) (q (q (w 0x43e0e48a76814b 0x13ac0af806b01b1 0x1ac7da881880d7 0x347c2c984eb167e) (w 0x1c01f81c90ab6 0x61449a406b821e 0x161c65e84eb13d6 0x2064007821f03ae)) (q (w 0x347c003803f00aa 0x72402a8cd90392 0x1642035c05d00d6 0x70a06cc1c900aa) (w 0x1740f780070232 0x282473d405d80d6 0x1740e4808100aa 0x7dc6cd405d80d6))))) (q (q (q (q (w 0x1c0e48109200e 0x74440c406b89d6 0x11ca007c72d001e 0xefc213842b171e) (w 0x37403084088103 0x2041e2855913a2 0x243400381c900aa 0x18601f8c55022a)) (q (w 0x1024762805f1381 0xdc34280610196 0xfbc00383df0ca2 0x129c01f805d0362) (w 0x1866ca8c0080bf 0x18480380cb1645 0x129c02f811f116a 0xfbc01b890d0392))) (q (q (w 0xfc02e81b118aa 0x17c05584b680bf 0x243462a8055022a 0x194402e803f0362) (w 0x17e1f7800707be 0x2ae48680ab18a9 0xbdc4f740dd807e 0x1ebc35d87a3024a)) (q (w 0xad4318862b0f1e 0x194402a84b708ba 0x2554092410f86d6 0x285c17787011006) (w 0x394084830d056a 0x3fcc1378c55021e 0x17408f805b006e 0x1824094410f807e)))) (q (q (q (w 0x3c946ad8429078a 0xf7c02f80dd021e 0x315448683ef000e 0x17e02e81b1007e) (w 0x3d02040ca010101 0x1c1ef80dd80aa 0x2aa02fc05f07de 0x2ae01f805d0362)) (q (w 0x8cc4c883651971 0xa8c0308649198e 0x554373805b090e 0x12cc40189c101ce) (w 0xbbc13d80830976 0x154309818f0ca2 0x3fcc1378c550392 0x2ac02f8fc1006e))) (q (q (w 0x2434003840900d2 0x18601f805d0362 0xf423580810789 0x1840849007096a) (w 0x72402a805f0156 0x6c44868c55006e 0x243202fc03f00ba 0x17401f81b10dce)) (q (w 0x20601f89ca80c3 0x20432889d305dd 0xfc62a886f00aa 0x6c402f806100ba) (w 0x21d2030c0d900bf 0xfc16040819abe 0x7246bd40ab80ba 0x63a055c0ab00be))))))) (q (q (q (q (q (q (w 0x39e7e080d98c26 0x2ae02e803f0156 0x12dc1e280cb1e01 0x15408480d313a6) (w 0x17ec2dc87c2821f 0x3414783b5067e 0x32c066819105b6 0x12dc25d81450076)) (q (w 0x19440e48055200e 0xfc06981090156 0x1bc21684230862 0x19444e988b5078a) (w 0x2b7a065c0550156 0x2c1c08f411389de 0x1c3446f8a710c46 0x181c1da805b1356))) (q (q (w 0x3241b2826f1e4a 0x12fc27584f1029a 0x1bc08781930336 0x72408983c50196) (w 0x42402f805d007e 0x154055865113a6 0xfd480340c981a6 0x243427581f718b6)) (q (w 0x1c01f81c90192 0x424055865100ba 0x16c04189c08193 0x3ccc50f82b504d6) (w 0x5545508f250c62 0x3242048ff3121a 0x9bc1b5852f000e 0xdc5ce88b5023e)))) (q (q (q (w 0x17403080ab00aa 0xbbc40140cb807e 0x18405580c90196 0x21ba065c03f00ba) (w 0x18406480cb05de 0x1202065c0ab007e 0x43e730861f1d8a 0x2a60c98ec50151)) (q (w 0x2a406d88dd0015 0x1a402f81c9021e 0x243400380c90812 0x32c01f805d00c2) (w 0x102201bc0ab006e 0x243400380c90106 0xfc02e803709d6 0x1a402b843280c3))) (q (q (w 0x4ec3038431121a 0xf140348061014e 0x1394277890d0812 0x724064803709d6) (w 0x17c02e8007007e 0xde01f805d0582 0x15e06d837b0321 0xdfc7378ed10811)) (q (w 0xdc00381c900da 0x17601f890d18aa 0x4545f088710159 0xdc02b819706b6) (w 0x379a02fc03b0392 0x1954194821706a6 0x315401b890d0392 0xb146304061807e))))) (q (q (q (q (w 0x2c0b4800900c2 0x3182030c03700ba 0xdc00482c502d2 0x20c08a8be08107) (w 0x3154486805d0016 0x17c03081c9007e 0x2434004805d0016 0xdc62a816900ae)) (q (w 0xec4f3803f0392 0x7240b480570016 0xfc4868c55006e 0xec526400b80ba) (w 0x34c02b8193001a 0x2c20481650212 0x315401b80070392 0x2e02e803f121a))) (q (q (w 0xf1400682bf01ad 0x4240698adf0076 0x10243a98b2702ca 0x174005806900de) (w 0xfc0e48c55121a 0x26a005c037000e 0xee00584eb00aa 0xec007806b0b21)) (q (w 0xfc0e4805509d6 0xfc043800b000e 0x4ac04340078016 0x2992007c03f0016) (w 0x29f454980a50d3a 0x13ac00482770b22 0x3c2c3816900aa 0x72401b80070016)))) (q (q (q (w 0x29da003c0370066 0x3a040e1400b814a 0x78402a83a31a3e 0xf8c00d80b6801f) (w 0x4044cc8cdb0af6 0x1d244bc8ce1008a 0xad457d87051286 0x128c1f1857a806f)) (q (w 0xee29e897b0ece 0x111401fc94310cd 0x247471e83a4808b 0x10ec4de405798ce) (w 0x1765548867086e 0x295c17889fd0d11 0x20fc1198c2f0202 0x323c4cf821b112e))) (q (q (w 0x340c64885550e62 0xac43008365099a 0x318460c866518e2 0x17e35586a104f2) (w 0x2154025816d1675 0x1a7c40e830b0d7a 0x159444681cf0a1a 0x18602a888901de)) (q (w 0x29e2034c0250c41 0x1ae350866f0c7e 0x3e8a041c6130365 0x1a8434f82e30642) (w 0x8f415d867300aa 0x3742043c6a10642 0xbe43398bd51336 0x3d545e882bb010e)))))) (q (q (q (q (q (w 0x4fc01586a10642 0x2f142a0409b80aa 0xc4c359875d062e 0x105c38b872f0e4e) (w 0x124c46b8fe10dae 0xb7c71d40a581de 0x2bc484e898b2072 0x12fc0f486130366)) (q (w 0x22ba053c0551b0e 0x4fc2688a8d05c2 0x10f470240a980aa 0x22544b884630926) (w 0x134407786db115e 0x8a47c385650152 0x29c2b48055027e 0x40dc65588a08153))) (q (q (w 0x1fac4ff824501ca 0x1f740aa861306d6 0x2a43f287ef0fc2 0x3e435082570492) (w 0x4fc1148f870aca 0x2a6053856900aa 0x554249843d12e5 0x2ae457889508c6)) (q (w 0x1fbc4808e311671 0x391c05584d10fca 0x4fc11480a91af2 0x15a407c85651f0e) (w 0x2732054c055014e 0x32602a80ada10a 0x1faa065d085185d 0x13443f08613210a)))) (q (q (q (w 0x404a065c0c90196 0x21fc85d8fcb06c2 0x15401584d1185e 0x22142ca8b1881af) (w 0x1fbc231863110fe 0x8a406b87ed0fca 0x2a40658d790056 0x29c2b2856901f2)) (q (w 0x9f44e640a980aa 0x4262b28055152e 0x43e1ab909d0b8d 0x1faa089c055185e) (w 0x13443f08613021e 0x29c08480550226 0x35c0558f86821f 0x424114856509a2))) (q (q (w 0x2a40878e471af2 0x35e053856900aa 0x1fac84e85fd158d 0x2a406b87e10c26) (w 0x29c2b280550d3e 0x12fc04d81088153 0x1c5204dc0a9014e 0x55406bc74d0502)) (q (w 0x39cc416836b014a 0x26d41228873117a 0x3e42b986a10c26 0x292084c0ef04ae) (w 0x2154434836b01ae 0x381c447881d112e 0x15cc35084630212 0x95c2b2856901f2))))) (q (q (q (q (w 0x262c7fa40d781de 0xc846c180d71116 0x35e07c856500d6 0x4260aa8a9f1ce5) (w 0x3bc08482e51519 0x9fc6df410988c6 0x215443480a51ac2 0x118c084888f103a)) (q (w 0x2962b280250ae6 0x222c3098a9f1159 0x942b280d7014a 0x35942e340a584ae) (w 0x1a7c4e485fd00d6 0x35e2b480f90aca 0x29c2b484bf010d 0x21c1ab8dbe810f))) (q (q (w 0x12fc06b80a504c2 0x133c05480a70aca 0x39ca043c09b098a 0x4182052c1550bae) (w 0x2a344b986d9087a 0x2f3c7748463014a 0x16d402740a58c26 0x118c15a889312e6)) (q (w 0x222c42a883f0bae 0x15942b480a51c0e 0x3584552404f80d2 0x27242fe89c300d6) (w 0x40d448240a58d3e 0x35e350869f04f2 0x15942ef82631b7d 0x385c02b833c8213)))) (q (q (q (w 0x1a7c44181090cea 0x29402780d70d42 0x21c2b280250ad2 0x29c07c80a90136) (w 0x21f43f0404f897e 0x29c01280a9009e 0x2c474989d8809f 0x272a02bc4d1185e)) (q (w 0x40946df40878f42 0x21c6a08c470662 0x1a8402b80a5039a 0xc942b480f90aca) (w 0x13c0e4859300aa 0x15e05384bf004a 0x95c4ec8e930f01 0x1f4c2978b1d00b6))) (q (q (w 0x31c41d38780810f 0x32c43f82790e6a 0x171c3f680871f0e 0x1fac2fe87a1213a) (w 0x15c3f287e10c26 0x13c0e483250b26 0x159425f80550d3e 0x29c2b480f9004a)) (q (w 0x2a340a690ba809f 0x21e4c1886e80af 0x4fa04dc0550ae1 0x30ba053c055015a) (w 0xac450540a9803e 0x14bc02089310cfa 0x1e243a38501029a 0x1d1407786e1151a)))))))) (q (q (q (q (q (q (w 0x2a4667880b0e96 0x95c02a88b9115e 0xa22056c04f014e 0x2c639086e10da6) (w 0x219c565876b02a2 0x3e541b58b7a8197 0x39cc4e58b350b5e 0x95c04d801f143a)) (q (w 0x7c19340d7815a 0x35e34f80d70136 0x12840a980b10e95 0x118c077882f0636) (w 0x229c260880310de 0x2b406b88291166 0x2b602780a704ae 0x21d444a840b1015))) (q (q (w 0x2d5c1b28d388163 0x23ac3b5862f0e42 0xc6c538844510ce 0x35e12b856d0162) (w 0x5c00a86bf0d95 0x128425180b301a2 0x14ec1cf812f0262 0xdbc39086d30e86)) (q (w 0x1e743c98c0711d6 0x35453786311856 0x15b4058831b01ae 0x38467a401584ae) (w 0x3bc4e18357213a 0x15b402a801501ca 0x5602780a7015a 0x128c33185d320b5)))) (q (q (q (w 0x9141d6874b0f3a 0x22347be80ef0636 0x160c00a88031172 0x13c05380ad0ada) (w 0xac47ec80ae802b 0x534431893106f2 0x1b840208ae111ae 0x202c07a874b0e8e)) (q (w 0x20c442680a9199e 0xac02788af1182 0x1e5a00bc055002a 0x285c0658965088a) (w 0x21b417f882e814f 0x17dc40980128153 0x10bc28881550b3a 0x4e2318747105e))) (q (q (w 0x14c4338419006d 0x216450b87051286 0x4c41288a91086 0xde30988608027) (w 0x31cc59a8311057a 0x5c04d801f143a 0x6f200bc015009e 0x1c5c36686e10512)) (q (w 0x54c476874b10b6 0xc4444d844f02aa 0x118c417904f1c8e 0x130440188b9108a) (w 0x5c41488b3114e 0x15400a802b009e 0x202c02e8894802f 0x2a1c1d24053909a))))) (q (q (q (q (w 0x20fc309884b213a 0x14c18183111fb2 0x5401580170ada 0x2152056c04f00aa) (w 0x223c40e883f014e 0x391c015804f0816 0x17442a40a780aa 0xe1c28440af9072)) (q (w 0x2bb2058cf2d1626 0x35463488eb0896 0x184c425909d0162 0x15434f883f1076) (w 0x219c04585768163 0x54436889430036 0x223c40e87051532 0x280c50b82b50342))) (q (q (w 0x29c05780b100ba 0x5c2b680531c8e 0x13c02a80150056 0x11438f408b815a) (w 0x11630288d30c3e 0x354615836500c1 0x14c205883f008a 0x5401580170ada)) (q (w 0x29e056804f00aa 0x184c425909d0b85 0x2be02a883f1076 0x21a458282b10095) (w 0x29c057805d103a 0xac027808b068a 0x5c2868055002a 0xfc382404b815a)))) (q (q (q (w 0xfe5018a17086e 0x423406a860f0e35 0x7643fc4045808a 0x1ff401f87f7008a) (w 0x14c056804b0fea 0x15b4723802b009e 0x11600a8055002e 0x280c15a84411531)) (q (w 0x29bc84681bc8097 0x1b6c36b88df0e2e 0xc44025885b110a 0x200c45c8845111a) (w 0x5c2b68e47008a 0x15402780150056 0x3df45a28062802b 0xd42608c551c92))) (q (q (w 0x12b200ac0150392 0x32409f40179c1a 0x218a022c0550056 0x3bc37088d700ae) (w 0x22bc667880b0e96 0x15e05487f880a7 0x18e18d85811fb1 0x1e746128a6f1161)) (q (w 0x174442c408b8e96 0xe6c6f5836b014f 0x42342c0405780ae 0x22c39086e100ae) (w 0x11402980f900c6 0x13c00a85650ad2 0x1fda02bc25700aa 0xdac39080a9a11a)))))) (q (w 0x40cc5378c2b0f3a 0x15c077880d0ff2 0x154029807104ae 0x1142b480f90aca) (w 0x2bc04f002a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,143617366974359995321851920390),(1,15100993671),(3,1761313),(5,9076811514042455261344),(6,98967590600851),(7,14429708433),(8,569520125813204011401949216799),(9,167636614816232281719457458327044599059565284750991382),(10,1117015867856715801),(11,309514329630174497402702463008),(15,15503974559),(18,15101321425),(19,1040437077709955105),(20,1414163272303001611),(21,14362787926),(23,12550594695),(24,1040455773099319455),(25,14429937823),(26,6509830169),(27,8486506696482279399503),(28,65289410679054060817121415),(29,67797768039999964398932169738355474454),(31,16118674516362671603517557238237700118),(32,9298276029017134923869),(34,1826902),(37,14623272718881952226481212117575999510),(39,14966521945),(41,41210489964512083116538653626035601433),(42,1827031),(43,9150589446843349073945),(45,12214255649),(46,240186967199484578607015387161),(47,619038332179588478670945763359),(48,37056672695710966623160680258761646105),(49,9150449835259397087257),(50,67103463428216661654749323),(52,15571099871),(53,9298280537015145136309),(56,15100985398),(59,963203790936997240536834424849),(63,23575307942155871548686342),(64,9150449838560012861473),(65,8486511197880870182991),(66,16980336813),(67,74961665822243225328615488),(69,8762624936448243132231489169858582),(74,1116976275706552375),(76,9150449855604658192552),(77,123160269373598),(78,65288783350142316842197135),(79,1004408282235002969),(82,623997043660332429569726595102),(83,4422025845074074680750819852361750),(84,96719895033063491569451038),(85,5030577359833727278589091772620822),(91,2028471242300489109506482273075206),(93,135801901146166),(94,621511189427015803494387097747),(96,8486502173637977514081),(97,999919526014607414),(106,138553432170620),(108,8486511185786644848673),(110,16980435159),(112,127005875413142),(113,549711876184927797274559578252),(115,1035951072483721249),(124,16980386015),(125,2069031110956671750377099334271002),(129,65590940738811861810855958),(133,9664471073),(141,1017933924859830439),(143,9298167925029865488417),(145,75264118777706049229471897),(146,94905288935630121780789279),(148,616563963000154922866363801745),(153,9076784491345179459782),(154,36574286084317389668155447),(155,9187518997881440100524),(156,2072749),(158,36574286156377732552253472),(159,14362820694),(163,15101255840),(165,864784047791677473),(173,27202970916778938684489734),(176,136904701649119),(190,106115557130408),(192,614076294640027436117242904608),(193,93702598165047054264844328),(196,8523395679382079324310),(198,1139533865859399713),(208,36572183006858804033962009),(213,623991603198879133623030046752),(214,999917325514956935),(215,127005002817671),(218,85222285762590),(219,869293695605997728),(220,8523404687681718485192),(221,9187519002831188582569),(223,8486511185786644996129),(238,68609897962408223053373471),(244,1008923974476439630),(245,10551947481160811274251),(246,106113476534302),(255,999899733261688896),(259,15503532174),(262,24830951459),(264,91819019944070),(265,94018043199622),(266,74962477438437426713411718),(269,136905708339384),(270,14905419600110310195234),(271,92918531571846),(272,8523400182430743036072),(273,99515601338502),(278,8264979098125117898785),(279,139104999768245),(280,23757373539),(282,1324114368224616454),(284,11409891463),(285,299616552193149965110375399446),(287,27505276271257128777539606),(288,10588976087196347531296),(292,123710024900743),(293,126456052400296),(299,1581239),(301,62478746290120708636058139310286241846),(303,3579082724898160951313),(305,12550848685),(307,136904701305013),(308,5071152112789361035923291163017354),(310,163830185680906),(311,8265006138415519318049),(312,11806461178467179749408),(314,1135044010799022294),(324,29233222134314316329594321042099601097795785900042),(326,1414190210337841178),(328,931005870987166365753912754266),(329,1004403334365626518),(330,623988277804297955955711361172),(331,1693472765024043064),(332,9187482971833334423705),(334,184098969582458433884272994155385385299833410908815416),(347,9150521915397517869208),(348,8486466127797655748697),(350,5111781304270628213411732624179232),(353,103916332564659),(355,56221839838157080735432850),(357,1013430877135962272),(359,114859759342597481028821024),(360,7870367244415686452791706793541649),(363,6936791021664374833292),(366,76170850035906269853155452),(372,1013430876128878737),(373,1927646747346526234),(375,1040437076837539873),(377,9187586561771992162464),(378,9297983263151156813948),(379,9298167939323516395550),(383,8043645209524696244251),(384,8080511661237051899962),(387,123617129618052973334986786),(391,1130530514425798827),(393,11806208973589042167833),(394,9187514500331140153544),(396,1108001519159402643),(398,4612231007314721300559),(401,12953493537),(402,14362001441),(405,1135044010261799036),(407,1013431976446197920),(411,136904164516009),(413,15839486091),(421,549703411785724604306112462912),(424,240186967199484584104573526038),(426,120409208348827),(427,14966775981),(428,9298276029012705771609),(441,15101313177),(446,864778000074915873),(449,1670888794243072032),(456,1040454124100567220),(457,1040451924875534483),(458,11806749441829015871520),(460,11806479192865622130736),(462,64475265903537215234865257122017591328),(464,1414234198319259698),(471,6826119560573819879577),(472,7626485623293390492850671692644386),(473,1121531011081502901),(474,127005875388566),(475,1805998431794724936),(476,8523400167037580157081),(480,931024605758134528724196319254),(481,8265006123571307733025),(482,14228750536),(490,30225064172449968842620944),(493,69521277845149911622082586),(496,15168397451),(499,1139533863175045153),(502,13651113089833116254247),(504,5030646715912979893412611723821206),(508,767588113435582454307299311638),(510,124259781001403),(512,1108003718316875911),(516,67706930159792552986853409),(517,3579060206902305873945),(530,137454121754794),(535,36573843362474465589395478),(538,871614364352427296577523671066),(540,623959260079304414858322509841),(551,4612231001816558919705),(552,710606902247952746125117874198),(554,623996740063656299681330946118),(560,15168430219),(563,916177786918906049288787607570),(570,777456570215056156365320282161),(571,75264155630660151472914585),(572,12550651934),(581,8597223192472751399094),(583,1121523315171066008),(585,27506087995559712257204246),(589,436943330768311068062866956005191537016864),(590,14564114486),(591,571995401502796124848812802183),(596,1950091627960139831),(599,36572404390320531703070746),(600,614076294639856274589303955482),(606,1107986125795041427),(608,123160268890208),(609,14942407690241203429452),(611,76473708716139979472593040),(614,98968060395688),(623,583966414772609378673503750622413647503383),(633,1121520017173348512),(634,123709756276889),(636,139103657795805),(637,9298280536465456431248),(641,12618117929805699014681),(642,37781330205429360683589654),(643,1139547059730956440),(644,819754099772031030),(645,7896044216647773003834),(647,6862900447730471485473),(649,9298127374490807648380),(650,19647258430245742634549270),(651,29319845736435318991872026),(655,5030498141343689653481935330533408),(665,39187627820239607358676298457290181064915926900746),(671,7707625170971151930721002603479100),(673,127008694313179),(674,136904298946720),(675,139103322202313),(677,74357129229058903094009991),(679,139104865706189),(687,136904701280424),(698,479174402192653274194729057817822721859606),(702,7932852140254388469906),(703,16980181180),(706,9150296712870456139806),(707,123709487775768),(708,37782510945688660766023759),(711,16926990841650492131721241),(716,3340836193038695045151628670940637943520772325308301359480674635485536266),(721,4611978784842451247129),(722,309521583221999196218746953783),(723,1126024165214027944),(724,1103504516534673574),(727,1135033564565086301),(734,29319845736440270149992480),(736,6863004000285063077946),(742,127008761364649),(744,37783396384898398025883670),(746,1621353597059530792),(750,5111707018196975146580953457221654),(755,711622072874549265),(764,129757876052138),(766,16779002029),(773,8043645194136902647841),(774,16980394157),(776,52289251679527006711832598),(778,27112816718),(780,9298280512273448853676),(798,122056462246027),(801,122607828803737),(802,9261387039519393898649),(804,1135044010798940371),(818,12617998490),(819,1139547606466412574),(820,15101255825),(821,1581209),(824,1121523865530884277),(827,118210453299335),(839,9335156010214433161424),(840,8228090130621636223126),(841,824242854582894678),(842,1139548160517415093),(843,931007081019835672894481694776),(845,122058743996555),(850,1751918947952836614),(851,1666400589724663858),(852,1769933346462318598),(854,14315123789751604543522),(855,1823976541990764550),(856,1841990940500246534),(857,15089887040847405711394),(858,15503646862),(860,13758832809),(861,3547451),(862,37781330205429911982964758),(865,837768498281513018),(866,3481873),(868,3219733),(871,3449113),(872,3514649),(873,3547417),(874,5821668117791996939387748397580320),(875,3383583),(878,15436529837),(879,3514655),(880,3547423),(881,14499591230488700059682),(882,4021809071424283148322),(883,14228791441),(884,11141259399),(885,75566055071195375340806291),(886,10884029392041627942946),(889,3689583026114675408906),(891,19647110820264355939172366),(892,9187586552977107288248),(894,12987052816778589241376),(895,8191340774706602262675),(897,3449143),(899,3547447),(900,3383611),(905,135797739798606),(906,18136064199188913963876374),(912,3547457),(914,1040432130579177617),(916,1445688469694644279),(917,1824012830304206920),(918,711649014735487006),(919,1837523629186318408),(920,12282314921),(921,12618009843415447429145),(923,3383631),(924,3481935),(925,8228229747156544340001),(926,3187027),(929,3383639),(931,29319845736440270485192726),(932,3514711),(935,1035908187906162790),(936,3383643),(937,119311441690777),(938,139103053766856),(939,3514715),(940,104878779373510317423648799),(941,8043618185727237677083),(943,1116972981198831736),(947,15052993577442018517068),(948,3579064710499651502097),(951,4464634531228745654297),(954,122056462221451),(957,15571099793),(958,490938543972614188),(960,864778000075456545),(961,1012721393541430119660534218762),(962,123617277192009961460531234),(963,15101231313),(964,3416435),(965,3449203),(968,2028456387322359838346022978994186),(972,1126023616598900895),(976,1135044010798981336),(978,37783396411922746716946464),(979,842257802848190598),(983,3383667),(987,9335174027361318961352),(991,8191070523541031100558),(997,1292635901755064352),(1002,8043645190834743615543),(1003,684627416971264024),(1007,16510574751),(1012,136903762043084),(1017,16980320460),(1021,1121531559629217961),(1027,1013431425616298014),(1032,9298280537012527620276),(1034,837749804301860922),(1036,864771402066083904),(1039,80273610948686),(1040,1139477230540742688),(1041,1747451636638908488),(1045,1008886590141939808),(1049,12952510521),(1051,1135006073687965820),(1054,136901681406121),(1056,14351814606019314769930),(1060,123709823836320),(1067,9150593984536695742522),(1071,37783396384898949862441016),(1077,15503646784),(1084,623989184129606153074459131969),(1085,126454038388760),(1087,1017936125963493558),(1088,4237620758467613838740568924691081802153418784),(1089,1035950524472975542),(1090,10552379831124628865055),(1091,55915217504139753480732694),(1096,14832853192),(1100,626473226929714901794324021457),(1102,203424282624101),(1103,136903761952921),(1105,8301904116411758010391),(1109,136904768757977),(1114,16980353224),(1121,1116991675178483832),(1123,999919524538212491),(1124,217903744039531901117022855190),(1128,299607786041985620508739362830),(1129,11807055684404653776928),(1130,1008889883777048600),(1131,10551947470165694996502),(1132,75566387108082907220230294),(1134,15503851689),(1135,3449209),(1136,120407194804371),(1137,8264979067335235330075),(1138,122056462254225),(1139,26599578134303431016497166),(1141,36574286124865180886564896),(1143,7932924208294927843466),(1144,76171514154707425087144116),(1146,37782916774043986778521632),(1147,74355727132372120443805843),(1150,12550717582),(1152,86441553801713007995387935),(1153,94018847850526),(1155,69521204589664903401562266),(1158,1008911880251637793),(1159,309514329630138468605683499040),(1160,11437526296992653131814),(1161,137455665471710),(1162,1900749),(1163,15385107025064159043639),(1169,309514328670813196232205615135),(1170,16980443344),(1171,127558852821175),(1172,1121523864993988761),(1173,16980394186),(1174,19647258394216945615552526),(1175,1715924790516776992),(1177,137454457438423),(1179,74357129233564152391475347),(1180,136904298971296),(1181,9297875165764312416380),(1182,103371201177208931308200006),(1183,16779067597),(1185,3514721),(1186,2892097),(1187,15089702383366206349318),(1188,1013431976446206112),(1189,98967590625448),(1190,309517654397557380915957006361),(1191,75566055066682428521947194),(1192,106114214789273),(1194,3416379),(1195,2580767),(1196,1134987379708313724),(1197,837756952268292154),(1198,14942425704640249831496),(1199,9224371956382132928666),(1201,29319845722916825407553568),(1202,3383607),(1203,36574286156372784414244886),(1204,36574286084320138514333728),(1206,1544767111539646486),(1207,139104865706201),(1208,3449175),(1210,217903744039531901117022855194),(1211,120406792085643),(1212,26296202859679909463449626),(1213,15053106169082507141192),(1215,819735405792378934),(1216,9150449853955188408377),(1218,123709890977992),(1219,1396148323769171990),(1220,9150593984536427307062),(1221,136904701575352),(1222,3416445),(1224,9150593972441799458873),(1226,122056462246035),(1228,26599578080275080573018134),(1230,8080642278820653785222),(1231,1532070),(1232,1711498158918238268),(1235,2398346977999235506208),(1237,1414163272303042586),(1238,139104731513051),(1239,986406526632845459),(1240,8302030243596516425758),(1241,3416411),(1243,1558296054712688666),(1244,12987052816778924777545),(1245,135255433986217),(1246,26599578080260235488075790),(1247,139104932839607),(1248,127005875323022),(1249,15436333086),(1250,1035947767908458579),(1251,19647110820264355939139598),(1252,136904835317790),(1253,15436611648),(1254,15436791894),(1255,11141374097),(1256,8191327264458348617875),(1259,4237577169921693101025309759306218522854637574),(1260,15101305032),(1262,7932964726946336424000),(1263,12080971918),(1264,126453636219014),(1266,35062206468091818094813210),(1268,120407194804374),(1269,118208171557017),(1271,1711436585998450748),(1272,37783211994006760236449824),(1273,37783211921949166198521888),(1274,3039543),(1277,7674408551144833646648),(1279,571983612040409045366091284506),(1283,1135043456143368222),(1286,136905574113505),(1287,135797739929686),(1289,19647258443769187041280026),(1291,1396148323836420118),(1292,1116976274834137143),(1293,1414162722278686746),(1294,1884387),(1296,137454121345163),(1297,2072777),(1298,129757406134416),(1299,126456051654710),(1300,16980394154),(1301,11140423695),(1303,1532046),(1306,1121498023584948377),(1307,7084369466306188484638),(1308,4464503917492159569945),(1309,14942272559708702466054),(1310,16577749175),(1311,999887088878035089),(1312,8191345281055680061587),(1313,1139548160517701813),(1315,36574286124849236289986582),(1317,1035907084434268175),(1319,1715985815358570584),(1320,98967590600846),(1321,127008492970167),(1322,1010265462141132823407404638240),(1326,74357424408490929508499590),(1327,139103322177696),(1328,2535548817784198423395765091368994),(1329,8043613682685285965914),(1331,139103322218657),(1333,1135044011805573321),(1334,13872496542762007986201),(1335,13872514559909296537625),(1336,2072784),(1338,12953493664),(1340,9298280544712330510548),(1342,1013431976446238880),(1343,127004935708817),(1345,139104932692046),(1346,98967590600871),(1349,1126023616598900890),(1350,10551929440923711389721),(1352,309504657042854804172140847118),(1354,1108012515953549478),(1356,16926990841650492131688462),(1357,12953493657),(1358,15503450247),(1359,16711999696),(1360,1135044010798981320),(1362,1121523312889266344),(1363,29319808829436374502596625),(1364,106690950599804599530684447),(1368,29319698112917294823981070),(1369,1013430876934512799),(1370,9187523506430144848025),(1372,29319845736440270149648410),(1373,16711999681),(1375,8191219146726578593823),(1376,139103389311181),(1378,120407261962375),(1379,8523409194577598709928),(1380,16926990841650492131721238),(1381,29319698112917294823981078),(1382,127008761110697),(1383,12987052816778052313120),(1384,127008694313175),(1385,68010268428354430184857630),(1386,139103322202272),(1387,1022419932166848682),(1388,16711901399),(1389,74357424408491479600349384),(1390,16711999672),(1392,10551929453568162258970),(1393,299616552193190517850000261152),(1394,41542878105489425341999258353432526870),(1396,137454120689707),(1397,616563963369103337681707253912),(1398,106114146811920),(1400,136905574113496),(1402,2398324455051618361358),(1403,1679505),(1404,9187514500331140169928),(1405,11437373169657520209951),(1407,137454793015371),(1408,549708852911251646710138282073),(1409,614086269754220192650973413528),(1412,136905037242576),(1413,4543789635498434097596882393235481),(1415,12953518261),(1416,11141374091),(1417,2072764),(1418,11409776786),(1421,139103389302988),(1423,137454457438391),(1424,31738066224962816346259490),(1429,309521584107429388863228280864),(1430,1139532766213980314),(1431,1121523865061097589),(1432,11437526309087280939033),(1433,94909864187584743916134450),(1434,16980394202),(1435,544759510679549846362470342795),(1436,111830250545357214578073655),(1438,137454457438381),(1440,12953321625),(1442,15503974569),(1444,4612122917624928198735),(1446,8080574727575089348755),(1448,203424885522482),(1450,8523395681032286576793),(1453,127008761372873),(1454,16510599355),(1455,16980123808),(1456,1666526483470663730),(1459,1139548161323008212),(1460,916182631476738765572878811220),(1461,15168397517),(1463,15503941847),(1465,12953518225),(1466,16510599387),(1467,127008492970199),(1471,14020088512499308568635),(1472,1819510327235371014),(1473,9076838540038198575238),(1474,8523395679932774531207),(1475,26297162157928485549760526),(1476,9224214310052061986962),(1478,16980320457),(1481,74357129089431368774181011),(1488,139102852350153),(1489,137455464046751),(1491,616563959642325039907743432736),(1492,63145347823020697107979014712485896223),(1493,9076635854412245549202),(1495,1040433780786192519),(1497,127556302250144),(1499,136904701624539),(1500,9076843046387410739414),(1503,9298280544712330551512),(1505,14698029195),(1506,11806479192865622130720),(1507,11806479192865622065184),(1510,3579060207452397232153),(1512,9187482970185811812533),(1515,139104999932077),(1521,12765556774406822780959),(1522,16980558046),(1526,1933393),(1527,616563959642325039907743424544),(1529,1932097572362125344),(1531,1121530462130856089),(1534,1116971880478400527),(1536,16980541660),(1539,36574286124867380446691360),(1541,10551929453568162258958),(1550,609136020754371208081289920646),(1551,36574286156395326617550880),(1553,1121523315305160857),(1554,1540281106246066198),(1556,1540281106246066246),(1557,37783396371375504784556064),(1559,16644882552),(1568,871585959134110364018242494496),(1569,136905708019881),(1573,137455665397943),(1574,9150621010532305518689),(1575,8191178615430451503246),(1576,1121523865061097655),(1578,1008911880251703329),(1579,6862837367098044964922),(1582,1116992773347090489),(1583,74960116147105199498666038),(1584,12550815898),(1585,1950161447351156768),(1586,1121531562716274869),(1588,1116992771535577142),(1590,11806479223652350337056),(1592,1126002723327918234),(1593,15436529718),(1598,37783396371375504717447200),(1599,819734300642762767),(1600,15503769769),(1601,57128423418805974448898184),(1602,9224371956933029609619),(1603,16711999693),(1604,990895282853142668),(1607,128108541165738),(1608,15503540393),(1611,611610389601619231736155209866),(1613,12953428001),(1614,1359887),(1615,4990044759108075033841701747089430),(1616,122607896027271),(1617,8043600154838469697559),(1618,127005942538390),(1619,999886538786676871),(1622,1035948325248360595),(1623,1126002723394896011),(1624,80273879416966),(1625,1396148323836420134),(1627,309514329630169990502728065046),(1633,5071152112789360977328657788190762),(1637,309514329630048393312789061646),(1640,75566055066689030155616402),(1642,136904701657257),(1644,122056529404043),(1645,12617969311018801094687),(1647,16779067565),(1648,26296202859679909463449614),(1649,1134986279256858705),(1650,999887088878010503),(1651,999887088878035079),(1652,986376289995923603),(1653,9799024774),(1656,136904701427881),(1658,810742502202261534),(1659,864790096045736000),(1662,1116998273120755879),(1671,16644882605),(1672,9150566928848098377817),(1673,127008761372807),(1676,1107987775196676231),(1677,2072808),(1678,1035929631335989407),(1679,118208238706835),(1681,87420973473808),(1683,118208171556999),(1686,124259445203082),(1687,999899733261705361),(1688,9076798003243572650119),(1689,1134986279055695888),(1691,15168258235),(1692,16980541628),(1695,711652313672458273),(1696,136902151053472),(1697,14698520746),(1699,11342585991),(1701,1237127),(1702,15503655095),(1704,16779100333),(1705,122060556427403),(1706,123159598211216),(1708,16980345013),(1709,16712040679),(1712,16711811241),(1716,16980541533),(1717,9298140900131283918875),(1720,1121518916453343385),(1721,130307766149332),(1722,14020088509750865256508),(1723,9150422813659485626426),(1726,1117015863091470423),(1730,1558295504688332826),(1731,1117015867252736089),(1735,4612208495364367941682),(1736,74357535124988017478656210),(1737,1360011),(1739,9076635854963142459558),(1740,616568497062287809880083726488),(1743,309512515282083774287235506198),(1746,3615971714397513334806),(1749,1126036811543961773),(1751,544759813944144032382082695302),(1752,215426352729881618392866275342),(1754,1417358),(1755,15168135341),(1756,139103322177695),(1759,1004422575752052904),(1764,999899733328912531),(1765,1107987775196700807),(1767,8191178615430451511449),(1768,9076626847212521013386),(1769,15436283928),(1770,1121523862846480534),(1776,91270069543056),(1777,1417382),(1781,5801393134317497642352485331558432),(1782,124806650757288),(1786,127005942538291),(1787,12953518113),(1788,102815478456455),(1789,1116980129165262968),(1790,36574286124867380379582496),(1792,1126002723126591549),(1793,12618117932005862875158),(1794,103372308143979641864503318),(1795,981886983951990811),(1796,116010692018355),(1797,100616723685511),(1799,1040454121818611890),(1800,127005942538418),(1802,120409073991835),(1805,9076838540038198714502),(1809,810742502202212376),(1810,1004403333560213654),(1814,98967590600782),(1815,9076635854963142344851),(1817,1013431976714764481),(1818,963853886832238615),(1819,1008905284121591904),(1821,12081004712),(1822,136902151184556),(1827,963870386419859479),(1837,1621353597059670056),(1839,1121498023584800846),(1840,936843840987472014),(1841,11409809553),(1843,129757875871889),(1849,15436562490),(1851,106114483224718),(1853,999887088878043281),(1854,8195009592078115662199137635729442),(1855,16779067531),(1856,122056462180491),(1861,9187586568371209437337),(1863,529893348768457662137108791310),(1865,15503794321),(1866,16980435113),(1867,123707340349587),(1872,8117414168678689357977),(1873,16980582631),(1876,12282085511),(1877,9224385467731911786650),(1878,1107987775264055465),(1879,1121523314298642585),(1880,1107989424464371878),(1882,9297870661063897899023),(1884,319503),(1885,11806461178465904492561),(1886,11806208971389213605905),(1887,126458870366287),(1888,7121280980949899935802),(1892,12987052816778924843040),(1893,86871284777103),(1895,37782510941183411803652118),(1901,968380033428209799),(1905,9076626847211648532614),(1907,8191178615430451437703),(1909,206716307021912),(1911,8043744286519219970071),(1912,9187500967539139477657),(1914,37783396371375504784531488),(1917,1013393482733314071),(1918,118210453299347),(1919,9150566944792560541789),(1923,8080633258976679764108),(1929,122601586933790),(1932,1396217593270296598),(1938,9150593972440189042721),(1939,1116998272918601785),(1941,1012665177679264895597375979554),(1943,13651032017342168522807),(1944,13651612981694099316791),(1948,124259780763821),(1949,9150449851754554531870),(1951,137454389682315),(1952,139103724880087),(1953,824252750724522122),(1954,106115221364881),(1956,58332847759922129178673174),(1958,1116976276981882958),(1959,9150566947541339070491),(1960,9150422813660022513722),(1963,1008921229187932304),(1964,1135026959375114318),(1965,9298275989428407902297),(1967,118208171548817),(1972,123709957996704),(1973,96718677800160054364004384),(1974,981890834323800154),(1976,27506309415035391927640086),(1980,139103724880055),(1982,15436873824),(1983,11585046203638290464813),(1984,5608458783280471924752),(1985,136904097358007),(1992,842273747645841542),(1993,7896012694752607789190),(1994,16913318012),(1995,9298167937122211668057),(1999,74961665921321318558793817),(2000,684613669787197518),(2003,1187979),(2005,1008911879848984609),(2008,6789163011584847667345),(2009,9076748446053338235030),(2014,1013430876934234265),(2016,1008911880251097121),(2021,136351992373368),(2022,999899733261762713),(2024,7969822186296669536401),(2025,15436824666),(2028,1116998272919207993),(2030,12765561280206010277919),(2032,27808651527885493341773846),(2033,1013430876934635673),(2038,1666456668978987090),(2040,1135030266232520905),(2041,8265123235304366096417),(2046,1302667),(2048,8302034751047320739985),(2049,1004403334365520010),(2050,864777999538044961),(2054,8523395679932774555783),(2055,15503335559),(2057,124807120380038),(2058,15570919595),(2060,138555109056590),(2061,8486322015906839584791),(2064,3689583028863454478346),(2068,10551893412126692392977),(2073,9150296712868308394014),(2075,963857191877664907),(2076,16711999661),(2079,1950076232918024206),(2085,1126002723394896018),(2087,4464634533428104454169),(2088,127008761233591),(2094,1400667868462891030),(2096,1878051078231638042),(2099,121510666264714),(2103,7084369463005371957271),(2104,1139548161323049165),(2106,94018915754118),(2111,1126029664383090897),(2112,1121531562649469142),(2114,15503679671),(2118,1441254689458290720),(2119,936836693692129415),(2120,7038605254280348607563309261258778),(2121,127008559702186),(2122,1107987775196831897),(2124,1121523315909263513),(2125,1392655),(2126,15503900841),(2127,10589300325476649353238),(2132,999899733798363233),(2138,9224489056021100806326),(2139,5866762756954025672728),(2140,123709957603473),(2141,136351992463480),(2143,137451504312474),(2145,1008911879848075288)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2451688 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8cc4cf80a71bd5 0x1b843838a171662 0x15402983110116 0x3d42b480f90aca) (w 0x13c00a804500ae 0x20412b82b680a7 0x72400a8569004a 0x21dc0e6880c80af)) (q (w 0x18e03185d08103 0xf1c3d78fed20a1 0x217c404808b8f26 0x39409680ef14de) (w 0x118c309808100c6 0x13c12b873b06fa 0x154192856901f2 0x29e02b80150aca))) (q (q (w 0x159439d80630101 0x391c02b832501f2 0x542b48055014e 0x5401280a7056e) (w 0x317200ac0530392 0x198415883031c22 0x1d0c3c487930d4e 0x118c61286310e8a)) (q (w 0x1f943f686130fd6 0x217c045866080a7 0x18c43f58ca50606 0x1fb402784630c26) (w 0x543f780550fc6 0x1f8402980e51c8e 0x1f9404d80f90fde 0x1f7402a87e3009e)))) (q (q (q (w 0x91464e4053802a 0x13c0088451034e 0x23543f380550fc6 0x10ec2bd4057802a) (w 0x18e2288aa9034e 0x1c0c4b883c10941 0x15c3ec408191be 0x1543f1804f00c6)) (q (w 0x23543f387e10fa6 0x1f7402980150aca 0x32940084057802a 0x235472380e50fa6) (w 0x543f080550aca 0xd0c74a80108117 0x1a7c302808b0d2a 0x159446a87e10fa6))) (q (q (w 0x391c00a87dd00a6 0x3292045c05500ae 0x29e02a80110606 0xdac3ce8c630fb5) (w 0x18c40538c2b0cc2 0x5446a87ed009e 0x394723808b01aa 0x14c2b287e100ae)) (q (w 0x543ee80550fa6 0x184c00f87ea80a7 0x5402980578fc2 0x1c7c2228bf280a7) (w 0xada045c8d30c3e 0x1542b8802503fa 0x5402b805304ae 0xadc0fc87b0814f))))) (q (q (q (q (w 0x2aa42bd84450896 0x2b63e982570fb2 0x1fac1918b451c45 0x1f9c0568c9b0c26) (w 0x5402a87e30aca 0x14c053856d009e 0x123a00ac0150fc2 0x2192029c01500aa)) (q (w 0x3842053c8591d9e 0x251a056c0e11f26 0x1d84251803b07a6 0x1b6c36b86d512e2) (w 0x26a057c015009e 0x1a843fd409b833a 0x39cc7b88fd28163 0x9246df8321015a))) (q (q (w 0x5402780b10136 0x15409f80ef033a 0x2ce5c6857e815b 0x354411580550721) (w 0xa22056c69f015a 0x1b4c1858a8d02a6 0x204c42e87210dc2 0x3dc43a5883910a2)) (q (w 0xa22064c0ef184a 0x54436886df0e2e 0x285c564870512ca 0x210c42c830b056a) (w 0x32441288a910da 0x15409f80ad01de 0x4dc70840ad809e 0x5407c861900aa)))) (q (q (q (w 0x34b481b82fc8193 0x28746b08dbf0642 0x15435086190192 0xd5c07c8025002a) (w 0x26e056819d0136 0x2b41c8848b0ce1 0x220c00a80550136 0x5204dc0ad0136)) (q (w 0x18443440ad84ce 0x21bc282885a80c3 0x127406a806100ba 0x175c6328d990166) (w 0x159400a804f0d42 0x15409f80ef0136 0x88202ec0ad044e 0x14a030c0550376))) (q (q (w 0x174030909d067a 0x19c2029c055002a 0x18600a805d8bae 0x1a7c84e8dab1549) (w 0x14c030801500aa 0x2f341e9807e80a7 0x187c51284450122 0x53c29581a70be2)) (q (w 0x1c540a680af02a2 0x223c34f80ef04d6 0x3541b58893103a 0x102c50e8b6b1506) (w 0x1544e685651efa 0xc8404d80531396 0x545e88485091a 0xa0418b82ae80c3)))))) (q (q (q (q (q (w 0x257438a85150df6 0x2441e680af0daa 0x23c4de81a7125a 0x18465082a500ea) (w 0x67402785e1078a 0x224c40e888f01de 0x2a0c06a836b07c2 0x3df42058a1d16d6)) (q (w 0x272c02a89cd0aca 0x54190809b00a6 0x5435083210436 0x168c41f80b11c5a) (w 0x35434f8cdf1ce6 0x5450e8b6b1506 0x27342b28f7d0816 0x26c02989cb00aa))) (q (q (w 0x17c2908d3680c3 0x28744e5840b00c2 0x1a7c02989cd1efa 0x14e04d856500aa) (w 0x1fd4723830b007d 0x17413388030fee 0x2724333806b1156 0x1ffc00a804f0456)) (q (w 0x17600f87fd00aa 0x17484e903919e9 0x1fe400f801500aa 0x22b202ec053003e) (w 0xe7202fc6131692 0x18b43528001068e 0x3ac07985b5009a 0x30a42de89b70e66)))) (q (q (q (w 0x3c4c4498463184a 0xb3c44e805f103a 0x1d0c3a887af131a 0x1dac3b087630e42) (w 0x2cd42d78f950aee 0x272c2b4856d0982 0x14c02789c3139a 0x602a805d143a)) (q (w 0x136000801f18a9 0x9405289c91155 0x132029c56901f2 0x272a026c01502c2) (w 0x3df42b489c3039a 0x6000804d006a 0x2b72026c0a710b5 0x402ec0150662))) (q (q (w 0x157c19b801480c3 0x186000801500c2 0x337c71e8b0f1c75 0x5434f8a1d066e) (w 0x1b72000c0610002 0x3754723406184ae 0x1ae00a805501ca 0x1ac03180ad0fb1)) (q (w 0x1f7400a804f0bae 0x15c3e980550fc6 0x388a027c0010fc2 0x5402a909d2072) (w 0x1f9c02780578002 0x46e980012186 0x13c02e8056809f 0x13e00087e110f6))))) (q (q (q (q (w 0x1fac0128a9f0029 0x402787e10c26 0x5ec12382108003 0x3f2c85d88fd02f2) (w 0x9e484d81a6802b 0x8d435786f0809f 0x154350908080af 0x17481c8ef080bb)) (q (w 0x1760008c231316 0x11d2035c8e3114d 0x29650b809b872e 0x38dc053cbc32005) (w 0x378c00f85710772 0x267c02a8001048a 0x29c67a40ad848a 0x412283b91bc6))) (q (q (w 0x75405640a7803e 0x364c80140ad90d6 0xee41ab86c3015f 0x52058c001048a) (w 0xc7c70740158992 0x2c2059c0010576 0x2058c245133e 0xee41108245015e)) (q (w 0x2c40008055068a 0x26404e8eca815f 0x19945c480c5017e 0x9e470a8a2f18c2) (w 0x26624e80010d3e 0x1a9410e836905a1 0x3aec0d380ff0d5e 0x5443b587210dc2)))) (q (q (q (w 0x112c3b4857b029e 0x203c4238c7f0f72 0x1474067409d907e 0x37c16f82d3092e) (w 0x37c7e8846d0002 0x3e9c57b83c512fe 0xb2404e8e93201e 0x127402a802b0002)) (q (w 0x142413990928163 0x20e41a880e50162 0x20ec41f909d0132 0x15c442688451312) (w 0x154057802b003e 0x215403188508133 0x4232058c10110ae 0x225479380810e36))) (q (q (w 0x154015810100c6 0x25c421b84a2817f 0x13c55486db0dfa 0x5405f887510d2) (w 0x264080801f0ae2 0x5602a80af0056 0x131c04d8bc701a9 0x1b5c29789550e2e)) (q (w 0x302c54c825f0db2 0xad40808bfd0f9e 0x2fe26488951182 0x36c1118daf1699) (w 0x18447cf40c99122 0x25dc0f983c50192 0x2fc749900f15ee 0x12fc2648875213a))))))) (q (q (q (q (q (q (w 0x40400f85710002 0xac00a80b1056a 0x2fe04c8055015e 0xe7c37e809300fd) (w 0x1d9400d814f02a2 0x2044cc8ac90e36 0x207444a8f271d1e 0xad4015810100c6)) (q (w 0x2aa446486fc80ff 0x1fc43a88690127 0x7c00a80b1017e 0x2bc01580990202) (w 0x1f2c027401580aa 0x259438b88d2809f 0x216c35e8a1701aa 0x22e44378991009e))) (q (q (w 0xac04c8101002a 0x7c02a8571015e 0x13fc02a81b8802b 0x5402e800109ee) (w 0x13fc27b81b8802b 0x2cc67a404f80ba 0x35a4503409986ae 0x250c3308ec90c5e)) (q (w 0x423438d871f11be 0x13243fc80991e76 0x7c02a87ff1016 0x3541b58d8e8133) (w 0x34e430082b1140e 0x16a4758833b1c22 0x33d42ca9003063e 0x9146e583571706)))) (q (q (q (w 0x15484e80010d42 0x352057c01f0fee 0x20435e871b11a6 0x1324302808a8167) (w 0x2fe02a87ff0117 0x2fc5038b2b01a9 0x1fdc0578f3b0fea 0x1fe440584c90132)) (q (w 0x15400f909d0ffe 0x15c400a8803009e 0x5600f800100aa 0x15409f86930d21) (w 0xca4361404f8002 0x26600086a11b2e 0x2f1a057c7cb1109 0x1c8438386bb014a))) (q (q (w 0x2fe6ac8cf4814b 0x3184638909d0999 0x15c4056816d04c6 0x5448680550d3e) (w 0x17e2065c279003e 0x8ea06ac5eb0bea 0x2e0c5dc82330ba6 0x32408f863101aa)) (q (w 0x14ac0368e3b07ce 0xf140b3846d1e0e 0x403c57b88911032 0x132484e8e9312ee) (w 0x4350869f03aa 0xc9408085710392 0x2b402d82b500aa 0x54065826f121a))))) (q (q (q (q (w 0x12fc06440cb803e 0x1b406a8e3b193e 0x59c2368f070a56 0xf74448882b078a) (w 0x3a4c4bb900f15ee 0x4040658991213a 0x1a7c2b880ad00b6 0xc940e480010d42)) (q (w 0x7c792890d00aa 0x321c44f40ad802a 0x2b4000805d0193 0x3942648c9e815b) (w 0x11dc0678f251e76 0x14ac03682c301aa 0x59c2368f07169a 0x224439683c501a6))) (q (q (w 0x16c8078af707ba 0x15c40538e9312ee 0xc940e486a10d3e 0x11e4401890d00aa) (w 0x400f80ad002a 0x154027802a802b 0x1b0c11b8098803f 0x382c04788fc809f)) (q (w 0x13c13c811b0d22 0x13e1f080012006 0x14845178ecb1711 0x26634f82791a6e) (w 0x13c0ce8a1d1ce6 0x3892053ca1d033a 0x400c65889df020e 0x1a846e5808f0002)))) (q (q (q (w 0x31ca056c3e10002 0x272c61784c900fe 0x7c0538345015a 0x6742b883e11a1e) (w 0x1fe00a8a1d00aa 0x3df2027c04f0131 0x3ec203fc01500fe 0x412c12580c519fa)) (q (w 0x267c70a811b18c2 0x266000869f04f2 0x480186431c75 0x261a056c3e1014f) (w 0x406c1a840cb8202 0x272c61786130992 0x2ca067c19d002a 0x20fc79384c90202))) (q (q (w 0x7c0678869112a 0x2640568e7307c2 0x6742b8807f1a1e 0x3df400a8a1d00aa) (w 0x37e43d3401f802a 0x34dc08d86910a42 0x1fe1f080011b6e 0x2b634f8cdf0159)) (q (w 0x2ad433985e10765 0x227c14c81228167 0x33e50e8b6b0002 0x19cc53583b31c59) (w 0x397c5418d71113e 0x2ca06ac0010d42 0x227c1258e3b146a 0x2b400086a11ae2)))))) (q (q (q (q (q (w 0x7c34f8cdf16d6 0x287402a819d0ae2 0x2d24432401f802a 0x4fc42c885510ae) (w 0xa4c23082108167 0x4347128dbf097a 0x5450e8cdf0ae2 0x1a846e580550d3e)) (q (w 0x287405680d78002 0x3c9c15e40df802a 0x27c59a8037112a 0x287406f80550ae2) (w 0x37e00a8f7d002a 0x37c075c56d1385 0x109206fc01f002a 0x337c06a881f04f6))) (q (q (w 0x17c75f40ff8d3e 0xb645fb84bf01fe 0x3ab417e8dbf11ee 0xcb46e5810d0656) (w 0x1a7c0008cdf0d42 0x2cd402a8571027e 0x2bfc2de405f943a 0x3547ac84630c0e)) (q (w 0x2cd434f80371116 0x3df402a813f143a 0x337c2b8805f013e 0x15434f8015143a) (w 0x5400f80eb01be 0x21fc0868690803f 0x17e00080550ae2 0x13e2b68345009d)))) (q (q (q (w 0x17c02780cf0131 0x287434f8cdf003e 0x1a8484a401f802a 0x4047b8404f8002) (w 0x27e2b680d68133 0x15b404f8db700bd 0x270c02f809e819f 0x272c0ea8cdf015a)) (q (w 0x7c00a8a1d0d3e 0x3ce40368c8880bf 0x169c71b84090a36 0x1fc8018dcb009e) (w 0x4350869f07c2 0x17c0e48015143a 0x1542b8801f121a 0x17e00a8a1d019e))) (q (q (w 0x21e480c8af701a9 0xdc4458db5166a 0x6fc2b680891396 0x7c00a8a1d0216) (w 0x5600a8f7d00be 0x3cea00fc56507f9 0x219201bc3032132 0x2214458884f1202)) (q (w 0x1184053405f909e 0x2bdc4ec82e880ff 0x164a04fc0011d26 0x382053c4fd0f42) (w 0xb74000824505ea 0x5402a80f90aca 0x17740a690be815b 0x25c4252843d1b0a))))) (q (q (q (q (w 0x40436c86db1366 0xb74056884f00be 0x3e402a869f112e 0x11423180150aca) (w 0x1d481f878e80bf 0x9ec15889c10c5a 0x400c2ca80e505f6 0x2b1c5c18293063e)) (q (w 0x1a7c2fe909d048a 0x159400080550d42 0x11423180150492 0x10f40a69060815b) (w 0x40a45c390bb0db2 0x118c3e78bfd10c6 0x110425240cf8202 0x1e3437087491816))) (q (q (w 0x18c431380d58f1e 0x1c408081dd019e 0x118c00a8595013e 0x33e056805f008a) (w 0x2ae08080ab10c5 0x1e1206ac10101a9 0x1e446889c7055a 0x26043b9809f0f76)) (q (w 0x189c59c823110a2 0x18c406a889d041a 0x21fc03881010156 0x542b28055019e) (w 0x17c2d5804508c6 0x13f402e405f815a 0x17600a800100be 0x35cc25f85571fc5)))) (q (q (q (w 0x3c9c44a861f085e 0x20fc2e985d70202 0x94000805d00d2 0x2b40228463002a) (w 0x1a841248e1a80bb 0x1184801405f80aa 0x400f804f1b7e 0x159434f85fd143a)) (q (w 0x1c200fc01500ba 0x1c2027c36b095e 0xccc745862f13ca 0x13c6178d611b7e) (w 0x21fc739815506d6 0x3e544e585fd003e 0x1a8434f805d143a 0x3e401285650002))) (q (q (w 0x353200fc045002a 0x22b4000804f94c6 0x1a7c44585fd0c26 0x216202ec0150aca) (w 0x22ba034c6bd015e 0x1a4181830d2132 0x22b402e88431dde 0x21b444588b10c26)) (q (w 0x15940008055003e 0x7e022801501f2 0x21dc0e8809f0fa1 0xc7c6a6405d81f2) (w 0x1a7c2fe909d1bda 0x17c2b2800100aa 0x17f403f405f802a 0x159434f805f143a)))))))) (q (q (q (q (q (q (q (w 0x27c3dd405f802a 0x1594245862080d3 0x16c0ee8069004a 0x74400a804500be) (w 0x34cc4f2407f803e 0x27c0aa836b0f9e 0x72405381d100d2 0x16c02e8001004a)) (q (w 0x3e4022801f00be 0x159403f887f002a 0x6a2034c05f002a 0x31c4252814d0882) (w 0x1e3413c86e10e92 0x77431388510f1e 0x16c080869f0b2a 0x114231801f00be))) (q (q (w 0x1d645748d8480ff 0x21fc42882ff01f6 0x205c43a863100fe 0x17c02d804500d2) (w 0x724053805d0b56 0x401280f9003e 0x17f402a909d158e 0x17600a85650d3e)) (q (w 0x15a402e809f2009 0x3a2a02ec01f002a 0x1c3461787031e32 0x27944d5862f0c62) (w 0x21fc739815506d6 0x17450e8f951396 0x3e42b280010d42 0x17c02d8101002a)))) (q (q (q (w 0x22b202ec045003e 0x182c4458613013e 0x15a42b2801f00ba 0x3dac054401f802a) (w 0x1fdc4818e0080bb 0x1a9c59c86890562 0x1c5c38c87af131a 0xdc30f860100ba)) (q (w 0x434f805f0fea 0x20343fc89c3004a 0x202c022880108c6 0x3e42b28053140e) (w 0xde00a8569003e 0x38440da805105ad 0x38413d8eb10552 0x1a848018245063e))) (q (q (w 0x24f2028c1c90002 0x164c3c88749097e 0x14dc3c6815702b2 0x2ce44f2852f0a72) (w 0x50202ec36b0b4a 0x91c01782a90046 0x2b5c63880db2026 0x1743fb890310fe)) (q (w 0xdc0e4805100b6 0x202c503909d158e 0x20043fe880d00a6 0x20143f887f90bfa) (w 0x15a4022801f1386 0x542b2802501f2 0x5600080550d3e 0x600a866b0001))))) (q (q (q (q (w 0x213200ac1c91681 0x20ec41c8989013a 0x2a443e7401f827e 0x40a2011c8631016) (w 0x1ee4012c44b0482 0x1bb40c1402f909a 0x11677588c0806f 0x1465eb8a431bd9)) (q (w 0x3a5433c8605166a 0x23341b589aa80a7 0x3bea02ac875109a 0x3944ff405d86e6) (w 0x7341b987e480bf 0x1332034c00110da 0x23bc2f982d3159a 0x378c7d38d4d0542))) (q (q (w 0x3b2c5d5407f848a 0x97c072809d8d6a 0x914329819d0f76 0x27c03f8b1e813f) (w 0x2f9405988650a6a 0x27e000865310b6 0x3de2053cfb31601 0x10428b40a98002)) (q (w 0x45405340419172 0x1f446208aa71f2e 0x40aa80411176 0x4941818df4814f) (w 0x235c36c89551b3e 0xec44778f96815b 0xe7c1a783690562 0xa84181826b0736)))) (q (q (q (w 0x29c5678fa71a9a 0x1d8405688bb106a 0x1b5c4aa88df0e2e 0x16ac46b86d90db6) (w 0x104122886b0ca6 0x29e04f81550152 0x93437b809107a9 0xc0c7658835118a)) (q (w 0xda41b384cd00ea 0x1ad46528bab06d6 0x3944ff83b501c2 0x194c0ce8de3014e) (w 0x27c0aa824510d6 0x134c299409f8152 0x250c2bb89b903d6 0x1c5c38f85c10dae))) (q (q (w 0x4e474a88d30d86 0x1662053c81310ba 0xdc40a984d909a6 0x27cc28b8c0706de) (w 0x29c43286310a6a 0x214443188391302 0x16ac42d885d1026 0x4e477f88c2814f)) (q (w 0x2be45c85171d2a 0x19e428b852f00a1 0x2d5411740518c0a 0x7743f38ded027e) (w 0x14442281a10272 0x55433c8b351d2a 0x29c0aa80af0002 0x93c01b4051813e)))))) (q (q (q (q (q (w 0x1c7c382839f1966 0x2b241b4836709be 0x213c15a830d095e 0x145c29a8835118a) (w 0xdac25740af82aa 0x2bc45d8845019f 0x14d428b40af82aa 0x2bc437887701ab)) (q (w 0x29c0aa80510082 0xeba020c5ab013e 0x1c946a682a11bc6 0x10fc6d84051848a) (w 0x16c08087590a32 0x3c94231815500a2 0xc9455f8c5504de 0x40ce8041000e))) (q (q (w 0x1eec36b90288083 0x17c056409f8e2e 0x23a02fc15506d6 0xa846c9830f00fe) (w 0x1a8c0018245054e 0x4020819d0ca6 0x35645338a5e80ff 0x4e48388ded0fe6)) (q (w 0x29e33c8b351d2a 0x197c33087771cb5 0xaac15688df0dc6 0x2bd44e386db0566) (w 0x19a43dd80792052 0x1f6c77d904f027e 0x4409885d06e6 0x260405388650c62)))) (q (q (q (w 0x16ac42888631072 0x1fb2056c07f0082 0x2be46685a306e6 0x35e0008875109a) (w 0x2b2206fc30d00e1 0x37c03882b500ba 0x17600080d702aa 0x20ec0d083730fb9)) (q (w 0x55405380d700ba 0x4020807f015a 0x72485c8abe80bb 0x40ce804100ba) (w 0x216c058813e8083 0x211406a884e80bb 0x344418d8c2a80ff 0x14fa056c8af0fca))) (q (q (w 0x137426b80b1931a 0xc6c5e289690e32 0xdac02787e5015a 0x2f946f188b10c62) (w 0x21644548653048a 0x8ba027c001115e 0x39477782330312 0x1c5c4b28a171966)) (q (w 0x19e474a88d31bda 0x210c1868b350272 0x25ec29f40ad8002 0xfac23e898d128e) (w 0x27cc38c80fd095e 0x1af41b5813d12d2 0x2b445886311ed6 0x20940278843061a))))) (q (q (q (q (w 0x13e45788591152 0x13c0ce80691fe5 0x106020804f90da 0x225441f8f6b112d) (w 0x2f92034c86910aa 0x381c25840ad8002 0x2a4020819d10aa 0x17c257883e8153)) (q (w 0x381c44a889706d6 0x2a40ce886910aa 0x293c344405f8082 0x18c41b5861f0c02) (w 0x13e02f804e8153 0x6741be83731f81 0x13c020805f8002 0x1b6432d89168083))) (q (q (w 0x13e04c890112f2 0x27612286530139 0x15e206bc00114a5 0x1b9a06fc4470a7a) (w 0x7cc0368e611e0e 0x2b3c4a3897a80db 0x15e43da87c90346 0x1f403c86d71286)) (q (w 0x24b438b871f0876 0x102075c36b178e 0x31b437240d781ae 0x263438b86890d16) (w 0x15e207cc6d90dae 0x1b0c4a18d590a5e 0x234c74a80850e3e 0x110c202894e81f7)))) (q (q (q (w 0x1cdc4a183c70af2 0x1c5c38f8b850976 0x19444e3839f01ca 0x2c8457140ff8002) (w 0x23ac26c836f14c2 0x17544ae8778820f 0x41c09e89f30213 0x136407f82ab055a)) (q (w 0x18c4475805d097e 0x217402085ab10ca 0x260441c88631026 0x216c42a844b00f2) (w 0x216c3dd844b01f6 0x19fc42a88631072 0x1aba07dc0d70082 0x181451240ff81fa))) (q (q (w 0x19a083c0410a9e 0x25c06f86c1050a 0x1b144a188410692 0x1c7438f81510e12) (w 0x2f1c011892d0e2e 0x233415a844b06d6 0x20c442687cf17fa 0x107c2bc4067833a)) (q (w 0x1b144a1872f012e 0x1c7c26c84d3128e 0xe7c21c80fd0e3a 0x338c18686f7138e) (w 0x213c41a88c50fa2 0x1e0c3b88b68812f 0x1cbc39582190e7e 0x14ec2cf877d076e))))))) (q (q (q (q (q (q (w 0x1a2406f8acf02a2 0x26344a181a513de 0x1c6438f86d70f5e 0xdac3188bc70e2e) (w 0x67c0754097812e 0x25c63f8eb5019e 0x3fa033c19d00ce 0x1c240148097829e)) (q (w 0x33c35e836b0c2a 0x3c9c44b8717056a 0x207444a8069107e 0x10428685ab00ce) (w 0x1b7c420807680cf 0x26c18287110d5a 0x1bd203bc2ad0556 0x3f4075c26d0d5e))) (q (q (w 0x1dc35e892301ff 0xaac0118151029e 0x1f3c5fe88cd056a 0x6744608831109a) (w 0x39f44fa81828047 0x11bc4ac40778de2 0x1da425f8b85096e 0x1dc357804302a2)) (q (w 0x39407b80fd0ca2 0xab46708a99027e 0x1f4415a830d0556 0x16ac4278835118a) (w 0x354c4bf410f8002 0x12dc1eb846f1122 0x432884bb170a 0x7c4c48ef48227)))) (q (q (q (w 0x3e481480e50226 0x12743dc82ab055a 0xdac06b8041101e 0x1da00fc63101f6) (w 0xfac105828112ba 0x30ac4f9859d04b2 0xad4186813d1246 0x43c1b58631003e)) (q (w 0x19c01180410b56 0x7e06b80fb020e 0xc34067819f0d79 0x67400f8c7f1d6a) (w 0x3ec08380670046 0x54404b401f81ae 0x225c06786bd0c2a 0x7c40e883f1e4e))) (q (q (w 0x35c2d580670046 0x2c200fc10701f6 0x4f438c847d07d6 0x18c47b58c2b13e6) (w 0x22ec422899106d6 0x7c011c8b31172 0x10428680fb020e 0x3a54361401f81ae)) (q (w 0x21473387551ab2 0x1cf45b440678c0a 0x134c39588230ee2 0x250c33080df159e) (w 0x1c7c24c87af11be 0xe7c02e87170e36 0x2174020850d0b56 0x218c318885b10aa))))) (q (q (q (q (w 0x2054373908e812f 0x10c46c846f08d2 0x204c28681f302b6 0x9640844043829a) (w 0x30ac4f9813d09b2 0x25ec2bc40b18c62 0x1ec21d86b101f3 0x2b3c3ed8043034a)) (q (w 0x39407b80fd01da 0x237c4b386db0eca 0xf5412c824f0cbe 0xdbc409885d0122) (w 0x174058886506e2 0x19c4328631012e 0x218c41c898110b6 0x19fc2d5885d10aa))) (q (q (w 0x10e00f80d70082 0x21402ece951185 0x21144c48c1e812f 0x18342dc85b70266) (w 0x346c28484450ba6 0x25c2578e9514e2 0x12241b28527029a 0x30046ac86990c5e)) (q (w 0x25bc7338755078a 0x433f854f0c0a 0x11241e58442812f 0x1dc4357895d00fa) (w 0x1174202862d0462 0x19fc29785270a52 0x11243be40fb8002 0x23d42bc847f050e)))) (q (q (q (w 0x37c07d89630d16 0x1ebc4c689430692 0x5440a787090e6e 0x1c5c38c871f029a) (w 0xdac15a8bc71426 0xa2c07d868c820f 0xf5439c878b0f46 0xc14387870d0e12)) (q (w 0xdac15a82550136 0x3ee0a78151029a 0x248c35e828101fd 0xad40a8814f01f6) (w 0x8c423340fb820e 0x15e43b987410a76 0x1f421d80f70d62 0x6940d18ae100f6))) (q (q (w 0x1c3436f89430f16 0x143407d80550e22 0xad446688311182 0x2da207dc895109a) (w 0xedc26487710e7e 0x2b3c29d825b12ba 0x237c4a189ef01be 0x1c6c38f87af131a)) (q (w 0x18c442387170e32 0x10ec4a380f881ff 0x96c764407d80fa 0x394089813f1312) (w 0xd34567807d034e 0x1b8435d894311be 0x1a243d687ab0f52 0x9541ea828b0502)))))) (q (q (q (q (q (w 0x3fc6368bc7178a 0x1274427836b0c62 0x14342d58847101e 0x19fc134895e80fb) (w 0x286a07cc0011aa6 0x3e40a686f71456 0x39409f81891122 0x244450b8afb0466)) (q (w 0xe7c38b89650e12 0x3fe000830d056a 0x15e441b852f1d41 0x7cc03a843b00da) (w 0xf5c44880f880db 0x1b454c80e50976 0x1a5c25f8f5b0ca2 0x250c3c98acf0762))) (q (q (w 0x93c659870512ca 0xd9c1ea824d04b2 0x2442d5836506d2 0x231441a830d056a) (w 0x1da036c001029a 0x7412782810d5e 0x1c244888a170692 0x1b4138871712ca)) (q (w 0xad42d58151029e 0x1b64628835061a 0x69450d807b01d5 0x1c1438086df12aa) (w 0x3f41ea824f1966 0x2b241b4836701ee 0x231407f806d095e 0xc3415a8091106a)))) (q (q (q (w 0x1674358897a80db 0x53c10580fd09b2 0x30ac09e89f302a2 0x18c406789230d7a) (w 0xad4186806d06d6 0x10c04b80fb00fa 0x10406b801f0122 0x14f405b406d8b56)) (q (w 0x54407e86a709b2 0x1af43d78c2b13e6 0x1c5c15a836b019e 0x20fc7939019112e) (w 0x1b4447881d00d2 0x25c04885ab01f6 0x10406b801f0086 0x7c02180970046))) (q (q (w 0x7e020850d01ae 0x202011c0011359 0x1c1c1fc40438202 0x18a407282330f1e) (w 0xf5c2ca84bb0b9e 0x22442ec84ef16b6 0xad401188770c62 0x432888511076)) (q (w 0x350c2a588188047 0x18c4661826b1aa6 0x148c2348b6710ee 0x19fc3288023190a) (w 0x20ec15a88750082 0x2b2a011c00110a2 0x404572814d12ea 0x21c011813f0992))))) (q (q (q (q (w 0x19fc0ce886b1076 0x21a443788750082 0x2062011c001003e 0x277424f84b708de) (w 0x1b600086510ea6 0x4fc26481010125 0x21ac41d808700da 0x674011840d0822)) (q (w 0x21a443788750082 0x2dbc020401f803e 0x2146ac805c8047 0x218c4268549015e) (w 0x534755405d8002 0x113c36d845d15c2 0xdcc6bb87db0086 0x27a021c00110ca))) (q (q (w 0x40402188d300ce 0x150c09f88551072 0x19fc06b8b6f00ba 0x3aaa021c041003e) (w 0x300434c848902fe 0x19fc56a860516ce 0x225c220845480bb 0x38d415a86bd19c2)) (q (w 0x1741b980711fb2 0x2dbc09f85430086 0x406b8041003e 0x3f64268804a8087) (w 0x20ec08088750fba 0x17600083728097 0x21ac011813f0096 0x10c4348851003e)))) (q (q (q (w 0x6345bf811e803f 0x14462a40238a5e 0x10e00f819d121a 0x35645eb8e951c6d) (w 0x1dc20e84c28097 0xd2434486610502 0x18c41cc825913de 0x12c08f869706d6)) (q (w 0x263438b87930046 0x2bec380896512aa 0x10c02d8991056a 0xc94020867f0b56) (w 0x20a40038f2504de 0x7c0ce81d51166 0x2afc22c82ca8047 0x152400081c9033a))) (q (q (w 0x8c021c041003e 0x1d0c4a185748047 0x180434387a30f56 0x40417781670c3a) (w 0x176422b886b00b6 0x22442a988770c62 0x13240ce890d0a5e 0x21a4003832510de)) (q (w 0x3a5467b40678002 0x320a036cd5917ae 0xa540ca80c7007a 0x59c06985270dfe) (w 0x1c0e4806d05de 0x19c437890d18aa 0x7c0118875033a 0x10c00080410cfe))))))))) (q (q (q (q (q (q (q (q (w 0x8e3b38a54803f 0x194c1228e2f1dc5 0x1060a680ce807b 0x10e00f8a1d1669) (w 0x116c0b38d470425 0x12244a5861f165a 0x2d9c6008d590776 0x337c514854f0aa6)) (q (w 0x2874302833b0cf6 0x10e0218001003e 0x1002033c01f1ce5 0x4060806d8caa) (w 0x1dc513806880ef 0xc342648721027e 0x27bc4f987a50f5a 0x3e541b58c2f0c62))) (q (q (w 0xfdc01c407b9ce6 0x2a4163845b01b6 0xc0c18d87e10222 0x4fc00884c91856) (w 0x42a403b80050dd2 0x3e541b58f7d0182 0x2c2002c0011ce6 0x20b44258107061a)) (q (w 0x461b58613117a 0xad42d989651221 0x224c41f81810e2e 0x2dac002801100d2) (w 0x18c41b5807b0b5e 0x39cc7ca8c2f1efa 0x16021801f143a 0x1d444c68ba90249)))) (q (q (q (w 0xdac38b87190e12 0xe600f8c2e8023 0x10e00083730fd5 0x15fc34c854720cd) (w 0x1a613d86790c0a 0x122483f817f1659 0x13e46008b670b16 0x41c43f98a5f00d2)) (q (w 0x19e43028a291256 0x4002801f143a 0x11e023902080d3 0x1a600f80691f29) (w 0x374a03bc60113e1 0x55429f407d8636 0x197c1f5877d051a 0x1074384898d11be))) (q (q (w 0x1c6438d847d0b3e 0x2f144f989f10e2e 0x18c42b9807d18fa 0xe4033805d06d6) (w 0x160348005003e 0x16002801f1395 0x1a2201cc043116d 0x3df2033c5a10b3e)) (q (w 0x1a600281d5003e 0x73402f86130085 0x16002801f00d2 0x1a600083730fdd) (w 0x1600f80051395 0x2c2430387e909f5 0x226431d86e680fb 0x2063028679124a))))) (q (q (q (q (w 0x26fa042cde10139 0x13b43d040878002 0x435140919542 0x11a42718ada8127) (w 0x13b453540978002 0x22f401188ca813b 0x27e0008c4a8047 0x202054c00116e9)) (q (w 0x356a040c5d70c96 0xdac181862f00ee 0x1274427898b15e2 0x19d437c8d9080ef) (w 0x2892057c0010c9a 0x2a058c6051582 0x2e00088a314fa 0x15e128820900ad))) (q (q (w 0x34e2c690011309 0x34a06bc1fd1515 0xbc2069c001040a 0xad450b814f00ae) (w 0x10643958b8080af 0x15dc22f83e30042 0x239c02284a30af6 0xc0c0fe83aa81d7)) (q (w 0xf746408aec81ef 0x940178e93201e 0x20fc426866b1c8e 0x3aa012c19d04ae) (w 0x25c43b080cb04a2 0x1b6c36b88df0e06 0xad40808c0b1532 0x6c82e82f0805f)))) (q (q (q (w 0x405457240198032 0xa9c152814d0b7e 0x408086a31e92 0x19fc2d5802f00ea) (w 0xbe3358d7c8037 0x15cc09f80250036 0x404464857a8037 0x215441c88571552)) (q (w 0x4fc12b85730036 0x9610184f48037 0x3ae12b80711089 0xd3c16682830dc5) (w 0x1bbc35481510052 0x8240108251046a 0x25c402280cb0946 0x11944aa88df0e06))) (q (q (w 0x239c54c86d90db6 0x8615a81011816 0x336c22e85490a4d 0x54402b87050e92) (w 0x40415a8019029a 0x427c57040198002 0x6601081010032 0x1f1c3f383031e89)) (q (w 0x110403c8a391332 0x8400c888d1172 0x3e8444a40198202 0x2ff403c8f808043) (w 0x9401080f719c2 0x6425f802f01a6 0x6609f80eb056a 0x1b6c31288df14d9)))))) (q (q (q (q (q (w 0x40460588e71532 0x16fc3bd402f8622 0x1d403c82a70f76 0x946bb87db005e) (w 0x215441c885b0d46 0x19fc00d801910c6 0x409f85ab04ae 0xdb47bf86888033)) (q (w 0x1b641838955131a 0x1f8200dc1a71532 0x1e245b0402f8cd6 0x69c00d86d90ee6) (w 0x2ddc00c401b856a 0x7f442440198002 0x18c4457404595a2 0x4a02bc6291162))) (q (q (w 0x132433587e50622 0x95c7a48f4f02aa 0x291a009c1010ae6 0x1f9445880d38c62) (w 0x14bc02940eb915e 0x210c3ad851700fe 0x1fe2b98257107e 0x1fba07bcca301d5)) (q (w 0x1d5c4a187e1086a 0x5547a482eb01da 0x3de335825701ee 0x34441ac815501a9) (w 0x3dc33585731e9a 0x1fc009813f1e82 0x14a009c0010032 0x15cc0598a23116a)))) (q (q (q (w 0x18c4335851e80a7 0x14c7a088650a6a 0x1fc009886310b2 0x2aa009c0010032) (w 0x13e0aa82b5009e 0x2e00584eb1df5 0x684029c66b0fcd 0x95c422806b1172)) (q (w 0x1c2035c0130032 0x277a03fc06b04ae 0x7f403a8a75040e 0x29c45886310036) (w 0x2ac02788251152 0x1ac00c85ab0202 0x19a43e2404f80fe 0x2c318801b00f2))) (q (q (w 0x222c45780a71162 0x19442d588251152 0x5540058f488037 0x13c09f86510036) (w 0x2e00c806b00fe 0x2164827866b0fb5 0x6e31882571072 0x219400d8045027d)) (q (w 0x2c431885b014e 0x40fa005c0130032 0x15ec0aa876b1946 0x14bc71940139562) (w 0x40404c8fe1097e 0x2a00cc00108c6 0xa0c379400b9576 0x2f8c0248251059a))))) (q (q (q (q (w 0x6a450b89ab069e 0x1b8438386bb1366 0x36943a587450b36 0x40425f8103184a) (w 0x16c15a8007064a 0x2a6c760401b82aa 0x7240e587db12a2 0x9ac648817c8093)) (q (w 0x285c38089550692 0xea453a830306ca 0x4040e482b51bee 0x1c192825700b6) (w 0x54287404f8016 0x2c0ce804f10b6 0x6c4a4832e802b 0x3da422c87ba8037))) (q (q (w 0x72400a804f0092 0x374a005c0010016 0x3b400ac00b0cd6 0x8e404782a48093) (w 0xe145728e3b0be2 0x38f409f83a50996 0x3e540698c2f15b2 0x67451280b1002a)) (q (w 0x2dac024814d00c2 0x2c50e83e10cfe 0x3db41d2404f8002 0x1ae3268c431c7a) (w 0x2cca03cc38d1625 0x15ec03a876b0d76 0x132c6b084450026 0x1ac1d2813f1eda)))) (q (q (q (w 0x1f9403c80eb1c7a 0xad403082570cd6 0x4e0aa800b0092 0x38f47ca80d3185d) (w 0x13c00a8b7300f2 0x2c03080490026 0x40644d08f948027 0x2dac52580b1144a)) (q (w 0x3d146e94049943a 0x2b641d283650092 0xf6c01740498016 0x1e8c65983030092) (w 0xd3c38687090e06 0xa94153826b0466 0x1b7c09f81a500ea 0x3d24175810101da))) (q (q (w 0x4e009800b056a 0x4c12b800b18e5 0x1e944198c068027 0x4c0058f7c805f) (w 0x4c0e780148027 0x39ca009c00b1efa 0x4e00980158016 0x9412b8efb18e5)) (q (w 0x4c0a680d6804b 0x1247a48c728093 0x2c12b8015004a 0x140a012c0130cfe) (w 0x25401086630b62 0x8661788930fc2 0x12600083730025 0x3f4c61781550341))))))) (q (q (q (q (q (q (w 0x161c00081fd1272 0x9400580130092 0x647e94049802a 0x12409f80130016) (w 0x95c6398015004a 0x151485a40158016 0x1c0e480130cfe 0x40058257002a)) (q (w 0x39cc00d8fd28033 0x2c0e480130032 0x2e0008257002a 0x1d7a009c0012171) (w 0x2c4e1401599d2 0x347456282128033 0x26bc12b83e10756 0x38f41d5401b943a))) (q (q (w 0x6c32b802580c2 0x6433f86a304ae 0x347c109401b8002 0x3ff433b83ab1a3a) (w 0x1692024c2570032 0x941d48c2f06ca 0x39cc7ca8fd30b5e 0x12409f8a1d166a)) (q (w 0xc0200dc01b1efa 0x12600081c119ca 0x34a027c001118d 0x20340f687d31c8e) (w 0x2c12b87f71016 0xa841d083a880d7 0x361c264801480eb 0x5d42088cd0802b)))) (q (q (q (w 0x26000867f0012 0x352c40a83010dd5 0x18c401780490a5e 0x4432886310ae) (w 0xbc411980748093 0x15dc3b587070d76 0x39406385270a5e 0x5467581710382)) (q (w 0x2b1400082b5027e 0x2edc03580090092 0x6c5af867f1266 0x29fc7ab40158002) (w 0x38ec46e86b91902 0x200c59e83ab14ea 0x6c005867f002a 0x34c476d40158002))) (q (q (w 0x3cbc02b40498002 0x19ac2c24057856a 0xbdc4058a07005e 0x33aa035c00b101a) (w 0x1944024869b1dfa 0x5400d8b5f00d6 0x19ac1a040498002 0x1e3c02b85950b9a)) (q (w 0xea418183650952 0x4fc05983ab14ea 0x2d7c00a82570092 0xbcc55240498036) (w 0x192c6a085d71766 0x413c77e813e80d7 0x19ac34d87e71056 0x22ec45c8631153a))))) (q (q (q (q (w 0x1ac0248803114e 0x6c005801516be 0x11bc49b40158002 0x4806401b8002) (w 0x11745a88a208093 0x1cb420885230a52 0x6b200dc0010036 0x34741d540758002)) (q (w 0x29d40db407984ae 0x2ec5f2407f80f2 0x2c3fa800104ae 0x30c3fa408f84ae) (w 0x25600082570016 0x7144a880bd0539 0x317c4fd87d90382 0xc0c1b2813f09b6))) (q (q (w 0xeac1d4831d005e 0x2a744268c690d46 0x184c425806b0176 0x127400587f5107e) (w 0x412b88430a6a 0x213c12b8845012a 0x5612b8015011e 0xfa00dc0490035)) (q (w 0xe1c589402f8622 0x4e44e18e9519ea 0x179c475403f8016 0x202c50385850622) (w 0x7e43d98abb0fa6 0x6401f801503ea 0x24fc22d403f8016 0x12633c8a711446)))) (q (q (q (w 0xfe00a81e3007d 0xba041c08303d1 0x1fbc466889701ea 0x23e0f18014805f) (w 0x162a04ac0010975 0x42c640998002 0x2c6000852c8157 0x71a059c0010a45)) (q (w 0x425b40bd8002 0x31e00081c08187 0x38a069c0010a4d 0x448940d78002) (w 0x3ae0008a4081c7 0x339a076c00116b9 0x452e40f78002 0x3ee0008b9281f3))) (q (q (w 0x2c0a07ec0011b91 0x41f840ff8002 0x4260008e808207 0x302087c0011dcd) (w 0x460e40c18002 0x44e0008c4c8223 0x34ba08ac0011b9d 0x47e641198002)) (q (w 0x48e0008e7a823f 0x2742093c0011f05 0x44ca412d8002 0x4ce0008ca68263) (w 0x336209bc001147d 0x4627413b8002 0x50600084f2827b 0x3da20a1c00115a5)))))) (q (q (q (q (q (w 0x449c41458002 0x53e00090a88293 0x1920a8c0010c79 0x43ba40658002) (w 0x55e00081fe82a7 0x23920adc0010f7d 0x455f41618002 0x5a6000834a82cf)) (q (w 0x197a000c00119c9 0xad43188cb307da 0xfc0f1880282d7 0x187a00ac00b002a) (w 0x7c452f87f3089a 0x325a01fc6050032 0x2acc04990750922 0xa9c4ec85ef011a))) (q (q (w 0x114c3c3825d0c36 0x3ff40a283ab04ca 0x7c4009807900fe 0xc920bac01902db) (w 0x195c0494179800e 0x9741c28a5082f7 0x273c04483a90756 0x195c056406180c2)) (q (w 0x5f600a800704ae 0x1c12b867f02f5 0x724030417b802a 0x35a030c019002a) (w 0x116c6aa90751fe2 0xa9c15b8073011a 0xeac4a8825d0d72 0x343c7fe807900fe)))) (q (q (q (w 0x7240bd806104ae 0x660be8019002a 0x6400a81c90049 0xd40f687d28033) (w 0x9600a800b1006 0x273c53a8e771509 0x205201aca7f0112 0x8b407b81310276)) (q (w 0x7245af40618392 0x361c09a4073802a 0xea4674830306ca 0x13c54e8ceb0756) (w 0x22ec3188061000e 0xd408588b900e6 0x540e48019004a 0x229c827805280c3))) (q (q (w 0x1cc45d863100c2 0xd40bc810b1172 0x5401281c90032 0x9608280c6802b) (w 0x5600c8abb0029 0x2c3fa805b011d 0x34e200ac257002a 0xe1c3f989b10d1e)) (q (w 0x3a5467a90711ab2 0x1a1409c803f0cf2 0x2aa00cc0150016 0x12a4403879d052e) (w 0x514181836508a6 0x1fdc00a83ab0752 0x6450381fd0016 0x66005880b002a))))) (q (q (q (q (w 0xd600c816d0029 0x320201fc05d0029 0xfc1a0804507ba 0xeac53a814508a6) (w 0x540f88257153a 0x6600c8035007f 0x5400c8abb02e9 0x2c0b687f48033)) (q (w 0xd612b8019002a 0xd4005803f0fe9 0x7c4035801904ae 0x95c00580190fea) (w 0x270a005c035002a 0x5e200ac00b000a 0x200417b89f30b4a 0x272a00cc80d06d6))) (q (q (w 0x1c41040358016 0xb9c33c80930cae 0x116617803f806a 0x1bf2029c3c31961) (w 0x574012406197da 0x235407b805300d7 0x3e52039c1c903b6 0x7405b4079808a)) (q (w 0x1a9c29e84d9105a 0x1af40b58cb30052 0xad403d80cf18fa 0x1c244b2830d0016) (w 0x1c6c46f87170f5e 0x3dac38c898d00ce 0x3c3e6401d86d6 0x7403c40678896)))) (q (q (q (w 0x7602280351ce6 0x25943d788df02d5 0x22ec7b587170e36 0xc3400e885b116e) (w 0x1ca00ec045006a 0x7401a80799ffa 0x20aa00ec00b002a 0x1fe0e480f700d6)) (q (w 0x76617801d1ef9 0x7940a3805d0a0d 0x41440c408f9b72 0xaa055c0f702d2) (w 0x7940a3805d20de 0x344364877681af 0x18dc31c80b90baa 0xf24176812f04a6))) (q (q (w 0x2cc453686630942 0x1fac15c850301ea 0xb9c01580210c26 0x1d0c46f86cf028e) (w 0x3dac38b871b12ca 0xc340f2805d1f2a 0x5402280351ce6 0x195c5d14021803a)) (q (w 0x1f82022c0070cfe 0x18c482780b980ba 0x3467ca86131fa6 0x2714318876f0071) (w 0x1142b980d11196 0x8401f82e702f2 0x76617801d002a 0x3dfa010c30b0b1d)))))))) (q (q (q (q (w 0x2cba01cc77d0e12 0x49201fc689191e 0x2202022c90112ae 0x1c244a187170f46) (w 0x3d402640d18e22 0xb9c01587db0a16 0x288c3db404d90b6 0xf12082cb6b0c0a)) (q (w 0x19343f48a6b012e 0x1bcc143803e812f 0xfe014834904d6 0x1c0c6058eb90195) (w 0x32e388870d0dbe 0x29444f87ad007d 0x2dac173888f0fc2 0xc0c1b582b5143a))) (q (q (w 0xfe35e83050612 0x184c45e809b020d 0x32c1a4820b007e 0x40435e85a306d6) (w 0x3e545b580970056 0xb9c50e82b5020a 0x39cc7be89cb1386 0x2c073801d0016)) (q (w 0xf6c38980d0812f 0x3e540aa8045024a 0x3df44e18fd30b5e 0x196473982b5006a) (w 0x287404b8b35003a 0x4da04bc00b01ce 0x3944f4409b83ce 0x28740828f95007e)))) (q (q (q (w 0x4ac00589cb003a 0x27a4072803a807f 0x289435986010d1a 0x2f1475e82ab060a) (w 0x250c38b87a3178e 0xfc38887090e92 0xac5b5809b0f82 0xdac7be82e715b2)) (q (w 0x272c50e81051f2a 0x39cc005801d012e 0x1af201dc81d111e 0x1f8201fc30b01ea) (w 0x4147ca803f0076 0x39cc00589cb143a 0xb9c00e8ad90056 0x4cc470874e8077))) (q (q (w 0x2967fe89ab029a 0x3af401182ab1e55 0x1c5c06f8bc7178a 0x29438887091286) (w 0x22f43f5809b0f9a 0xfc01d8613105a 0x272c0828f9506d6 0x2b640158e731efa)) (w 0x287400e82e70016 0x23812e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,87971601760391),(1,15100993671),(2,136352328269855),(3,1761313),(4,120410885841035),(5,1581242),(6,98967590600851),(7,14429708433),(8,794795287732159825144460042271),(9,15100805265),(10,136354878406814),(11,309514329630174497402702463008),(12,343041848662144468038287224210327391887390),(13,4125978184973532871411991826860400102512934942),(14,136354878406711),(15,1117019714067316767),(16,19647073935783407774810137),(17,8486511200631930675232),(18,720663361889706131),(19,1040437077709955105),(20,1414163272303001611),(21,14362787926),(23,41875712281177807832963433290476740640),(24,1040455773099319455),(25,14429937823),(26,15436562496),(27,51509653890049997393332488773183012898),(28,1022571418777703923253017796658),(30,8523233532751855566982),(31,37782141889192402234900505),(32,46850487741056600907374624),(33,126458937524248),(34,2535526531840143661293822783258655),(35,3689583028863454478351),(36,139103389352080),(37,9335178528212502937696),(38,5111721883152174010411797308694560),(39,120407261962379),(40,127005875183761),(41,67706930164296152614223905),(42,777502516148304386026660913178),(43,916151800548384024223971500087),(45,12214255649),(46,1843353),(47,105558351028255),(48,12987570743930547527712),(49,1967611635298177712997310776205334),(50,8080439604742458556555),(51,69521167443921295007948879),(52,138553565610008),(53,87971601784979),(54,118209983733895),(56,15100985398),(57,67706930164291751815684129),(58,118208238706823),(59,623997043955318122139366113312),(60,8265006123568018759713),(61,5111781307900025510739402482524192),(62,76171514154725019018199184),(63,8264857501484532367393),(64,139104932913297),(65,1035951073960067161),(66,8523233532200959066256),(67,16980582583),(69,76469022639588129984929824),(71,139104865755295),(72,1135044010798981335),(73,2048246),(74,1108004270018969750),(75,1035951072081068087),(76,123709823844560),(77,10671562897),(78,1135044011805565129),(79,16779255991),(83,1139547060670570714),(84,2015451),(85,7084270387666290294848),(86,2072822),(87,9187514495383337795768),(88,1126020317460381850),(89,1126020867820241098),(91,2028471242300489109506482273075206),(92,15100133400),(93,135801901146166),(94,87421510402190),(95,9335043387784330199070),(96,1035928528602734689),(97,1108004270019068054),(99,87971601793174),(100,136904701583513),(103,37783396267789414484410394),(104,52343403263126653600875749773700194336),(105,1126020867820241050),(106,37782510941178460310331418),(107,8301899624363982323735),(108,8486511185786644848673),(110,16980435159),(112,127005875413142),(113,16779256039),(117,990912328639144083),(118,2015419),(123,87971601784967),(124,9076834030390988685446),(125,9076626847212588228755),(126,100616052662419),(127,74961702814824861019668632),(129,614092616688564651548300476566),(130,139104932872411),(132,10671497355),(135,824246703410520199),(136,74357424390476526972452998),(137,1117019163707097185),(138,824246703410593945),(140,100615985455249),(141,1017933924859830439),(143,100615985512601),(145,87971601793169),(146,94905288935630121780789279),(147,16711639223),(148,616563963000154922866363801745),(150,972895731307700371),(154,36574286084317389668155447),(156,2072749),(157,10738720907),(158,824246703410585742),(159,14362820694),(160,136904298954912),(161,8301755495981364944926),(163,15101255840),(164,16711950496),(165,864784047791677473),(167,100616522113121),(168,10671562891),(169,10671538315),(171,100615985438784),(173,716154813990183054),(176,10671571089),(179,864777999537676319),(188,704545),(198,1139533865859399713),(213,623991603198879133623030046752),(215,127005002817671),(265,94018043199622),(266,74962477438437426713411718),(271,92918531571846),(279,139104999768245),(280,23757373539),(287,27505276271257128777539606),(305,12550848685),(307,136904701305013),(311,8265006138415519318049),(314,1135044010799022294),(328,931005870987166365753912754266),(383,8043645209524696244251),(393,11806208973589042167833),(394,9187514500331140153544),(396,1108001519159402643),(426,120409208348827),(449,1670888794243072032),(457,1040451924875534483),(458,11806749441829015871520),(482,14228750536),(517,3579060206902305873945),(540,623959260079304414858322509841),(585,27506087995559712257204246),(589,436943330768311068062866956005191537016864),(596,1950091627960139831),(614,98968060395688),(637,9298280536465456431248),(649,9298127374490807648380),(651,29319845736435318991872026),(702,7932852140254388469906),(706,9150296712870456139806),(708,37782510945688660766023759),(721,4611978784842451247129),(727,1135033564565086301),(744,37783396384898398025883670),(802,9261387039519393898649),(804,1135044010798940371),(818,12617998490),(851,1666400589724663858),(856,1841990940500246534),(862,37781330205429911982964758),(883,14228791441),(884,11141259399),(892,9187586552977107288248),(899,3547447),(900,3383611),(905,135797739798606),(912,3547457),(916,1445688469694644279),(919,1837523629186318408),(920,12282314921),(931,29319845736440270485192726),(932,3514711),(935,1035908187906162790),(943,1116972981198831736),(960,864778000075456545),(964,3416435),(972,1126023616598900895),(976,1135044010798981336),(983,3383667),(1002,8043645190834743615543),(1003,684627416971264024),(1007,16510574751),(1012,136903762043084),(1032,9298280537012527620276),(1036,864771402066083904),(1039,80273610948686),(1045,1008886590141939808),(1054,136901681406121),(1067,9150593984536695742522),(1077,15503646784),(1091,55915217504139753480732694),(1103,136903761952921),(1109,136904768757977),(1121,1116991675178483832),(1129,11807055684404653776928),(1141,36574286124865180886564896),(1144,76171514154707425087144116),(1155,69521204589664903401562266),(1158,1008911880251637793),(1159,309514329630138468605683499040),(1162,1900749),(1171,127558852821175),(1172,1121523864993988761),(1175,1715924790516776992),(1181,9297875165764312416380),(1185,3514721),(1186,2892097),(1190,309517654397557380915957006361),(1194,3416379),(1196,1134987379708313724),(1197,837756952268292154),(1202,3383607),(1206,1544767111539646486),(1216,9150449853955188408377),(1221,136904701575352),(1222,3416445),(1230,8080642278820653785222),(1235,2398346977999235506208),(1245,135255433986217),(1249,15436333086),(1253,15436611648),(1259,4237577169921693101025309759306218522854637574),(1264,126453636219014),(1269,118208171557017),(1272,37783211994006760236449824),(1273,37783211921949166198521888),(1283,1135043456143368222),(1286,136905574113505),(1287,135797739929686),(1291,1396148323836420118),(1292,1116976274834137143),(1294,1884387),(1296,137454121345163),(1303,1532046),(1307,7084369466306188484638),(1309,14942272559708702466054),(1310,16577749175),(1333,1135044011805573321),(1336,2072784),(1340,9298280544712330510548),(1354,1108012515953549478),(1359,16711999696),(1360,1135044010798981320),(1362,1121523312889266344),(1372,29319845736440270149648410),(1382,127008761110697),(1386,139103322202272),(1397,616563963369103337681707253912),(1400,136905574113496),(1404,9187514500331140169928),(1413,4543789635498434097596882393235481),(1416,11141374091),(1418,11409776786),(1421,139103389302988),(1434,16980394202),(1435,544759510679549846362470342795),(1436,111830250545357214578073655),(1444,4612122917624928198735),(1476,9224214310052061986962),(1488,139102852350153),(1491,616563959642325039907743432736),(1493,9076635854412245549202),(1495,1040433780786192519),(1503,9298280544712330551512),(1506,11806479192865622130720),(1507,11806479192865622065184),(1527,616563959642325039907743424544),(1553,1121523315305160857),(1559,16644882552),(1568,871585959134110364018242494496),(1576,1121523865061097655),(1578,1008911880251703329),(1579,6862837367098044964922),(1584,12550815898),(1586,1121531562716274869),(1588,1116992771535577142),(1592,1126002723327918234),(1593,15436529718),(1598,37783396371375504717447200),(1603,16711999693),(1607,128108541165738),(1608,15503540393),(1622,1035948325248360595),(1623,1126002723394896011),(1624,80273879416966),(1627,309514329630169990502728065046),(1637,309514329630048393312789061646),(1642,136904701657257),(1649,1134986279256858705),(1656,136904701427881),(1659,864790096045736000),(1673,127008761372807),(1676,1107987775196676231),(1679,118208238706835),(1681,87420973473808),(1683,118208171556999),(1686,124259445203082),(1692,16980541628),(1695,711652313672458273),(1706,123159598211216),(1708,16980345013),(1709,16712040679),(1717,9298140900131283918875),(1722,14020088509750865256508),(1743,309512515282083774287235506198),(1768,9076626847212521013386),(1769,15436283928),(1777,1417382),(1782,124806650757288),(1789,1116980129165262968),(1790,36574286124867380379582496),(1793,12618117932005862875158),(1794,103372308143979641864503318),(1796,116010692018355),(1802,120409073991835),(1841,11409809553),(1849,15436562490),(1855,16779067531),(1865,15503794321),(1866,16980435113),(1867,123707340349587),(1873,16980582631),(1876,12282085511),(1879,1121523314298642585),(1893,86871284777103),(1905,9076626847211648532614),(1911,8043744286519219970071),(1944,13651612981694099316791),(1951,137454389682315),(1953,824252750724522122),(1960,9150422813660022513722),(1965,9298275989428407902297),(1967,118208171548817),(1973,96718677800160054364004384),(1976,27506309415035391927640086),(1982,15436873824),(1992,842273747645841542),(1994,16913318012),(2003,1187979),(2005,1008911879848984609),(2009,9076748446053338235030),(2014,1013430876934234265),(2025,15436824666),(2028,1116998272919207993),(2030,12765561280206010277919),(2032,27808651527885493341773846),(2046,1302667),(2055,15503335559),(2073,9150296712868308394014),(2076,16711999661),(2087,4464634533428104454169),(2103,7084369463005371957271),(2106,94018915754118),(2114,15503679671),(2120,7038605254280348607563309261258778),(2139,5866762756954025672728),(2145,1008911879848075288)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2451688 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x77c07b806b103d 0x1cbc01486b08077 0x3a4078841b01a2 0x253438983e509aa) (w 0xfc00b86bd121e 0x207401d87e10616 0xdac15a8659111e 0x3dc035874e802f)) (q (w 0x19c015403b83be 0x1fac185803f121e 0x3e5400b86130076 0x3df44e58fd30b5e) (w 0x2c0118b351ce6 0x25c7fe8a1d003a 0x1e44e5401785ce 0x2c04b80171efa))) (q (q (w 0x8e0828b34802f 0x113437c8303134d 0x13a404e831515f2 0xee50e80230c9a) (w 0x10e02186130171 0xdac01d802b007e 0xd473980231f2a 0x287400b801d05ce)) (q (w 0xee07280c68047 0x5c01181c90291 0x77c0554017803a 0x1e62011c151003b) (w 0x380a033c67f03ca 0x281c00c407992da 0x251403040199016 0x14bc00d40618056)))) (q (q (q (w 0x27cc25f85850f5e 0xdac63e867f0e2e 0x203450380191ed6 0x202c51b8651015a) (w 0x200c15a87f905ce 0x31f4045880c8033 0x64015401b8992 0xb9c4058a370036)) (q (w 0x2fa00cc8030ff2 0x4d200dc139031a 0x6c4068a0706d6 0x640bc814b0992) (w 0xb9c4058a371006 0x3a5405f40198ff2 0xe200dc1390aba 0x1c5c23e84dd083a))) (q (q (w 0xdac63e89f113e6 0x6c4068a071ed6 0xad4405805d0fa6 0x116474980fe8037) (w 0x17400381c91a7e 0x1fdc3fc80190036 0x7c173880b146e 0x18200cc00b002e)) (q (w 0xb9c30288d301ba 0x27ac07b895a8037 0x112c42a401f83be 0x1eec00f8f5111d6) (w 0x2604431885b001e 0x315a00fc00b05ce 0x21640b1885502c2 0x215c6fe88eb0a6a))))) (q (q (q (q (w 0x218c42d801f0056 0x18c400582e71302 0x218c428801b10ca 0x7e005801710b6) (w 0x14bc69c862f1bf9 0x33dc0158d59071e 0xb9c09c8e9501ba 0x285c00e906e8073)) (q (w 0x1e7443687070012 0x13246fe86610a6a 0x6ac43b802b0c62 0x3f62004c2e70072) (w 0x21d417380090046 0x7c005801710de 0x3cc458d40098032 0x154c2b087af114e))) (q (q (w 0x6c02587170056 0xb9c33c88d301ba 0x347c02089588037 0x77c0a889eb00ea) (w 0x13c13d8064803b 0x8e0b189591276 0x136c07281530fad 0x349c0118c7d0d7a)) (q (w 0x74186839302c6 0xab438380368047 0x310421c876b0556 0x3d6c3e888c5106a) (w 0xdc31a88ea806f 0xc342d58f5b19c6 0x1c7c4a18c40806f 0xad401180371ed6)))) (q (q (q (w 0x2dc3534023803a 0x1c243d7841d0052 0x27c44f984dd01e2 0x33c63e86bd0e2e) (w 0x22ec7b5863106d6 0x8c3f388291166 0xc3415a800f003a 0x3dc0358958803b)) (q (w 0x31f401781df02a2 0x31f2011c30d0992 0x8c45d8f6b0936 0xb9c00d801d0056) (w 0x7c00b830d056a 0x3cc200dc0090032 0x22bc58d84450706 0x14bc2a985611742))) (q (q (w 0x230c5078d59045e 0x19e409c8e95015a 0x1ca45e2401d8b56 0x1d7a011c8cd06d6) (w 0x54407b8dfb004a 0x740118a1903be 0x7c004801b1172 0x21ba004c019002e)) (q (w 0x403c83a401b804e 0x1fc7d58e630246 0x72409d801b00e6 0x6400b800b0012) (w 0x18c482788588013 0x21943ed80670056 0x794047805d028e 0x218c004801905ce)))))) (q (q (q (q (q (w 0x1f742e8886c8037 0x3f6443a80d710ee 0x22c407a8078803b 0x53401d401f80d2) (w 0x79400f80cf0d7a 0x233401f87ec8047 0x19c015801d0046 0x23c02e81471fb2)) (q (w 0x2c00d82e703ca 0x29a00ec0090032 0x485b402395aa 0x4ec07280f5018e) (w 0x18c459c8290804b 0x7e1738fd9003e 0x22bc3b883d11475 0x1541078231112a))) (q (q (w 0x1e4c7028057003e 0x25943a489550f12 0x9450b87050e02 0xb9c02e8fd900ce) (w 0x1c0bc801b0046 0x64004801d0392 0x2600580170b56 0x660048ea3002d)) (q (w 0x5c33f80e30011 0x2bc416f8dec8037 0x1f6c25f8c231316 0x9bc205810100c6) (w 0x214442d88550fee 0x7600480170016 0x12540cc80a30329 0xf1457884fb153e)))) (q (q (q (w 0x192c04e80910fd2 0x14d45d38365190e 0xac00e8274803f 0x1fdc28b814d003e) (w 0x2144004801705ce 0x216c29a88550016 0x6c42c801910ca 0x344c2f981ae803b)) (q (w 0x219442d801f12b6 0x192c049800b10a2 0x26c25f84fa803f 0x7c015804d1692) (w 0x219442c8855003a 0x6c00c82e710b6 0x35200ec0170012 0x21dc436886905fe))) (q (q (w 0x7e00587f910de 0x192c27d812914f1 0x1fbc06480238bae 0x5c4068d6b0042) (w 0x6c00f801d056a 0x18a010c0090032 0x12fc278802b1dde 0x222c2d187e50046)) (q (w 0x8e1738801114e 0x24a2012c53517dd 0x1f9c0158717072a 0x4942d180450e12) (w 0x8401180251006 0x6c00c82e7003e 0xad400480170bae 0x17a46ad401f803a))))) (q (q (q (q (w 0x6ac011c2750043 0x144a013c64b0126 0x192427d80c31f4e 0x321c3f440298c96) (w 0x192c04980230052 0x5c0048019003e 0x1f54254876a8053 0x111425f84f10af6)) (q (w 0x8c007807d09f6 0xdac3258093004a 0x3d7c27884fa801f 0x1f9c18589a6804b) (w 0x3c011836b004a 0x7c04980270052 0x5c325800b003a 0x3e004801b0032))) (q (q (w 0x9d400dc0210125 0x64325800f000e 0x2481c8009002e 0x3b2c10f4007802e) (w 0x2cc14f802d166e 0x33c42f485ed0bd6 0x356c5528cd504ba 0x116400588f12072)) (q (w 0xb7c53c84950132 0x2efc3248a0d1316 0x1c455864b0032 0x3e00b80090bae) (w 0x3c7de801b15d5 0x175c4558bbf14f2 0x5c32582e70016 0x1e00480070032)))) (q (q (q (w 0xf12004c1e50291 0x193c04e87e9025a 0x3eac084882a801f 0x32b44ce857c802f) (w 0x2eac12281110242 0x6632a806d0242 0x47468c401b995a 0x608e8000803b)) (q (w 0x79474b813b042a 0x3ec02c8ee2803f 0x193c1968115027a 0x55c0ed80168043) (w 0x43c01090c30232 0xcb46e840178392 0x3eac07e811f02be 0x193c0e4800b002e))) (q (q (w 0x1ba200bc00700b6 0x1443fa4023829e 0x54003800b000a 0x31f4056880c804b) (w 0x202c00988030b0a 0x194c3fc90330fee 0x1c00580050fea 0x2032012c025002a)) (q (w 0xa9c63e80a114e2 0x1c3fa880b048a 0x143fc90330fee 0x200c2c280150016) (w 0x1401281f303f6 0x1fd412280850016 0x54003800b000a 0x8e01180c0802b))))))) (q (q (q (q (q (q (w 0x8c40182010285 0x9602e890c8047 0x143fa880b0046 0x8e00a80070016) (w 0x2c62a80130f01 0x14401240278392 0x143fa80270046 0x1600a80070016)) (q (w 0x3f7200ac00718e5 0x118c0aa80e52122 0x16bc09f8cb706d6 0x2a43228f951fa6) (w 0x54327809f010e 0x10c01a8e731efa 0x11a011c12b000a 0x2f1c1a6888f062e))) (q (q (w 0x34428b8313178a 0x16bc66581550022 0x3e54054836b1fa6 0x3df400a80870c9e) (w 0x1401a8e731ba6 0x39444340118046 0x113404a8155015e 0xdac18a83df1fa6)) (q (w 0x21c7ca8a6b0152 0x193473980150006 0xd4008800509d2 0x17ec30b8098804b) (w 0xc0c202852f18a2 0x9ac2498fe1097e 0x8fc2318f711b3e 0x3e54054836b1fa6)))) (q (q (q (w 0x21c077864f143a 0x4fc7398dd3002a 0x440118005004a 0x37b2008c9c3006a) (w 0x99c122883d1bc6 0x1c41c8023924e 0x21ac41d40258bae 0x1da013c0070016)) (q (w 0x940138ea30046 0x14011c5d7000e 0x4c06c40118022 0x4402f81670392) (w 0x66a009c9c30016 0x227c63280db00de 0x3abc4c588111542 0x7240058c55065a))) (q (q (w 0x1c008805b0c9e 0x1400980810bae 0x50445587a0804b 0x440e48081004a) (w 0x4e00980050bae 0x72400581491219 0x1600280110026 0x3e9c7a1815b0425)) (q (w 0xa9c00a82431cc6 0x582008c0050112 0x3044154013a0ea 0x3dc07e8dfb004b) (w 0x4340a981df023e 0x18c45854029802a 0x30bc7ca8dd306d6 0x6c00589cb1ce6))))) (q (q (q (q (w 0x1ea00dc029002a 0x6c4e58f7d0b5e 0x4450e800b0092 0x2ec3ef4011800a) (w 0x17d4398401b800e 0x3ecc0188ded0162 0x45c1c9817101c2 0x19fc6f18b11042a)) (q (w 0x9140028baf0ca6 0x6e00880050036 0x14731900f0025 0x14d44978d748027) (w 0x213a014cc6906d6 0x24c22580290cf2 0x20fc05d87b91086 0xa60038839108a))) (q (q (w 0x355454a810307b9 0xca456685ed0c46 0x3439889bb0bb6 0x85408b80e11f66) (w 0x194c6f18b11007a 0xa41228005175e 0x14013801b0026 0x9c4e5400d8022)) (q (w 0x4ec4f040118016 0x140f280fd0002 0x28f40184013801a 0x7940a3801f0026) (w 0x34002800700e2 0x1740eb87d6801b 0x32c402988191a46 0x400580fd0276)))) (q (q (q (w 0x724002800700b6 0x77c0104001801a 0xc643368914800f 0x3e40ae800f120e) (w 0x21c0908019013a 0x8c00a864f003a 0x140008009002e 0x1c844c689d68017)) (q (w 0x223c05a815901e6 0x1d1c3b58763103a 0x118c2bb85891572 0x374c005813f0106) (w 0x3e547e9800706d6 0x21c3ef801d0b5e 0x4473980150c9e 0x2400b80231efa))) (q (q (w 0x1a04000c001000a 0x1e13c8000800b 0x2004c1770001 0x5bc000400b82e6) (w 0x3e0b28000801b 0x2008c35d0001 0x1a0c000401386c6 0x5e0758000802b)) (q (w 0x200cc0ed0001 0x34b4000401b995e 0x7e70a8000803b 0x2010c1270001) (w 0x318400040238cca 0xa61aa8000804f 0x2015cb890001 0x31c4000402da10a)))))) (q (q (q (q (w 0xc60198000805f 0x2019c11b0001 0x28bc00040359f22 0x61318000806f) (w 0x5400880290025 0x18842a686e68023 0xac76580cd002e 0x4400f8015006e)) (q (w 0xca008c007191e 0x4400382a1143a 0x4e012875e8023 0x5e0028a210039) (w 0x6c00e4025943a 0x5e0028a1d002e 0x4450e8e7f0039 0x195c00c4011800a))) (q (q (w 0x2f200cc0110062 0x6e089811d011a 0x34009808d1d51 0x447be801b0016) (w 0x62c063400b8032 0xac70480c501a6 0x1c0138023005e 0x5c0088009002a)) (q (w 0x2e00580210013 0xd2006c007003d 0x1401b80271e7e 0xe004800b0006) (w 0xe0018025001a 0x9c01780010999 0x1c0018c91000a 0x40078b148003)))) (w 0x1802d000e 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z886 := (m.upC 17 0 [16, 21] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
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
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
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
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h55 h57 h59 h61 h78 h87 h88 h95 h97 h103 h117 h120 h128
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u18 := Z883
  have u82 := Z884
  have u23 := (R u87 Z1129 87)
  have u34 := Z1712
  have u98 := Z1713
  have u53 := (R u117 Z2700 117)
  have u119 := (R u55 Z2806 55)
  have u56 := (R u120 Z2859 120)
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2451688 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3971,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z821,(R u98 Z1841 98),Z2753⟩,⟨⟨Z328,Z4087,Z328,Z328⟩,(R u18 Z1077 18),(R u34 Z2135 34),(R u127 (R u117 Z3165 117) 127)⟩,⟨Z531,(R Z1393 u95 95),Z2270,Z3574⟩,⟨(R u78 Z701 78),Z1535,Z2463,Z3823⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3995,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z902 82),(R u98 Z1932 98),(R (R u120 (R (R Z2910 u88 88) u119 119) 120) u128 128)⟩,⟨⟨Z388,Z4118,Z388,Z388⟩,(R (R (R (R u87 Z1177 87) u88 88) u95 95) u119 119),(R (R Z2193 u47 47) u59 59),(R u127 Z3258 127)⟩,⟨Z557,Z1424,Z2317,Z3619⟩,⟨(R Z745 u31 31),Z1644,(R u34 (R u18 Z2561 18) 34),Z3868⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4039,(R Z191 u66 66),(R Z191 u66 66)⟩,Z953,(R u55 Z1977 55),Z3010⟩,⟨⟨(R u65 Z441 65),Z4149,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1273,Z2224,Z3372⟩,⟨Z612,Z1444,(R Z2355 u14 14),Z3706⟩,⟨(R Z773 u95 95),(R u98 Z1740 98),Z2630,(R Z3906 u103 103)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4059,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1000 82),(R u57 Z2070 57),(R (R Z3094 u59 59) u64 64)⟩,⟨(R u78 Z504 78),(R u82 Z1331 82),Z2250,Z3467⟩,⟨(R u78 Z647 78),(R Z1497 u95 95),(R u78 Z2375 78),Z3758⟩,⟨(R u78 Z805 78),Z1799,(R u120 Z2690 120),(R Z3928 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3975,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 (R u1 Z833 1) 18),Z1867,(R u120 (R u117 Z2783 117) 120)⟩,⟨⟨(R u87 Z334 87),(R Z4103 u103 103),(R u87 Z334 87),(R u87 Z334 87)⟩,(R u18 Z1087 18),(R u98 Z2151 98),(R (R Z3199 u61 61) u64 64)⟩,⟨Z542,Z1399,Z2274,Z3589⟩,⟨(R u78 Z712 78),(R u78 Z1540 78),Z2479,Z3835⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3999,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z909 82),(R u98 Z1943 98),(R (R (R u57 Z2934 57) u59 59) u61 61)⟩,⟨⟨(R Z403 u88 88),Z4125,(R Z403 u88 88),(R Z403 u88 88)⟩,(R (R (R u87 Z1181 87) u95 95) u119 119),Z2199,Z3319⟩,⟨Z564,Z1428,Z2326,Z3635⟩,⟨(R (R Z750 u31 31) u47 47),(R (R (R Z1656 u88 88) u95 95) u128 128),(R u98 (R u82 Z2587 82) 98),Z3876⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4043,(R u1 Z207 1),(R u1 Z207 1)⟩,Z963,Z2016,(R Z3016 u121 121)⟩,⟨⟨(R u65 Z449 65),Z4156,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1288,Z2229,Z3413⟩,⟨Z616,(R (R Z1469 u31 31) u61 61),(R u78 Z2359 78),Z3722⟩,⟨Z777,Z1751,(R Z2641 u119 119),Z3910⟩⟩,⟨⟨⟨(R u78 Z275 78),(R Z4067 u103 103),(R u78 Z275 78),(R u78 Z275 78)⟩,(R Z1021 u88 88),Z2091,Z3112⟩,⟨Z515,(R Z1362 u31 31),Z2255,Z3495⟩,⟨(R u78 Z652 78),Z1502,(R u127 Z2418 127),Z3763⟩,⟨Z809,(R u34 Z1812 34),(R u117 Z2731 117),Z3933⟩⟩⟩,⟨⟨⟨⟨Z88,Z3984,Z88,Z88⟩,(R u82 (R u65 Z859 65) 82),(R u117 Z1898 117),(R u120 Z2794 120)⟩,⟨⟨Z353,(R Z4107 u103 103),Z353,Z353⟩,(R u82 Z1108 82),(R u98 Z2158 98),Z3221⟩,⟨Z546,Z1404,Z2285,Z3595⟩,⟨(R u78 Z718 78),(R u78 Z1546 78),(R Z2486 u128 128),Z3854⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4013,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 (R Z916 u66 66) 82),(R u98 Z1950 98),(R u57 Z2966 57)⟩,⟨⟨(R u1 Z414 1),Z4132,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1235,Z2214,Z3327⟩,⟨Z590,Z1433,Z2330,Z3651⟩,⟨Z757,(R u34 (R u1 Z1668 1) 34),(R u55 Z2600 55),Z3895⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4050,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u18 Z972 18),(R u120 Z2053 120),(R u127 Z3061 127)⟩,⟨(R (R Z484 u2 2) u14 14),(R u18 Z1305 18),Z2233,Z3437⟩,⟨Z632,Z1478,(R u78 Z2364 78),Z3733⟩,⟨Z785,Z1764,(R Z2646 u119 119),Z3917⟩⟩,⟨⟨⟨(R u78 Z293 78),Z4072,(R u78 Z293 78),(R u78 Z293 78)⟩,(R u87 Z1052 87),(R (R Z2114 u97 97) u121 121),(R Z3119 u128 128)⟩,⟨Z520,(R (R Z1367 u31 31) u59 59),Z2259,Z3505⟩,⟨Z657,Z1515,(R Z2430 u103 103),Z3773⟩,⟨Z813,(R u98 Z1827 98),(R u117 Z2736 117),Z3961⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3988,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z886 18),(R u34 Z1916 34),(R (R u120 (R Z2906 u119 119) 120) u128 128)⟩,⟨⟨Z380,Z4114,Z380,Z380⟩,(R u82 Z1121 82),Z2170,(R Z3227 u128 128)⟩,⟨Z551,Z1412,(R (R Z2302 u47 47) u61 61),Z3615⟩,⟨(R u78 Z722 78),(R (R Z1628 u31 31) u64 64),(R (R Z2538 u97 97) u121 121),Z3861⟩⟩,⟨⟨⟨Z176,Z4034,Z176,Z176⟩,(R u87 Z949 87),Z1965,Z2978⟩,⟨⟨(R u1 Z426 1),Z4139,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1256,Z2220,Z3337⟩,⟨Z605,Z1439,Z2337,Z3684⟩,⟨Z765,(R u98 Z1735 98),Z2623,Z3901⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4055,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u18 Z983 18),(R u120 Z2057 120),Z3071⟩,⟨Z495,(R u82 Z1323 82),Z2240,Z3462⟩,⟨Z638,Z1493,Z2369,Z3741⟩,⟨Z795,Z1781,(R u120 Z2679 120),Z3923⟩⟩,⟨⟨⟨Z309,(R Z4079 u103 103),Z309,Z309⟩,(R u117 (R u87 Z1064 87) 117),(R u34 Z2119 34),(R u127 (R u117 Z3152 117) 127)⟩,⟨Z525,(R Z1388 u95 95),Z2266,Z3546⟩,⟨Z663,Z1530,(R (R Z2459 u47 47) u64 64),Z3799⟩,⟨(R u78 Z817 78),(R u98 Z1837 98),(R (R u117 Z2748 117) u119 119),Z3966⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3972,(R u65 Z24 65),(R u65 Z24 65)⟩,Z822,Z1850,(R (R Z2776 u53 53) u56 56)⟩,⟨⟨(R u87 Z329 87),Z4091,(R u87 Z329 87),(R u87 Z329 87)⟩,(R u18 Z1081 18),(R u34 Z2137 34),(R u127 Z3166 127)⟩,⟨Z532,Z1394,Z2271,Z3575⟩,⟨(R u78 Z702 78),(R u78 Z1536 78),Z2466,Z3824⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3996,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z903 82),(R u98 Z1936 98),(R (R u120 (R Z2911 u88 88) 120) u128 128)⟩,⟨⟨Z394,Z4122,Z394,Z394⟩,(R (R (R u87 Z1178 87) u88 88) u119 119),(R (R Z2195 u47 47) u59 59),(R (R u127 (R (R Z3263 u95 95) u119 119) 127) u128 128)⟩,⟨Z558,Z1425,Z2323,Z3620⟩,⟨(R (R Z747 u31 31) u47 47),(R (R Z1653 u88 88) u95 95),(R u98 (R u82 Z2577 82) 98),Z3873⟩⟩,⟨⟨⟨Z194,Z4040,Z194,Z194⟩,(R u87 Z960 87),(R Z1980 u47 47),(R Z3012 u121 121)⟩,⟨⟨(R u65 Z443 65),Z4150,(R u65 Z443 65),(R u65 Z443 65)⟩,(R Z1283 u121 121),Z2226,Z3385⟩,⟨Z613,Z1446,Z2356,Z3716⟩,⟨(R Z774 u95 95),(R u98 Z1742 98),Z2635,Z3907⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4063,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1010 82),(R u57 Z2076 57),(R (R Z3096 u59 59) u64 64)⟩,⟨(R Z509 u66 66),(R u82 Z1332 82),Z2252,Z3488⟩,⟨(R u78 Z648 78),(R Z1499 u95 95),Z2376,Z3759⟩,⟨(R u78 Z806 78),(R u34 Z1800 34),(R u120 Z2691 120),Z3929⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3979,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 (R u1 Z836 1) 18),(R Z1875 u53 53),(R u117 Z2787 117)⟩,⟨⟨(R u87 Z340 87),(R Z4104 u103 103),(R u87 Z340 87),(R u87 Z340 87)⟩,(R u18 Z1089 18),(R u98 Z2152 98),(R (R Z3200 u61 61) u64 64)⟩,⟨Z543,Z1400,Z2275,Z3591⟩,⟨(R u78 Z713 78),Z1541,(R Z2482 u128 128),Z3837⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4000,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z910 82),(R u98 Z1944 98),(R (R (R u57 Z2935 57) u59 59) u61 61)⟩,⟨⟨(R Z404 u88 88),Z4126,(R Z404 u88 88),(R Z404 u88 88)⟩,Z1196,Z2200,Z3321⟩,⟨Z565,Z1429,Z2327,Z3637⟩,⟨Z751,(R (R (R Z1657 u88 88) u95 95) u128 128),Z2594,Z3878⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4044,(R u1 Z211 1),(R u1 Z211 1)⟩,Z967,Z2020,(R u127 Z3049 127)⟩,⟨⟨(R u65 Z450 65),Z4157,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u18 Z1297 18),Z2230,Z3417⟩,⟨Z617,(R (R Z1470 u31 31) u61 61),Z2361,Z3724⟩,⟨Z782,Z1753,(R Z2642 u119 119),Z3911⟩⟩,⟨⟨⟨(R u78 Z282 78),Z4068,(R u78 Z282 78),(R u78 Z282 78)⟩,Z1023,Z2094,Z3113⟩,⟨Z516,(R (R Z1363 u31 31) u59 59),Z2256,Z3496⟩,⟨(R u78 Z653 78),Z1504,(R u127 Z2420 127),Z3764⟩,⟨Z810,(R u34 Z1813 34),(R u117 Z2732 117),Z3934⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3985,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u82 (R u65 Z862 65) 82),(R (R Z1900 u97 97) u103 103),(R u63 (R u55 Z2823 55) 63)⟩,⟨⟨Z363,(R Z4108 u103 103),Z363,Z363⟩,(R u82 Z1109 82),(R u98 Z2160 98),(R Z3224 u128 128)⟩,⟨Z547,Z1406,(R (R Z2297 u47 47) u61 61),Z3596⟩,⟨(R u78 Z719 78),Z1548,(R Z2487 u128 128),Z3858⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4014,(R u65 Z130 65),(R u65 Z130 65)⟩,Z917,Z1955,(R u57 Z2968 57)⟩,⟨⟨(R u1 Z415 1),Z4133,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u57 Z1239 57),Z2217,Z3328⟩,⟨Z593,Z1436,Z2331,Z3661⟩,⟨Z759,(R u34 (R u1 Z1669 1) 34),(R u55 Z2601 55),Z3897⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4051,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u18 Z974 18),(R u120 Z2054 120),(R u127 Z3062 127)⟩,⟨(R u78 Z486 78),(R u82 Z1316 82),Z2235,Z3439⟩,⟨Z633,Z1480,(R u78 Z2365 78),Z3735⟩,⟨Z786,Z1766,Z2647,Z3919⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4073,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u117 (R u87 Z1053 87) 117),(R (R Z2115 u97 97) u121 121),(R Z3120 u128 128)⟩,⟨Z521,Z1369,Z2261,Z3521⟩,⟨Z658,Z1527,Z2435,Z3774⟩,⟨(R u78 Z814 78),(R u98 Z1828 98),(R u117 Z2744 117),Z3962⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3991,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z890 18),(R u34 Z1917 34),(R (R u120 (R (R Z2907 u88 88) u119 119) 120) u128 128)⟩,⟨⟨Z383,Z4115,Z383,Z383⟩,(R Z1126 u88 88),Z2174,(R Z3229 u128 128)⟩,⟨Z554,Z1413,Z2304,Z3616⟩,⟨(R u78 Z723 78),(R (R Z1629 u31 31) u64 64),(R u34 (R u18 Z2551 18) 34),Z3863⟩⟩,⟨⟨⟨Z184,Z4035,Z184,Z184⟩,(R u87 Z950 87),(R u55 Z1968 55),Z3003⟩,⟨⟨(R u65 Z434 65),Z4140,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1262,Z2221,Z3339⟩,⟨Z606,Z1440,Z2341,Z3688⟩,⟨Z768,(R u98 Z1736 98),Z2624,Z3902⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4056,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u18 Z985 18),(R Z2059 u103 103),Z3087⟩,⟨(R u78 Z497 78),(R u82 Z1325 82),Z2242,Z3463⟩,⟨(R Z643 u14 14),(R Z1494 u95 95),(R u78 Z2370 78),Z3742⟩,⟨Z796,Z1792,(R u120 Z2680 120),Z3924⟩⟩,⟨⟨⟨Z315,Z4081,Z315,Z315⟩,(R u117 (R u87 Z1065 87) 117),(R u34 Z2122 34),(R u127 Z3153 127)⟩,⟨Z528,(R Z1389 u95 95),Z2267,Z3550⟩,⟨Z664,(R u78 Z1532 78),(R (R Z2460 u47 47) u64 64),Z3813⟩,⟨(R u78 Z818 78),(R u98 Z1838 98),(R (R u117 Z2749 117) u119 119),Z3967⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3973,(R u65 Z25 65),(R u65 Z25 65)⟩,Z823,Z1852,(R u120 (R u117 Z2781 117) 120)⟩,⟨⟨Z331,Z4099,Z331,Z331⟩,(R u18 Z1082 18),(R u98 Z2145 98),Z3177⟩,⟨Z539,Z1395,Z2272,Z3578⟩,⟨(R u78 Z704 78),(R u78 Z1538 78),Z2470,Z3830⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3997,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 Z906 82),(R u98 Z1937 98),(R u57 Z2922 57)⟩,⟨⟨(R Z400 u88 88),Z4123,(R Z400 u88 88),(R Z400 u88 88)⟩,(R (R (R (R u87 Z1179 87) u88 88) u95 95) u119 119),(R (R Z2196 u47 47) u59 59),Z3317⟩,⟨Z560,Z1426,Z2324,Z3632⟩,⟨(R (R Z748 u31 31) u47 47),(R (R (R Z1654 u88 88) u95 95) u128 128),(R u98 (R u82 Z2583 82) 98),Z3874⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4041,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u87 Z961 87),Z2011,(R Z3013 u121 121)⟩,⟨⟨(R u65 Z446 65),Z4151,(R u65 Z446 65),(R u65 Z446 65)⟩,(R Z1285 u121 121),Z2227,Z3395⟩,⟨Z614,Z1447,Z2357,Z3718⟩,⟨(R Z775 u95 95),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2636,Z3908⟩⟩,⟨⟨⟨Z244,Z4064,Z244,Z244⟩,(R u82 Z1011 82),(R u57 Z2080 57),Z3105⟩,⟨Z512,(R u82 Z1334 82),Z2253,Z3489⟩,⟨(R u78 Z650 78),Z1500,(R u127 Z2411 127),Z3760⟩,⟨(R u78 Z807 78),(R u34 Z1810 34),(R u120 Z2692 120),Z3930⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3980,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 (R u1 Z838 1) 18),(R u117 Z1886 117),(R u117 Z2788 117)⟩,⟨⟨(R u87 Z343 87),(R Z4105 u103 103),(R u87 Z343 87),(R u87 Z343 87)⟩,(R u18 Z1094 18),(R u98 Z2154 98),(R (R Z3201 u61 61) u64 64)⟩,⟨Z544,Z1401,Z2276,Z3593⟩,⟨(R u78 Z714 78),(R u78 Z1542 78),(R Z2484 u128 128),Z3840⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4005,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z912 82),(R u98 Z1948 98),(R (R (R u57 Z2938 57) u59 59) u61 61)⟩,⟨⟨(R Z405 u88 88),Z4127,(R Z405 u88 88),(R Z405 u88 88)⟩,Z1199,Z2201,Z3323⟩,⟨Z571,Z1430,Z2328,Z3639⟩,⟨Z752,(R u34 (R u1 Z1663 1) 34),(R u55 Z2595 55),Z3879⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4048,(R u1 Z212 1),(R u1 Z212 1)⟩,Z970,(R u120 Z2051 120),(R u127 Z3050 127)⟩,⟨⟨(R u65 Z452 65),Z4167,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u18 Z1299 18),Z2231,Z3432⟩,⟨Z618,(R (R Z1471 u31 31) u61 61),(R u78 Z2362 78),Z3726⟩,⟨Z783,Z1754,(R Z2643 u119 119),Z3912⟩⟩,⟨⟨⟨(R u78 Z287 78),Z4069,(R u78 Z287 78),(R u78 Z287 78)⟩,(R (R Z1046 u23 23) u53 53),Z2097,Z3117⟩,⟨Z518,(R (R Z1364 u31 31) u59 59),Z2257,Z3498⟩,⟨(R u78 Z654 78),Z1509,(R u127 Z2424 127),Z3765⟩,⟨Z811,(R u34 Z1815 34),(R u117 Z2733 117),Z3938⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3986,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u82 (R u65 Z864 65) 82),(R u34 Z1906 34),(R (R u55 (R (R Z2829 u23 23) u53 53) 55) u56 56)⟩,⟨⟨Z372,(R Z4112 u103 103),Z372,Z372⟩,(R u82 Z1119 82),(R u98 Z2163 98),(R Z3225 u128 128)⟩,⟨Z548,Z1407,(R (R Z2299 u47 47) u61 61),Z3613⟩,⟨(R u78 Z720 78),Z1606,Z2488,Z3859⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4015,(R Z164 u2 2),(R Z164 u2 2)⟩,(R Z940 u23 23),(R u55 Z1961 55),(R u57 Z2969 57)⟩,⟨⟨(R u1 Z417 1),Z4134,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u57 Z1248 57),Z2218,Z3331⟩,⟨Z594,Z1437,Z2332,Z3670⟩,⟨Z761,(R u34 Z1719 34),(R u55 Z2606 55),Z3898⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4053 u103 103),(R u65 Z226 65),(R u65 Z226 65)⟩,(R u18 Z981 18),Z2055,(R u127 Z3063 127)⟩,⟨Z488,(R u82 Z1319 82),Z2236,Z3445⟩,⟨Z634,Z1481,Z2367,Z3737⟩,⟨Z787,Z1769,(R Z2670 u56 56),Z3920⟩⟩,⟨⟨⟨Z300,Z4077,Z300,Z300⟩,(R u117 Z1058 117),(R (R Z2116 u97 97) u121 121),(R Z3122 u128 128)⟩,⟨Z522,Z1370,Z2262,Z3524⟩,⟨Z659,Z1528,(R (R Z2456 u47 47) u64 64),Z3793⟩,⟨(R u78 Z815 78),(R u98 Z1829 98),(R u117 Z2745 117),Z3964⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R Z3993 u103 103),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 (R Z900 u2 2) 18),(R u34 Z1922 34),(R u120 (R (R Z2908 u88 88) u119 119) 120)⟩,⟨⟨Z384,Z4116,Z384,Z384⟩,(R u87 Z1167 87),Z2185,(R u127 Z3253 127)⟩,⟨Z555,Z1421,Z2306,Z3617⟩,⟨Z724,(R (R Z1630 u31 31) u64 64),(R u34 (R u18 Z2557 18) 34),Z3864⟩⟩,⟨⟨⟨Z185,Z4036,Z185,Z185⟩,Z951,(R u55 Z1970 55),Z3004⟩,⟨⟨(R u65 Z437 65),Z4141,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1264,Z2222,Z3341⟩,⟨Z607,Z1441,Z2343,Z3697⟩,⟨(R Z771 u95 95),(R u98 Z1737 98),Z2628,Z3903⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4057,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z998 82),Z2064,(R (R Z3092 u59 59) u64 64)⟩,⟨(R u78 Z498 78),(R u82 Z1328 82),Z2243,Z3464⟩,⟨(R u78 Z645 78),(R Z1495 u95 95),(R u78 Z2371 78),Z3745⟩,⟨Z797,(R (R Z1794 u97 97) u103 103),Z2681,Z3925⟩⟩,⟨⟨⟨Z318,Z4083,Z318,Z318⟩,(R u117 Z1069 117),(R u34 Z2128 34),(R u127 Z3154 127)⟩,⟨Z529,(R Z1390 u95 95),Z2268,Z3559⟩,⟨Z670,Z1533,(R Z2461 u64 64),Z3816⟩,⟨(R u78 Z819 78),(R u98 Z1839 98),(R (R u117 Z2750 117) u119 119),(R Z3969 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3974,(R u65 Z26 65),(R u65 Z26 65)⟩,Z830,Z1854,(R u120 (R u117 Z2782 117) 120)⟩,⟨⟨(R u87 Z332 87),Z4101,(R u87 Z332 87),(R u87 Z332 87)⟩,(R u18 Z1083 18),(R u98 Z2148 98),(R (R Z3198 u61 61) u64 64)⟩,⟨Z541,Z1398,Z2273,Z3579⟩,⟨(R u78 Z706 78),Z1539,Z2476,Z3833⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3998,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z907 82),(R u98 Z1942 98),(R (R (R u57 Z2933 57) u59 59) u61 61)⟩,⟨⟨Z401,Z4124,Z401,Z401⟩,(R (R (R (R u87 Z1180 87) u88 88) u95 95) u119 119),Z2198,Z3318⟩,⟨Z562,Z1427,Z2325,Z3633⟩,⟨(R (R Z749 u31 31) u47 47),(R (R Z1655 u95 95) u128 128),(R u98 (R u82 Z2586 82) 98),Z3875⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4042,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u87 Z962 87),Z2013,(R Z3015 u121 121)⟩,⟨⟨(R u65 Z447 65),Z4152,(R u65 Z447 65),(R u65 Z447 65)⟩,(R Z1286 u121 121),Z2228,Z3412⟩,⟨Z615,Z1453,Z2358,Z3719⟩,⟨(R Z776 u95 95),Z1746,Z2640,Z3909⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u14 14),Z4065,(R (R Z272 u2 2) u14 14),(R (R Z272 u2 2) u14 14)⟩,(R u82 Z1012 82),Z2086,Z3111⟩,⟨Z513,Z1341,Z2254,Z3491⟩,⟨(R u78 Z651 78),Z1501,(R u127 Z2414 127),Z3762⟩,⟨Z808,(R u34 Z1811 34),Z2697,Z3931⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3983,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u18 (R u1 Z840 1) 18),Z1887,(R u120 Z2793 120)⟩,⟨⟨(R Z348 u103 103),(R Z4106 u103 103),(R Z348 u103 103),(R Z348 u103 103)⟩,(R u82 Z1107 82),(R u98 Z2157 98),Z3220⟩,⟨Z545,Z1403,Z2283,Z3594⟩,⟨(R u78 Z715 78),(R u78 Z1545 78),(R Z2485 u128 128),Z3841⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4006,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z914 82),(R u98 Z1949 98),Z2965⟩,⟨⟨(R u1 Z411 1),Z4131,(R u1 Z411 1),(R u1 Z411 1)⟩,(R (R Z1205 u23 23) u56 56),Z2207,Z3325⟩,⟨Z588,Z1432,Z2329,Z3641⟩,⟨Z754,(R u34 (R u1 Z1666 1) 34),Z2598,Z3881⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4049,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u18 Z971 18),Z2052,(R u127 Z3051 127)⟩,⟨Z455,(R u18 Z1303 18),Z2232,Z3434⟩,⟨Z630,(R (R Z1473 u31 31) u61 61),Z2363,Z3730⟩,⟨Z784,Z1763,(R Z2645 u119 119),Z3916⟩⟩,⟨⟨⟨(R u78 Z288 78),Z4070,(R u78 Z288 78),(R u78 Z288 78)⟩,(R u87 Z1051 87),Z2103,(R Z3118 u128 128)⟩,⟨Z519,(R (R Z1366 u31 31) u59 59),Z2258,Z3500⟩,⟨Z656,Z1513,(R u127 Z2427 127),Z3767⟩,⟨Z812,(R u98 Z1826 98),(R u117 Z2735 117),Z3939⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3987,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u82 (R u65 Z866 65) 82),(R u34 Z1910 34),(R u120 Z2897 120)⟩,⟨⟨Z377,(R Z4113 u103 103),Z377,Z377⟩,(R u82 Z1120 82),Z2166,(R Z3226 u128 128)⟩,⟨Z550,Z1411,(R (R Z2300 u47 47) u61 61),Z3614⟩,⟨(R u78 Z721 78),Z1617,(R Z2511 u53 53),Z3860⟩⟩,⟨⟨⟨Z172,Z4016,Z172,Z172⟩,(R u87 Z948 87),(R u55 Z1964 55),Z2977⟩,⟨⟨(R u1 Z424 1),Z4135,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u57 Z1251 57),Z2219,Z3333⟩,⟨Z599,Z1438,Z2335,Z3680⟩,⟨Z763,(R u34 (R Z1729 u2 2) 34),Z2622,Z3899⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4054,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u18 Z982 18),(R u120 Z2056 120),(R Z3068 u121 121)⟩,⟨Z489,(R u82 Z1322 82),Z2239,Z3460⟩,⟨Z637,Z1491,(R u78 Z2368 78),Z3739⟩,⟨Z794,Z1780,(R u120 Z2678 120),Z3921⟩⟩,⟨⟨⟨Z305,Z4078,Z305,Z305⟩,(R u87 Z1063 87),Z2117,(R Z3123 u128 128)⟩,⟨Z524,Z1381,Z2265,Z3525⟩,⟨Z660,(R u78 Z1529 78),(R (R Z2458 u47 47) u64 64),Z3794⟩,⟨(R u78 Z816 78),(R u98 Z1836 98),(R (R u117 Z2747 117) u119 119),Z3965⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R Z3994 u103 103),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z901 82),(R u34 Z1923 34),(R (R u120 (R (R Z2909 u88 88) u119 119) 120) u128 128)⟩,⟨⟨Z386,Z4117,Z386,Z386⟩,(R (R (R u87 Z1176 87) u88 88) u95 95),(R (R Z2191 u47 47) u59 59),(R u127 Z3255 127)⟩,⟨Z556,Z1423,Z2311,Z3618⟩,⟨Z735,(R (R Z1631 u31 31) u64 64),(R u34 (R u18 Z2560 18) 34),Z3866⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z4038 u103 103),(R Z190 u66 66),(R Z190 u66 66)⟩,Z952,(R u55 Z1974 55),Z3007⟩,⟨⟨(R u65 Z440 65),Z4142,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1267,Z2223,Z3355⟩,⟨Z611,Z1442,(R Z2351 u14 14),Z3703⟩,⟨Z772,(R u98 Z1739 98),Z2629,Z3904⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4058,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z999 82),(R u57 Z2067 57),(R (R Z3093 u59 59) u64 64)⟩,⟨Z501,(R u82 Z1329 82),Z2247,Z3465⟩,⟨(R u78 Z646 78),(R Z1496 u95 95),(R u78 Z2374 78),Z3756⟩,⟨(R u78 Z804 78),(R (R Z1795 u97 97) u103 103),Z2682,Z3926⟩⟩,⟨⟨⟨(R Z323 u23 23),Z4085,(R Z323 u23 23),(R Z323 u23 23)⟩,Z1076,(R u34 Z2131 34),(R u127 (R u117 Z3164 117) 127)⟩,⟨Z530,(R Z1392 u95 95),Z2269,Z3572⟩,⟨(R u78 Z700 78),(R u78 Z1534 78),Z2462,Z3817⟩,⟨Z820,(R u98 Z1840 98),(R (R u117 Z2752 117) u119 119),Z3970⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
