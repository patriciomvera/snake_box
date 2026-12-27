import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def s2400012 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 1597603) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 3154468875) (lf 5973352521) (lf 132506789404873)) (node (node (lf 5301739535) (lf 1876035) (lf 5301739535) (lf 5301739535)) (lf 106114751783085) (lf 113813078204559) (lf 63228563054643)) (node (lf 5838659603) (lf 101167352135846) (lf 14832836821) (lf 3178761)) (node (lf 12886147216) (lf 103915929829532) (lf 6241869901) (lf 3342709))) (node (node (node (lf 4764852231) (lf 16241680498) (lf 4764852231) (lf 4764852231)) (lf 7315365933) (lf 50033081294923) (lf 59380809154602)) (node (node (lf 927837190414786698) (lf 15369617486) (lf 927837190414786698) (lf 927837190414786698)) (lf 8855234388183685070992) (lf 5436416017) (lf 8121131123)) (node (lf 963870386017198226) (lf 66524816023593) (lf 119311441748119) (lf 3309863)) (node (lf 1876137) (lf 811075) (lf 6174736464) (lf 9664503824))) (node (node (node (lf 84122371432583) (lf 136351119769646) (lf 84122371432583) (lf 84122371432583)) (lf 25841409253391) (lf 120410416439435) (lf 7584194637)) (node (node (lf 1812111379) (lf 126458467762266) (lf 1812111379) (lf 1812111379)) (lf 1482805) (lf 63228026200147) (lf 66527500640313)) (node (lf 237595) (lf 136901614280857) (lf 8120901717) (lf 3195205)) (node (lf 100617059377319) (lf 1876169) (lf 860261) (lf 117657945423896))) (node (node (node (lf 13624369291) (lf 113262583201856) (lf 13624369291) (lf 13624369291)) (lf 26941189365777) (lf 15906513101) (lf 62129655382064)) (node (node (lf 1220629) (lf 131956831289446) (lf 1220629) (lf 1220629)) (lf 16443154581) (lf 133605092909203) (lf 16242262234)) (node (lf 12684861589) (lf 4362575925) (lf 1117012018962432152) (lf 3293523)) (node (lf 3825606697) (lf 118211393167559) (lf 127558852821190) (lf 117658213859356)))) (node (node (node (node (lf 1597575) (lf 14362632278) (lf 1597575) (lf 1597575)) (lf 90068884478223274941366282) (lf 3837319128084159971336) (lf 136905372803273)) (node (node (lf 5301723143) (lf 15436636262) (lf 5301723143) (lf 5301723143)) (lf 97318524493969) (lf 114363102445710) (lf 63228495937586)) (node (lf 5838921751) (lf 100617260679318) (lf 14832803989) (lf 3162383)) (node (lf 417827) (lf 4362567736) (lf 761941) (lf 83572547584016))) (node (node (node (lf 9597689991) (lf 105564793733166) (lf 9597689991) (lf 9597689991)) (lf 15906218155) (lf 50033081278475) (lf 15906726059)) (node (node (lf 360314359609671692) (lf 133054732320846) (lf 360314359609671692) (lf 360314359609671692)) (lf 7717953587) (lf 114912858316945) (lf 7852679221)) (node (lf 48929945346057) (lf 94300641436780481642561560) (lf 118761685926038) (lf 3326251)) (node (lf 1026919682631073954) (lf 1859779) (lf 720976) (lf 131951059927056))) (node (node (node (lf 1812062219) (lf 113261912113206) (lf 1812062219) (lf 1812062219)) (lf 25841342136334) (lf 1679437) (lf 132507057873069)) (node (node (lf 3422773267) (lf 136354072559706) (lf 3422773267) (lf 3422773267)) (lf 7852204085) (lf 63228026183699) (lf 66527433523256)) (node (lf 6107127827) (lf 7084382990303170461848) (lf 8120901657) (lf 3342661)) (node (lf 100617059360903) (lf 1630279) (lf 1908965) (lf 126454038577176))) (node (node (node (lf 86321394720907) (lf 15369502784) (lf 86321394720907) (lf 86321394720907)) (lf 62125695688745) (lf 1695823) (lf 132507057660081)) (node (node (lf 117108525703317) (lf 133056611369066) (lf 117108525703317) (lf 117108525703317)) (lf 31339772796951) (lf 8929206034056095482002) (lf 7785513052)) (node (lf 1745010702) (lf 4094074909) (lf 51133398278171) (lf 3318163)) (node (lf 11879653543) (lf 118210990497927) (lf 1908841) (lf 128653330300956)))) (node (node (node (node (lf 1335443) (lf 1335397) (lf 1335443) (lf 1335443)) (lf 129204361715851) (lf 13490512009) (lf 9150666052578913616040)) (node (node (lf 113809185431691) (lf 16107724912) (lf 113809185431691) (lf 113809185431691)) (lf 132503030849681) (lf 5436465225) (lf 134706483716307)) (node (lf 118207768879251) (lf 35737953558569) (lf 48934106587207) (lf 3195173)) (node (lf 1466531) (lf 12953559225) (lf 761885) (lf 95667175669776))) (node (node (node (lf 11208351879) (lf 117659421818926) (lf 11208351879) (lf 11208351879)) (lf 12684992653) (lf 99740291179273090748661770) (lf 15772246187)) (node (node (lf 11879456911) (lf 15369683030) (lf 11879456911) (lf 11879456911)) (lf 92487031301390908245950482) (lf 132505178579089) (lf 136905641320661)) (node (lf 396347555212083208) (lf 106115288719529) (lf 1777753) (lf 3162419)) (node (lf 56628540153895) (lf 696397) (lf 106994141352965631956762658) (lf 10200834072))) (node (node (node (lf 5033385995) (lf 15369420854) (lf 5033385995) (lf 5033385995)) (lf 792729753094504590) (lf 6241787981) (lf 1067481769849749676)) (node (node (lf 12013707411) (lf 15705350250) (lf 12013707411) (lf 12013707411)) (lf 12685058227) (lf 120410953392339) (lf 136905574121688)) (node (lf 6107127827) (lf 4094058523) (lf 136903762043081) (lf 3162443)) (node (lf 6715398561535624495238) (lf 56629748359175) (lf 57731273482311) (lf 136349643374616))) (node (node (node (lf 112711552835723) (lf 133053792796736) (lf 112711552835723) (lf 112711552835723)) (lf 35737416605713) (lf 43435743043599) (lf 1085497268139327664)) (node (node (lf 954862087519248530) (lf 136355683172466) (lf 954862087519248530) (lf 954862087519248530)) (lf 30790016974870) (lf 7852433491) (lf 3162371)) (node (lf 10537345169) (lf 499741) (lf 50583642456090) (lf 3178857)) (node (lf 12416589993) (lf 127008023044231) (lf 66527500755017) (lf 11677319203)))) (node (node (node (node (lf 1006706695) (lf 15704809578) (lf 1006706695) (lf 1006706695)) (lf 3288703019) (lf 15638143177) (lf 59930564976683)) (node (node (lf 113811198697611) (lf 16644595832) (lf 113811198697611) (lf 113811198697611)) (lf 106114751733905) (lf 7583965261) (lf 16309182643)) (node (lf 118209782145171) (lf 66524279136281) (lf 48384350765078) (lf 3326245)) (node (lf 1417379) (lf 1597507) (lf 121510666338460) (lf 13087408144))) (node (node (node (lf 13356032135) (lf 126455514972206) (lf 13356032135) (lf 13356032135)) (lf 1433647) (lf 113813212455051) (lf 62129722712141)) (node (node (lf 114910844559497) (lf 133055269191766) (lf 114910844559497) (lf 114910844559497)) (lf 819754100241744018) (lf 1080978823225868432) (lf 1117027413064843444)) (node (lf 119309428007061) (lf 136901614297257) (lf 8120901719) (lf 3277113)) (node (lf 56628540137479) (lf 1679555) (lf 8929260084949279064226) (lf 105563317338136))) (node (node (node (lf 10403045515) (lf 133053121708086) (lf 10403045515) (lf 10403045515)) (lf 96768768655502) (lf 14027432139) (lf 62129722499121)) (node (node (lf 12013756563) (lf 16242221170) (lf 12013756563) (lf 12013756563)) (lf 12416622741) (lf 120410819158163) (lf 136904768684216)) (node (lf 119857170497674) (lf 4026941466) (lf 136903761928345) (lf 3342667)) (node (lf 3288670247) (lf 56630687883271) (lf 56631426072614) (lf 100066027552796))) (node (node (node (lf 1140973579) (lf 14362001475) (lf 1140973579) (lf 1140973579)) (lf 62126769446929) (lf 43435675926542) (lf 1990771)) (node (lf 3691192343) (lf 101717107957911) (lf 14564368595) (lf 3260675)) (node (lf 105563586494608) (lf 106115557138589) (lf 14698569931) (lf 3244397)) (node (lf 1400875) (lf 1646665) (lf 108807456308923179341512744) (lf 12885426211))))) (node (node (node (node (node (lf 1138823) (lf 13825064995) (lf 1138823) (lf 1138823)) (lf 7181033515) (lf 7047094345) (lf 132506789404841)) (node (node (lf 3154239499) (lf 1597541) (lf 3154239499) (lf 3154239499)) (lf 97318524526737) (lf 114363102478534) (lf 63779392733266)) (node (lf 47832446984211) (lf 101167352135830) (lf 16443449557) (lf 3227913)) (node (lf 1335331) (lf 1581121) (lf 761947) (lf 3252619))) (node (node (node (lf 2617434119) (lf 16643981347) (lf 2617434119) (lf 2617434119)) (lf 11879686315) (lf 58829174317131) (lf 58830449360938)) (node (node (lf 927837190414786694) (lf 126457662455886) (lf 927837190414786694) (lf 927837190414786694)) (lf 8855301943827363070096) (lf 7583965201) (lf 66528306159701)) (node (lf 963870386017198214) (lf 66524816023577) (lf 119311441649815) (lf 3326247)) (node (lf 1482925) (lf 1630403) (lf 6174736464) (lf 15369109520))) (node (node (node (lf 900812294115631238) (lf 105565330604086) (lf 900812294115631238) (lf 900812294115631238)) (lf 26391433527334) (lf 129206509461643) (lf 7584194605)) (node (node (lf 1812127763) (lf 128657491050586) (lf 1812127763) (lf 1812127763)) (lf 3825639475) (lf 63228026216531) (lf 66528238960728)) (node (lf 6107144219) (lf 106115288604825) (lf 5973385241) (lf 3227973)) (node (lf 127005338443943) (lf 1745101) (lf 893029) (lf 119856968712216))) (node (node (node (lf 13624500363) (lf 117660629778496) (lf 13624500363) (lf 13624500363)) (lf 62125695688749) (lf 14027432077) (lf 62129386946608)) (node (node (lf 86321931657363) (lf 133056342933606) (lf 86321931657363) (lf 86321931657363)) (lf 9002857885867424759956) (lf 8043744303020015894674) (lf 7852630109)) (node (lf 12684861581) (lf 4362575917) (lf 1117012018828214424) (lf 3342675)) (node (lf 3288670217) (lf 127007486189767) (lf 127558852821158) (lf 119857237147676)))) (node (node (node (node (lf 1204363) (lf 14630469667) (lf 1204363) (lf 1204363)) (lf 96218878664843) (lf 14027399367) (lf 136905372803241)) (node (node (lf 5301985295) (lf 15704342595) (lf 5301985295) (lf 5301985295)) (lf 132503030849705) (lf 113813011087502) (lf 16443662563)) (node (lf 47832446984199) (lf 1515577) (lf 16443416725) (lf 3244303)) (node (lf 811043) (lf 4362567728) (lf 6241820701) (lf 85771570872336))) (node (node (node (lf 11208302727) (lf 11677491246) (lf 11208302727) (lf 11208302727)) (lf 12685025453) (lf 58829174300683) (lf 130307900137643)) (node (node (lf 360314359609671688) (lf 136353267253326) (lf 360314359609671688) (lf 360314359609671688)) (lf 3691405331) (lf 132505178595529) (lf 8121131093)) (node (lf 48932092846103) (lf 106115288719541) (lf 972895731106496662) (lf 3178801)) (node (lf 1368103) (lf 630851) (lf 1859683) (lf 133050571571216))) (node (node (node (lf 2885804043) (lf 117659958689846) (lf 2885804043) (lf 2885804043)) (lf 97318524510375) (lf 5436448843) (lf 132507057627309)) (node (node (lf 5570256915) (lf 15435874405) (lf 5570256915) (lf 5570256915)) (lf 4094074901) (lf 102157552558725185994768402) (lf 136905641238745)) (node (lf 221195) (lf 9150418326558640242840) (lf 103972048106303450790821912) (lf 3162439)) (node (lf 127005875364007) (lf 47834058006599) (lf 1941733) (lf 128653061865496))) (node (node (node (lf 95117487743115) (lf 126456722931776) (lf 95117487743115) (lf 95117487743115)) (lf 35737416622097) (lf 44535523139655) (lf 132506789224625)) (node (node (lf 117110136316053) (lf 136355146301546) (lf 117110136316053) (lf 117110136316053)) (lf 31339772698647) (lf 1744981) (lf 7785513020)) (node (lf 213014) (lf 499765) (lf 51133398212635) (lf 3162467)) (node (lf 12416524455) (lf 127008023109831) (lf 66528037642343) (lf 131951865233436)))) (node (node (node (node (lf 1597587) (lf 15435874339) (lf 1597587) (lf 1597587)) (lf 1053937981860438178) (lf 14564335817) (lf 1925227)) (node (node (lf 96216999387271) (lf 16241279043) (lf 96216999387271) (lf 96216999387271)) (lf 106114751766673) (lf 7583965263) (lf 134706483585203)) (node (lf 100615582834823) (lf 35737953558553) (lf 48934106587159) (lf 3227941)) (node (lf 1859747) (lf 12953559217) (lf 121510733455517) (lf 100065222246416))) (node (node (node (lf 13355835527) (lf 119858445107246) (lf 13355835527) (lf 13355835527)) (lf 15906349229) (lf 99740291233316286277107722) (lf 1062978719843958954)) (node (node (lf 14026940559) (lf 126458199326806) (lf 14026940559) (lf 14026940559)) (lf 100617462112403) (lf 132505178546321) (lf 136905641320629)) (node (lf 10268893333) (lf 106115288719513) (lf 5973401685) (lf 3309875)) (node (lf 30239724199943) (lf 827477) (lf 106994141370980030466244642) (lf 10939990040))) (node (node (node (lf 5033517067) (lf 126456051843126) (lf 5033517067) (lf 5033517067)) (lf 96768768688294) (lf 7315529805) (lf 1080994217999302828)) (node (node (lf 10403111059) (lf 16107044965) (lf 10403111059) (lf 10403111059)) (lf 12148170901) (lf 133605092925651) (lf 136905574121656)) (node (lf 120407060603027) (lf 4093992987) (lf 119311441666201) (lf 3195211)) (node (lf 8486285992611741450374) (lf 56630687948871) (lf 57181517660230) (lf 10469269532))) (node (node (node (lf 112710479126669) (lf 136352327729216) (lf 112710479126669) (lf 112710479126669)) (lf 62126769446957) (lf 43985767317574) (lf 132506990543024)) (node (lf 1237015) (lf 30790016876566) (lf 6241853525) (lf 3187075)) (node (lf 12953297049) (lf 4362575925) (lf 50583642390554) (lf 3211625)) (node (lf 15637815465) (lf 7896134315035445444742) (lf 66527500754985) (lf 11678277678)))) (node (node (node (node (lf 2617319431) (lf 16107044899) (lf 2617319431) (lf 2617319431)) (lf 4094009387) (lf 14564270217) (lf 58830516477995)) (node (node (lf 113811198697607) (lf 117661569302606) (lf 113811198697607) (lf 113811198697607)) (lf 132504104607913) (lf 5436448785) (lf 133605898215603)) (node (lf 118209782145159) (lf 35737953542169) (lf 48384350666774) (lf 3162407)) (node (lf 1482915) (lf 581699) (lf 121510666272924) (lf 113259361976336))) (node (node (node (lf 7305658333200028598407) (lf 128654538260526) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 26941189349415) (lf 129207314784459) (lf 62129722712109)) (node (node (lf 14027202705) (lf 136353804124246) (lf 14027202705) (lf 14027202705)) (lf 1089971177462849698) (lf 1728595) (lf 2039929)) (node (lf 14564139161) (lf 136901614297241) (lf 5973401625) (lf 3309881)) (node (lf 88858040197222780681601030) (lf 1745091) (lf 8929278099347788546210) (lf 10201096216))) (node (node (node (lf 11476787339) (lf 136351656640566) (lf 11476787339) (lf 11476787339)) (lf 96218677297294) (lf 15906480331) (lf 62129454063665)) (node (node (lf 14161240211) (lf 16643981413) (lf 14161240211) (lf 14161240211)) (lf 16443187381) (lf 133604958691475) (lf 1990891)) (node (lf 51129237069837) (lf 4026875930) (lf 1117012018962530504) (lf 3178833)) (node (lf 3825541159) (lf 98530627489893313900199942) (lf 128108608643239) (lf 105563585773596))) (node (node (node (lf 1140973575) (lf 14362894422) (lf 1140973575) (lf 1140973575)) (lf 91880723694654925561987088) (lf 114912858300615) (lf 64329148555347)) (node (lf 5838675991) (lf 101717107859607) (lf 14832804051) (lf 3293443)) (node (lf 10470228112) (lf 106115557073053) (lf 990912328639266970) (lf 3309933)) (node (lf 3154485291) (lf 5436416071) (lf 108807751456828358694338600) (lf 12886237248))))) (node (node (node (node (node (lf 1204359) (lf 13825761358) (lf 1204359) (lf 1204359)) (lf 58827026554891) (lf 7047159881) (lf 136904835915977)) (node (node (lf 5301723147) (lf 1876163) (lf 5301723147) (lf 5301723147)) (lf 132503030849709) (lf 936862535504150670) (lf 63779392733234)) (node (lf 3691175943) (lf 828762948696850582) (lf 14564368533) (lf 3244301)) (node (lf 319523) (lf 35738222010417) (lf 6241869853) (lf 3187075))) (node (node (node (lf 4764917767) (lf 16644333688) (lf 4764917767) (lf 4764917767)) (lf 12684992683) (lf 58829979623499) (lf 15906726115)) (node (node (lf 927837190347636870) (lf 128656685744206) (lf 927837190347636870) (lf 927837190347636870)) (lf 1466419) (lf 101553901283135817486237712) (lf 66528306159669)) (node (lf 963870385950048390) (lf 94298575369917379513745432) (lf 118211661586583) (lf 3244331)) (node (lf 1876141) (lf 1663171) (lf 753752) (lf 126453501706256))) (node (node (node (lf 900812294652502150) (lf 12214362166) (lf 900812294652502150) (lf 900812294652502150)) (lf 26391433527310) (lf 8634004080183119200394) (lf 110016382146554406048989228)) (node (node (lf 3422740499) (lf 131956025983066) (lf 3422740499) (lf 3422740499)) (lf 4094074931) (lf 50033618214931) (lf 66528238960696)) (node (lf 6107144219) (lf 136902151184553) (lf 8120901705) (lf 3260741)) (node (lf 100616656707719) (lf 1876181) (lf 958565) (lf 10201374744))) (node (node (node (lf 7453250302387237781643) (lf 119859653066816) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 35737416622121) (lf 15906611405) (lf 132507057856721)) (node (node (lf 117108257235091) (lf 136354877866086) (lf 117108257235091) (lf 117108257235091)) (lf 1499191) (lf 8929188018558074372242) (lf 7852630077)) (node (lf 8117414155484147122316) (lf 4362575901) (lf 1794139) (lf 3178841)) (node (lf 7046832169) (lf 113812943986823) (lf 127558852591782) (lf 15369207836)))) (node (node (node (node (lf 1335435) (lf 14631067738) (lf 1335435) (lf 1335435)) (lf 129204361732267) (lf 14564270279) (lf 8855486620552901755048)) (node (node (lf 81605370723237347941498886) (lf 15705071722) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 106114751783057) (lf 1712209) (lf 16443662547)) (node (lf 84023517546404981246148614) (lf 35737953558581) (lf 9003002018649834406036) (lf 3211543)) (node (lf 1368227) (lf 4362534960) (lf 761933) (lf 9663963152))) (node (node (node (lf 13355786375) (lf 13087653934) (lf 13355786375) (lf 13355786375)) (lf 11879686285) (lf 58829979607051) (lf 15772442827)) (node (node (lf 360314359609655304) (lf 119861129461846) (lf 360314359609655304) (lf 360314359609655304)) (lf 7717969971) (lf 114912858284177) (lf 8121131061)) (node (lf 48932092846089) (lf 101717107974297) (lf 118761685827734) (lf 3211569)) (node (lf 30239724216359) (lf 630857) (lf 63229100089443) (lf 136349106503696))) (node (node (node (lf 5033287691) (lf 119858981978166) (lf 5033287691) (lf 5033287691)) (lf 97318524510351) (lf 6241755211) (lf 1080994218402152620)) (node (node (lf 5570453523) (lf 15436914790) (lf 5570453523) (lf 5570453523)) (lf 7852236853) (lf 102158438002440724053245970) (lf 136905641107641)) (node (lf 6107127819) (lf 9150449853405299277976) (lf 136903762043093) (lf 3211591)) (node (lf 127005338427527) (lf 56630151028807) (lf 2007269) (lf 131951596797976))) (node (node (node (lf 112709673787531) (lf 128655746220096) (lf 112709673787531) (lf 112709673787531)) (lf 62126769446959) (lf 44535523139599) (lf 132506990739664)) (node (node (lf 117110136348821) (lf 133057014022256) (lf 117110136348821) (lf 117110136348821)) (lf 30239992635415) (lf 5973385299) (lf 7785381948)) (node (lf 213006) (lf 4094009373) (lf 50033349713947) (lf 3309923)) (node (lf 11342766217) (lf 118211393151111) (lf 62129454243913) (lf 133051376877596)))) (node (node (node (node (lf 873787397950750854) (lf 15436374118) (lf 873787397950750854) (lf 873787397950750854)) (lf 1053936882281627786) (lf 15638077641) (lf 59930565173323)) (node (node (lf 113809185431687) (lf 16241942642) (lf 113809185431687) (lf 113809185431687)) (lf 132504104607917) (lf 5436465169) (lf 16309313747)) (node (lf 118207768879239) (lf 66524816023607) (lf 48934106488855) (lf 3260709)) (node (lf 10773348927599370633250) (lf 12953526449) (lf 121510733389981) (lf 105562780467216))) (node (node (node (lf 11208417415) (lf 11677769774) (lf 11208417415) (lf 11208417415)) (lf 15906218125) (lf 120410416455883) (lf 1941613)) (node (node (lf 114910844559501) (lf 128657222615126) (lf 114910844559501) (lf 114910844559501)) (lf 133602945179827) (lf 1080978823360118984) (lf 136905641074869)) (node (lf 12416393367) (lf 136902151184567) (lf 66526426882133) (lf 3178809)) (node (lf 56628540203047) (lf 11953940565911115726914) (lf 133606435250403) (lf 95667712540696))) (node (node (node (lf 9597722763) (lf 128655075131446) (lf 9597722763) (lf 9597722763)) (lf 792729753094504590) (lf 7315628109) (lf 1974385)) (node (node (lf 12013723795) (lf 16108003440) (lf 12013723795) (lf 12013723795)) (lf 16443154611) (lf 118211795902611) (lf 136905573990584)) (node (lf 120407060603019) (lf 3422904347) (lf 136903762043033) (lf 3244363)) (node (lf 8486322021408760414342) (lf 47834057990151) (lf 57181517660198) (lf 10940022812))) (node (node (node (lf 918828892453732493) (lf 13825065027) (lf 918828892453732493) (lf 918828892453732493)) (lf 35737416572945) (lf 43985767317518) (lf 132506722107568)) (node (lf 1677910035) (lf 30239925518358) (lf 7852466261) (lf 3195139)) (node (lf 12953297041) (lf 4362575917) (lf 50033282596890) (lf 3309929)) (node (lf 15637881001) (lf 8486430125394151096454) (lf 66528037642313) (lf 12214255651)))) (node (node (node (node (lf 1543626759) (lf 16107462768) (lf 1543626759) (lf 1543626759)) (lf 4094042157) (lf 15638012041) (lf 59380809351242)) (node (node (lf 783705509597364358) (lf 119860592590926) (lf 783705509597364358) (lf 783705509597364358)) (lf 132503030800529) (lf 62127843418129) (lf 1099011914909499570)) (node (lf 819738705199775878) (lf 66524816023605) (lf 47834259308566) (lf 3211559)) (node (lf 1417385) (lf 614467) (lf 121510263619740) (lf 117657408552976))) (node (node (node (lf 9740061028098951421958) (lf 131953073193006) (lf 9740061028098951421958) (lf 9740061028098951421958)) (lf 26941189349391) (lf 120410282221707) (lf 7315742797)) (node (node (lf 7674638247921714299016) (lf 14630559834) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1089970077883973778) (lf 50033618231379) (lf 66528306077785)) (node (lf 7969822186296669536392) (lf 106115288703129) (lf 66526426882121) (lf 3350935)) (node (lf 88859811084653856798556166) (lf 1679561) (lf 1876069) (lf 13087473688))) (node (node (node (lf 13624270987) (lf 12885450816) (lf 13624270987) (lf 13624270987)) (lf 1450033) (lf 13758980237) (lf 62129655578704)) (node (node (lf 14161436819) (lf 16644874360) (lf 14161436819) (lf 14161436819)) (lf 12685058197) (lf 133605361377491) (lf 1990875)) (node (lf 414364153013288980) (lf 3355787290) (lf 977398781112287384) (lf 3162451)) (node (lf 2751782921) (lf 98531217785703672605851654) (lf 128108608413863) (lf 13087506460))) (node (node (node (lf 43431850270727) (lf 14630469699) (lf 43431850270727) (lf 43431850270727)) (lf 91882494582086001678942224) (lf 114912858300559) (lf 64329148555315)) (node (lf 47832447000599) (lf 100617327796375) (lf 16443416787) (lf 3326211)) (node (lf 12886179992) (lf 105565801316508) (lf 1810525) (lf 3285391)) (node (lf 58827026571307) (lf 5973286983) (lf 108807751488355205353373736) (lf 1597475))))) (node (node (node (node (node (lf 1335431) (lf 14362001443) (lf 1335431) (lf 1335431)) (lf 7181000715) (lf 5973286921) (lf 136904835915945)) (node (node (lf 3154239495) (lf 15435874371) (lf 3154239495) (lf 3154239495)) (lf 106114751783081) (lf 114363102478478) (lf 63779392602162)) (node (lf 5838659591) (lf 101167352037526) (lf 16443482325) (lf 3326221)) (node (lf 352291) (lf 35738154893360) (lf 6241869853) (lf 3219847))) (node (node (node (lf 4765048839) (lf 100067235512366) (lf 4765048839) (lf 4765048839)) (lf 11611234445) (lf 58829979639883) (lf 15906726091)) (node (node (lf 1187857) (lf 131955220676686) (lf 1187857) (lf 1187857)) (lf 3691421747) (lf 132505178595533) (lf 7852679253)) (node (lf 1253401) (lf 94300641405253634983526424) (lf 118761685926086) (lf 3309867)) (node (lf 1876149) (lf 1728707) (lf 753744) (lf 128652524994576))) (node (node (node (lf 1138699) (lf 13087719478) (lf 1138699) (lf 1138699)) (lf 26391433494542) (lf 8634058123378647646346) (lf 132507057873101)) (node (node (lf 5570224147) (lf 133055537627226) (lf 5570224147) (lf 5570224147)) (lf 4094107701) (lf 63227757748243) (lf 66528238829624)) (node (lf 221203) (lf 136902151184537) (lf 5973286937) (lf 3293509)) (node (lf 127005875314855) (lf 1026937276964864194) (lf 1876195) (lf 15369175064))) (node (node (node (lf 9887797121271134789642) (lf 12885729344) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 26941189333009) (lf 8707854109071898132620) (lf 132507057856689)) (node (node (lf 99516339626131) (lf 131957099724906) (lf 99516339626131) (lf 99516339626131)) (lf 31339772796967) (lf 8929206032956583854226) (lf 7315628093)) (node (lf 1812127759) (lf 532541) (lf 51133398278219) (lf 3211609)) (node (lf 7046897705) (lf 127008023060679) (lf 127008761233574) (lf 126454307012636)))) (node (node (node (node (lf 1597579) (lf 1876003) (lf 1597579) (lf 1597579)) (lf 129204227498123) (lf 15638012103) (lf 9150634525732254580904)) (node (node (lf 96216999387275) (lf 16107044931) (lf 96216999387275) (lf 96216999387275)) (lf 132504104607919) (lf 5436465229) (lf 16443662515)) (node (lf 100615582834835) (lf 66524279136309) (lf 1761367) (lf 3178789)) (node (lf 1400995) (lf 35738154893360) (lf 6241755165) (lf 10939924496))) (node (node (node (lf 10134610055) (lf 113261375242286) (lf 10134610055) (lf 10134610055)) (lf 15906250925) (lf 99739700883462732043010058) (lf 15772442795)) (node (node (lf 114908697059465) (lf 14362124374) (lf 114908697059465) (lf 114908697059465)) (lf 7717937171) (lf 132505178595473) (lf 112434528969722038816768052)) (node (lf 396347555212083220) (lf 136901614297269) (lf 118211594469526) (lf 3244337)) (node (lf 56628003282983) (lf 696393) (lf 106993846205060452603936802) (lf 85772107743256))) (node (node (node (lf 2885902347) (lf 12214640694) (lf 2885902347) (lf 2885902347)) (lf 97318524477583) (lf 7315497035) (lf 8855504637150434525356)) (node (node (lf 10134659219) (lf 15704342629) (lf 10134659219) (lf 10134659219)) (lf 12416622771) (lf 102158438020455122562727954) (lf 136904835801273)) (node (lf 745499) (lf 4094058539) (lf 119311441764505) (lf 3342663)) (node (lf 127005875298439) (lf 56630687899719) (lf 1892455) (lf 133051108442136))) (node (node (node (lf 95118293049483) (lf 131954281152576) (lf 95118293049483) (lf 95118293049483)) (lf 62125695688721) (lf 44535523106831) (lf 132506990739632)) (node (node (lf 954862087250813074) (lf 136355548954736) (lf 954862087250813074) (lf 954862087250813074)) (lf 30790016974886) (lf 6241820755) (lf 7248511036)) (node (lf 180238) (lf 499757) (lf 50583642456138) (lf 3342691)) (node (lf 15637749927) (lf 127007486173319) (lf 62129454243881) (lf 136349911810076)))) (node (node (node (node (lf 1105927) (lf 15704342563) (lf 1105927) (lf 1105927)) (lf 1417261) (lf 14027399305) (lf 59930565173291)) (node (node (lf 113811198713999) (lf 16643981379) (lf 113811198713999) (lf 113811198713999)) (lf 132503030833297) (lf 62127843434513) (lf 16309313715)) (node (lf 118209782161559) (lf 66524279136297) (lf 48384350765126) (lf 3309861)) (node (lf 1384611) (lf 106115490054320) (lf 121510666338508) (lf 9664225296))) (node (node (node (lf 13355901063) (lf 15369355310) (lf 13355901063) (lf 13355901063)) (lf 8707709976289488486540) (lf 129206509478091) (lf 7584194667)) (node (node (lf 14026940553) (lf 131955757547606) (lf 14026940553) (lf 14026940553)) (lf 133602945163411) (lf 941365585509941392) (lf 1103514964915290292)) (node (lf 14563877015) (lf 101717107875993) (lf 5973401673) (lf 3211577)) (node (lf 56628003266567) (lf 1646787) (lf 8634112179769926238370) (lf 100065759117336))) (node (node (node (lf 11476770955) (lf 131953610063926) (lf 11476770955) (lf 11476770955)) (lf 96768768688270) (lf 6241755149) (lf 62129722695729)) (node (node (lf 14161207443) (lf 16241279077) (lf 14161207443) (lf 14161207443)) (lf 12685090997) (lf 133605361361107) (lf 1121530463204868280)) (node (lf 85772310036618) (lf 4026941482) (lf 136903762026649) (lf 3293515)) (node (lf 8486322024707295297670) (lf 56630151012359) (lf 57181517430822) (lf 95667980976156))) (node (node (node (lf 1171471) (lf 13826023502) (lf 1171471) (lf 1171471)) (lf 62126769446953) (lf 43985767284750) (lf 1085497268139327664)) (node (lf 1677910023) (lf 101717107957927) (lf 7852499029) (lf 3227907)) (node (lf 12953264273) (lf 4362575901) (lf 14832853203) (lf 3342697)) (node (lf 15637749897) (lf 8486466154191170060422) (lf 66528037642281) (lf 12215148598)))) (node (node (node (node (lf 2617368583) (lf 16241279011) (lf 2617368583) (lf 2617368583)) (lf 7315267629) (lf 1663051) (lf 59380809351210)) (node (node (lf 927820697673220230) (lf 13825253454) (lf 927820697673220230) (lf 927820697673220230)) (lf 132504104607889) (lf 7583965257) (lf 2007157)) (node (lf 963853893275631750) (lf 35737953443865) (lf 119311441748167) (lf 3260711)) (node (lf 1482921) (lf 680003) (lf 6241853521) (lf 119856431841296))) (node (node (node (lf 9740205152083657170950) (lf 133052584837166) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 26941189316623) (lf 129207314800843) (lf 7315742765)) (node (node (lf 1204243) (lf 15369715802) (lf 1204243) (lf 1204243)) (lf 1089971177395601554) (lf 63227757764691) (lf 66528305946681)) (node (lf 1269787) (lf 136902151184565) (lf 66526426882073) (lf 3178821)) (node (lf 88859811120682653817520134) (lf 1745097) (lf 827491) (lf 113259898847256))) (node (node (node (lf 11476885643) (lf 13087801408) (lf 11476885643) (lf 11476885643)) (lf 35737416622125) (lf 14832771277) (lf 62129655578672)) (node (node (lf 7748434236364146507923) (lf 128658296356966) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 16443220149) (lf 120410953375891) (lf 1925339)) (node (lf 12684861595) (lf 1548349) (lf 1117012018962530456) (lf 3277139)) (node (lf 7046766631) (lf 98531217821732469624815622) (lf 127008828350631) (lf 113260167282716))) (node (node (node (lf 3154255887) (lf 14631329882) (lf 3154255887) (lf 3154255887)) (lf 91882494649641645356941328) (lf 114912858267791) (lf 64329148424243)) (node (lf 3691175955) (lf 828762948696850582) (lf 14295916693) (lf 3350935)) (node (lf 12886179984) (lf 105565801250972) (lf 6241869909) (lf 3309941)) (node (lf 7181017131) (lf 7047028807) (lf 136905372803303) (lf 1335363))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x23ce13782791051 0x23cc3c8826d0f29 0x23d6249847291e7 0x174a47bc8ef1156) (w 0x175247cc39b0742 0xf1a47dc1850316 0x102c24348fd8826 0xf2429348ff8916)) (q (w 0x1fc12249018ba6 0x24162a487c89207 0x15243e649078bd6 0x53c0b5490991de) (w 0x121a486c8c91217 0x244604b890f8952 0x158a482c90511c9 0x16d42f049138826))) (q (q (w 0x245e2a983c6922b 0x230248cc5eb0d85 0x128c3d2491b829e 0x1da438b491d91c2) (w 0x247e1da81950e8e 0x1842490c30b0605 0xbc244492383de 0x249e22c88fc924b)) (q (w 0x12b41e349298912 0xadc181492b8952 0x53c0b6492d821e 0x24c60da8242925f) (w 0x1faa499c26d0719 0xf24244493586ca 0xe241b287e2926f 0x24ee07983029273)))) (q (q (q (w 0x14b249ec4a30b51 0x24a4245493f822a 0x250610182449253 0x16a44a1c6c10cc5) (w 0xfac3d24945871a 0x1e1439849478f3a 0x1cc60ca82b10e1e 0x183a4a4c31505dd)) (q (w 0x120a4a5c40f0bba 0xe1a4a6c4a70872 0xb6c35c438786ce 0x1ab41b586ea8d73) (w 0x19d4230866e929f 0x9a42fb865e92a3 0x2556015804492a7 0x255e20584130a59))) (q (q (w 0x256601c83e703a5 0x102c1fa84a7078d 0x257607c816e92b7 0x19ba15cc2cf0571) (w 0x72c2f1495f8bfe 0x258e2aa86d892c3 0x524b2c347072d 0x524b3c87b1012)) (q (w 0x52406c87f101a 0x120a3fdc85f0ff6 0x153c48b496987d6 0x3c0098156922f) (w 0x211c3fb801482af 0x25ae10582568fef 0x216a4b6c1cb0611 0x1b524b7c84b0a72))))) (q (q (q (q (w 0x7bc0d449718aaa 0x1cdc3c3871092e7 0x20240d44975832a 0x1cfc1da48099162) (w 0x65437f871892ef 0x173435989728dff 0x1c660c686d50db2 0xc224b9c4df0a51)) (q (w 0x14ba4bcc18d0322 0xe5a4bdc3a3074e 0xf84244497d851e 0x22dc2ff88b292ff) (w 0x120c02e809c9303 0xe8c1fb49838912 0x261e0e585e4930b 0x18c4c4c1cb04b5))) (q (q (w 0x264244848707ee 0xdde1bb838a9317 0x26361d183a90bcd 0xc9a4c7c5eb0bad) (w 0x52193c8db12ea 0x523f9c7f3105a 0x524bcc97b12f2 0x3c2402c877100a)) (q (w 0x256c33a499185a6 0x265626a85289327 0x6340e949978a9e 0x19bc20a860e83a7) (w 0x1a3c15e49998ce6 0xa1c12c499b85aa 0x5043f3499d8382 0x17242e686d2933f)))) (q (q (q (w 0x104c20c86749343 0x104c22c84b89347 0x21024d2c4890916 0x194a4d3c8310a72) (w 0x12e2329c5cb08c2 0x12224d4c3bf0786 0x80c1ad49ab87de 0xd2a4d7c371135b)) (q (w 0xe321a5c19d0346 0x18d433749b184d6 0x19bc23086509367 0x26d60d081f50cea) (w 0x26de42681b51181 0x1bc24dcc5cb0ca1 0x438789bb8f0a 0x152436349bd832a))) (q (q (w 0x27061018248937f 0x217fc2a505fd 0x2612378c6f30de2 0xdc24446f38816) (w 0x271635086869387 0x1bce24586f3090d 0x1f424e3c2230429 0xe5a4e4c313062a)) (q (w 0x67c4e5c29b0702 0x80c42049cd833a 0x274625583c6939f 0x16e24dfc319137d) (w 0x122a2dcc1930b8e 0xc541c649d3887e 0x128c137866293ab 0x2766251866293af)))))) (q (q (q (q (q (w 0x95a4edc2ad0d11 0x95a4eec2250456 0xab41ac49df83d2 0x278e27e84e493c3) (w 0x12224f2c331072d 0x16b431149e78956 0x27ae31a866c93d3 0x1cfc3aec7850eb9)) (q (w 0x1d463c2875093db 0x27be1da842f0e7e 0x27c641e826b0f51 0x27c24f9c23904da) (w 0x18dc37749f191e6 0x27de36f886493eb 0x19824fcc31910e5 0x7ac18149fb8c6e))) (q (q (w 0xfac24549fd83a6 0x280602c848693ff 0x14ba501c3710fb5 0x120a502c0350072) (w 0x15e42934a0787c2 0x19cc0f9860e9413 0xfb42974a0b8cda 0x283e1528308941b)) (q (w 0x1ada508c19d0699 0x284e36886d905b6 0x285643585ad10d9 0x1b6250bc47b0a4d) (w 0x7d43064a198bd2 0x96a50dc6d10daa 0x27f41844a1d8422 0x1ef43d9801493fb)))) (q (q (q (w 0x44dd873e8f67 0xaac4de473f876a 0x65c00a49bb854e 0x1b442e68a12832f) (w 0xc2c2f486d2943f 0x16da510c2f30baa 0x10341f945b78b8e 0x16641e1859a9447)) (q (w 0x166e26e85288b33 0x1b5249fc917127d 0x1e4a512c6d103ea 0x5aa513c82700fe) (w 0xacc1814a2981f6 0x28b635086c69457 0x1cfa517c5830add 0x1792214c4210852))) (q (q (w 0x1942518c4150816 0xd54344465188ca 0x18dc30e4a338c46 0xb42088044946b) (w 0x28e62ff8674946f 0x15ca51dc14f0ae5 0x194251ec4270286 0x28fe33a866d045e)) (q (w 0x70c00a820b0351 0x192c1e34a41839a 0x139a521c9a30cde 0x5b2522c6df0db6) (w 0x5040b54a478102 0x292e1f5852e9493 0x96a526c5830ae5 0xc44c149df93be))))) (q (q (q (q (w 0x1845004a4f8912 0x1bf439e87589403 0x197a528c0010862 0x1c5c0ca85ef04ee) (w 0xdd41da87470ed2 0x1ba437784f5059a 0x17b424f865c94a7 0x295e249865c94ab)) (q (w 0x169252cc4910b51 0xcdc1834a5b8b22 0x160c2d24a5d838a 0x2986075813c94bf) (w 0x169a3a4c7490769 0x160c2d34a63891a 0x299e084851a94cb 0x1692534c48d08e5))) (q (q (w 0xc641784a6b8afa 0xdc2944a6d81fa 0xcec36b4a6f8a4e 0x121c019848294e3) (w 0x29d6017848a94e7 0xd6253bc3671051 0xfd42934a7986e2 0x124c2d34a7b94de)) (q (w 0x120c53983f694fb 0xc0c01a81d287ef 0x53c1ae4a7f8602 0x2a0e246865c9503) (w 0xc1a542c10902d5 0xcc41804a8783e2 0x2a2e06b83029513 0x181c2f181eb0db1)))) (q (q (q (w 0x2a3e0e385e2951b 0x1d0c1da4a918c0e 0x178c01c83f28e87 0xfbc2f34a938bc2) (w 0x178449185e6952b 0x2a5e2ff86d09247 0x183254cc0310911 0x1a7c3764a9b83de)) (q (w 0x2a7e07d87b4953b 0x149c29781170ac5 0x1d1e3a383b49543 0x17f2551c5310b49) (w 0x2a962e985d903be 0x152429481110f69 0x27b41da4aa78a62 0x2aa62ab86d493db))) (q (q (w 0x1432555c10905e1 0xf4c23940e981d2 0x2abe1e988f4955b 0x149a558c5e90d85) (w 0x17fc3364ab387d6 0x2ade19a86d4956b 0x25522dcc3a90b71 0x3444c8495583da)) (q (w 0x16de0c985b69323 0x74215ec1910579 0x6340eb41d1831a 0x138e1d384e283af) (w 0x16ea35bc5cd0d6d 0xe8c1f945bb8326 0x139e1d384e687e7 0x852109c18f0425))))))) (q (q (q (q (q (q (w 0xe9c2724215831e 0x13a61d384e889cb 0xafa0eac18d03a9 0x17244a542bf8322) (w 0xfd61d183f49297 0x1ae215dc1910575 0xe9422346b98b9a 0x193e2e5864e888f)) (q (w 0x249a222c3a50889 0x17243064927874a 0x18462e486108c1b 0x183a326c5cb0c99) (w 0x64415c460f8b92 0x266e0c8899a8573 0x278a4f8c38313e1 0x63c4e349e3874e))) (q (q (w 0x288e1d18a22938f 0x822522c3a71489 0x6344ac4209830e 0x17e62e085f892b3) (w 0x10ca1efc39b07bd 0xe742184433873a 0x10be1ce842e8863 0x17f22fdc5c10bf5)) (q (w 0x171435745fd8b82 0xac60c482b08d5f 0x19120ddc1850375 0xe7c26746458b86) (w 0x132e1cf84ca899f 0x6fa266c39f0999 0x6140de41bf830a 0xf761cd83dc837b)))) (q (q (q (w 0x16c21edc39b07b5 0x62c2d745b18316 0x16ce0c585b28b5f 0x29724cbc111132d) (w 0xe8c4ad4a5d8226 0x1cc60c4873092b7 0x2902193c823064d 0xe745284a41831e)) (q (w 0x262e007898a94a3 0x264a214c39d0851 0x1bec00049938746 0x1bf637e80008df7) (w 0x237ac6f50001 0x1be400046f78dee 0x1be638781948003 0x652387c7110329))) (q (q (w 0x1c540ca47118e26 0x65638b81948e27 0xed238ac7410769 0x1e143b543b58e8a) (w 0x1d063c2874a8e2f 0x1c6a384c7850e11 0x1e1c3a9471b8f0a 0x1bd63c386f48e8b)) (q (w 0x1c52387c7870e1d 0x1e0c38147158f0e 0x1bde3c186f68e07 0x1d0a388c7830e21) (w 0x1df438f47438f06 0x63be80008e3f 0xed2389c77d0e25 0x1da43ab43b58efa))))) (q (q (q (q (w 0x1d4e3b487608e97 0x1d1a37dc7690df5 0x1cf438347478ed2 0x1c8e39e87228e0f) (w 0x1bf2394c73d0e51 0x63400a46fd8e7a 0x66e0cd8014831b 0x520c9c1930029)) (q (w 0x63c00a41838306 0x6460c88014831f 0x520ccc1990029 0x204400a473d8ffe) (w 0x1d8640a80148eaf 0x523b4c8210029 0x1f5400a476b903a 0x1e0e41280148efb))) (q (q (w 0x523c2c8190029 0x1c0d440158f1e 0x3600681a8800f 0x6a2008c0110351) (w 0xe842d841a99002 0x16be1d085ae8b63 0x16c22d9c3a10b65 0x16fc2d745b18b7e)) (q (w 0x16ce2df85b28b5f 0x16ea3c3c3a90b6d 0x7bc4a545bb8b8e 0x64e1d481928f1f) (w 0x1cf20c1c7fd0305 0x220c3ab473d8732 0x6a644281a88eaf 0x1da23b0c8890ec1)))) (q (q (q (w 0x22443b54769912a 0x1df63ee877c8ed7 0x1e123c1c8990f05 0x1e6400a4785911a) (w 0x1f56001898a802b 0x14d629e85350e8d 0x15d428e816708f1 0x1f762138aac8a7b)) (q (w 0x19d23ffc6370cb9 0x26e4117819d0c1e 0x29e2408ca0b1003 0xbe415c4815828a) (w 0x1bac1c286c49033 0x1c0c8481d8cbe 0x109c2b74821801a 0x2216200891e904b))) (q (q (w 0x252e2f885f3123d 0x262e00280d713f9 0xc0a53cc3530c41 0x10d41fb4aad8a42) (w 0x2aee02e84469573 0x26e255ec4890906 0x2afe3368675045e 0x2b0641d8a351079)) (q (w 0x41c561c1010df9 0x1bfa563c16f158b 0x1ac454b4ac986ea 0xf541e5873e9597) (w 0x2b364fa883c8797 0x138a51ec5871479 0x25a44174acf81ae 0x1d8a568c41f084e)))))) (q (q (q (q (q (w 0x1c3f94ad38dfa 0x247a56ac00d0022 0x2b3441d4ad783fe 0x2b662ff8a3e959b) (w 0xe2a490c2a51241 0x17fc33a8adb84ba 0x2b7e31b883c95bb 0x20ca570c435090d)) (q (w 0xfc42974ae38dba 0x15cc264842895cb 0xd1456a4ae78ae2 0x1222574c837067e) (w 0x2bae02e8003130a 0x1bb440a867f0ae1 0x2bb633f86ec902b 0x14b2577c0f302d5))) (q (q (w 0xc40c64af181e6 0x24ee152893a95e7 0x10a257ac7470ee9 0x1d1c3bd4af78202) (w 0x2bee1108af98c8a 0x2bf638787730bf1 0x24da57fc05d0fe5 0x247a49bc51b00ee)) (q (w 0xf72580c6430c82 0x14a2581c6fd0e9e 0xbec2944b058976 0x2c261b3838a960f) (w 0x20562c381451029 0x15c2585c3350db1 0x262a586c1430b0e 0xf24297498b81ba)))) (q (q (q (w 0x2c463a683de961f 0x133256ac83715a9 0x11ac2d04b1393da 0xf7a58ac5170ade) (w 0x22439f43df8042 0x2c6624985a0962f 0x1b1c36181e70bf1 0x2c762d6861c9637)) (q (w 0x2b5258ac4c31629 0x1d341ef4b1f852e 0x167c38a847508e6 0x18dc3744b218a8a) (w 0x149c06b84e69647 0x8843224b258a5a 0x2b9a593c6e90dda 0x50c0b5816d003a))) (q (q (w 0x12543c881710fae 0x2b9e3f888350b4e 0x1782322c7790c89 0x1bf23bcc3e70c02) (w 0x2b9c3da4b298112 0x21042a285410a92 0x45c0e84b2b8b4a 0x2cae2c18b2a965b)) (q (w 0x20f2597c3e70bc1 0x1d7c2664b3194fa 0x123c2b983b50292 0x20d421388250b4e) (w 0x1b6c41d4b339056 0x14e42a28b33166b 0x2104595883f0a82 0x11d41ef84729657))))) (q (q (q (q (w 0x2cce14f867487bf 0x11e2595cb2b0b49 0x2cde1ea851b003a 0x14b2595c5831655) (w 0xbac0dd4b39822e 0x175c36481dd0032 0x12442f8840908ee 0x20ac41a871f076a)) (q (w 0x20a40b98a9e8e3f 0xb1c3a3819506ea 0x1b0c37581e70be2 0x1d7c26786a1145a) (w 0x16442c687d70e3e 0x1fc441588350c6a 0x145c28d80c709de 0x11342394a9f87a6))) (q (q (w 0x1f437e4b3b88a2 0x11dc2398791009a 0x20ac336848d0966 0x1234505407d8fe2) (w 0x1bf259ec5cf106e 0x11dc239804d003a 0x2cfc03e8b3c967f 0x269c28d8517018e)) (q (w 0x20ac3f8883107a6 0x1b0c2f485f10e92 0x1c7c3af84cf0d42 0x13bc0638a9f1676) (w 0x20d41e985170a36 0x20c459588411056 0x31c267407d934e 0x111238fc5170a36)))) (q (q (q (w 0x1b7441f4a9f88b6 0x1dcc58d4b3d9066 0x1a8452c8b418e2a 0x20ac41a8b3d0b1a) (w 0x19544d38b2b1082 0x1c7a03ec58900fa 0x5d44144b3d93da 0x2d1624985a89687)) (q (w 0x1f64d3807d107a 0x1a1434180cd0995 0x2d260aa87f2968f 0xe2a5a5c3790019) (w 0xdd43758b4d843e 0x1e445a1831d032a 0x1f5c3f88835092a 0x1342194b438b22))) (q (q (w 0x16b45a7c47708e6 0x1d745a18b470ba2 0x1d0c3a389770eaa 0x1a8436185f30be2) (w 0x16344158835145a 0x12442498b410b12 0x16242c6882b106a 0x1b7441f85a90d42)) (q (w 0x143c59588331082 0x46c57245d180fa 0x2b9626f87f28e87 0x1bac1b381731051) (w 0x20ec2d68b210c2a 0x143c41588350dbe 0x1f5c350858d0a82 0x20cc2a487b50b22)))))))) (q (q (q (q (q (q (q (w 0x1a844bb875d168e 0x143c41588350b1a 0x21042e885410a8a 0x14b203ecb2b00fa) (w 0x113430e45d18792 0x1f441f4b2188aa 0x1f659588330dba 0x1bfc3bb4b438b4a)) (q (w 0x2d4e36f883296a3 0x1e44339829f14ed 0x18541ef848d092a 0x25dc3a6875d168e) (w 0x1bb431a863d0e2a 0x173c5a9883b0dd2 0x14e42a2882b106a 0xf7e41f86a10a82))) (q (q (w 0x1dee3a3877b164d 0x184c3bd848f0b4d 0x15042a2882b106a 0x2d1a3bdc6a10caa) (w 0x20ec2d6863d13da 0xf7c41c86e90ef6 0x20ac41a883f0d42 0x1b742a085390a8a)) (q (w 0x2d0c595883300fa 0x33456943df9082 0x6e43418685168e 0x174c2ec80470d7a) (w 0x45c1e487f3104e 0x2a9c294852714de 0x14e429887f11056 0x3362a487b50a82)))) (q (q (q (w 0x2cc23bdc6a11645 0x4f203ec07d07be 0x103c2f143df9322 0x21439f49918bce) (w 0x29de1f8852c93db 0x2a9e08a81110fe5 0x2c9e13b8321070d 0x19da53cca790ae5)) (q (w 0x41c2144b2b8c6a 0x2d561e985169687 0x5ba5abc6bf0dd9 0x190432e4b5981f6) (w 0xefc1f38b248c83 0x2cae2f48b2a96b7 0x2afa5aec3670711 0x2c125afc3bd0c02))) (q (q (w 0x12ec3434b6181e6 0xf1a5b2c2a516c7 0x2b725b3c5950b26 0x1c941044add94c6) (w 0x1d444bb4b698e22 0xabc3434b6b969e 0x163457a85fa96db 0x16a40f284050b12)) (q (w 0x2dbe32e86610b4e 0x2dba5b8c335072d 0x2dce41e84930c6e 0x15ea5bac6e30c39) (w 0x116c5098b778a3e 0x19b455f8a930786 0x16ec2ff85e116be 0x2dee1b886ee96f3))))) (q (q (q (q (w 0xe40e84b7d8b22 0xaf25bfc5e30bc2 0x2e061848307059e 0x12342498ad91079) (w 0x15442964b83906e 0x14c436a4b8587ce 0x2e1e1c485a50616 0x249a5c4c30b0719)) (q (w 0x2c7c25b492789f2 0x2e2e337866d03e2 0x20a25c6c30b0da5 0x40428e4b8f868e) (w 0x18241e34b91898e 0x124424789ec9727 0x145c2398479097e 0x27b61e98b371722))) (q (q (w 0x2cde2a8854d078d 0x17825cac5110d05 0x18145974b978c0a 0x2e6608d8a76965f) (w 0x2e6e2f0840d1525 0x15662ac8557078d 0x1b4c18182d50d6d 0x4243da88270676)) (q (w 0x2c5a5cec0f301f6 0x27b423c8533010a 0x123c24883d31722 0x2c5e2838a1293db) (w 0x23f25cfc5ff152e 0x284a47ec50108be 0x169a5d0c3bf0c12 0xd1c36c4ba38afa)))) (q (q (q (w 0x2dfc2688b06974b 0x284c54986d90bc6 0x2c1e2ff8ba1151a 0x1aec415883516dd) (w 0x2b942934ba78b9e 0x2e9e31b8ba695cb 0x20b4583883d0926 0x2ea603e8469106e)) (q (w 0x12345bc81531691 0x16942c885a90fae 0x17841f88469106e 0x1f441685bb0bfe) (w 0x1f423485ff1736 0x20b42dd8ba90a62 0x20d42e78b731076 0x20ec03e86bb1056))) (q (q (w 0x32404286f08faf 0x1baa5a4c16f02d6 0x1a1431a861f069e 0xf0c35a869f1716) (w 0x20fc50986d10db2 0x28ca5b9c8371742 0x16b40b7816b08e2 0x149c29684bb01e6)) (q (w 0x174c1e483d31062 0x1f42348b730bd2 0x20fc3eb88390b5a 0xaa43424a339076) (w 0x1fc441a86ff0d52 0x162435386e896e7 0x8642f78b730e92 0x295430f865d0cc2)))))) (q (q (q (q (q (w 0x2b0424986370846 0x16b44158835107a 0x2dd45a34b739076 0x2dd655283d308d6) (w 0x1d1c4bb87750eba 0x1694248848f0b12 0x28cc29885ad0b52 0x1f5c41c8b730caa)) (q (w 0x1f435d882b106a 0x2d4c41d8833107e 0xf4c4f684728faf 0xbfe18582fe93db) (w 0x8c0dd86fb0e41 0x299c28d842b03be 0x27b42e985d91722 0x1fc4415883507a6))) (q (q (w 0x2e9c41e41bb8b5a 0x11a441b8b83160e 0x20ec41685bb00fa 0x1d1c3ba8aa49467) (w 0x6ec21185370a66 0x20ac41a83d313da 0x2d220ddc5ad0fe2 0xf241eb852d01e6)) (q (w 0x112424885d312ee 0xf1c2d386a70bd2 0x13ec34186891426 0x20c45d08a7b0976) (w 0x16b45b986550376 0x20dc4168a331072 0x11a43f8882b106a 0x20ec41f807d0d76)))) (q (q (q (w 0x1f5c2be8aa30afa 0x1bba0ddc83316a6 0x1bf43ac44238cb2 0x11dc5a780850112) (w 0x2b9a3ebc3d31722 0x14ec3da85330a6e 0x2cfc28e49ed962a 0x10a441e83d50926)) (q (w 0x1a2434f80c9152e 0x1fc42e785af0d06 0x1d1c3b687490986 0xf5641588350842) (w 0x1b52210c5e90bad 0xb7c35b4a33865e 0x28bc1ea857095cf 0x130c58a85370a66))) (q (q (w 0x160c309883f00fa 0x2a3456a43d58376 0xf0c5c586250c92 0x2a5c50986d90d6a) (w 0x6ea583c8370bfe 0x2c1c41e849314ca 0x11a41ea883116b6 0xf560dd856500fa)) (q (w 0x27b641f89ed0375 0x12ec41e8ba114f5 0x53c53285710926 0x160c1ea89ed1062) (w 0x1f42348837105a 0xce436c43d58376 0x1ada583c60713db 0x15d258ac60d033e))))) (q (q (q (q (w 0x124c3ff4b49883e 0x2de641d883d16e7 0xf34027863d0e7d 0x174c311861d07ae) (w 0x2de42ff88390b5a 0x209426084c9149a 0x1f43f8882b106a 0x160c41d8427107e)) (q (w 0x20f2260c5e90376 0x1ba431a86371716 0xefc1e1869f0d6a 0x20dc50986d10db2) (w 0x160c41d807d08d2 0xf561ea84c10376 0xf54260c53114bd 0x130c5aa41bb8376))) (q (q (w 0x2de6246867287ab 0x2dfa519c6b31465 0xd9c56e4a8d951a 0x2e0e2098b5e95bb) (w 0x5aa5c5c64b15a9 0xcec36a4ba781f2 0x2eae29d85a89753 0x2b8a5d6c33b0f6a)) (q (w 0x6ea5d7c1bb0982 0x12344f54bb18db6 0x2ece2c185a10dd2 0x20f42ff8a970d3e) (w 0x160c5d7807d1632 0x20f45b98b349633 0x6ec03e85e90bfe 0x2ede54b8b30976b)))) (q (q (q (w 0x2c4c24883fd08e5 0x18f452684ed0196 0x1b6c41d8427104a 0x20d45db869f0dd2) (w 0x1f40dd86791056 0x2c6658c8583175e 0x20ec41284bb14f5 0x2cc62c18b30976f)) (q (w 0x2cc430486db176d 0x1f40dd8469105a 0x2c644188583175e 0x2cc62c18a7c9633) (w 0x11cc27683fd1625 0x7c458f4bb78b42 0x123424a86770f22 0x18f452680cb176e))) (q (q (w 0x2ec441d8427104a 0x1ba431a8b31107a 0x1b4436c869f0d66 0x19e441588351632) (w 0x160c5d7807d0376 0x12400f873e8cef 0x12f42628491091e 0x20943ee8a4d08f2)) (q (w 0x2cd41e98583084e 0x2ed441c83d30bae 0x1fc441588350bd2 0x1b4403e44bd8376) (w 0x1444534407d975e 0x1ba431a8bb30cda 0x209431b883d0b06 0x1ba45d8883b084e))))))) (q (q (q (q (q (q (w 0x12f42c1807d0d3e 0x1f60dd8ae30cee 0x2cba0ddc3730711 0xdc440a44bd8b6a) (w 0x1f7632383c68cef 0x27ba40ac3eb0bc1 0x10341fb405380a6 0x53c52649ef8906)) (q (w 0x20e42d685d294d3 0x120c4b48ae38792 0x2acc57185269633 0x1dc4974ae38976) (w 0x20bc598c487163f 0x107c5344b3580fa 0x53c2b84baf966a 0x2ece35a86d49763))) (q (q (w 0x2b5614a8ae915aa 0x1cb613e870f0e59 0x24961f689250a59 0x2c6420f8ae30add) (w 0x2ba6048848a95c7 0x2eba5dac4fd078d 0x2443f94baf94c6 0x17fc0e94bb7812a)) (q (w 0x1ffc41e4bb98c16 0x2a325ddc5e90bfe 0x2eb65dd86d9175a 0x1bc42f483d90ba5) (w 0x1a2434f80c90da2 0x2c625ddc5ad0d06 0xf1c2f4843514c6 0x20ec2dd8b2f102a)))) (q (q (q (w 0x20c455984d10dbe 0x20bc41f8837105a 0x2ebc5a94bbd80fa 0x9744b2882896a7) (w 0x18dc32f835f06ce 0x17a42ff883d159a 0xcec54649659076 0x9dc5c74a8d8db2)) (q (w 0x1a7c35486ff0daa 0x197c3748749043a 0x20f456686370932 0x1ed454685e90bfe) (w 0x20d429b85330a76 0x20ec5d687f11056 0x2ef45a985bb0b4a 0x20cc551883f105a))) (q (q (w 0x2afc56f4b8f975e 0x284c34f83c30dd2 0x2b7e41d88370da2 0x174c22083c915c9) (w 0x2b9649285ad1632 0x20ec57285e915bd 0x1b7c2d3848d107e 0x20cc03e882f1062)) (q (w 0x16943728b94977b 0x97456a88290716 0x182c31a83c70ce6 0x10d4560861d1742) (w 0x174c1e48483083e 0x20dc4168adf0bd2 0x20ec2d6807d105e 0x20e45de86df107e))))) (q (q (q (q (w 0x2ebc5c78a631066 0x2bfc2444ad59546 0x2b7e1f58969124a 0x2bfe34f830b0dad) (w 0x261401b802d0279 0x145c01283dc805b 0x35c2964b8f8a32 0x2b7e55983eb15be)) (q (w 0x2c925cac9a70b49 0x2b7a5d7c3bf07c2 0x2ef603e882f1546 0x15242968aa70f69) (w 0x24943f94aa78a62 0x2a8425d856e977f 0xc422381d10786 0x1224568841900ba))) (q (q (w 0x20ec56a8adf12d2 0x20541f585e703de 0x20bc4168b530b76 0x1682568c83300fa) (w 0x2b4656885a1891a 0x14b43da80031659 0x2a9e2988549154e 0x1344596c1191495)) (q (w 0xc41e387f303a2 0x122420c84350882 0x20dc4168adf12d2 0x16845e0c1ef07d6) (w 0x179c0f78aa715a2 0x2b5442083eb102a 0x20bc4168b530b76 0x1a8437645a180fa)))) (q (q (q (w 0x2b542d08b9495a3 0x2f0e20a89228b43 0x20bc41e85eb15c5 0x20cc41f883900fa) (w 0x2bbc2944bc58a62 0x1a0c30e84bb0ada 0x2b8c50586bd0c6a 0x16942988baf178a)) (q (w 0x1f441788371066 0x20fc42088390b5a 0x1a0c35e8ae48adb 0x169429880cd0976) (w 0x1f4417856d0aca 0x20fc42088390b5a 0x33641d8b9514c6 0x3322b6c7150e99))) (q (q (w 0x33656a8b530b42 0x168613982770dfd 0x17ce2f981b10ba9 0x1cc23a6c10902dd) (w 0x107c2434ad58586 0x2b9601881d095c7 0x2f163a3877f0d5d 0x2ef21eec02107b9)) (q (w 0x20dc2da89151786 0x245603e882f07d6 0x2a325deca6315bd 0x1ed44b286d10d16) (w 0x1b6c5de88310a76 0x210403e882f0a62 0x13d42128bc492cb 0xdac52a86e914f2)))))) (q (q (q (q (q (w 0x20cc41d8637159a 0x20ac41a86dd0db6 0x259441c883d0cf2 0xb3427a8bc4884b) (w 0x2b36207848292cb 0x14a25dec443090d 0x1ba25e1c4e10232 0x16924b2c6ef12ca)) (q (w 0x1972212c0cd084a 0x20ec31b86e90d7a 0x2b7c246883d122a 0x269c298807d105e) (w 0x5dc41449158d76 0x128c24c879114a6 0x2d4c41d86370cba 0x15143f8882b106a))) (q (q (w 0x20e42f585490f6a 0x20f406685a5122a 0x10dc4874425884a 0x1ed622d866c8f23) (w 0x243e25385ff12d2 0x120a48ac4391661 0x129c4e84a53886e 0x2acc348881493a3)) (q (w 0x1a72598c5ff152e 0x1ac429486d505f2 0x24545df4b5389a6 0x182455f4915894e) (w 0x281a5dfc3c70956 0x7c45c54a078956 0x19b433a8abf0d66 0x2e2e2ff8a970db2)))) (q (q (q (w 0x2bac5e3c6dd088d 0x2bae5df83bf07ee 0x1b742438b1f1065 0x2d4c3f98bbf0872) (w 0x20b42db88371786 0x249442086db1662 0x10e603e882f0a62 0x29a427086151201)) (q (w 0x17a436e8833122a 0x10044b286350cda 0x19e441588350b4e 0x1b6c41d8b311072) (w 0x1f441788410a62 0x35415c47f38892 0xae629486d50d3a 0x1fcc5df84d30d62))) (q (q (w 0x1b6c2db88370872 0x21042988b31105a 0xae221cc07d105e 0x2efc26986b116a6) (w 0x1b6c2db8439094e 0x20bc41b882d1662 0xae6298884100fa 0x20cc21cc41f1475)) (q (w 0x20b41de8ab907ee 0x20b436d8b8b15d6 0x210429882b9106e 0x1694531807d105e) (w 0x19d215cc425019a 0x2aec24445b783e2 0x156a3f9c3eb12d2 0x242a2adc3bd0786))))) (q (q (q (q (w 0x134c4e849018212 0x20dc4168ab315be 0x29e420f8b34922b 0x123450586350dde) (w 0x29a635d88370b4e 0xef453cc3e11579 0x20ec2d38a69091a 0x245436e86db1066)) (q (w 0x200248ac07d105e 0x1aec5ca480188b6 0x1ed63da8abe94d3 0x122a400c8011415) (w 0x24545344a0b883e 0x2af42078abe922b 0x12ac1de86dd0db6 0x334551891494d3))) (q (q (w 0x2f02066c2b9084a 0x20542f385e91506 0x295402942b987d6 0x20d42d68ac10c3e) (w 0x20f431b807d1056 0xae441740539076 0xf740b742b980fa 0x1340b643dd8a36)) (q (w 0x1096103814b0c42 0x25dc3a08ac507b9 0x16242cf849f0e92 0x14e42d443dd8b1a) (w 0x10941ee8b6f122b 0x14c41c82b91062 0x20ac41a883d0c6e 0x16342c4807d0fe2)))) (q (q (q (w 0x160c41986df1076 0x17fc40a4053819a 0xf762f48abe8573 0x121c1e484350ba6) (w 0x12042bd4a838912 0x187a560c52f1577 0x1a0c34486e306aa 0x3cc09f8ac10976)) (q (w 0x2a0c03b816f02da 0x123415c88390b5a 0x14c41d857d0b52 0x160c41986df0b76) (w 0x20bc41f882d019a 0x10bc30e4ac580fa 0x18d43a885ad084a 0x123433689771682))) (q (q (w 0x1b0c2d485e90806 0x109642086a10caa 0x16244158835158a 0x16ec029883b0b1a) (w 0x3342c188330dbe 0x2b1603e883f105a 0x2efc2688a170af5 0x1dc09f8a83094e)) (q (w 0x2c6250bc16f02d6 0xfb4509895b0bd2 0x14a429684d10af2 0x20e42d68a1701e6) (w 0x16ec41d88370572 0x20bc41f882d0dbe 0x180c553483780fa 0x285e1f588150bce))))))))) (q (q (q (q (q (q (q (q (w 0x285c41c85ad168d 0x1a842a289770eba 0x2b1429888371082 0x15f441588351062) (w 0x1f4417858d0b12 0x1b7c2dd80531076 0x20b406685831066 0x2e7428d4837907e)) (q (w 0x2afc2f083c30792 0x285e41685bb0bfe 0x1d241fd84030ba5 0x41c080814b0dfa) (w 0x2a0c03b816f02da 0x123450b88390b5a 0x1fc441588350b52 0x20fc41d807d105e))) (q (q (w 0x16244158835084a 0x14c41d807d0b1a 0x160c41986df0b76 0x20fc41b882d019a) (w 0x5ac0a58bba80fb 0x16b455285110a2a 0x20ac41a8bad1072 0x269c29c85310fe2)) (q (w 0x1d1c3ba85370a1e 0x1f42cf853712ee 0x16ec0298655106e 0x20d441686df1076) (w 0x20cc2c685891056 0x14e41f80cd0b06 0x2a5203ec2070c45 0xfbc2f24425839e)))) (q (q (q (w 0x1b740294511839e 0x14e06685831066 0x139a066c4f909cd 0x35c55947f18a9a) (w 0x292a416c3eb0a5a 0x248a417c0db01a6 0x2e5a419c5e10832 0x7a40e8483587c6)) (q (w 0x20e623083c6906f 0x16a4364865b0719 0x269e26185189077 0x5ba50bc4c30a2d) (w 0xa941804aa781e6 0x2b7e0a28570958b 0x11943364aeb8986 0x17fc2f04b19878e))) (q (q (w 0x2cd636e8a129663 0xe5a5a9c3450db1 0x140c35b4b6f84ba 0x1b4a5cac6d31717) (w 0x13fc2bd4b9785be 0xd406b818c973b 0x2eee1f6852c975b 0x111a5e0c32310b5)) (q (w 0x95a254c48b0952 0x13e44944bc983f2 0x2f2e50683ed0a5a 0x17d62fa85f71601) (w 0x121a5e6c5490b49 0xc8c1c44bcf8132 0x51c0a586fc97a3 0x6ee18e81ba97a7))))) (q (q (q (q (w 0xdcc1c482c90dd9 0x97c13286f897ab 0xd8418d838897af 0x97c132819497b3) (w 0x4400687f697b7 0x93c41b4bdd90a2 0x1c5ee48378062 0x2f7e049825897bb)) (q (w 0x95a5f0c29104ad 0x19a412b4be38c62 0x2f9614282568cd3 0x21525f3c0990915) (w 0x13e42714be98dbe 0x277c0ea825a97d7 0x2fbe0268a5097db 0x96a5f8c03904b5))) (q (q (w 0x94a4e3c259138e 0xa4412c4bf3842a 0x2fde0e185e297eb 0x2b3a5fcc6290ce5) (w 0x11642234acf89f2 0x157c1df856097f7 0x15864288bdc8abf 0x7525eec37b06f2)) (q (w 0x70c1294bfd83de 0xcf41a1856097ff 0x30060a1816c8687 0x1222601c3e3078d) (w 0x15ea602c3ed012a 0x120c24588fd00b2 0x2c5c3684c078882 0x284c58a8a1a962f)))) (q (q (q (w 0x2c5625584829427 0x1d52604c69f0dad 0x2eb42964c0b8e22 0x6ac1794c0d8a4e) (w 0xab41784c0f8bce 0x304e257817a9823 0x30560ce82851331 0x14b260bc66b04ad)) (q (w 0xfb450680cd819a 0x306e06a81909833 0x14b25fdcbfb0911 0x1baa493c489124e) (w 0x10341fa4c1d8c7e 0x137c60fc52f0a52 0x308e10d89bc9843 0x15ea612c2791611))) (q (q (w 0x72c1834c27888a 0x63c0c6825a9853 0x30b6189838c9857 0x17842f381ef03a1) (w 0x283427c852c985f 0x16ac3114c3187da 0x30d61f885e69867 0x179a61bc4190bc9)) (q (w 0xf242ec4c3987d6 0x30f61f58c2e9877 0x67c0f582bd0605 0x26f261fcb8103a6) (w 0x23720d7c1b7035e 0x16e43194c419342 0x15b41ed4c438db6 0x117c25c456d8736)))))) (q (q (q (q (q (w 0x311e15682ee988b 0x171c2e488151199 0x312e34a8ab29893 0xfac4ff89271495) (w 0x13e428f8928924f 0xe842df89bc989b 0x314620f8622989f 0x314e20c840f0a59)) (q (w 0x289416b83910691 0x8d40324a258daa 0xc45c04c558452 0x14c42e84c57987e) (w 0xc401985e698b3 0x317635086c498b7 0x29e262fc4a311d9 0x2c2253cc3bd12ae))) (q (q (w 0x6ac5624c6184d6 0x279a562c24306ae 0x103c24449e787ca 0x178a631c4ab157e) (w 0x6ac1214c658bfe 0xd5a633c5e304ba 0x30da634c2a706d6 0x268c3ee4c3787c6)) (q (w 0x283e0d58a0e8fbb 0x2612635c2031185 0x18dc3754c6d881e 0x1bd438e81be98df) (w 0x31ce206898498e3 0x19b263ac5ad0d09 0x1fc3cd4c778c12 0xf4c23b4c798116)))) (q (q (q (w 0x31f624b866298f7 0x219263fc08b02dd 0x5043ef4c8194be 0x32160a087ea9907) (w 0xd5a643c49308e9 0x22c4304c8986ce 0x1eac14688709917 0x340038768991b)) (q (w 0xa040034c8f91b2 0xa044104c91850e 0x89410a4c93850e 0x63c0c68252992b) (w 0x325e0d4800d000e 0x95c129805915e5 0x325e0088c9695e7 0x1c00680110ff5))) (q (q (w 0x11844dc4c9990d2 0x219264dc66f0cea 0xfbc01d4c9d884e 0x32864c883f2993f) (w 0x218a651c5b50bcd 0x94a652c86b07a6 0x138a653c1f103d6 0x8344e34ca98a5a)) (q (w 0x128c4534cab84b6 0x72412d4cad892a 0x1fbc2a487ae995f 0x23242a487c29963) (w 0x32d6629860e9967 0x32de222857b0dc1 0x16c265cc47f0a5d 0x11ca65dc6ff0ede))))) (q (q (q (q (w 0x7241844cbd884e 0x33062cc8466997f 0x330e2c185910fc5 0x23a2662c6a11151) (w 0x1a843d54cc78d42 0x332e2d688529993 0x472666c2870351 0x962667c52914de)) (q (w 0x334e62d8cd1839a 0x3356017803504b1 0x1b4c36a84191535 0xefc54d86d899af) (w 0x336666b86b70a06 0x78416384511109 0x1bac374865d043a 0x6c01f48858cbe))) (q (q (w 0xf0c25b401b880e 0x101e1258300807f 0x329c12c805b0429 0x329e0f881eb033a) (w 0xf1a66dc5eb0cbd 0x26c60d4cdd8966 0x96418083070132 0x7d420c861099bf)) (q (w 0x80c30f4ce18d9e 0x339630385e299c7 0x121a673c06102b1 0x68c1bf4ce9887e) (w 0xcd4180437d86fa 0x33ae2d685d886ff 0x1842676c0391819 0x8cc4cc4cef882a)))) (q (q (q (w 0x1f42679c1a519e3 0x1f0267ac5390a76 0x37415e4cf78a92 0x1a4e16a869319f3) (w 0x305e20a8c170c19 0x33ee67a8cf71175 0x33f63df853b1135 0x259a67fc2d50601)) (q (w 0x103c53d4d0192f2 0x14ec3e54d038a4e 0x341e29d87ce9a0b 0xaf2684c05b04a5) (w 0x342e183830101aa 0x1f72684cd0904b1 0x1b6464d86d30a06 0x7cc0f782588fbb))) (q (q (w 0x31b460b84889a1b 0x318e1de8c629a1f 0x34461de844711fd 0x1b62689c60b1935) (w 0x146a68ac527081e 0x1b6467d4d1787a6 0x15743684d198a62 0xf042e683c50b92)) (q (w 0x215c24988489a37 0x347e04588489a3b 0x384152869f05c5 0xdc40ae83590dda) (w 0x1d2404186fc81c3 0xef41e1855c82bb 0x16ee1d485ba9a43 0x2b3a5d6c3a71759))))))) (q (q (q (q (q (q (w 0x141c5734acf8a42 0x19462e5865095cf 0x2eda54dc5c91535 0xccc1a14bb7812e) (w 0x33de29c8cf68687 0x208200dc1dd0035 0x12ac63b41dd8022 0x20861068be48957)) (q (w 0x2e825f2c11b197d 0x62c62743c18782 0x313e2a88d149743 0x2c4a49fc009127d) (w 0x17145e24b13873e 0x31361d38c4c978b 0x344a63bc9a119ad 0x6945214cbf833a))) (q (q (w 0x2ae61de8ab89487 0x17d2580c5c31601 0x3c60345f58b82 0x2f2e0048bca980f) (w 0x252a0d7c185035d 0xc051494b8b82 0x1409140a18142 0x6a40ee40a38242)) (q (w 0x48e2a88bae8243 0x343a0eec1a51829 0x8a43274baf93be 0x1bdc385808c8c9f) (w 0x335e0e48b80982b 0x175264acc9504a1 0xd2c1cb4d0f8b5a 0xe42ee8bfc8697)))) (q (q (q (w 0x1e2c24a87de9a27 0x342411482149a2b 0xcac1cb4d2384a6 0x349e1de89b89a4b) (w 0x34a600780130ff5 0x74a695cb7d0fc1 0x342c696c2bd000a 0x19ba698c2d11a5f)) (q (w 0x14b2699c5c90b96 0x1a5c62d4d3587ea 0x34e601783069a6f 0x31da693cd270c1d) (w 0x82c0cc4d3b8396 0x34a415a82b71932 0x34f668889849a53 0x34fe00681a90319))) (q (q (w 0x2bca6a0cd3b060d 0x18bc2dd4d4380be 0x178c4c886109a8b 0x17a41e489869a8f) (w 0x1c3c39b83249a93 0x1cde36e88c88e1f 0x17ea6a5c0970911 0xf242f24b5196a2)) (q (w 0x353e2ff86d29a9b 0x354650681d3060d 0xc026a9c09b1385 0xb541814d558566) (w 0xdc45684d578da6 0x356e36f88c89ab3 0x357647185eb11e1 0x357e46f85eb11d5))))) (q (q (q (q (w 0x346b0c0111855 0xa0414381a91922 0x3400887609ac7 0x359614382811922) (w 0x1c00680110f05 0x32842f34d6791ba 0x35a635088b89943 0x4726b5c4270c45)) (q (w 0x8341294d6d81a6 0x35c61af897c9adf 0xc0a4f2c29b13c9 0x130c3414d73822e) (w 0x35de0f78d0a9aeb 0x35e646e86a111b1 0x443c186a1191d 0x35ee6bc8007001a))) (q (q (w 0x1c00680110325 0x72c6a34d7d8b8e 0x3606008818c9aff 0x23b26c1c4fd0d6d) (w 0x161c4644d858d42 0x1a8442d4d878fde 0xd1414383969b13 0x183420a8acc9b17)) (q (w 0x27bc1d18482959b 0x36362f586c493df 0x2c2a6c7c0f70df9 0xdc1834d918a62) (w 0x36562d087489b27 0x34e26cbc523023d 0x104c36c4d398062 0x349c64d4d99882a)))) (q (q (q (w 0x366e08c83029a4f 0x121a6cec1cb0601 0x2c2a6cfc05b00c6 0x368e3058da1972a) (w 0x1b4c6d2cb8b0db1 0x36a61a286071b4f 0x35f26d5c3450da5 0x36ae3698dab067e)) (q (w 0x36b619783391af9 0x2e2c35b84fd14dd 0x36be33c86e09717 0x1f1c00680110f65) (w 0x1e126d8c7c7000e 0x2344008800d000e 0x36d6040892e9b67 0x36de0088007031d))) (q (q (w 0x4400680071009 0x6d442448a19142 0x5043f14db99146 0x36f60b6892f1b77) (w 0x17f26dfc5ff16fd 0x53c6dd4af595ea 0x37062138a3a9b77 0x6646e1c1d51a11)) (q (w 0x42407c87c09b8b 0x372610188549b8f 0x33b25e6cbcd0f9d 0x95a676c0030012) (w 0x372e0018031042a 0x371c3db80fb1095 0x373600680149b8f 0x3400880070ec1)))))) (q (q (q (q (q (w 0x446474dcf919a 0x37462918b9a991f 0x240a6e9c2a514fd 0x1fc4974dd58406) (w 0x376625786749baf 0x376e1e9808b08f1 0x308a6eec10905e5 0x377e12382430096)) (q (w 0x1ae26f0c141174d 0x9b41c54de38a06 0x379e25786709bcb 0x8226f4c2ab05e9) (w 0x37ae1ab8359009e 0x17140ed82c90329 0x37be3038b529bdb 0x6526f8c08b048d))) (q (q (w 0x2bc0214df38d52 0x172436840af882e 0x109c46f4df58b9a 0x37de23b847507a6) (w 0x23ce4f988f310dd 0x250442a81b511bd 0xe1c4364df9848e 0x37f631b8ce29bf7)) (q (w 0x27ea508c1a31421 0x1fc0b64dff892e 0x380e2c487469c03 0x259a1b9c3731591) (w 0x12643204e059a72 0x381e2d087808c83 0x169a704c58d1295 0x16243a444238846)))) (q (q (q (w 0x381c3574e0b8b1a 0x151452c4e078592 0x380e2c68e029c1b 0x342a707c113060d) (w 0x1db42d84e118cf2 0x2a560e68a949c27 0x6fa70ac4030d85 0x385e1218245003e)) (q (w 0x351a70cc0230379 0x1bfa70dc5e31a1a 0x1ba270ec317061e 0x1c6c70b4e1f9c06) (w 0x1dc2444e178df2 0x388e04a89aa9c43 0x3142571c07715c5 0x1b9c2d34c5183f2))) (q (q (w 0x95a712c6610dcf 0x5d43f04e278422 0x38ae04c82569c53 0x38b62a085451601) (w 0x962717c09b138d 0x1692718c09b0392 0x1bfc7058b5796ae 0x38ce0dd83891c1a)) (q (w 0x2eb25abcb570711 0x11042434e358882 0x1bc271cc0911c6f 0x70c6724e3b8296) (w 0x1916388864499cb 0x326a71ec1410fc1 0x187a71fc95f0452 0x252c2ea4e418c6e))))) (q (q (q (q (w 0x26ce2f489b29c87 0x1c4c353875f0995 0x51c0a786850d12 0xd9c644835903fe) (w 0x391e5ae88629c8b 0x392617a801f02dd 0x7fc0a38ba1020a 0x32241ac8e45040e)) (q (w 0xab41b38807115e 0xd64174816a9c97 0x22b40a78b5d1c9b 0x218c1b3884b0dba) (w 0x394636f88ac9c9f 0x394e456814f06b1 0x394c36f8e4b1169 0xab47238311061a))) (q (q (w 0xd9c4258e4f1172 0x12542d34e4790c6 0x393e3f085911c97 0x395637786190ae5) (w 0x395e48581731b8d 0x2f2272cc37b1011 0x2f260b6835b00ee 0x1e7272dc07704b1)) (q (w 0x6ac1294e5d82ea 0xa3c4fa88b69cbf 0x22d40a785831792 0x398636d86dd115a) (w 0x39841b88e570fc1 0x395e72386dd115a 0x190c3a487290411 0xd5c279858d080a)))) (q (q (q (w 0x169c4fd86630cc2 0xd64251814b0b52 0x942730c8af10f2 0x257417a80770356) (w 0x5cc0fc87c11b8e 0xd640a087e106ae 0x398e42588b9055a 0x22dc3ce84a31c49)) (q (w 0x389612e828f051a 0x38941cb830b05e1 0xdc43f081731b8e 0xde472c4e2586be) (w 0x22dc730879c9cb3 0x8e412e828f051a 0x22e4731884b055a 0x395c45c82ad1c4a))) (q (q (w 0x1b52712ce471096 0x299272bc6b3067e 0x16442d34e618946 0x1bc2732c4a31cc7) (w 0x2243784e67820a 0xd62734c1470296 0x39b61b88e6b8282 0x39be16882cf12f9)) (q (w 0x105e20e84170ce9 0x2ff2738c4991b29 0x1c6c37c4e738062 0x39de03b82569ceb) (w 0x1b1a5b1c69f16c5 0x31142434e7999f6 0x16142d34c4591fe 0x39f625185a69cf7)))))))) (q (q (q (q (q (q (q (w 0x39fe34f8531152d 0xd9c740c30b0711 0x1b642818a429d07 0x26044af8d4f0fba) (w 0x22cc43d88b1116e 0x3a161368b089163 0x17542ec83ff0bf9 0x268c23283c68bfb)) (q (w 0x16c46714e878ce6 0xa7c6ec4e898c7e 0x397603f8e5c9d17 0x3a3618b81ad05dd) (w 0x53c747c6dd1159 0x3a4645a820306b6 0x1f844ae81730f81 0xdc43f08e5d06e2))) (q (q (w 0x20c442586db1d22 0xbd23e0ce471c4a 0x394a748c24902ce 0x51c71d4e538dbe) (w 0x6b4749c6f91c77 0x31a4748836f0366 0x22d274ac35d06ae 0xab474a82031ca6)) (q (w 0x394e43c88af100e 0xd4c3f08e5d02d9 0xab474a8e5306e2 0x22bc43c87c11172) (w 0x3894418884b100e 0x3fc73347c19c8e 0x38962c186ec9097 0xd5a723c25d0489)))) (q (q (q (w 0x1dbc7444e538406 0x16bc35286849cbb 0x1bea352c76d032a 0x90a733c0870106) (w 0x14047434e8983f6 0x22b42c18b569d0f 0x3a5e45d86dd06ce 0x16a274cce0317b5)) (q (w 0x1bfc70585451c2a 0x2b4458486eb043e 0x201c457887906ce 0x3a5c6b488b91176) (w 0x22ec5ae8321063a 0x2c2412e8bc89d2f 0xd9c36e88ad029e 0x3a760a78bc89d37))) (q (q (w 0x3a7e38a87670a95 0x3a8633986350ddd 0x318412e879d095e 0x3a3c1b385831612) (w 0x22da751ce9b1062 0x3a6c4188ea31d0a 0x19d43258b929d47 0x12c466e4b938ce6)) (q (w 0x3a3a752cb9319bb 0x3a8c44d808b125e 0x2b52747ce9b1062 0x3261ad83570192) (w 0x22b256ac36715b5 0x3a6e1b386df1d3a 0x11ca5c3ca9d170d 0x1d2421983cd0922))))) (q (q (q (q (w 0x2b5474d4e9d8eb2 0x380c3ba4e9b9062 0x33ac2ea85fd07fe 0x35547024ea38b5a) (w 0x6ac12c8d0b1a12 0x7844588b871d46 0x2b541c48b090616 0x22bc43c8e9b116a)) (q (w 0x22e474b86bb06ce 0x19543e088311d1e 0x3a8e079890a9c0b 0x1ca42d082a91bd5) (w 0x342466a8c1a8e53 0x37ae0e58c290602 0xd5437586a91c89 0x22cc2d68e411792))) (q (q (w 0x201c4578e831bd6 0x20c445c836710f6 0x22d431b8e8f0f82 0x2c2413b825d1d36) (w 0x3902418ce05116e 0x374c7294bc98b5a 0x97465f88b10b9e 0xd9c5c348b19612)) (q (w 0x22b46e9c583170f 0x22c2702ce970dbe 0x1f041b388b71d06 0x381445a8e970472) (w 0x218c4188e851062 0x31dc16a8cd89063 0x381649d83589163 0x1a22722c48d0b51)))) (q (q (q (w 0x34245f94e8f8b5a 0x24ee49d816a97e7 0x2a3a4b3c10f12cd 0x3241c44a8f83ea) (w 0x180425986749d2f 0x5bc0118e3a9d37 0x3a9e045824902da 0x3aa616882d70601)) (q (w 0x2f6a755c08b125d 0x7046854ead9cce 0x2b8e57186209d5f 0x5bc0d580f3060d) (w 0x1f743374eb18492 0x3ace35087ec8fbb 0x232275ac3150fb1 0x89c0b24eb78b06))) (q (q (w 0x14e424a88aa9d73 0x96275dc5a50b4e 0x182c42b4ebd8136 0xe7c28e4ebf8ac2) (w 0x9640294ec18736 0x1dc0d5823f1d87 0x26c6684ec584ba 0x3b1e13a838c99a3)) (q (w 0x592764c09913bd 0xc3437c4ecb80ae 0x8cc115895e9d9b 0x3b3e645816e8457) (w 0x1eb2768c09b04b5 0x3aee75d85a50a72 0x16443f78d151229 0x17fc42b4ebb9d76)))))) (q (q (q (q (q (w 0x10740214ed390a6 0x1e6c24987a89dab 0x145423b4cad995a 0x3b662d4816f1daf) (w 0x1694251853911dd 0x2040b74edb8b4e 0x3b7e29d87b89dbb 0x16a42c184951139)) (q (w 0x10642ae4ee18b4a 0x3b8e36a86d30a02 0x12bc305829d0ce9 0x3b961418256853b) (w 0x2f064e48bc10f6d 0x27264e489f90f71 0x9624fcc0fb18fd 0x36da773c2890382))) (q (q (w 0x15c26dbc1a9001a 0x113452845138a26 0x3bae0da82469dd3 0x13b4225808702b9) (w 0x15c42b98c010992 0x16142d385a50802 0x3bb645c815d8286 0x144e2d2851302d5)) (q (w 0x16940b585690a31 0x323e46c8c8e8ad3 0x3bbe3d683150f25 0x18ae031862b153d) (w 0x1e7a54fc18d0601 0x162c3a44ef18b06 0xc841b9458b8b1e 0x3bce0a785128b1f)))) (q (q (q (w 0x3bd644e81450fbd 0x1c7a77bc1c71a15 0x8f44974ef987f6 0x53c1b38b0906b6) (w 0x3bf61a982449df7 0x17043614eff82da 0x1c0c3824f018b8a 0x1c162ff86d88e07)) (q (w 0x3c0e45681091099 0x1ba4376845315f5 0xea41d185e095f7 0x169c22585729e0b) (w 0x73c64f4f078b02 0x1060208113012a 0x201c4568eed0fc1 0x382a64fc879115e))) (q (q (w 0x446e64eed86e6 0x16443f64dcd800e 0x2a7e0c88a9e9e13 0x2324785c5831de5) (w 0x3c3e4e788ea9e1b 0x432788cbd31c15 0xad46b9410d8e1a 0xb0c193470d865a)) (q (w 0x5b41a98ea69e27 0xd840458eff17ae 0x3bfe2018bc49d4f 0x3c565eb871b037d) (w 0x1fa278bc2c90dd5 0x1b5278cc7df084e 0x176278dc3410d66 0x12c37d4f1d87a6))))) (q (q (q (q (w 0x229431b88a69e3f 0x3ad675a87ee9e43 0x3c8e42483151155 0x15862b083151acd) (w 0x1daa52cc53714b1 0x3c9600680070022 0xab4793c4c30d11 0x202c43e891e9e53)) (q (w 0x223c48f4f2b917a 0x326a796c81b11a6 0x230a797c66f0466 0x25d41944f318b06) (w 0x3cce35986d292eb 0x1d2279ac4bf0e7d 0x21c0b386fd1e0e 0x80c5404f378106))) (q (q (w 0x16143ed4a81854a 0x3cee119866e9e73 0x10b60a6842d0ae9 0x343a79ec2231b6d) (w 0x5cc3f44f3f836a 0x3d0e0a0816c9e83 0x3002727ce4f0f39 0x22c6de4f458116)) (q (w 0x23aa7a4c89d1e8f 0x3d2e46f88e71b1a 0x1fbc7a6c141135d 0x3d4610188e69e9f) (w 0xf7e08b83df1ae5 0x3d4e0cf81a30541 0x1f7a7aac59114f9 0x31e46de4f579cda)))) (q (q (q (w 0x3d6e2d68ce29eb3 0x3bcc2c28dd70f15 0x3d7e03f8c009ebb 0x15a629d80fb0ad1) (w 0x4400680071019 0xe5c14f817a9ec3 0x3c9646a8f249ec7 0x3d963df85491155)) (q (w 0x31c27b3c1751959 0x198c12385f7030a 0x53c4644c7184de 0x3d8645f8f609ed3) (w 0x1e227b5c5491acd 0x3d9424a87ad0a92 0x37327b6c5a50b4e 0x5d43c44dcd8f46))) (q (q (w 0x3dc60ba879e9edf 0x1fba7b9c1750f59 0x16443ef4f758b22 0x3de62c887ea9eef) (w 0x1e727bdc5831ed9 0x3ddc2d24f7d9c02 0x304c3394cfd99fa 0x3e0645883069eff)) (q (w 0x169c7b284931211 0x330c2d24f838b4a 0x3e1e5168c8e9f0b 0x3827c4cea91a15) (w 0x73c08f4f8b8282 0x3e3653f83010606 0x5d47c7cc7902dd 0x49c2878cfd01f6))))))) (q (q (q (q (q (q (w 0x5d463c4cfd93f2 0x3e4e62081209f23 0x3ec49bc93702dd 0x33f47cbc48d1f2b) (w 0x3e5c2d44cfd8b52 0x16a424689369f33 0x2e6e5cd8b0a926f 0x3e6e1bd83791ec1)) (q (w 0x22727cecef31189 0xf8c5274f9f9216 0x1ad418089d10aba 0x5d46d08b0b05aa) (w 0x3e8619a8d4f0bfe 0x16a27d1c07f02dd 0x24f44624fa5995a 0x5aa7d3c5831de2))) (q (q (w 0x5d47d4cc7f1906 0x33f629d8cfc9f57 0x3d8c7c680131f41 0x17fc6d082df05aa) (w 0x3e3619a89a11a9e 0x39b41cb837b0fc1 0x14a27d0c809052a 0xe460f4fad8a06)) (q (w 0xe5a7d7c3070a5e 0x27ec695825d1cb2 0x22d445b86370926 0x33ec5a24d2b9136) (w 0x27ea7d8c89b116e 0x5ea7d9c4a304de 0x67c1c083970532 0x3aac44d4299833a)))) (q (q (q (w 0x15443064fb5915a 0x3ede19a8ab70da6 0xdec1cb822d02c9 0x2f411883969f73) (w 0x330c7c142318526 0x5d463c816c9f77 0x32ca7dec165027e 0x32cc7704fbf9216)) (q (w 0x3db67b68f7b1de2 0x3d227bdc59702c9 0x2ec27a4ccc31762 0x3f0e7b08fc18b06) (w 0x3e0a7e2c1751ed9 0x49c7b64fc78afa 0x1a645568ab69f93 0x176c34e4aad8d1a))) (q (q (w 0xdec5b74fcb8da6 0x2dbe63c817b048e 0x3f3629386cb0bc1 0x3f3429185dd1615) (w 0xc0c1bf8fcb0d16 0x148c2f34fcb955a 0x17742974fcd85fa 0x2adc3698fcd060e)) (q (w 0x2ab47e586970d1e 0x3cc7a38f9e9f97 0x3d1e09383031f8a 0x3cc7e6cc7f1f3d) (w 0xa5479d83969f9f 0xdec0378fbc9e77 0x48479d8fbb1f7b 0x158c1e285050a02))))) (q (q (q (q (w 0x14a44bc83e70bba 0x1d0c7e783070a5e 0x3d1c15a82b70d32 0x1b747da81271f96) (w 0x14942f3474399fa 0x17744a84f4785f6 0xa542b183c70a5a 0x3ef24a8c1a50ef2)) (q (w 0x73c0c689511f8e 0x3f0c0778f470612 0x138426986951e92 0x3ed409383a70976) (w 0xcd41958cfd0dba 0x140c34e4f478e86 0x14a41f385df0ac6 0x49c7a383090a5e))) (q (q (w 0x3f340798cfd1f6a 0x177e36e8743066a 0x14a42988fc51f09 0x3f3407985df0d32) (w 0x3ed40938743066a 0x3e122efccfd0dba 0xa54298839706f6 0x1a3c7c98ab71f6e)) (q (w 0x1aec19a8a7f056a 0x33f436e8fb50472 0x5d47e447438bbe 0x27f450284bb1e92) (w 0x33f47da82390612 0x1d0c7e680f30bbe 0x39144084f478dba 0x3d260ba8fba9023)))) (q (q (q (w 0xf141e188111f92 0x307c1f485310ac6 0x3d1c34c852f0a52 0x177c3a18fcd01e6) (w 0x1b747da81270db6 0x3f1414c43e999fa 0x1d0e1988fcb0bbf 0x3ebc0f786930da5)) (q (w 0x32fa408c303060e 0x14c47d28f478536 0x2ab462783f50a4e 0x5d4408811b0db6) (w 0x1d0e3a183310532 0x177a408c1750531 0x3ed41f483310e86 0xfa636e8cfd024e))) (q (q (w 0x242c0798a810605 0x177e45686db116a 0x3dfa3a1cfa70b49 0xa545b8837b0466) (w 0xad4090868f1f6e 0x8e44d08fcb14fe 0x23ac7d987ac955b 0x1d0c7d3c5491212)) (q (w 0x242c7b04fb5824e 0x16945248cb09f77 0x3b41714fbd9986 0x20541d4868b13a2) (w 0x1a2e1bc83970cd6 0xa543358d7d1029 0xe5c4858f9a9f8b 0x1e7a345c68b1f8a)))))) (q (q (q (q (q (w 0x1dc03f848b0872 0x312a21cccc302de 0x33bc4d488151226 0x293c62484390d16) (w 0x29fc18085cf07d6 0x1b742ef81270472 0x3cea345c3e919fa 0x30e47da8a690c1e)) (q (w 0xad417e86971f76 0x177c55686db0d16 0x49c36e83e919fa 0x116c339468b81e6) (w 0x12bc14f87f312d2 0x312e1bc8d3e8fe7 0x1a2c69fc1751f79 0xfa42ef8127155a))) (q (q (w 0x1a2e0798cfd0dba 0x260a556c07f1de1 0x39843d64fb599de 0x49c2a48cb31212) (w 0x3f1e34c8a4a9f8b 0x3f1c0e986991419 0x14b27e7c303060e 0x1a2c7e74fd19066)) (q (w 0x1b7467e82390bbe 0x242c45645df87d2 0x5ac09f81648d17 0x1414280837b00de) (w 0x30dc3f985630872 0x64c6be8ab319c2 0xfac61c85e50d2a 0xbec19a832b024e)))) (q (q (q (w 0x1a2c08c811b0bbe 0x1b741f486db01e6 0x6944e8450599fa 0xe9c25d84d31f86) (w 0x149c2818aa0986f 0x3f0e4c18c370d3a 0x266462a813f02d5 0x11ec7dd8199052a)) (q (w 0x1ae41e18abf08fe 0xe8c292869d0b9a 0x29a43078e8b1f86 0x46408d80f30656) (w 0xcd417c86db0f0e 0x339c22c8f7a98ab 0x59422f859699cf 0x1bc673848b00b2))) (q (q (w 0xdec34e83a70332 0x26a47dd86b901de 0x49c11c89830872 0x339e0938fbc8873) (w 0x28041bd806f02c9 0x141c4d48fbb0332 0x149434e86b90a16 0x3cc34584390746)) (q (w 0x1e1c62a8ce702ea 0x1a2c08d81190a0a 0x33f411c80f305f2 0x177c19a832b0dba) (w 0x297a037c3e90db6 0x49c21cc8ad19f6 0x30dc52783088a0b 0x292c7e383eb0fe6))))) (q (q (q (q (w 0x30dc5274c558db6 0xc244fe8a0d07da 0xf0c7228abe986f 0x1a6429485310ac6) (w 0x315465a8e8b186e 0x1b6c093823914d2 0xcd4282806f07d2 0x33f436e85df0656)) (q (w 0x29e434a8922986f 0x173c52583eb1892 0x3f143a14a798db6 0x158a7bdc6dd18ab) (w 0x30c404a8ced1a22 0x344618489fd0006 0x14c47dec1751f09 0x3dec68886990a52))) (q (q (w 0x1bc2828c3714f2 0x33f409382390db6 0x177c19a83e90dba 0x14c465f874280df) (w 0x67454481e90e32 0x2ada2efc6db0662 0x3d1c3a185310d1e 0x20322efc6db0bbe)) (q (w 0x14c42d447439216 0x123423d852714f3 0x1dc0b74c379002 0x1a6461b80651a23) (w 0x57c0f786031512 0x29a41cb8c9b02c6 0xcc414c81a10536 0x8e40ce86db0426)))) (q (q (q (w 0x1fc0a7879e82bf 0x31520b1c16f02d6 0x4642ef874302be 0x33f4079868b0236) (w 0xcc440883e90dba 0x31da0afc12700de 0xa6636d8f470d1e 0x7a414c8c9b1ef5)) (q (w 0xc0c18381c703de 0x49c36d881102be 0x1be0378331033a 0x64a0afc3c30ac5) (w 0x3e7a14cc1190236 0xb7c5b8825d1be2 0xcd42ff8d4f1b42 0x177e1bc8d2487d3))) (q (q (w 0x2a260d182a102f6 0x3ea40ba8b6f1f76 0x1bc093823907d2 0x2cda1f4c1ab066a) (w 0xae44878b0b0752 0x117c7dc4c378bfe 0x26a40bd800d01de 0x24402c8a890972)) (q (w 0x1d0c221896913fe 0x366c1f48123186e 0x33f409386df0d16 0x29fc1bf89a100de) (w 0x2e6a077c3350472 0xcd443d8d2b0bfe 0x2cc42918b0a87d3 0x31fc402468b8bfe)))))))))) (q (q (q (q (q (w 0x2a245b7800c9737 0x26bc3ef4c558472 0x3d543f44d2b9906 0x34aa6f8c8a511ce) (w 0x31540ba8df118fe 0xfa46cd868b1736 0xcd411c8a7f1342 0xdfc01a85bb0356)) (q (w 0x38f44d74c5581e6 0x3ecc3ce81750fc2 0x8e445a8f8d116e 0x2adc2908c069a57) (w 0x26a41dc86b7031a 0xd44c18a890972 0x1e147a6877c980f 0x110404889fe9be3))) (q (q (w 0xfac60381751be2 0x20d46958d9b0d16 0x3bc2dd86e118aa 0x8e41bf8a7f006a) (w 0x3cc0378cfd024e 0x3942077c3351342 0x1f840ba879d1bae 0x5d4660468b9cda)) (q (w 0x1894544806d0176 0x353c0cd8b370c5a 0xcd44d0898d0bce 0x3e3a312c6df156e) (w 0x3edc14f866b1306 0x46c2918625180f 0x1b4c07982390d16 0x1e72312cab7066a)))) (q (q (q (w 0x1f840ba8c559f46 0x179c6034cc19cda 0x16ec660811b0a46 0x2dc455b86d30c4a) (w 0xbf415e82d105aa 0xcd407782a501aa 0x1bc67e81270472 0x3e1c6b340ef81e6)) (q (w 0x1b7c69f81628c4b 0x301e07780f3024e 0x2d2a660cc7f1135 0x34cc1cb817b06f6) (w 0x2d2e63c824704ba 0x2d2a69fcf4f11d5 0x330408c8b9b1f56 0x2d2e0798cfd024e))) (q (q (w 0xe5c7bf837b1895 0x31244c1866b0cca 0x315408c83eb102a 0x3cc67e81270472) (w 0x173c01a806f0b76 0x26e421a84829737 0x19cc1cb85dd0466 0x2e6c257829f1d16)) (q (w 0x6ac03786e11696 0x2dbc7b54b4b806a 0x49c11c8a891f4a 0x6ac07780f31f56) (w 0xfac7da881496df 0x5aa5cdc23918aa 0x25a2625c1751c7a 0x20cc2938cef0af2))))) (q (q (q (w 0x312c1f588151892 0x2d2c5b786e11736 0xc0453f80350b9e 0x3bc0798cfd0472) (w 0x2d2e0378c070b76 0x31525b7c0f31f1d 0x1eb25cdc5bb1872 0x5bc03f87ab145a)) (q (w 0x15247d187ac9983 0x3bc0798cc11ca3 0x3d1e5a5830b00de 0x28227aac0f31f55) (w 0x183c50383e11346 0x3a2c3708c4b1872 0x33f47a3829f1eaa 0x301c2dd80ef01e6))) (q (w 0x28265a582fb00de 0x33047a3c1271f4d 0x28dc05e4cc181e6 0x1ac2d4848d090a) (w 0x5d46f884410122 0xa4e3128fbd0526 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(13,1188999232510689289),(22,569517707961641409315949715604),(31,959381633421082768),(32,8523328107792261324935),(41,1425454),(55,1094480824604418073),(62,58830449360907),(80,113261375783055),(81,117659959230615),(87,941344690694856838),(100,282280554316423092120041373736),(102,73148055835491134084399250),(112,6936804533558204145690),(116,73752592536779443454320793),(119,75262753538474218931740697),(134,118477903405421912725274630),(144,1026919683100868776),(145,9187568539678377894089),(171,13087506587),(174,34760307072599183811952669),(175,1117012018358452376),(177,119856431489046),(193,80273610948643),(198,873790146729820294),(199,873792345753075846),(200,873796743799586950),(201,124804368777350),(202,14905419600110310195234),(203,873791246241448070),(204,873793445264703622),(205,873797843311214726),(212,107214464712872),(215,2089335797133173826439968242941962),(221,8120705077),(222,10847144907794660253702),(223,10847144912192706764806),(232,819750800968704134),(233,1035923583082487942),(234,1035927981128999046),(235,1035927981531652230),(238,9150670557827942441133),(260,10994736874783114616842),(265,128654538801323),(266,128654404575370),(277,1121528813870096557),(280,62871263891930617895567496),(329,185597739723462332947639008693054801175465038417690671),(332,1022435325195247754),(334,1121528812259319953),(344,11289920813158069854226),(348,9187564043226314367183),(349,133053122248883),(350,133052988022930),(351,133053122240658),(383,824250001340702771),(403,614054529363309102598229131288),(417,869296444452053046),(421,74960522106096258035064984),(441,15089887047995372142626),(443,4362469405),(446,12886450332),(447,1121502422369714342),(451,4362534960),(474,14794739153262386675778),(480,1121529364297220297),(485,16617114724944771795730637837180223498),(490,4243215057748501389391),(493,12027664488512367419398),(494,1085496167017054313),(495,534855084556336815274632355976),(500,41376968024649371389798423145873735766),(505,963883583378350214),(506,1035941177416278150),(507,69521130771167260737863874),(515,6789226075725338370219),(523,132504641470601),(528,128100017422374),(529,62128581476401),(530,1040455772629557383),(532,2028466290842674116885172300431366),(534,58829979664395),(535,12175256455500821782538),(536,12175328513094859710474),(537,12175328519691929477130),(540,1117012568717852758),(546,1053955576194228362),(547,1053962173263995018),(596,579421832554398342737652990090),(597,1121528814205788361),(606,9187573052624927908041),(608,1777755),(613,12470404365078758055954),(614,12470512451469814947858),(615,12470512453668838203410),(625,981902380739747986),(626,1089988771796639890),(627,1089990970819895442),(628,1089990970954113170),(642,1117012568717312025),(648,1044962121035997319),(649,50583642497050),(666,122408203798455938494070850),(670,3357699279667998572614),(684,9187505488733100589209),(685,136354006221005),(687,136354006220952),(688,74960116241692341310070841),(692,6107619353),(694,247614002861602096447494873094),(709,15052993575241854238749),(711,123617129618057371784257570),(716,14832844956),(717,1094495120471548054),(720,123616834470152191827386402),(727,194620672491619),(728,194621209362531),(729,194621209395299),(731,1085495067505270953),(732,16242229475),(733,16242262243),(744,118761685434439),(751,869295345544593565),(761,544992186337779753),(762,299615645683329272013247643682),(764,13282160193960348811304),(765,13282196222757367775272),(766,108807751488354105707266086),(774,1080992019110232232),(775,1117020816129196200),(776,1117024664621220008),(786,74962329850981186456453176),(789,130305953980587),(800,7584153677),(802,2271899778577775211286597128749090),(806,131957302050988),(807,1080994218401956011),(808,130307833176236),(809,131957301846188),(820,8892398111550401233038),(827,7718264861),(837,8670933591072390397999),(841,16443400371),(850,67128468243458542767206983551720685602),(855,13724918087124272185396),(859,134706416484532),(860,136355885252793),(883,7315521597),(888,14351864145614343323654),(889,8486466158039661658246),(890,14499438098204019736582),(891,14647012050793696149510),(892,14315123789751604543522),(893,14942159955973048975366),(894,15089733908562725388294),(895,15089887040847405711394),(897,2203913),(898,1121528813870317752),(899,3350797),(900,3186959),(902,1094492919233421465),(903,2028399433919380983149711151349784),(904,14647165183078376472610),(905,14794739135668052885538),(906,14499591248083033849922),(907,3187043),(908,9187573042176412975271),(909,3186983),(911,102158438020457321854566470),(913,3350823),(916,556721062227269493118264945847412707393570),(918,2271877479334687806636249575604240),(920,282280554095039643588122443794),(923,136355750281306),(926,80273610948675),(927,2028448957264014187361744988487686),(928,3187015),(929,981864992377716758),(930,3219787),(931,14942313105852063088706),(932,15052993570294320398402),(933,3318091),(934,5838921742),(936,3187019),(937,3318099),(939,80273610948709),(942,3187027),(944,1035908187906162790),(948,1089951383434608754),(949,1080944184179867760),(956,1085494518957662409),(957,544998784414605404),(958,702641815480746012),(961,1116972981198831736),(962,1053922586415644778),(963,15705358563),(967,136355079839911),(968,1058459725644046478),(985,684627416971264024),(986,1085496168627699915),(992,14362787926),(1002,64685206127272410331078795),(1003,19109802629869004883880630917278482466),(1006,616566985905067335888789700780),(1016,75264561477046371756957842),(1017,596757829619378413292070903953),(1019,819735405792378934),(1021,864771402066083904),(1023,62129588469840),(1024,614091105900292577526392905928),(1026,927821796849270862),(1028,963869287847886934),(1030,981864992377716826),(1032,869295894494904465),(1034,1044962122311327951),(1036,101716839293074),(1038,4464634545524142047297),(1040,1085496714558021774),(1042,481935743771099215),(1046,1040450275608486035),(1047,1040449725315375251),(1048,14362869846),(1049,74962256293719262833090758),(1050,1121523315976560841),(1051,100067437764751),(1052,8744783628215627874498),(1053,544997683224911928),(1061,14351864157160289263626),(1090,19276098118592977042564909442877825058),(1104,927840490828922958),(1112,616567288431679170616388640935),(1145,8855301942176215605295),(1146,62127709175878),(1147,9150666037728257851462),(1148,6980165699),(1149,6980165667),(1150,1026942225639678146),(1151,113813011112078),(1152,6107619383),(1153,26391433527313),(1154,1117019161626460249),(1155,8486186887577791701081),(1156,1117024659184681049),(1157,745494),(1158,136354072559638),(1159,9187564043225576104141),(1160,932357836364963985),(1161,1117012018828288152),(1162,8120885328),(1163,8412692696941886718105),(1164,544999334170386520),(1165,126458467762203),(1166,1080990364070625361),(1167,2028448957264014187371642338213922),(1168,100615380738099),(1169,74962256293719262832951494),(1170,972895730972352647),(1171,8523422700980246069390),(1172,68916778559838786648817806),(1173,8412670175645416308881),(1174,1094475876802961555),(1175,745486),(1176,463901001410535466),(1177,62126769504303),(1178,1080949679992610877),(1179,113805359767574),(1180,981870486714064952),(1181,101167351095322),(1182,7584022545),(1183,8412683683694915035271),(1184,58827093696526),(1185,4464621021529240969264),(1186,544997682688041008),(1187,7637848342013284106256),(1188,544971292731129894),(1189,2454431560583041301546289728946210),(1190,1085481323408703627),(1191,8121057333),(1192,2765620475205551789467375985902285994918609046),(1193,544997684566941737),(1194,109962371203209),(1195,118211527385238),(1196,7933005284633293947047),(1197,72846267160992591470190726),(1198,3691192334),(1199,1121528814205984944),(1200,1044962122311065775),(1201,1121523864993988761),(1202,2434171435411844410366175868420162),(1203,64684283546847403920375894),(1204,1040449725382910154),(1205,792729753295634571),(1206,1040432131183337622),(1207,1117010367546597430),(1208,1121530462063755417),(1209,986407080079573139),(1210,2434136759790973803798492227059736),(1211,14315123807345938333762),(1212,7932924192900087103622),(1213,14430003350),(1214,1085473625686343855),(1215,968388282987126926),(1216,9187528005075795230806),(1217,7674777888649368436870),(1218,1035945575462789254),(1219,1044962120432017583),(1220,1040432130981970062),(1221,1035943925054292115),(1222,15503745190),(1223,544997684231585830),(1224,127008761258150),(1225,596757225119620152176533700742),(1226,972895731307430035),(1227,118211795427475),(1228,74962293209726508034556072),(1229,16443138194),(1230,869295345141883022),(1231,126454307012635),(1232,16711983288),(1233,132505715417264),(1234,8855414550312466382990),(1235,517963990832963606),(1236,131955691233424),(1237,1040445877024571527),(1238,58827899002906),(1239,58827026440218),(1240,35737886384145),(1241,132502963200105),(1242,8892384587557446713513),(1243,8486484158686758821927),(1244,130307833036972),(1245,2028404385074964498368057458114566),(1246,2028404384168011861222355525255174),(1247,66528238559257),(1248,58827026513934),(1249,936862532081139847),(1250,66528171671602),(1251,1053938531213361290),(1252,1116998270905163831),(1253,72844901903755158689751196),(1254,1085473625417785500),(1255,1116988373153439787),(1256,8892357580805304344770),(1257,1058466322848465038),(1258,66524816007216),(1259,62129386676241),(1260,62129386684433),(1261,63228495937591),(1262,103915594293390),(1263,96218677321870),(1264,63225945579546),(1265,1103514963975757970),(1266,1085473625686335657),(1267,1085481323139809415),(1268,517972787932512298),(1269,132506722107501),(1270,1121523865061089449),(1271,8486479672687237652682),(1272,1080959577744744497),(1273,1080943079768596527),(1274,62129588371516),(1275,129205501902912),(1276,47834057793561),(1277,62129588273200),(1278,8486326530506415587462),(1279,1040449725315760270),(1280,114363102093451),(1281,105563585773629),(1282,118211594215559),(1283,1085485721589465289),(1284,596745436358659762439535845401),(1285,113812742193227),(1286,968389382498336903),(1287,100615380688935),(1288,1116998273120706712),(1289,616567288431679170618536394952),(1290,8634112159971199967296),(1291,517963990832963654),(1292,136903694680169),(1293,75264635363109006095352008),(1294,1058442130840731787),(1295,1121529363693240532),(1296,75264634746043277766869014),(1297,977398780709625990),(1298,9187577545776375971992),(1299,819750799357165583),(1300,5838684185),(1301,828762948898046099),(1302,66528171720760),(1303,6107578442),(1304,127007620407462),(1305,1121529912375042229),(1306,62129588420682),(1307,109412682498185),(1308,1121528813870252208),(1309,6174761034),(1310,58829979639837),(1311,8892384613399460028624),(1312,571997214079711165617330774162),(1313,72846340898429289400500397),(1314,129206845071506),(1315,5301813265),(1316,237590),(1317,1040449725517127830),(1318,6107512858),(1319,7674777888649368625296),(1320,262466865186225991416331452422),(1321,1058460275534569670),(1322,62129655570505),(1323,62129655578703),(1324,5839118409),(1325,720925),(1326,100616656593031),(1327,745560),(1328,65289853400927223210492040),(1329,1712220),(1330,745552),(1331,48384350666807),(1332,133606837706953),(1333,1810520),(1334,544983387359035417),(1335,118761685926023),(1336,9187577554574280941721),(1337,114363102478471),(1338,932356186828890247),(1339,1040450275608019079),(1340,1777744),(1341,69521204589670402503540930),(1342,7584055375),(1343,8486331036855090659496),(1344,98413472079919),(1345,596757829176611515124358635618),(1346,5838921754),(1347,824256049930616982),(1348,594269556280102515988296302736),(1349,950360688727310483),(1350,75264192600716640590872729),(1351,1040455771153162409),(1352,1121523315976364201),(1353,70126220951341723301773506),(1354,1040455772629491847),(1355,1121530463808970968),(1356,936862535235461255),(1357,1080992019110232231),(1358,16442425404),(1359,7158165463545855164550),(1360,74961333870937287085834423),(1361,1777756),(1362,891353100192596835057327996998),(1363,1237006),(1364,1121530461929537689),(1365,47832514355250),(1366,981863889845477391),(1367,508963388580814922),(1368,128101225758808),(1369,1040450275608510671),(1370,1121528814205984976),(1371,1121530462130938039),(1372,69521315265630145689002178),(1373,66499000698578623949652111),(1374,8634058125577939419334),(1375,1085496168627699916),(1376,544759813907237043329574289551),(1377,123615875086320927223398406),(1378,6789226010845494239274),(1379,15089828501748159987722),(1380,123616354697178089397747746),(1381,9187573055923462799573),(1382,8855486620551492485288),(1383,119861331779735),(1384,66528171753532),(1385,12507189738243388162054),(1386,1450049),(1387,17780452892580513814275791073520713762),(1388,75264524655623515829674192),(1389,11878801468),(1390,1121528813869301825),(1391,50583642456093),(1392,986402681496641678),(1393,7674777839166848057359),(1394,819750800968704143),(1395,134706416558269),(1396,932356186828841099),(1397,517964540790104093),(1398,517964540253012019),(1399,1237018),(1400,118761685827607),(1401,7158129430352400441490),(1402,2434166482744992868098160277864488),(1403,16617195862012337906097615701350211590),(1404,2271899778577775247328590166507564),(1405,2353036844632617677339224235900994),(1406,2271889873848535090615370251567138),(1407,1121523865060548665),(1408,279807395206457740615961870370),(1409,2068998919981883390543564107759622),(1410,118761685434451),(1411,1121523315305275561),(1412,532528),(1413,1121523865061171383),(1414,6107578397),(1415,118211594076231),(1416,14462706768234112671750),(1417,282280555275775397087943393298),(1418,1085481323207401670),(1419,9187568547375831818456),(1420,596757225045801650684908077250),(1421,108807788399861599707005000),(1422,517973337956999242),(1423,1171547),(1424,58830449516621),(1425,63779258589276),(1426,8929206035155875692742),(1427,66528037314601),(1428,123615579938415747535069194),(1429,1085481871217631337),(1430,8523364151436311453843),(1431,1121523315976626377),(1432,1121528813870399686),(1433,1085495067505336465),(1434,9187523509179930837204),(1435,9187505488733838868674),(1436,972895730301067417),(1437,51132592922694),(1438,18943527403751223005433429638244778050),(1439,1012659133566734209357168435218),(1440,20106926473090276269509791982956380226),(1441,16617195862012337906097615701350211602),(1442,7584022607),(1443,102158511920029105136517204),(1444,111606537797658),(1445,477900472504169123133576831001),(1446,59927746281517),(1447,99740291233318485568880710),(1448,2434149150677748454006948261855266),(1449,1121523865061171369),(1450,463919145969926223),(1451,66526628028476),(1452,5838675982),(1453,8929264583050610270409),(1454,532536),(1455,1085496168560591049),(1456,118761684885527),(1457,134704335314994),(1458,116010490167411),(1459,8412710713539151020189),(1460,2150183021712667094620374800023562),(1461,17614299407965097948433072918719152194),(1462,63779392602131),(1463,113259832279087),(1464,1121502422705299632),(1465,62129588469839),(1466,2207046511436774618066400667696992010143156437898893058120),(1467,66499000730108219589451930),(1468,132506990280785),(1469,7248511005),(1470,884765),(1471,8560329705972183711912),(1472,1089971726278901906),(1473,1085496168560664777),(1474,1121523315238314134),(1475,16710860865),(1476,12415672368),(1477,1103514964042612871),(1478,136905574121529),(1479,98531217830747915955060808),(1480,63227757641747),(1481,616566985757421333402327842989),(1482,9187568547375093317812),(1483,1121523863249158325),(1484,1040450275608289415),(1485,4908922549845193583031946947452950),(1486,8117553797862142460053),(1487,75264561580636860640370904),(1488,29922832695026112912244742),(1489,1810512),(1490,1121523865061171353),(1491,3691200537),(1492,1121530462130856089),(1493,5839126553),(1494,116009685147786),(1495,576949579437753854169768378502),(1496,6174761042),(1497,1121515068766748853),(1498,9039931532844889342146),(1499,932325396946477102),(1500,9187564044322335940742),(1501,972895730904776839),(1502,1058460275534053515),(1503,616566985978854322080776290498),(1504,1116992773347090489),(1505,1094493471136735379),(1506,297140974714950986839901093940),(1507,1094503366003351690),(1508,517976086736068650),(1509,8412683685340961161351),(1510,1089954680828477532),(1511,936862535503962251),(1512,66524816048153),(1513,1842008533760172038),(1514,6174548021),(1515,117269494144196338226946082),(1516,4362510361),(1517,122105197422654854925770786),(1518,7121294492848293650486),(1519,792729752825897095),(1520,1085463728873414798),(1521,1058457524674879630),(1522,968374537145409671),(1523,932356186829086859),(1524,120408737923126),(1525,981904030141407378),(1526,8486322025257252274310),(1527,262466865186225991416331493382),(1528,896312544523829383),(1529,1053939081573400742),(1530,1085463728604979342),(1531,1044962122311000233),(1532,1085496716772638891),(1533,70730204160228680669446282),(1534,1049465169229701254),(1535,1040428282691272873),(1536,6107144206),(1537,69823878752919380542677186),(1538,968388282986668167),(1539,71031513169823016820269081),(1540,1121523865061097589),(1541,12212194965348715659298),(1542,7969961822627082592394),(1543,8523413684425008275478),(1544,63225677144086),(1545,1085482423054205080),(1546,1582191371073917348503010435743750),(1547,70428415436174596618125454),(1548,73148055835488931839885447),(1549,873796744135131270),(1550,63778855551021),(1551,8486470663288824971398),(1552,69521315270132641979064454),(1553,16616688737389691836617105506075492358),(1554,7583834129),(1555,579422437386256546727319519370),(1556,1040432681274695830),(1557,7158124910807975280774),(1558,35737819283481),(1559,8523413684433464967302),(1560,968391031765778567),(1561,124801751007274),(1562,1040455773166289031),(1563,616566985868173859287786332343),(1564,1040455773166624934),(1565,109408319979558),(1566,69823804979453883109982342),(1567,73148498413213370851410054),(1568,15369437304),(1569,1062978720112394410),(1570,8855432564711244300430),(1571,63225677144102),(1572,125908511481958),(1573,963876432860856342),(1574,8412692696942356586638),(1575,1121514518809747640),(1576,111611906711650),(1577,128107534688406),(1578,963849490866233366),(1579,73148498413213370851410063),(1580,118207567044679),(1581,127008760782983),(1582,66528171851832),(1583,1090003058870067217),(1584,4362461201),(1585,1085496166949920910),(1586,1121528813870399654),(1587,8560329705971847127082),(1588,3691421738),(1589,1053962165612306475),(1590,1049465171377447046),(1591,63779258589244),(1592,1349348909090230666698773332285251678342561798),(1593,1035947225669755014),(1594,522480785875066930),(1595,9187577558973266985127),(1596,113259361722383),(1597,463918595744325646),(1598,508963937799503889),(1599,5301985302),(1600,119859653050432),(1601,113260167282715),(1602,131951865233435),(1603,62127709175822),(1604,4362485802),(1605,927847080649941007),(1606,8929021365024385925136),(1607,1089970077414260850),(1608,8412584591307564245127),(1609,564559297937638673671957897362),(1610,70729134109445421756694666),(1611,8412526042313250930856),(1612,864790096045736000),(1613,1085496168627437740),(1614,8043645166094993940544),(1615,8929206034052403609647),(1616,8523413693231168536710),(1617,1094503917571063974),(1618,8486466149785069477952),(1619,128655277023401),(1620,65894427117316265315844242),(1621,788225053686874250),(1622,131955220938833),(1623,824254950485901447),(1624,1116978479696125980),(1625,1117012564556595289),(1626,9150634525731381903510),(1627,599233709292084770475236081802),(1628,7933045822529712865423),(1629,282281160255261575416230772770),(1630,481935193277063238),(1631,1121528814071316649),(1632,5030636817228811322418928376209433),(1633,14631010397),(1634,1089984367642452046),(1635,1089999760805240938),(1636,1089950282781990928),(1637,8486321992267675230262),(1638,7195099482442733838508),(1639,7969961829223346929810),(1640,1040445325188653191),(1641,1040455770549117063),(1642,96768768532615),(1643,8929048386624566739079),(1644,616567288431679170616388649127),(1645,544997684567400496),(1646,8892357580805304238225),(1647,62569069330520607659778214),(1648,131957033476281),(1649,59380809351215),(1650,1121523315976298665),(1651,1117012564824498198),(1652,1058466322915647630),(1653,517972787932479526),(1654,118761685573767),(1655,1117024664621293736),(1656,614091105752709596294837280936),(1657,74962293182682366792278184),(1658,136349643120727),(1659,117657945710681),(1660,133055068405939),(1661,136353804386393),(1662,106108710936601),(1663,1103483076057931942),(1664,6752183951195412414550),(1665,70428415467721786926940354),(1666,1053925882802675799),(1667,1089954680358510679),(1668,96768768655499),(1669,1089972277175812262),(1670,128104850071694),(1671,517972787999858726),(1672,1171478),(1673,128106460790951),(1674,927827294809628700),(1675,463919145969901590),(1676,1044952773643403353),(1677,136904567341208),(1678,1080977172481056822),(1679,927841582420713487),(1680,119311374590104),(1681,1067481766359851174),(1682,869298094457921712),(1683,614091106010991057464523587752),(1684,4929100957977402469016370397888576),(1685,2776772209432846692781968136444281556860321839),(1686,73148498399705322359160999),(1687,599232499037977971053705937064),(1688,599232499222449917039696265384),(1689,16175112368),(1690,69521204589668203077222534),(1691,1094501715057696903),(1692,101167351849095),(1693,75264635363083714307678375),(1694,4746653365566915461945481910894726),(1695,1117021360918298671),(1696,75264635363083714307678358),(1697,7158129430351393734795),(1698,16242204843),(1699,9150666051479267508390),(1700,1040432130981437511),(1701,936862535235526801),(1702,127558852329543),(1703,1121530463808970936),(1704,4665486586533020221603570274074774),(1705,936862533691826311),(1706,828762948898177171),(1707,9187523484988258820246),(1708,66528171753501),(1709,136355213410394),(1710,9150675058121249792105),(1711,9150639029324163661929),(1712,4624869764775942602002249773301894),(1713,8412584591307564245134),(1714,69521647212432485109850214),(1715,1116991675178483832),(1716,1089988765688963158),(1717,481939042305957930),(1718,819740354534367366),(1719,1058442681200779430),(1720,1085473625417834557),(1721,968375087236792473),(1722,522480785270988887),(1723,8929273571555952459945),(1724,136355684065397),(1725,9150675030637351862389),(1726,124806650757288),(1727,74962256293718160435437736),(1728,564559297457987292910505246854),(1729,134706416476340),(1730,1090003059340124272),(1731,1117012564825276509),(1732,1116992770998689846),(1733,1121502422705234089),(1734,544999334170386488),(1735,123615100178949695544115210),(1736,1121523863517585497),(1737,896317493198766215),(1738,18777373889419200718953653516160606242),(1739,8006783227888810475654),(1740,136903225057464),(1741,968375087236792467),(1742,1040432681274720431),(1743,114363102224523),(1744,75264561540083570320007348),(1745,616567288468406001388272124073),(1746,9187582063672540201140),(1747,1121529363692978356),(1748,9187568546823726858409),(1749,9187577554575019221164),(1750,1121521114201645228),(1751,15705260147),(1752,810742502202212376),(1753,1053941280395296874),(1754,6107553809),(1755,1026919682631098536),(1756,8486430115490425069607),(1757,14631010331),(1758,14631010318),(1759,75264524642109965081100456),(1760,58830046847055),(1761,69519950035413760782459014),(1762,4665434584587745759659155688407174),(1763,117659959230487),(1764,1053942371987087403),(1765,8633868956249298886791),(1766,810742502202146832),(1767,1035926881885814886),(1768,574474002033404908086943563927),(1769,16710852673),(1770,58827093696529),(1771,6107291665),(1772,1085495067438088337),(1773,463918595677175855),(1774,47832514355238),(1775,136123914136696357036982884273683326713862),(1776,3691225113),(1777,136355885293753),(1778,62126769537071),(1779,8892393620597305114769),(1780,30239120080915),(1781,8523269561548874842287),(1782,14905496164052754554914),(1783,1121523315305357481),(1784,8633778868311550902319),(1785,122105824837159730362515490),(1786,16711983320),(1787,70730646359605113329934350),(1788,8634112154469145108494),(1789,1053947873034960944),(1790,62129588420655),(1791,508965587066945553),(1792,3154329617),(1793,1824012830908153922),(1794,828762940776857623),(1795,19940793260981850140194676532354359330),(1796,2454431560583373378968413519839266),(1797,1837523629790265410),(1798,8120819785),(1799,828762947891437703),(1800,828762948831068275),(1801,222109000056931),(1802,544999332492484681),(1803,16949685320931284596141119062757670946),(1804,10847144907794660253719),(1805,74962256293718159898493070),(1806,123617129618052973334986786),(1807,14942385176641851162690),(1808,114363102445583),(1809,1040445877024596103),(1810,7785373756),(1811,1058442681200525451),(1812,963876432860856348),(1813,932341891634380939),(1814,299615645683257204522665443362),(1815,8634008567837344481415),(1816,932345739992227975),(1817,2454419173928429397726217172746274),(1818,8080624277619236724887),(1819,986402681496125579),(1820,986402681496150155),(1821,1751936541212762118),(1822,117658213859355),(1823,75264524655624065786445995),(1824,62129588420650),(1825,20106662767097666646072554816033570850),(1826,1712216),(1827,97309933518862),(1828,30239925387271),(1829,6174662673),(1830,32989174489114),(1831,963856091828633679),(1832,9150233627837700710422),(1833,58827899027503),(1834,3948017612971368079386),(1835,1121529912375124149),(1836,7896075762190894997590),(1837,96768768655375),(1838,15053056633335231930413),(1839,96768768688167),(1840,7584047121),(1841,655389),(1842,7583539217),(1843,14942159963120948363279),(1844,14351922710002759065615),(1845,4026941469),(1846,409629),(1847,1085473625216540847),(1848,18777373889420711876228171802628988962),(1849,1049465169229701263),(1850,10884029392041627942946),(1851,96768768688143),(1852,9150548914451199721528),(1853,6107562013),(1854,7584055313),(1855,1121528813869506649),(1856,12415672380),(1857,1515585),(1858,7583834159),(1859,72846193342493847952310448),(1860,26391433551910),(1861,1085495067438227601),(1862,544965794837422121),(1863,517972787932577842),(1864,2029367053930761338907),(1865,247607957051759260403119644678),(1866,30225580708308929479000098),(1867,282280554500904043656019001384),(1868,2028471238975574139169477541355554),(1869,1085494517279621265),(1870,67792777975494571154230079913749659658),(1871,2434136767347830231678982132613144),(1872,1085481871217492028),(1873,1237083),(1874,616566985757421325704538464401),(1875,30226060373202689105190946),(1876,103916131229862),(1877,6107553839),(1878,2028404388097315963414624241598479),(1879,8929052894624254124201),(1880,828762939904573454),(1881,1089956879851757596),(1882,9150404801458388541468),(1883,136354072559709),(1884,66497856833793073716871316),(1885,1117005967755706455),(1886,932341891634348167),(1887,75264229273503114548084790),(1888,5839020054),(1889,96768164479022),(1890,3288653839),(1891,35737886334993),(1892,932341341543014539),(1893,66497856824778177679360139),(1894,960671696029278924051612762146),(1895,927847080649941014),(1896,932341341542989959),(1897,9187527987483609186358),(1898,1049431081818857606),(1899,3283912302273648320526),(1900,47834125164558),(1901,1117024655157944337),(1902,5301780497),(1903,864774697312247872),(1904,119860592574481),(1905,9187577548526832779416),(1906,788225053955334286),(1907,824254950418817166),(1908,262471398731836522570574807046),(1909,463901001410535438),(1910,247616118039010515035940519970),(1911,9150404794861318774800),(1912,119856431865872),(1913,6174761047),(1914,981897978934050843),(1915,8929264564356697718953),(1916,836881924263586380632608612425),(1917,6107439151),(1918,274745968703004686),(1919,2434178864865653283477311055216692),(1920,8121000024),(1921,981902378725490711),(1922,15571148995),(1923,6107537434),(1924,133051376877661),(1925,745559),(1926,136354072559703),(1927,1117021362126258219),(1928,30226576909058898680569862),(1929,614054529363309102048473317400),(1930,138851822372180542020913183647253517320198),(1931,59377654898741),(1932,8634004053787322966044),(1933,1121529912375025817),(1934,463924643528040486),(1935,122406174399872410482499590),(1936,1080992567254687822),(1937,9150512902143969075257),(1938,1080962878159519856),(1939,517967839324987442),(1940,517967839324987447),(1941,539769061058762446553242501160),(1942,594245071879327059109264850984),(1943,1085496168627544240),(1944,128657491050589),(1945,1121529913448792245),(1946,156546505898354161178027518096747805097990),(1947,16617195854581070413185022566957465615),(1948,864776896603971648),(1949,1085495066498629805),(1950,1026919682966642856),(1951,4243233079294842822703),(1952,1053948425945301020),(1953,237582),(1954,50033081049117),(1955,74962256307183873031528473),(1956,74962256235160370834243729),(1957,74962256307231153843945528),(1958,7181033501),(1959,1116978477548789807),(1960,1080992560945946667),(1961,1080963428250927248),(1963,113260167282738),(1964,981897978934591535),(1965,517973337956999215),(1966,702640712814616623),(1967,50030933418001),(1968,981883686357368922),(1969,8892199941622528704664),(1970,1117005967486820430),(1971,1080977173219876945),(1972,136354072559643),(1974,1117012568180981904),(1975,869281049946030096),(1976,981890832175677456),(1977,1116998820997038096),(1978,136349911810141),(1979,113260167405646),(1980,131951865233501),(1982,963849490866233370),(1983,8892393606851329228952),(1984,5050919226832315765689456015073430),(1985,1117024662808887388),(1986,14631010392),(1988,1089975026022015142),(1989,846777897162866717),(1990,338961451488759910778048037748427250270360),(1992,927847636646879247),(1993,6789212565475876470904),(1994,936862527852830745),(1995,932293507216449561),(1996,113805359767577),(1997,8043649714780571410522),(1998,1080983764853293143),(1999,119860592492566),(2000,596751783588174648912869244978),(2001,3154296849),(2002,131955220938840),(2004,113260167028758),(2005,927847635841572886),(2006,1103500120501665942),(2007,69521167673662056447795350),(2008,9150666042132076363862),(2009,62129588002833),(2012,66498041350774506225090708),(2015,1117012564556587030),(2016,745554),(2020,1117012568180916249),(2021,75264598429080213343633591),(2022,119860592238614),(2024,614090803558148201128545271958)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2400012,get4 s2400012 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2400012 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23c447589cf1791 0xa4c2a48909120a 0x46408d8fab1872 0xbec5048cc11896) (w 0x16ec5a5830b0656 0x33f40938239180e 0xa4e07780f300de 0x3ddc2d484931ef1)) (q (w 0x273e0aa857a890b 0xf8429281911002 0x15f424689830746 0x394406a85a50b52) (w 0x2e6c3708c550236 0x8e47b1829f16de 0xbe40798cfd024e 0xbf47548d25034e))) (q (q (w 0xbe603780d5057a 0x37c47d48e3719cd 0x2ec05881750236 0x301c17c8a891896) (w 0xbf415e8ea91a4a 0x3cc077829301aa 0x1bc67e81270472 0x34c42ff8da08163)) (q (w 0x3eba077c33505a2 0xe43458a4f0fe2 0x2adc6a78c3f0cd6 0x48416a82b31aae) (w 0x3bc5b88295053e 0xc1c4d082390dbe 0xa4e19a8303054a 0x14bc77185070d6d)))) (q (q (q (w 0x36406880dd1f72 0x36847c982bd0bba 0x22c435d8a8902f6 0xcd418383031342) (w 0x1534522852e81a3 0x355c55b85dd0d16 0xa9418382d50566 0x1f8217cc3350606)) (q (w 0x5d406e852f1cda 0xbe46d082bd0bba 0x8e414988b101a2 0xc0c15283071342) (w 0x355c6d04293866a 0x12543d542f9866a 0x31e412347f19152 0x97414f866b149e))) (q (q (w 0xe415e82d116e2 0x6ac11c8bb9000a 0x2dc405d84669307 0x1b40d182d10c9a) (w 0x15dc59b82bd1a02 0x14bc29680dd0af2 0x1b8419a830312f6 0x1b469583e880db)) (q (w 0x22c406881cf0bba 0xa4c2dd82f91306 0xcd44d08303060e 0xfac066406d8472) (w 0xa94159868b1496 0x37452540cd8606 0xa9406682bd1f42 0x2742066c6df0606))))) (q (q (q (q (w 0x293c34581a71862 0x140048039057a 0x8e47e480cd03a6 0x49c67e806f00da) (w 0x2c41838303054a 0x1e3c29740cd8dbe 0xaf47d08f3b01ba 0xe5c69982d10242)) (q (w 0x1bc03680cd053e 0xa94183812719fa 0x91a066c0b10606 0xc0c1688d2504ba) (w 0xa4e63c83070356 0x158c79d83c50241 0x14bc29487790bba 0x3e8400284df03a6))) (q (q (w 0x8e47e48293057a 0xa940938cfd00da 0x16ec05883070606 0x90a149c06f019a) (w 0x20521f4c8b50406 0x340422089690cd6 0x315c5e5468b839e 0x9741f4868b03a6)) (q (w 0x69c16882b31a4a 0xfa62dd81ab0472 0x1426f8a4b03a5 0x1b841f482bd1f42) (w 0xc0c15283070472 0x14bc2ee866e87d3 0x1406e823303a6 0xb4415e8fa10702)))) (q (q (q (w 0xa4c14f8175072e 0xc1c15280cd07d2 0x1bc05882390606 0x391433940cd99fa) (w 0xf1409082950c92 0x14a420685310ac6 0x2e0418480dd0a5e 0x33419586df0a0a)) (q (w 0x49c03780b100da 0x13e44e8429399fa 0xfac6248a4f0a5a 0xfa64bd85cf1496) (w 0x145028c3109cd 0x8e47b683e903a6 0x19241c882368d17 0x34cc006806b041e))) (q (q (w 0x1354297406b853e 0x19bc258878f078e 0x63400886490ce6 0xcac0e78e9b00d6) (w 0x1ae14f8d3312f6 0x74c4cc8649000d 0x1a2c14f8d3300d6 0x8e436f85050526)) (q (w 0x33f403780b100da 0x1ae066832b024e 0x22ec67d8a2d1171 0x16ec61c8cb6841f) (w 0x1b8423d857a846f 0x8dc60f8cb50cea 0xf141e18121052a 0x14a420685630a02)))))) (q (q (q (q (q (w 0x2c06c80dd0a5e 0x8de5c08309000a 0xa4e6b385490c49 0x12dc29785dd0ce9) (w 0xa544a883c309a2 0x49c11c83e90526 0x10362dd877912f6 0x17742988e451665)) (q (w 0x2544268852f0a52 0x25ec2dd81270526 0x8dc18586e1081a 0x290a206c1270656) (w 0x281414a852d09f2 0x74c65a82930072 0x83c11b897b081a 0x334185832b00d6))) (q (q (w 0x1bc058806d0472 0x1fba035c12719fa 0x24bc46240cd9cda 0x3bc4251807f0527) (w 0x5d4206c5a50b52 0x14a429886df1f0a 0xc2406e830b041e 0x2c40368b81060e)) (q (w 0x1ac0938cfd00de 0x48425a8230841f 0x25642b183c50786 0x2942978529146e) (w 0xc0c15e800b01ba 0x1ac7a48f6c814b 0x33f403780b100da 0x244c4b44231824e)))) (q (q (q (w 0x14b441984f90c5a 0x8c452583eb1892 0x1b42e786df0872 0x49c67e806f0162) (w 0x35a448c423180d6 0x22ec67d88b71166 0x10e651688ec878b 0x16942d484931eed)) (q (w 0x91c0458f5688f7 0x121624285a4896b 0xe5c0ba825d0969 0x2a2418182a505a2) (w 0x3dd225ac2390656 0x11ee2d2847b0872 0x281429684f91489 0x74c0028039078a))) (q (q (w 0x1b411c820f0462 0x49c67e806f0162 0x3d1c7d2420f80d6 0x2c4036806b041e) (w 0x8c60938cfd00de 0x6ac0e784b50149 0x1ac11c8fb1060e 0x33f403780b100da)) (q (w 0x15247ba40a5824e 0xc2c0ba8f8308f6 0x33f4058806d014a 0x8c4035806f024e) (w 0x1e742c88e28814b 0x33ec45b8fb30b4a 0x31247e84231916a 0x173c05283c587d6))))) (q (q (q (q (w 0x1ac10782310b76 0x33f403780b100da 0x2a2469640a5824e 0x23ba23dc303060e) (w 0x12d63d688eb1f66 0x16a436384a31991 0x11ec18584b50872 0x33f4058806d1e8e)) (q (w 0x1ac107806f024e 0x3aca23dc0a50472 0x1f9a282c6c70b22 0x16442b1ceb31232) (w 0x3342d282431ea2 0x14c41cb817504ba 0xe415e852d05a2 0xa940d581d3000a))) (q (q (w 0x189611c8303060e 0x14162d285051ee9 0x32c40a089af11d5 0xc2c0ba85050a92) (w 0x8c4052847b0c4a 0x2c4036806b041e 0x1ae0378cfd024e 0x25a2036c44315d1)) (q (w 0x33bc5598b5b1c6a 0x312440a88331246 0x2966a385cf07d6 0x23ac7878bc911dd) (w 0xf12058c8f111ca 0x297c464420f8b9e 0xf160cf8ef68463 0x7bc23dce450ce9)))) (q (q (q (w 0xa6c037819f1a16 0x3d6a312c06b0662 0x1e9c3d487ab0c6e 0x24f47a882488c5b) (w 0x16a448e862d00fe 0x49c408840d0dbe 0x342c0d583c50c4a 0x1ac198806f033e)) (q (w 0x30fc4c58528881b 0x1eb403f816f01e6 0x7140f78d191616 0xf140cf82391a16) (w 0xcc440885310662 0x49c035840d0a92 0x3314363406b80de 0x3dcc7ba406f98fe))) (q (q (w 0x3c945a288a0881b 0x18b621c88ee8c4b 0xcd44d08f8114fd 0x1ea466489188d17) (w 0xf12419c7ad123a 0x67c6d149138662 0x296c3f649238662 0x25661f5852c92a3)) (q (w 0x340d480071b01 0x28260a7889c940b 0x24a2521c5eb0d91 0x1dc6de4a89874a) (w 0x2d2e16a82bc95d3 0x3e325cdcbd30e91 0x140c2ae829b14d2 0x30dc5858f3b0fba))))))) (q (q (q (q (q (q (w 0x29a619a85ff1a9e 0xa6c5dcc6031935 0x5d43d74c07833a 0x3ecc3c48f4d186f) (w 0x1e2a625c7cb0f9a 0x1faa62ac93d1e9a 0x239c0b98c85135e 0x330652d87e8996f)) (q (w 0x148c5114ce782e6 0x375c3e14cfd806e 0x34ae36e87891a33 0x1ac52f86dd0f85) (w 0x34c60b98f849a5b 0x1faa696c6dd1a5a 0x297c3e14d699cda 0x38f47be4d8180d6))) (q (q (w 0x368e736878a9b43 0x1dc544ca890915 0x1b7c6988d809be3 0x2c2c6e882f89a63) (w 0x29a659885ff14d2 0x17a479d8c671935 0x29a43e886a10d86 0x1f1c3e787cb0406)) (q (w 0x1ef62dd82390f7a 0x17fc585813705f1 0x1e2c6ea87e885f3 0x29a612e85a50b22) (w 0x19d2598cf750b49 0x16442468eb31562 0x29a459885a50b52 0x1ef417c817302ee)))) (q (q (q (w 0xbe66988d2d00d6 0x5cc6738c55196d 0x312c0bb806b1896 0xbe6698806b05f2) (w 0x1a923dec10f1455 0x17fc58546a58552 0x32c47a28f649457 0x375c3c481750fe6)) (q (w 0x14a23f9c7c319f6 0x2ac608b8d730d32 0x315629c8f5d1191 0x319e3ce8dd71159) (w 0x5dc0b98ab118aa 0x1ac36d86dd0fe6 0x1fce17c85311456 0x1e240ba815d1961))) (q (q (w 0x1eec3e787c31bae 0xc1a0aec7c50f62 0x327c08b8f5907d2 0x28ac0b9823918aa) (w 0x23221f4c1770a62 0x31563d687ef1ebe 0x1ac36f83e902b9 0x1fcc17c85311456)) (q (w 0xfa603f8eb082bb 0x32de0ba8f4d1961 0x1f2c10183e90f12 0xbe42988a2b00d6) (w 0x13441ef4ce782ba 0x2e643bc85290086 0x14e46d04d2d822e 0x5dc0b98d2d1a7e))))) (q (q (q (q (w 0x5742dd86e119ce 0x14c451587f3078a 0x1fc0b4415d85f2 0x8e4068878901e6) (w 0x1b7c3e1814f02ea 0x8c63840d1878a 0x5bc12382010186 0x128c13783e902da)) (q (w 0x3dbc2e782e500fe 0x1eec36d80d10fa2 0x346035815d0f9a 0x1ebc0a0893b1cd9) (w 0x34603580d10fe7 0x24ee7a982df16e1 0x17744d48a4f1eb1 0x8e449d8d0b0d6e))) (q (q (w 0x14c436a8b0b0db6 0x57406881730dbe 0x28ae068817705f2 0x29140218a610579) (w 0x2e642948b5b01ba 0x14e464f81171ae6 0x5cc29886df18aa 0xb4c09e4a45878a)) (q (w 0x342530c2bd0086 0x28ac36d82f9148a 0x1e7a068c0d102ee 0x3bcc7ce88c31f66) (w 0x5cc515c6dd1986 0x1ac068815d1896 0x22d47d9879c948b 0x2c2c2e78a451302)))) (q (q (q (w 0xbe429880d11f96 0x3440ae8c4b02ee 0x2dbc09e498180d6 0x142c4d48043149e) (w 0x342c35b81cf0bba 0x181436a82391276 0x14c46f78c4b1616 0x1ac068815d05f2)) (q (w 0x1ac62581771302 0x1e224c0c0d102ba 0x29163e687cb1f66 0x22d43ce8fb3116d) (w 0x5cc02183de949f 0x14b426981c707ce 0x45c5cc8529060e 0x12d429c8a45149e))) (q (q (w 0x32dc3e54b5b8a62 0x574068898116b6 0x2d6c0bb806b05f2 0x3440ae82f900d6) (w 0x3745304b5b9302 0x2e64296852907ce 0x14e452781171ae6 0xf1429884b5148a)) (q (w 0x12d40bb8c4a896b 0x574068898116b6 0x3462068c06b05f2 0x57603587890dbe) (w 0x3e4c16a8aa3156d 0x330c0778b71052a 0x1b7c491817314fe 0x342a077c6bb0db6)))))) (q (q (q (q (q (w 0x2ada17cc9a119b2 0x67c49d868b026e 0x57407786db05f2 0x30da077c0d10472) (w 0x204453f82a51cda 0x1ac11c80ef02ee 0x17ac4eb40ef81a2 0xe406e8c3e896b)) (q (w 0x35cc2968529060e 0x14e4633868b822e 0x330c62a85a50a62 0x8e436d86df02e6) (w 0x3be06880ef02ba 0x204608b8d511f5d 0x3d0a491c03903a5 0x14e43d687ef00fe))) (q (q (w 0x190c52a493b9b42 0xc9439c8713076a 0x246436486ab0d5a 0x1fca389c5eb0c82) (w 0x1ce6077806b02ea 0x1ce24c0cd2f14fd 0x3dba077c0ef02ee 0x1f2c10187f307d2)) (q (w 0x1e921f4c0ef00d6 0x1ce647088df1f66 0x1ea43f9c63719b5 0x394c3d349d78f4e) (w 0x29860b983e8948b 0x1b52551ce6d0fcd 0x29fc2aa88110d26 0x293e7d08a4e9023)))) (q (q (q (w 0x291403f86dd1b79 0x28ac14a8b7106be 0x1aec7c98811149e 0xa9415a83e901de) (w 0x344530823914fe 0x48473687e49023 0x33c41cb4a2b854a 0xad451581a5052a)) (q (w 0x298411c8a7f1022 0x12d46d1429581a2 0x204406682951ad2 0x8e453f82a51546) (w 0x275a14ac0d114c2 0x2c2c066816f00fe 0xc040798137054a 0x7cc0f48739060e))) (q (q (w 0xe041cb825d0536 0xa5414dc19f033a 0x29841f480d101de 0x31d214ac3e902ee) (w 0x12d647688e71b0a 0x31ba39cc637198d 0x238c46f88118d42 0x260c1834a2b91c2)) (q (w 0x1b4c69281370542 0xb540d182d1156e 0x8e414d8a7f1302 0xa541f480ef01a2) (w 0x1a2c49d42a194c2 0xb446928a690a62 0xa8414d8a7f1302 0xfa406880ef0472))))) (q (q (q (q (w 0xfa40bb8a61052a 0xccc0ba8d2a81a3 0x8da077c06b01a2 0x80c07982490356) (w 0x5743e58e7902de 0xc2c0ba878900fe 0x1f3c35083310656 0x1ac19987d101de)) (q (w 0x2c020aec0d1066a 0x2b443758e030d4a 0x2c0470f42378d42 0x18dc11b4295832a) (w 0x17dc14a836b129e 0x15042a286c50bd6 0x1a840ae87cd145a 0x1f1418580ef0f9e))) (q (q (w 0xcd43e887bb0f62 0xcc41958db1042e 0x3be03580d10666 0x1f2c56886db0f9d) (w 0x16441b88141135e 0xcd43e880ef0f5e 0x1ae03580d10666 0x346524890b0fc5)) (q (w 0x178a077cf790b49 0x226a0aec1c703e6 0x3de20e3cebb1c9e 0x16942d488330946) (w 0x22dc73287e0846f 0x1aec11b85390f3a 0xa560ce89ca846f 0xa6e1d28441153d)))) (q (q (q (w 0x16942d485911a29 0x1f3429d88b68543 0x1e2c25187ea87d3 0x1a2e4fa88c48bef) (w 0x17da352cd051169 0x1f8244dc5a914b6 0x246249dc7af0a76 0x19dc46449838d42)) (q (w 0x2ba33bc7ef11e2 0x8e447940298052 0x23ce0c28dec815f 0x35924e5cdf51669) (w 0xee455c48cd919a 0x293e1978d56948b 0x2662530c19f1b51 0x17045a849999a66))) (q (q (w 0x2a8e2e18af894d3 0x264a322c5c30c89 0x6244dd49939a66 0x2ae60d28b929377) (w 0x336257cc1a51d49 0x6746e24b359342 0x22c64d088b096a3 0x2a0a3eecd330fb9)) (q (w 0x34cc7434a8399d2 0x2be614b8af896b7 0x238201fc3bf007d 0x20ca25ac8ef096a) (w 0x18dc3d348338946 0x2dbe331865f0946 0x2cf25c9c2291b6d 0x1e943cd8a5907a6)))))))) (q (q (q (q (q (q (q (w 0x16a4228879d0f2e 0xcc46bb4b3d8b4a 0x3eba61bccb5033e 0x19da625c30319f2) (w 0x9bc3d346778dbe 0x2baa62ac2031ea2 0x2bae3f788c91b0e 0x359a633c4f90af5)) (q (w 0x32ea638c37906f6 0x37f44a9894f0b7e 0x125c63d49538c6e 0x32de7608878993f) (w 0x1ac0cf8eaf00a5 0x3b6c3d64cbb8662 0x3e543e64cc79176 0x12346568833116e))) (q (q (w 0x33661468cfb0b52 0xa3466c8173046d 0x33660358053072e 0x3dd449e817319e9) (w 0x22ec47787ad198e 0x14c1cb828d19b2 0x20cc21c4cc780d6 0x10e667d830b0b52)) (q (w 0xc2c21c81750a09 0x20ca21cc33319f6 0x16942d48f7502ea 0xccc67d843911de) (w 0x16ec6bf8439998e 0x141603580531976 0x16a42c188331189 0x33da663ccfb0b4a)))) (q (q (q (w 0x32b40e385a902e6 0x331e36f8cc6838f 0x1dc1ca8aa71851 0x3366317898904a6) (w 0x141421c81cb1a8e 0x10e665d806b00a6 0x14163648a2d1ab9 0x1f3a673c3711455)) (q (w 0x2542678c7af1ab2 0x33ec07789190d42 0x5dc11b49519456 0x18924a8c951046f) (w 0xdec67d8db11f32 0x25440b98e5906f2 0x3dd4377462586be 0x23bc475863718e2))) (q (q (w 0x158a312c35f0c4a 0x8dc67d80ef14b6 0x5cc0ba8cc681df 0x1b7c57540ef81de) (w 0x3bc63888bb11e2 0x72c7c440ef8c4a 0x1ac02980ef046f 0x3be21c83911976)) (q (w 0x37aa21cc6df1189 0x14a2b1c1cb131a 0x11ea312c33312fa 0x1f4223dc6c90bd2) (w 0x1dc23d88bb16b2 0x34cc64b822904ae 0xa3c185832b1332 0x33ec4f2805312fa))))) (q (q (q (q (w 0x189603580ef0c4a 0x19cc2f3847f1941 0x325c1148d4518b6 0xcac12982591a66) (w 0x14c4be81cb051e 0x3bc03589e50c4a 0x254669389988c4b 0x18d452d8eb30dd5)) (q (w 0xe4c1af89991662 0x18941c889cd19f6 0x3abc64b49e581de 0x34cc4f2837906f6) (w 0x1ac02982370726 0x279607786250722 0x1bba20bc4170085 0x8cc4a886df1986))) (q (q (w 0x5cc4e689990c6a 0xe4c029823713ca 0x1ac312835f0722 0x31b433a40ef81de) (w 0xe46282862c846f 0x1896029828d1135 0x3bc67d86dd1f09 0x71e49b81c693cb)) (q (w 0xa1c4048db101f6 0x2bae67d828d0502 0x2cc62f5890b1189 0x1b0c59881c71165) (w 0x1b7407382e30d3e 0xc0c0e480f3023e 0x279457582b50602 0x3bc029828d072a)))) (q (q (q (w 0x1eb20e3ccfb00d6 0x33ec0e388ef127a 0x71e0358053051a 0xa1c40485390c49) (w 0x2762312c0530502 0x3e2c3f549d98bd6 0x27664ec89d693cb 0x27944ec8b2311bd)) (q (w 0x1b6c1718cc30d3e 0xad418181330dba 0xa341ca825d0c4a 0x5cc03580ef00a6) (w 0x3e2c3f74133838e 0x5cc0998d671eea 0xa041438395038e 0xc02099c06b00a6))) (q (q (w 0x35fc0e3c1cb0d2e 0x14c1ca82870266 0x4ce1c9806b01de 0x296c48e81750fcd) (w 0x1b242f586258b52 0x38242d2491d99f6 0x3c9435686ab042e 0x247440d888f11c2)) (q (w 0x1ab667d86c90d8e 0x10362d2893d0819 0xcc467d86ad11de 0xe5c692830b0666) (w 0x3e5c24246ad8266 0x121652d87af0b52 0x12162428a5b0fc1 0x12343ce8f950f11)))))) (q (q (q (q (q (w 0x16a452f893d167a 0x2464355848502ea 0x2312242ccfb1e02 0x103248eca5f0dba) (w 0x33ec48e8625090a 0x1e72206c0ef0cf2 0x226c29c87e11cca 0x226a242c17302ee)) (q (w 0x5dc24288b70a72 0x3dd44fa448582e6 0x5cc24288ef11d6 0x1b6c356835f081a) (w 0x2a9c184440d81de 0x37ac1988d7f0d2e 0x72c12c898d00ee 0x1ac0298133081a))) (q (q (w 0x33cc4a8413381de 0x1036147897d139a 0x26641148ae904ad 0x10341958331192e) (w 0x2fca242c28f1a66 0x326c4a886ad83de 0x8c467d847a9137 0xdec4be8cfb0616)) (q (w 0x1b74147889b090a 0x4cc36d806b00a6 0x34dc184448581de 0x27660e5825919aa) (w 0x1b2448649e5851e 0xadc1848cfb01e6 0x17a418589e5031e 0x2634684866f1bd6)))) (q (q (q (w 0xa3c0e58d2304a6 0x1ac24286dd00a6 0x121607781330db6 0x25f4206837b1135) (w 0x2ba636d8053051e 0x2ba4029828f0ac5 0x3bc09984850666 0x1ac02940ef80d6)) (q (w 0xe8c1dd8aa08267 0x36cc3f98f24890b 0xa04143825d119a 0x2a861e48af08fe7) (w 0x2dba312c9050c49 0x2bc63128aeb8bd6 0x12d2598cce70fcd 0x9741528b3d95e2))) (q (q (w 0x1d3c1ed4b6f851a 0x1ec5e985d507fe 0x1ea42d68ceb1dba 0x23b444788e711c2) (w 0x624578816b02de 0xc040798b3d0356 0xa342878b6f0606 0xf6e077825d0266)) (q (w 0x3c842468e370f09 0x336c63e86630c6e 0x1594217474f8bd6 0x17bc38886e10eaa) (w 0x187424e81ff040e 0x37fc1608e410cbe 0x1eb42d6863713f6 0x23bc47288eb1ace))))) (q (q (q (q (w 0xf6c478882311b6 0x974143828d0502 0x2c3c2eb43db8266 0xaf40d582fd01ba) (w 0x1fa224ec2d11a16 0x2bc66d98a4906f6 0x11bc1fd86ab0ad9 0x27d43ff86eb08a2)) (q (w 0x1fa2355c0210c6e 0x1aac5788a4906f2 0x17542eb816f0b7e 0xc0407981ab0382) (w 0x143c2f5849d0606 0x6ac721449d86be 0xaa4341830109de 0x18f431f85ad054a))) (q (q (w 0x239c25a8ad10dd6 0x23b440d888f1b0a 0x12761af8a2b093a 0x1aae2f785ed123d) (w 0x7fc7c481ab0baa 0x187c35486a71642 0x18dc2d686eb0dde 0x236c47788e511d6)) (q (w 0x12744788823112e 0x3bc099839706be 0x12d43a789d6893b 0x1fcc3de81731662) (w 0x35cc152828d04ba 0xc1c370824f0392 0x127409983db022e 0x5cc066474f81de)))) (q (q (q (w 0xf6c6b982a50e9e 0xe541edc0ef093a 0x1a842a487ce893b 0x17ac36283910e9f) (w 0x24241ed830b0666 0xccc1858391120a 0x1aa448f49d787b6 0x2dec3758b2109ee)) (q (w 0x1aa45a3491f86e2 0x380c4bb81950eba 0x128c2a185a71642 0x5d43d6893d1cc2) (w 0x17bc2f6891f0fde 0x18dc46d88971046 0x175248fc2170b5a 0x187c0fc891f1cbe))) (q (q (w 0x2c46b386370b5a 0x23bc47287d111d6 0xcc424e89d711e2 0x143c1ed832b0666) (w 0x330c4fa40b181de 0x128c77843db86be 0x17ac3ff83db02ea 0xe5c36e835f13ea)) (q (w 0xf6e31b8cdb04ba 0x127652481411c09 0x1b741818ea31185 0x24f248fc7f3056a) (w 0x5d43e587a70a92 0xd7c24e87e902e6 0x14c1ed891f072e 0x2b121edc0b100d6))))))) (q (q (q (q (q (q (w 0x1276101895306de 0x1b741818ea31181 0x127402988cd056a 0x1276409867904ba) (w 0x27d436e85831181 0x237c24e839706be 0x29221edc0b107b6 0x3a8c462449d9c0a)) (q (w 0x1fcc15a86dd0606 0x321424e47f38266 0x242448e449d8fd6 0xd7c24e8173119b) (w 0x2c41ed87f3072e 0x1524251878887b7 0x32c23f9c175093b 0x18dc3f98cc316f6))) (q (q (w 0x2c452186dd0ffe 0x17ac1ed83330616 0x1f2c2a48a428fe7 0xf6c199830b0fe6) (w 0x23341ed83330c4a 0xf6e05883db0666 0x1fbc5bd86dd1b0d 0x1eb473087368fe7)) (q (w 0x18dc3f988ef02ea 0x2c41ed88ef11d6 0x310c12684868163 0x3324712879e87b7) (w 0x17de2fb84a306e2 0x17dc2a4817719e1 0x1b7c66185a70b4a 0x161c21c45f78162)))) (q (q (q (w 0x1fac1b887eb15a2 0x1b6c05885f711da 0x67c75744398162 0x36c42a489188bef) (w 0xa041cb47379af6 0x1274419437b86f6 0xde41cb825d0cc6 0x14c2fb837b0e6e)) (q (w 0x221224ec5eb00d6 0x127431247379602 0x1b1224ec17502e6 0x17ac18585050e9e) (w 0x10e40b98625093a 0x1b7c52f88c4893b 0x127405881731212 0x10e605886db0872))) (q (q (w 0x127621c86770161 0x5d43d68e611ab5 0x10e447780b1093a 0x292058c0b10db6) (w 0x205461c820f03de 0x35fc66c85ba814b 0x2c448981330396 0x1a5c1438d468873)) (q (w 0x72c4c683011bd6 0x1a5c14c8308893b 0xcc41ca8d7f1a12 0x10e409981cb093a) (w 0x37aa058c0b101de 0x2c1221cc331050e 0x33b4184449d8a62 0x18962c38d588a0b))))) (q (q (q (q (w 0xa560cf83310529 0x5ec61b80b30ce9 0x8a419982fb04ae 0x266444d840d1a46) (w 0x1da2199c28f052a 0x1df440687830c4a 0x366c6b9817b011e 0x95c737832b0392)) (q (w 0x19243148c9704a6 0x266469983330dbe 0x3bc099828f052a 0x134465c42958162) (w 0x19d44ab83c7096e 0x95c17d897b186e 0xdec114864b1a46 0x34cc370889b03ba))) (q (q (w 0xcc42fb4333851e 0x19242ef8c96881b 0x34cc14a81750666 0xa3c077840d1332) (w 0x1a7214ac0b10266 0x255c1e384d31f5a 0xbdc4bd8cb50cea 0x7743258d2305f6)) (q (w 0x2ba43c3889b0662 0x8e407782950db6 0x2c4099828f1a66 0x30e462d809e852b) (w 0x138459643319a8a 0x27940c7809f0667 0x2e4c33980b30662 0x342421c8deb0656)))) (q (q (q (w 0x72c129898d04b2 0x4cc1478d33052a 0x122a058c0ef0162 0xe8c00783a5013a) (w 0x1c423340ef8012 0x202429c8d6680e3 0xcae50785d8852b 0x14b425d83c90d12)) (q (w 0xe9c24243318a52 0x5cc3e44485876e 0x177e0e08d08896f 0x389a312c2b71b35) (w 0x17ac62e4677811e 0x152448289090f9e 0x4644b9474f8722 0x2f4034817c8fe7))) (q (q (w 0x21bc4c188709013 0x260c3e7483390d6 0x20cc19187cd0f92 0x244e1b38bd0919b) (w 0x1d3a48fc86f0f9a 0x18dc44248cd919a 0x23e447d87c50f96 0x15242a089051212)) (q (w 0x1d3c46686c10d7e 0x121c11786528e9f 0x110c04c82571886 0x1a8471246538422) (w 0x1f3c3dc888586ce 0x1b7c46685491966 0x290a3a7c0b10e9e 0x230443287c30646)))))) (q (q (q (q (q (w 0x169448f86dd0b06 0x16823a7c74f0162 0x19043a48b090376 0x1f143d887bb0f72) (w 0x15042a28909120e 0x1d3e058874f0a92 0xdcc466cbdb0715 0x241e2d28e0b1c06)) (q (w 0x2d944fe491f8be2 0x218c35081170a52 0x222c580495390e2 0x45c6804973902e) (w 0x14e429889529307 0x238c6ca8cda92a7 0x1ce4320881f1126 0x15042e286bd0d42))) (q (q (w 0x18dc40e47398a8a 0x22cc45a85eb103b 0x357440e88e893af 0x1684705877a903b) (w 0x35cc185838d1e96 0x62c1d085bf054a 0x12ec40e86830d0e 0x1ce44eb81170a52)) (q (w 0x151429c85310376 0x1b140d582fe8e73 0x17ac4c786a10d0e 0x1baa17fc86b10e2) (w 0xd9c58486a10cb2 0xd8c1c5477b91c6 0x1d240ca85a1103b 0x23ec48c84f70e8e)))) (q (q (q (w 0x3c043bd85eb11f2 0xc8418e8499093e 0x20cc1c885a90b4a 0x2d344a5477b8162) (w 0x16342c486c30dd6 0x206c1c88ad1063a 0x23b46c288e1111e 0x1dec058883306ce)) (q (w 0x1dee35f8b5c8723 0x3894376858d1e55 0x2c24593836704e6 0x1ce40dd86df0ef6) (w 0x2e0239cc5450a82 0xbfa419c30901ba 0x14b41e484bb0e72 0x20c408b85310a52))) (q (q (w 0xe443a780b10a72 0x1b7c71288c485ff 0x23b41b38ceb11ce 0xbfc43788e11b0a) (w 0x14b41e488330356 0x14e441881170a52 0x1d3c05883910a62 0x18dc0f08cda85ff)) (q (w 0x21ac43687131486 0xe4642e88670ff2 0x9cc0dd86dd1e55 0x16342c4849f04ee) (w 0x16942d48a5f1612 0x49c17286db0722 0x2474058874f05fe 0x544378439185fe))))) (q (q (q (q (w 0x263c2b88977036e 0x17ac02385830c82 0x1fe443587fb10ca 0x14c742885d10ce) (w 0x12ec5e185450a82 0x14a426e852d0792 0x14c429c8831022e 0x2c43a782ff0722)) (q (w 0x21842468bce82a3 0x28bc41287ff083e 0x219443685eb0b06 0x16845c4471390d6) (w 0x16fc0d58749060e 0x23ec2e9898f0c82 0x1ce60dd85eb11f2 0x237c1b3858313e9))) (q (q (w 0x15142a087391182 0x45c298852d0792 0x1c4c05885391062 0x2f0c0a886db12f2) (w 0x45c29484dd0976 0xe4429885391062 0x546058874f05fe 0x1af437786150ba5)) (q (w 0x1b6c4738a2f1c4a 0x238446283670b06 0x13741e4815110de 0x45c294852d0976) (w 0xe4429885391062 0x546058874f05fe 0x2ef217fc11712cd 0x14a441843918122)))) (q (q (q (w 0x1eca30ac5310a72 0x25da389c0d305fe 0x45c7df47098e12 0x1c24046473981e6) (w 0x260c3d94709893e 0x66c093834c8e9f 0x12143a78a9f032e 0x3ce4432474f8a1e)) (q (w 0x65400e8f1e8f67 0x23bc742884091f7 0x24760a880b110e6 0x127c27682c31b29) (w 0xe242d28f0706b2 0xddc0a28e7b161a 0x108a4b3c3650b0a 0x108e58483670b06))) (q (q (w 0x198c09585ef064d 0x15d24c1c4a3127a 0x1bdc20f898f818e 0x234034870b00ca) (w 0xd740fc89830f5a 0x3cc00e8303054a 0x264486814f125e 0x247411c82e508d2)) (q (w 0x23244b387ef008e 0xd8c411889711b6 0xe34185838b06c2 0x54443988ef11ca) (w 0x15fc35549838162 0x124c53e86630b02 0xd8c1b089831156 0x236c44b88230716))))))))) (q (q (q (q (q (q (q (q (w 0x23bc47280b110e6 0x359a355c1511192 0x1c2c10587110582 0x11a40468ee704ae) (w 0x11c11c88db1046 0x2aba4c1c7ad011e 0x29f42bf8a5915ee 0x255c20880bc93af)) (q (w 0x275c418852d07ea 0x260c4558b450a62 0x243449780f3003a 0x9dc3d6808f00d2) (w 0x1aac12e827904e6 0x208c46489670fde 0x2c443988db112e 0x54447788e5123a))) (q (q (w 0xcc4292857a8823 0x169c2d685310afa 0x123447888eb0b52 0x121c24586dd0dbe) (w 0x247404c84410de6 0x1aae208815111ca 0x18dc2d08f170711 0x1d245b58b0906ce)) (q (w 0x124c52c83d31676 0x255e5a28a7d09e6 0x1f4404485471e21 0x3cc08b816f02d6) (w 0x260e46d88971046 0x312c16882d302c9 0xc2c4c186dd0606 0x2c443983670712)))) (q (q (q (w 0x1eb4034857d1156 0x255c4188b0904f2 0x22ac5a28a7d1eea 0x208c20885650d56) (w 0x2c443988db112e 0x1a60a888ef11ca 0x15c2169c0c71625 0x104657785290976)) (q (w 0x53c355c5a50a62 0x1c224ebc8c91307 0xadc47847098946 0x15d425d84c301be) (w 0x1dc07186f3083e 0x53c49780f30fa2 0x1a43c1890d0ad2 0x23244b387ef1176))) (q (q (w 0x236c47780b110e6 0x1f460a88823112e 0x159c214801d0a39 0x31ec5578a7d0a66) (w 0x124c5a28a5907a6 0x208c46487d11156 0x1a43c180bf11b6 0x54447788e51176)) (q (w 0x33ac36e88f08fa3 0x23ac4e383c90356 0x1eb404b8ce90912 0x169c76d848d12cf) (w 0x128c4b349e591ca 0xb0c2d04967891a 0x5042c5838906b2 0x1eb24fec36506ee))))) (q (q (q (q (w 0x1fbc584827902e2 0x16a467d853713fa 0x225c41189e512ce 0x2474058887311b6) (w 0x23bc47288bb00d2 0x22aa4b3c7d102a2 0x1f442b2896712ae 0x236c44b88231176)) (q (w 0x23bc47280b110e6 0x12742b847d182a2 0x17bc2e9449d8b4a 0xd8c1b086810dfe) (w 0x15d41ad835d099a 0x15b4026804b0eba 0x127c384874912ee 0x15d42d68bee899b))) (q (q (w 0x14a447884bb0662 0x13342d485311786 0x24bc00e849d0afe 0x225c411890b1e0e) (w 0x2fc058887311b6 0x13360a781190a1e 0x70416c81390699 0x18945e1830901be)) (q (w 0x4e608c82b709c2 0x23ac20f86591639 0x15f436f857b1612 0x14a429885a50b52) (w 0x11a426688c909be 0x23c408c823910e6 0xd3647780b10272 0x23dc1fc80890851)))) (q (q (q (w 0x2c941e483f508ee 0x135429884f31192 0x124c5a28a7d09be 0x4e41a688ab183e) (w 0x1e0c05f87d10232 0x208c058891d00d2 0x54447788e511b6 0x127c29b85a880d3)) (q (w 0x4042bf873e869b 0x3c1c4868ef3020e 0x236c44b88231192 0x13561a68047027e) (w 0xe2413982771e25 0x28a41b2837706b2 0x22ec26a81550fde 0x4fc35544d5827e))) (q (q (w 0x2c4439806909aa 0x54446482e511de 0x13560a888c90b06 0xe241ac80f31241) (w 0x1fbc1b2870982d6 0x5543e8c0b110e6 0x1a409f815109aa 0x144e28988ba89ab)) (q (w 0xd7426183610561 0x134025857506b6 0x1d1c3a487330dfa 0x144c49781070afe) (w 0x22ec783834d121a 0x4fc46d88971046 0x24ba1a6c8c9017e 0x242c2bf849f1e6e)))))) (q (q (q (q (q (w 0x208c42086ab0b52 0x2fc09f88db112e 0x34c06d85290a62 0x232417288ef069a) (w 0x2c443984d50f06 0x1a7247bc06902a2 0x8e4266490d9bc6 0xd3460f846911ee)) (q (w 0x239447782e51192 0x36c06980b110e6 0x54403484d50f06 0xd340a987d0869b) (w 0x4fc0a884d50f06 0x13e469a406980d2 0x1a220a8c4e7077e 0x1d21a6c1890316))) (q (q (w 0x23c5f04075894e 0x15244a987b8899b 0x139e2618e8e89ab 0x21ac4388ceb10d9) (w 0x1b0c190891e8fa3 0x23de3508a2d0376 0x307a48ecea3187d 0x2c48e415182a2)) (q (w 0x247e1908ec6923b 0x26424386690c65 0xd72319c2110886 0x297a334c1870312) (w 0x53c24e49218a72 0x20c452f85830e72 0x177a490c0b11242 0x4e43a745df8516)))) (q (q (q (w 0x1bac10f894a8273 0xd9c58481bb0d86 0x169422885890d42 0x151474c49538b52) (w 0x23dc58481bb15a2 0x2194029895786ce 0x202c45e887d0162 0x3caa4b3c8c71182)) (q (w 0x15042a2858d0642 0x2b441c486eb043e 0xd9c58489530376 0x2194405887d0d42) (w 0x279646388c10162 0x1d4c77c49fd9242 0x6ec1328bdb120e 0x16a42d28b090b12))) (q (q (w 0x202c45e887d0a72 0xfec2eb4a0f8cf2 0x202c43e894b1e56 0x2b160b8879e9457) (w 0x34240d58a2b04e2 0x24b44064ae984ba 0xc2c19087c315d2 0x16240dd838917a2)) (q (w 0x16a45848cc30b1a 0x14c496c3670b4a 0x21944188539141e 0x8ec5154a0f9182) (w 0xe2412f82650192 0xd9c58481bb0b12 0x16942d48451117a 0x19e4058886505ca))))) (q (q (q (q (w 0x380c3764a2b9182 0x6ec1c48bdb0d7e 0x2ba62a283671612 0x21f443280531456) (w 0x28ae058880b117a 0x18d4269895b0ce1 0x1bac30a852d196a 0x14c412e86bf0e72)) (q (w 0xd9c4968b090712 0x283c51581390bbe 0x219445f88c113fa 0x19c603480b11242) (w 0x21ac43685ad0d05 0x201c47b88b89243 0x201e28c8cb71166 0x3314449881f1c65))) (q (q (w 0x207c48348f78d42 0x2cac37549079126 0x27ac30f492d8d86 0x16b4101848d0bd2) (w 0x135443685a90d86 0x21ac43886a10dbe 0xc8c03744d580a6 0x1eec3d8895680df)) (q (w 0x1bc3e4895b8f9e 0x1be78080f3022e 0x204c58481bb1d31 0x1dec1b386ec93d7) (w 0xe842df895693fb 0x255e4e286830312 0x235c449881f15d1 0xe842df89ea95d3)))) (q (q (q (w 0x27f4574868312ae 0x1ba4abc5450ef6 0x3cc40385250906 0x15ec25d898b187e) (w 0x16942be8f0100a6 0x241a037c5a9091a 0x200419086a107f2 0x17a42e486c90d86)) (q (w 0x123403781bb0f6a 0x1a426a85a91e02 0x2c402986710dbe 0x24143e2895a80df) (w 0x20c43f98c3f022e 0x1bc29885390a92 0x1a4058805309aa 0x1ed42bd406f8ce2))) (q (q (w 0x1b0c25d84d58bd2 0x16b42be848d0d06 0x1b7c43685a50b52 0x2482403c6a110d6) (w 0x45c30a84bb0dbe 0x14e42a488310f72 0x201e43886a1100e 0x348c3c7848311ed)) (q (w 0x19cc33a892d042e 0xe2412e83211136 0x16a424683671612 0x7fc37f48f79e02) (w 0x207c4748e0b0c42 0x1b8c35083f91126 0x1b2436188010642 0x107c3da85e90b92))))))) (q (q (q (q (q (q (w 0x12340dd8f0111ee 0x2742371c5a50b52 0xe9c379848709a2 0x23de06e8a8a9003) (w 0x1bc36f86e3100d 0x1b8e05880690ce2 0x2662483c1170ba1 0x2c24375825d0c6a)) (q (w 0x1d3c2ef877b06ce 0x14e441885310fe6 0x19c403788070dc6 0x30fa037c0b100d2) (w 0x329443046e39316 0x19c436e806e8ef7 0x19c64e8848280df 0x1f6a403c73902a1))) (q (q (w 0x80c66049218b22 0x1694490836706b6 0xa842468a0092b7 0x256c02984cd0b52) (w 0xa8609f805f02aa 0x1cf43b0818312a5 0x24b24adc7690ff6 0x78410c87310d42)) (q (w 0xd6c1c482c304ba 0x3c041b383590716 0x16942d48921091a 0xa844ad80bf02a6) (w 0x1f6a150c13f05ca 0x1cc64ab886d135e 0x1cc402984cd02fd 0x4fc57786150976)))) (q (q (q (w 0x1cc60aa80b100be 0x6343fd8e830609 0x1fcc39887130322 0x14e42a48831090a) (w 0x2c437082a10a62 0x259a150c06f00d2 0x297c4f24485923a 0x121431988068e63)) (q (w 0x2c39885391062 0x1a415085b90162 0x23044a988c6890b 0x19a46408a5f10fa) (w 0x19a603780b1027e 0x1c4c30a80db0e9d 0x19a429c85491062 0x1b7c03780b1090a))) (q (q (w 0x297c50742a18542 0xa8405888310a72 0xa8452f8a2a890b 0x12762c1849c8cd3) (w 0x1214037813f0e72 0x19a633482a11456 0x12347788a011dc1 0x2192389c5a90b4a)) (q (w 0x2c439c849d1612 0x133412b825d0e26 0x4fc3a7805900be 0x1a4334848500de) (w 0x24346cd46698162 0x36406d8bc30e27 0xa8403784850cd2 0x1b6c15086dd0f0e))))) (q (q (q (q (w 0x12bc1c8406f8542 0xe462d68d6a8543 0x3cd2242cc611081 0x3bec4644669898e) (w 0x1bc42080b110e6 0x1ce62578e388e63 0xb2415484bf0d0d 0x2b1c193844b0e92)) (q (w 0x3ec6ed8ed914b2 0x22c46d88971046 0x3cc61f474f98fe 0x1eb439c88ab18fe) (w 0x2c44398069090a 0x1cc403788410f06 0x243636e8730900f 0x130c5a44807900e))) (q (q (w 0x33aa48ec8bb0de6 0x31340d5852f0792 0x3cc48e83311702 0x26447585ad1216) (w 0x1e0c47288dd0c66 0xcc60a788f10b72 0x19dc0fc839111d5 0x291c3d68291099a)) (q (w 0x23240a783311156 0x1a4403878311ca 0x15ea198c06f11e2 0x200424683919746) (w 0x16e62208099090e 0x17f41eb8e3b0ee1 0x78468481ab19d6 0x2c241c4870904ba)))) (q (q (q (w 0x16b42dc88ab06ce 0x23c419886df11d6 0x237444b88230caa 0x1e0c058887311ca) (w 0xcc6034880700de 0x53c2c189d70a25 0xcc436e806f1192 0x91412e8de68663)) (q (w 0x1bcc241807718da 0x27a4671841f0c6a 0x21044758f0f0b5a 0xf5e25788f111ca) (w 0xf842bd8b671e9d 0x137c311852f083e 0x3c3c1eb85ad0232 0x226446e86df11d6))) (q (q (w 0xf5e472884111e2 0x97c3a78c211061 0xe2c079814b03c2 0x3a9c63f816d0712) (w 0x1eb41eb88ab0116 0x208c03482e5090a 0x2c443988db112e 0x23c447288410662)) (q (w 0xf5e486873100de 0x53c49780771239 0x121603788c911e2 0x12140a781190939) (w 0x121603788c90662 0x14cc29e8b430a39 0x130c1ea8a5907a6 0x307c74188f6893b)))))) (q (q (q (q (q (w 0x22ac24e88bb0232 0x236c41188f1090a 0x2fc058887311ca 0x121603788c90662) (w 0x121409c8f0d1175 0xcc400580b100de 0xbc4e3413987ae 0xc36e86df1702)) (q (w 0x1b7c2dd4331800a 0xcc60e4833087af 0x335a242c1c91c5d 0x1460c449d800a) (w 0x179467083048a27 0x32182cc390d36 0x34222dccd6312d6 0xe9424145e58356))) (q (q (w 0xe8c29346338746 0x95c4f8469b874e 0x5940bc473184ba 0xf7e19d83de82f3) (w 0x1d3e2e485cb0cd9 0xfd2400c1191841 0x64c61c4807881e 0x20b61f5882d181a)) (q (w 0x15ea420c26d0cc5 0xf1245dc9c700be 0x26bc3ec43c5951e 0x2c0698c26921b) (w 0x4d609a811c923b 0x25ca496c1b51291 0x24b447049498c6e 0x3bd41ad492d90ae)))) (q (q (q (w 0x20f6496883c92a7 0x2152496ca9d0da1 0x1d3c5df490d921a 0x178c0f48cbe92af) (w 0x311a4adcdbf0bfe 0x122a4b3c5e30356 0x22441e3496b888e 0x30943c9497391aa)) (q (w 0x26be4e488429317 0x230a4e4c22d0545 0x348c339468b8d16 0xcc017852c93af) (w 0x14b409a86d493cb 0x2b6453d83f50d1a 0xc2209ac74f0db6 0x14a429686990f1e))) (q (q (w 0x20146e0880c8d1b 0x14123c7c11b0f0a 0x1e3c2948d010d32 0x14165e186db0a1e) (w 0x242c0b780810f3d 0x1e3e0a788648d33 0x19ca34cc6991f3d 0x117c23289eb95aa)) (q (w 0x2b7468184fb0b2e 0xd9c5e888ab125a 0x24b62be88610f7e 0x21b447589130f95) (w 0x1ee42a486c893fb 0x1aaa500c9af10e6 0x283e44e814f0afa 0x45c558833b0d19))))) (q (q (q (q (w 0x260c725879e8d1b 0xe22515c57d141e 0x280650083671782 0x237c52cc08b1dd5) (w 0x29644604a8b90aa 0x9745458825109a 0x8545f0867300a6 0x2be400189e508ca)) (q (w 0x138427d81350b2e 0x2b643048d030976 0x16642be81711402 0x28fc2f48a0f1456) (w 0x15f453186db0e9e 0x119627d8af8826b 0x232443289130f85 0x1b6c4fe8dc1104b))) (q (q (w 0x119400649138d1a 0x2b643058a331a06 0x15f4282892d1226 0x1b6c3a78a3f0d1a) (w 0x24b2232ca2b026a 0x2a5c4fe88251b82 0x141c2948a7b022e 0x117c259859709f6)) (q (w 0x1b6c2be813508ca 0x166451581751456 0x22742118860826b 0x29f44624465914e) (w 0x4d42be84651306 0x15f47b385a688cb 0x4d609a84650b32 0x4d4232c53114d5)))) (q (q (q (w 0x12ce6e088c4826b 0x303a27dc1750f4d 0xee42cb45058632 0x92209ac1350776) (w 0x3a0c36a43b9836a 0x16663058f608b2f 0x165a346c60b13d9 0x20622cbc6ed0d3e)) (q (w 0xcec6b9474f81aa 0x20966fa8a1a9033 0x322489c3130711 0x124c462492d8626) (w 0x12cc4734983913a 0x27b61488e9a8967 0x4724fec31d0df1 0x5cc3e14a0182e6))) (q (q (w 0x286e1018c32941f 0x1e4a49ac93510dd 0x2ee2515c7a5036a 0x7345ef4a3f833a) (w 0xfc40e685e694b3 0x23840da8856839b 0x29ae283882487e3 0xc0a545cc010fb5)) (q (w 0x4640c74a9d959e 0x30a20c7c30917ca 0x17fc6d24ab19d02 0xbc6574acf9a9e) (w 0x2ba612b805295b3 0xd145ca860b16a5 0x3e4a578c19f0c16 0x2a7434e4af7856a)))))))) (q (q (q (q (q (q (w 0x2c0601c8d92953b 0x80c4984b058912 0x2c761b887e6961f 0x962593c03103a9) (w 0x2cae0ea8d09013e 0x2cb61a2833f192d 0x2cc61298e7304ad 0x2cf62138df71169)) (q (w 0x2d0e4608c7b1159 0x25a25a4c1ab0bf9 0x2cdc4164b4d886a 0x2a865508476905b) (w 0x2a5c38282db1b05 0x150c2a3874896cb 0x2dbe16d834896d7 0x14a5bdcbd316d5))) (q (q (w 0xe24185825d1bd6 0x1b525c4c38b1bca 0x366a5cac32f19fe 0x4644ca4ba38566) (w 0x26ac2208768932b 0x5c43f64bb9890e 0x2ef25e7c585177b 0x115433041438286)) (q (w 0x2eea5efc4990b4e 0x18245da4bbb8236 0x11da5dac6d90daa 0x192c0384be58116) (w 0x123c2c085a680e3 0x303e08c87688c97 0xa8a60cc0bb0545 0x46c60740b5816a)))) (q (q (q (w 0x3086629860c981f 0x1bf211ac23502c9 0x7c42fb4c2781ea 0xcbc67f8d4e9867) (w 0xc005811e986f 0x13bc065873e9897 0x31c60ed824298db 0x13c01181db1845)) (q (w 0x5b412382450186 0x292a611c2c702de 0x8bc51c4ca589be 0x19244af422f956a) (w 0x32c60f38a68995f 0xe2a65acc711c2d 0x5aa611c38d1846 0x30607a812f0182))) (q (q (w 0x1b642078a9b060d 0x32e62aa833b0a5a 0x2c265dc4831151 0x2c6a14b0b9616) (w 0x106e20d80449983 0xd72662ca5f118d 0x9bc4814cc78406 0x335e4d388649207)) (q (w 0x3b4466cc0990321 0x33865fd848a99b7 0x192673c11b0ff5 0x179a03ac48700ea) (w 0x130c2b84cf18396 0x33de261857499e7 0x33e600680071ac1 0x367c10a48219042))))) (q (q (q (q (w 0x3416129805299ff 0x26ba68ac5ff1e09 0x1b3c4b049af9782 0x346647088571852) (w 0x1b4243dc69b10f5 0x2a4a681ca971a06 0x182433a4d279e0a 0x6d42d688589a57)) (q (w 0x271a696c5d70ba6 0x102c2f04d2f80ee 0x8346db4a939526 0x34d679188609a63) (w 0x3b924a1c9430719 0x2cf423a4d37841a 0x350e045816c967b 0x26740e08d09013d))) (q (q (w 0x61c0c586229a8b 0x5a4238851c9aa3 0x12bc33944718aea 0x356e0b988309aaf) (w 0x2e5a6b0c21f0ddd 0xcfc7994b9785ae 0x1b445b786d89acb 0x95c593825296df)) (q (w 0x122421a8c02964f 0x2bf2601c92b090e 0x20dc2444afd83ca 0x35ce21386209acf) (w 0x15d219ec33d12f9 0x21542618d77884e 0x9226bdc84d1092 0x219262ac24718aa)))) (q (q (q (w 0x13439f49399272 0x2b7c51d80c709da 0x5ac0b6801d1e0e 0x169c2d284010282) (w 0x28ee225842e8e7f 0x12c00e81ff1379 0x36060b5816d06b6 0x361e29985370e91)) (q (w 0x26f26c9c08108e9 0x78c00c821d0596 0x4c41c680c1025e 0xd9c377401982de) (w 0x4be35086e88183 0xe24138827513f9 0x12844bb41318716 0xc2442b41e38936))) (q (q (w 0x26f636f88e68597 0x229c65684271b25 0xe226c9c7a911ce 0x23c15140198032) (w 0x1daa6cacd0904b6 0x29226d0c1190236 0x24a450c4da381e6 0x3b741e488a70baa)) (q (w 0x16b446a889119d6 0xe5c127828d0f52 0x22c418182df01e6 0xcd417c8d3b0d6a) (w 0x6ac47088ed0162 0x161c3f44da591ce 0x285c781851a9b53 0x36ce0a788c49b63)))))) (q (q (q (q (w 0x322222ac4550c89 0x1343784dc183f2 0x3746156835c9b8b 0x12e26edc26d0485) (w 0x187444544138826 0x183225cc39d0742 0x1b4c0cf8de38832 0x13dc3574de785f2)) (q (w 0x37ae1b380c10dd6 0x38ec5eb83611d2d 0x5b412f82650046 0x80c4a0816f0492) (w 0xd8c749816c9bdb 0xe2c082830d0622 0x1be26fbc16f071a 0x59c425835906c2))) (q (q (w 0xbc471d8ecc9bff 0x37fe4dd8dff02d6 0xd8c18880850112 0x37de1c5838d1bee) (w 0x784177834f0711 0x5cc3f64e0983b2 0x389e0ba87ec9c3f 0xbfa714c0f91215)) (q (w 0x274405042ff8226 0xcb47b040a199ba 0x23f45ad4e2f866e 0x38ce142812096b7) (w 0x335e4388cd710c5 0xe2a71acc751185 0x16ea71bc86f13e2 0x38e661c89ff0886)))) (q (q (q (w 0x346a71ec5231309 0x34ca68dc9a10676 0x344450e4e43851e 0x392e3198876943b) (w 0x1974136863710d9 0x125c23b4e518cc6 0xcbc3598d4e9cb3 0x1acc54e8a329cbf)) (q (w 0x2a72519c32f056a 0x345444846cb8d96 0x140c4d1855c953b 0x5ba4d1cd4f0e0a) (w 0x234c0ca8e659cce 0x143c029826d1346 0xc2c0c4825d024e 0x39ce07d82c303c2))) (q (q (w 0x5aa73cc3d70bcd 0x1222734c16f1cd2 0x146c1e48e7b9c8a 0x39a442480970a76) (w 0x268c42b82790f26 0x39cc2b1884f0df2 0x62412e81270a1e 0x3b0416181e10616)) (w 0x734c0fb0626 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(12,2028458857761755621914343507148810),(13,1188999232510689289),(20,114910240563337),(22,569517707961641409315949715604),(31,117112015798416),(32,8523328107792261324935),(41,1425454),(52,1117024664419754118),(53,12953509935),(54,1058459725174284427),(55,1117019163707097209),(56,72845898136035275971076235),(58,40047192331988312521137636160897663115),(62,58830449360907),(80,72846193301957052319776911),(81,117659959230615),(82,74962330121229603585056975),(87,1080969473349263407),(88,16644579511),(90,72543260780689007853240461),(96,7248511041),(100,282280554316423092120041373736),(102,136349911810098),(104,14631010326),(112,6936804533558204145690),(116,73752592536779443454320793),(119,113812541128848),(134,118477903405421912725274630),(144,1026919683100868776),(145,9187568539678377894089),(151,66528171884636),(152,117270269065080568549752849),(153,12953510062),(154,1094496220117393614),(156,9150621008333282427014),(161,8928913262140654837787),(168,599232500292500697545736077446),(171,13087506587),(174,1040455771018895529),(175,1117012018358452376),(177,119856431489046),(188,544751652661578232786224021644),(193,80273610948643),(198,873790146729820294),(199,532372856547274895651708911754),(200,873796743799586950),(201,124804368777350),(202,14905419600110310195234),(203,873791246241448070),(204,873793445264703622),(205,873797843311214726),(212,107214464712872),(215,2089335797133173826439968242941962),(221,8120705077),(222,10847144907794660253702),(223,10847144912192706764806),(227,8966158076143683952815),(230,1040455773166362759),(232,819750800968704134),(233,1035923583082487942),(234,1035927981128999046),(235,1035927981531652230),(238,9150670557827942441133),(241,14315123807346273828881),(260,10994736874783114616842),(263,74962256293718162583183510),(265,128654538801323),(266,128654404575370),(277,1121528813870096557),(279,1121528813870252205),(280,136354072559704),(282,71636972226331059042861204),(283,72846267097939996992471174),(329,131956025982990),(330,9150548929847785488473),(332,1022435325195247754),(333,66196326490279354777616518),(334,1121528812259319953),(336,1085496716705276043),(344,11289920813158069854226),(348,9187564043226314367183),(349,133053122248883),(350,133052988022930),(351,133053122240658),(357,8855238887383789076534),(361,282280555275775397087943393303),(380,75264561576132708304085172),(383,824242854582894678),(386,330794342172799683370721218246018749218966),(403,614054529363309102598229131288),(405,6752183927553227538483),(408,120408805597319),(409,8966158069548157690003),(414,8892199941622327533721),(417,869296444452053046),(421,74960522106096258035064984),(422,7718191139),(441,15089887047995372142626),(443,4362469405),(445,869295894897729693),(446,12886450332),(447,1121502422369714342),(451,4362534960),(456,986403780672307280),(474,14794739153262386675778),(476,463901001343385614),(480,1121529364297220297),(482,1089998118584770729),(485,16617114724944771795730637837180223498),(490,4243215057748501389391),(491,16242204891),(493,584378731421040985658298343599),(494,1085496167017054313),(495,616559429491433382307091914888),(500,1080981568514555993),(504,8855473083357954695207),(505,963883583378350214),(506,1035941177416278150),(507,69521130771167260737863874),(515,6789226075725338370219),(518,1089977224978096297),(520,972895723186774042),(521,1080983221607956624),(523,8892123369431062618246),(525,977373488317800582),(528,128100017422374),(529,7584047169),(530,1040455772629557383),(532,2028466290842674116885172300431366),(534,58829979664395),(535,12175256455500821782538),(536,12175328513094859710474),(537,12175328519691929477130),(540,8523269566496677159081),(546,1053955576194228362),(547,1053962173263995018),(554,277331515939638287204440408098),(562,1810649),(568,3357699279667998179350),(573,1085464275340427320),(578,8634008572235994972295),(590,1089971726882881671),(596,579421832554398342737652990090),(597,1121528814205788361),(601,8855491117547673845839),(602,74962330121231253120090162),(603,1035934027704221720),(604,15704358979),(606,9187573052624927908041),(608,1777755),(613,12470404365078758055954),(614,1085463728873414795),(615,12470512453668838203410),(618,596757829213554544521375858793),(625,981902380739747986),(626,1089988771796639890),(627,4243233078744281964594),(628,1089990970954113170),(637,1053948426213736464),(642,69823804902845401920643094),(648,1044962121035997319),(649,8929206034605582499975),(666,122408203798455938494070850),(670,3357699279667998572614),(684,9187505488733100589209),(685,136354006221005),(687,136354006220952),(688,74960116241692341310070841),(689,1040432681274704047),(692,6107619353),(694,247614002861602096447494873094),(709,15052993575241854238749),(711,123617129618057371784257570),(715,1121515060645601340),(716,75264524651112766155096154),(717,1094495120471548054),(720,123616834470152191827386402),(727,194620672491619),(728,194621209362531),(729,194621209395299),(731,1085495067505270953),(732,68915892971990466314748043),(733,16242262243),(744,118761685434439),(751,1085468127255666827),(754,96768768434215),(761,544992186337779753),(762,299615645683329272013247643682),(763,1089972277175771305),(764,13282160193960348811304),(765,13282196222757367775272),(766,108807751488354105707266086),(774,1080992019110232232),(775,1117020816129196200),(776,1117024664621220008),(778,945861484931391577),(786,1094492919300546707),(789,130305953980587),(790,9150675063618673508408),(793,13960339651),(800,7584153677),(802,277331515939561726010775109666),(805,6107553869),(806,131957302050988),(807,1080994218401956011),(808,130307833176236),(809,8855495627750747005067),(820,19109680895795185690677187267669344262),(824,72846193301955953345216706),(827,1058442681200550027),(837,8855491117546331652156),(838,1121528812863414441),(841,16443400371),(844,119860593033238),(845,14497276099),(850,1053959970750283865),(853,118203674746906),(854,8634125661978016186537),(855,13724918087124272185396),(859,134706416484532),(860,136355885252793),(869,5050921700596626533153960816468146),(881,73148498539319109830754438),(883,7315521597),(888,14351864145614343323654),(889,8486466158039661658246),(890,14499438098204019736582),(891,14647012050793696149510),(892,14315123789751604543522),(893,14942159955973048975366),(894,15089733908562725388294),(895,15089887040847405711394),(897,2203913),(898,1121528813870317752),(899,3350797),(900,100609676509210),(902,1094492919233421465),(903,2028399433919380983149711151349784),(904,14647165183078376472610),(905,5030639288877022623496438497558675),(906,14499591248083033849922),(907,3187043),(908,9187573042176412975271),(909,3186983),(911,102158438020457321854566470),(913,3350823),(916,556721062227269493118264945847412707393570),(918,2271877479334687806636249575604240),(920,8855202846491604951089),(923,1293597046426616812937545711566062309217730594),(924,1085487920612253835),(926,80273610948675),(927,3689763195939836936221),(928,3187015),(929,981864992377716758),(930,3219787),(931,14942313105852063088706),(932,15052993570294320398402),(933,3318091),(934,5838921742),(935,12416606359),(936,3187019),(937,3318099),(939,80273610948709),(942,3187027),(944,1035908187906162790),(948,1089951383434608754),(949,1080944184179867760),(956,1085494518957662409),(957,8486466157489234174016),(958,702641815480746012),(961,1116972981198831736),(962,1053922586415644778),(963,15705358563),(967,119859652853787),(968,1058459725644046478),(985,981890282352779328),(986,1085496168627699915),(990,828762948898070675),(992,14362787926),(1000,73148646198845033249505318),(1002,64685206127272410331078795),(1003,19109802629869004883880630917278482466),(1006,75264524646595972656660652),(1016,1089984369185931345),(1017,986407080079843475),(1019,819735405792378934),(1021,864771402066083904),(1023,62129588469840),(1024,69521315270132644193656966),(1026,927821796849270862),(1027,1049465170840576134),(1028,515041091275998237371667669128),(1030,981864992377716826),(1032,544998784414605372),(1034,1044962122311327951),(1036,1121514516997619865),(1038,4362469421),(1040,596758131740044746872449204366),(1042,9187577558973267247304),(1046,5050891988524120531592713103032454),(1047,1040449725315375251),(1048,14362869846),(1049,1089987120582672534),(1050,1121523315976560841),(1051,100067437764751),(1052,8744783628215627874498),(1053,544997683224911928),(1054,594280738807008908822534692914),(1056,508963937866752047),(1061,14351864157160289263626),(1085,14497112150),(1090,66528171745345),(1101,74962293200719305290145964),(1104,927840490828922958),(1112,75264561576132708304052391),(1117,4746628607068213612759861215674510),(1126,122105197422659253173608482),(1145,1819518574713471015),(1146,62127709175878),(1147,116010826260627),(1148,6980165699),(1149,16616688715104353277841031299877453839),(1150,1026942225639678146),(1151,113813011112078),(1152,6107619383),(1153,62125561430033),(1154,1117019161626460249),(1155,972895729294188615),(1156,1117024659184681049),(1157,745494),(1158,8633895967393782816794),(1159,9187564043225576104141),(1160,932357836364963985),(1161,35738154885145),(1162,8120885328),(1163,8412692696941886718105),(1164,544999334170386520),(1165,126458467762203),(1166,579422437386256546727319494803),(1167,66524815892497),(1168,105563586011200),(1169,1035937327380496551),(1170,972895730972352647),(1171,8523422700980246069390),(1172,68916778559838786648817806),(1173,8412670175645416308881),(1174,2312442302471405939140906541449241),(1175,745486),(1176,463901001410535466),(1177,62126769504303),(1178,1080969474155085885),(1179,113805359767574),(1180,981890282352754744),(1181,963856092365529116),(1182,7584022545),(1183,8412683683694915035271),(1184,58827093696526),(1185,4464621021529241034800),(1186,544997682688041008),(1187,7637848342013284106256),(1188,70726329902555008782991400),(1189,2454431560583041301546289728946210),(1190,1085481323408703627),(1191,8121057333),(1192,74962293200719305290121384),(1193,8043708243427744776234),(1194,109962371203209),(1195,616566985978782262287715107010),(1196,1040450275608486038),(1197,75264524655623515695136942),(1198,3691192334),(1199,1121528814205984944),(1200,1044962122311065775),(1201,1121523864993988761),(1202,2434171435411844410366175868420162),(1203,8560329705967686451255),(1204,1040449725382910154),(1205,70730204160229230425260170),(1206,1040432131183337622),(1207,1117010367546597430),(1208,1121530462063755417),(1209,1080980472493310064),(1210,2434136759790973803798492227059736),(1211,14315123807345938333762),(1212,7932924192900087103622),(1213,14430003350),(1214,1085473625686343855),(1215,968388282987126926),(1216,73148498417721920294600872),(1217,1080983771161509969),(1218,1035945575462789254),(1219,1044962120432017583),(1220,1040432130981970062),(1221,819734304602464310),(1222,15503745190),(1223,409868249765961747),(1224,127008761258150),(1225,72846340956976084891861126),(1226,972895731307700371),(1227,118211795427475),(1228,9150670557827942449320),(1229,16443138194),(1230,869295345141883022),(1231,126454307012635),(1232,16711983288),(1233,75264524642103368145567896),(1234,8855414550312466382990),(1235,517963990832963606),(1236,131955691233424),(1237,1040445877024571527),(1238,58827899002906),(1239,1116998272919207993),(1240,35737886384145),(1241,132502963200105),(1242,8892384587557446713513),(1243,8486484158686758821927),(1244,130307833036972),(1245,247607957162471252242194317318),(1246,131956093091946),(1247,66528238559257),(1248,58827026513934),(1249,936862532081139847),(1250,66528171671602),(1251,1053938531213361290),(1252,8855301943827094438029),(1253,1121523865262686420),(1254,1085473625417785500),(1255,8117553796212875042955),(1256,8892357580805304344770),(1257,1058466322848465038),(1258,66524816007216),(1259,8892384600201830457510),(1260,8966158051953891205255),(1261,63228495937591),(1262,103915594293390),(1263,96218677321870),(1264,63225945579546),(1265,1103514963975757970),(1266,118761685377159),(1267,1085481323139809415),(1268,517972787932512298),(1269,132506990542913),(1270,1085494517279613073),(1271,8486479672687237652682),(1272,1080959577744744497),(1273,1080943079768596527),(1274,62129588371516),(1275,129205501902912),(1276,47834057793561),(1277,62129588273200),(1278,960678044181140015910979174434),(1279,1040449725315760270),(1280,7121262953905865769094),(1281,105563585773629),(1282,1026919682631073959),(1283,1085485721589465289),(1284,119860592492571),(1285,113812742193227),(1286,968389382498336903),(1287,981890832175677464),(1288,1116998273120706712),(1289,616567288431679170618536394952),(1290,8634112159971199967296),(1291,517963990832963654),(1292,136903694680169),(1293,124801751007279),(1294,1058442130840707094),(1295,1121529363693240532),(1296,75264634746043277766869014),(1297,977398780709625990),(1298,9187577545776375971992),(1299,819750799357165583),(1300,5838684185),(1301,8486322008206566809616),(1302,66528171720760),(1303,6107578442),(1304,127007620407462),(1305,9187573047676252905653),(1306,62129588420682),(1307,109412682498185),(1308,1121528813870252208),(1309,12175256457150223441930),(1310,58829979639837),(1311,1085496168560328873),(1312,571997214079711165617330774162),(1313,544997684231733304),(1314,8486488679886492393677),(1315,5301813265),(1316,237590),(1317,1040449725517127830),(1318,6107512858),(1319,1121523862846480534),(1320,262466865186225991416331452422),(1321,1058460275534569670),(1322,62129655570505),(1323,62129655578703),(1324,1040428282691068039),(1325,720925),(1326,100616656593031),(1327,745560),(1328,1121529363625943209),(1329,1712220),(1330,745552),(1331,48384350666807),(1332,297137347494716228791800496162),(1333,75264487744115471537578184),(1334,544983387359035417),(1335,118761685926023),(1336,9187577554574280941721),(1337,114363102478471),(1338,932356186828890247),(1339,1040450275608019079),(1340,1777744),(1341,69521204589670402503540930),(1342,7584055375),(1343,8486331036855090659496),(1344,98413472079919),(1345,72845861242548224036495458),(1346,5838921754),(1347,824256049930616982),(1348,8412692695292820635790),(1349,864776896469532686),(1350,75264192600716640590872729),(1351,1040455771153162409),(1352,1121523315976364201),(1353,70126220951341723503149250),(1354,1040455772629491847),(1355,1121530463808970968),(1356,936862535235461255),(1357,1080992019110232231),(1358,136904701403248),(1359,7158165463545855164550),(1360,7969961757748177854478),(1361,277331515939597768003812868140),(1362,891353100192596835057327996998),(1363,1237006),(1364,1121530461929537689),(1365,47832514355250),(1366,981863889845477391),(1367,508963388580814922),(1368,8523220017002955939900),(1369,1040450275608510671),(1370,1121528814205984976),(1371,1121530462130938039),(1372,75264524556531677361733805),(1373,66499000698578623949652111),(1374,8634058125577939419334),(1375,1085496168627699916),(1376,544759813907237043329574289551),(1377,123615875086320927223398406),(1378,981871040697942032),(1379,15089828501748159987722),(1380,123616354697178089397747746),(1381,9187573055923462799573),(1382,8855486620551492485288),(1383,9187568552323835166900),(1384,66528171753532),(1385,12507189738243388162054),(1386,1450049),(1387,17780452892580513814275791073520713762),(1388,824254950485975175),(1389,11878801468),(1390,1121528813869301825),(1391,50583642456093),(1392,986402681496641678),(1393,7674777839166848057359),(1394,819750800968704143),(1395,134706416558269),(1396,96768432914478),(1397,8633724811370449133616),(1398,517964540253012019),(1399,1237018),(1400,1121529364297031849),(1401,7158129430352400441490),(1402,2434166482744992868098160277864488),(1403,73449032767664997121982584),(1404,9187564032778806075537),(1405,2353036844632617677339224235900994),(1406,2271889873848535090615370587144226),(1407,1121523865060548665),(1408,109413756493959),(1409,2068998919981883390543564107759622),(1410,7674777880953391005831),(1411,1121523315305275561),(1412,532528),(1413,127557845917879),(1414,6107578397),(1415,481941788668854319),(1416,14462706768234112671750),(1417,282280555275775397087943393298),(1418,1085481323207401670),(1419,9187568547375831818456),(1420,596757225045801650684908077250),(1421,108807788399861599707005000),(1422,126454307012669),(1423,1171547),(1424,58830449516621),(1425,63779258589276),(1426,8929206035155875692742),(1427,8486322025807343861928),(1428,123615579938415747535069194),(1429,569514684466392652439331405958),(1430,75264044855604722401665196),(1431,1121523315976626377),(1432,8597218666330316988586),(1433,1085495067505336465),(1434,75264561576132708304060583),(1435,9187505488733838868674),(1436,972895730301067417),(1437,51132592922694),(1438,70730646913550066519760910),(1439,1012659133566734209357168435218),(1440,20106926473090276269509791982956380226),(1441,69521278372077118560002062),(1442,7584022607),(1443,102158511920029105136517204),(1444,108809485518330779562426408),(1445,134706416214162),(1446,8523382168583667310797),(1447,99740291233318485568880710),(1448,569511057688933808552142848134),(1449,1121523865061171369),(1450,463919145969926223),(1451,66526628028476),(1452,5838675982),(1453,8892357585753643434160),(1454,532536),(1455,1085496168560591049),(1456,118761684885527),(1457,134704335314994),(1458,9187568552323835429075),(1459,8412710713539151020189),(1460,2150183021712667094620374800023562),(1461,15052993573043099418649),(1462,63779392602131),(1463,75264192533143952200892568),(1464,1121502422705299632),(1465,62129588469839),(1466,2207046511436774618066400667696992010143156437898893058120),(1467,66499000730108219589451930),(1468,132506990280785),(1469,247614909260764835951730171910),(1470,884765),(1471,8560329705972183711912),(1472,1089971726278901906),(1473,1085496168560664777),(1474,1121523315238314134),(1475,16710860865),(1476,8523269560994420498492),(1477,1103514964042612871),(1478,136905574121529),(1479,98531217830747915955060808),(1480,63227757641747),(1481,1067478468093370536),(1482,1121515066753458342),(1483,136904768463029),(1484,1040450275608289415),(1485,247613398103517356855681835014),(1486,8117553797862142460053),(1487,75264561580636860640370904),(1488,29922832695026112912244742),(1489,968375087236817043),(1490,1121523865061171353),(1491,3691200537),(1492,1121530462130856089),(1493,5839126553),(1494,116009685147786),(1495,576949579437753854169768378502),(1496,6174761042),(1497,1121515068766748853),(1498,616566985757439349450776002744),(1499,932325396946477102),(1500,599232802560817564702544609394),(1501,972895730905047175),(1502,1089955232194904092),(1503,616566985978854322080776290498),(1504,1116992773347090489),(1505,1094493471136735379),(1506,297140974714950986839901093940),(1507,1094503366003351690),(1508,517976086736068650),(1509,8412683685340961161351),(1510,1089954680828477532),(1511,8928913262140654854235),(1512,66524816048153),(1513,1842008533760172038),(1514,6174548021),(1515,117269494144196338226946082),(1516,4362510361),(1517,122105197422654854925770786),(1518,7121294492848293650486),(1519,7583932464),(1520,1085463728873414798),(1521,1058457524674879630),(1522,43985767284783),(1523,932356186829086859),(1524,120408737923126),(1525,981904030141407378),(1526,8486322025257252274310),(1527,262466865186225991416331493382),(1528,896312544523829383),(1529,1053939081573400742),(1530,1085463728604979342),(1531,1044962122311000233),(1532,1085496716772638891),(1533,70730204160228680669446282),(1534,1049465169229701254),(1535,1040428282691272873),(1536,6107144206),(1537,571997215002192502084613578894),(1538,968388282986668167),(1539,1085496168560468137),(1540,1121523865061097589),(1541,12212194965348715659298),(1542,7969961822627082592394),(1543,8929192506210756149362),(1544,63225677144086),(1545,1085482423054205080),(1546,1582191371073917348503010435743750),(1547,70428415436174596618125454),(1548,8855378513267701153960),(1549,873796744135131270),(1550,63778855551021),(1551,8486470663288824971398),(1552,8855486620552029077654),(1553,30225580753343826241011726),(1554,7583834129),(1555,123615100178949695544049670),(1556,1040432681274695830),(1557,7158124910807975280774),(1558,35737819283481),(1559,8523413684433464967302),(1560,968391031765778567),(1561,1089971727017304233),(1562,1040455773166289031),(1563,9187564043223428407462),(1564,1040455773166624934),(1565,109408319979558),(1566,69823804979453883109982342),(1567,73148498413213370851410054),(1568,15369437304),(1569,1062978720112394410),(1570,8855432564711244300430),(1571,63225677144102),(1572,125908511481958),(1573,117657945956491),(1574,8412692696942356586638),(1575,1121514518809747640),(1576,111611906711650),(1577,128107534688406),(1578,8855491076861381099534),(1579,73148498413213370851410063),(1580,118207567044679),(1581,127008760782983),(1582,66528171851832),(1583,1090003058870067217),(1584,4362461201),(1585,1085496166949920910),(1586,1121528813870399654),(1587,8117553800061904306330),(1588,3691421738),(1589,1053962165612306475),(1590,16617236416925606785221221818539524102),(1591,63779258589244),(1592,256731570193645609),(1593,1035947225669755014),(1594,522480785875066930),(1595,9187577558973266985127),(1596,113259361722383),(1597,463918595744325646),(1598,508963937799503889),(1599,5301985302),(1600,119859653050432),(1601,113260167282715),(1602,131951865233435),(1603,62127709175822),(1604,4362485802),(1605,927847080649941007),(1606,8929021365024385925136),(1607,1089970077414260850),(1608,8412584591307564245127),(1609,564559297937638673671957897362),(1610,70729134109445421756694666),(1611,8412526042313250930856),(1612,864790096045736000),(1613,1085496168627437740),(1614,8043645166094993940544),(1615,4169428079254035374094),(1616,8523413693231168536710),(1617,1094503917571063974),(1618,8523382168583599734931),(1619,128655277023401),(1620,65894427117316265315844242),(1621,788225053686874250),(1622,131955220938833),(1623,9187564045425672847533),(1624,297137347494716231541116469282),(1625,1117012564556595289),(1626,16949685328359529442341665865445228578),(1627,14361845782),(1628,75264487744112170787610774),(1629,8929160991461878939726),(1630,481935193277063238),(1631,1121528814071316649),(1632,873795096478441611),(1633,14631010397),(1634,133055537627224),(1635,58827227914266),(1636,1089950282781990928),(1637,8486321992267675230262),(1638,7195099482442733838508),(1639,7969961829223346929810),(1640,1040445325188653191),(1641,1040455770549117063),(1642,96768768532615),(1643,73148055830977081713885206),(1644,62569069307998209462886534),(1645,512565815771121345115649622159),(1646,8892357580805304238225),(1647,62569069330520607659778214),(1648,8634058125027579117706),(1649,59380809351215),(1650,1121523315976298665),(1651,64986847178252377344000064),(1652,1058466322915647630),(1653,517972787932479526),(1654,118761685573767),(1655,1117024664621293736),(1656,1040455772025577647),(1657,517964540790104090),(1658,136349643120727),(1659,517963990765748250),(1660,68915929865478614002499726),(1661,136353804386393),(1662,119310837670039),(1663,1053956675906928811),(1664,6752183951195412414550),(1665,616567892931419408538531381442),(1666,96768433111086),(1667,1089954680358510679),(1668,96768768655499),(1669,1089972277175812262),(1670,128104850071694),(1671,517972787999858726),(1672,1171478),(1673,128106460790951),(1674,136905372786883),(1675,463919145969901590),(1676,5050914270840438401461761145094198),(1677,136904567341239),(1678,1080977172481056822),(1679,927841582420713487),(1680,119311374590104),(1681,1067481766359851174),(1682,869298094457921712),(1683,8560329705974331457736),(1684,4929100957977402469016370397888576),(1685,1121528812326690992),(1686,73146727183470236992585775),(1687,1053938531213328399),(1688,8670996634326321684648),(1689,16175112368),(1690,9150512907648506642489),(1691,1058442131310518414),(1692,101167351849095),(1693,75264635363083714307678375),(1694,4746653365566915461945481910894726),(1695,1117021360918298671),(1696,75264635363083714307678358),(1697,5301985306),(1698,510089633608674139846841860230),(1699,9150666051479267508390),(1700,1040432130981437511),(1701,936862535235526801),(1702,127558852329543),(1703,1121530463808970936),(1704,7181254691),(1705,936862533691826311),(1706,828762948898177171),(1707,1085497266461343889),(1708,66528171753501),(1709,117658281517142),(1710,9150675058121249792105),(1711,9150639029324163661929),(1712,50581561810989),(1713,8412584591307564245134),(1714,1121529913448865973),(1715,7674777888649905578151),(1716,131951865233458),(1717,481939042305957930),(1718,819740354534367366),(1719,1058442681200779430),(1720,1085473625417834557),(1721,486447589735653418),(1722,522480785270988887),(1723,481935193411280922),(1724,136355684065397),(1725,579421832443605242671085830170),(1726,124806650757288),(1727,74962256293718160435437736),(1728,2170465435548075678556735379030034),(1729,134706416476340),(1730,1090003059340124272),(1731,15052993573043837698114),(1732,1116992770998689846),(1733,1121502422705234089),(1734,544999334170386488),(1735,123615100178949695544115210),(1736,1121523863517585497),(1737,8855491110952751726683),(1738,594269253753459172555980325003),(1739,8006783227888810475654),(1740,136903225057464),(1741,968375087236792467),(1742,1040432681274720431),(1743,114363102224523),(1744,8855405529915917942896),(1745,1237021),(1746,4908937406033208044152244646764656),(1747,1121529363692978356),(1748,1053928081825964123),(1749,9187577554575019221164),(1750,1121521114201645228),(1751,15705260147),(1752,65894353195179197715898438),(1753,131956025983003),(1754,6107553809),(1755,1026919682631098536),(1756,8486430115490425069607),(1757,14631010331),(1758,14631010318),(1759,75264524642109965081100456),(1760,11476148274),(1761,69519950035413760782459014),(1762,117570803266390011985125382),(1763,117659959230487),(1764,1053942371987087403),(1765,8633868956249298886791),(1766,810742502202146832),(1767,1035926881885814886),(1768,63225609928730),(1769,16710852673),(1770,58827093696529),(1771,6107291665),(1772,1085495067438088337),(1773,508942495175229478),(1774,47832514355238),(1775,136123914136696357036982884273683326713862),(1776,3691225113),(1777,1080992019110371496),(1778,62126769537071),(1779,616567892968420991323814166711),(1780,30239120080915),(1781,13724918085474601934900),(1782,2312459644210278253055939835084814),(1783,1121523315305357481),(1784,8412692695292820635663),(1785,122105824837159730362515490),(1786,16711983320),(1787,30226060373202688702545954),(1788,8634112154469145108494),(1789,1053947873034960944),(1790,62129588420655),(1791,16616688747294118882158346824367292422),(1792,3154329617),(1793,1824012830908153922),(1794,828762940776857623),(1795,19940793260981850140194676532354359330),(1796,292764215637532713),(1797,1837523629790265410),(1798,8120819785),(1799,828762947891437703),(1800,828762948831068275),(1801,222109000056931),(1802,544999332492484681),(1803,16949685320931284596141119062757670946),(1804,10847144907794660253719),(1805,74962256293718159898493070),(1806,123617129618052973334986786),(1807,1089977222964330524),(1808,114363102445583),(1809,1040445877024596103),(1810,7785373756),(1811,1089977222427459612),(1812,6107357209),(1813,932341891634380939),(1814,299615645683257204522665443362),(1815,8043613682685285965914),(1816,932345739992227975),(1817,72846193157825370428661928),(1818,70730203750352729691340850),(1819,8855301942176216121404),(1820,73148535450834849361936523),(1821,1751936541212762118),(1822,8486479664990051819654),(1823,75264524655624065786445995),(1824,62129588420650),(1825,132506520658095),(1826,1712216),(1827,97309933518862),(1828,30239925387271),(1829,13960241230),(1830,32989174489114),(1831,963856091828633679),(1832,8633940979753912238127),(1833,58827899027503),(1834,3948017612971368079386),(1835,1121529912375124149),(1836,508950193299922958),(1837,96768768655375),(1838,15053056633335231930413),(1839,9187573055923462529205),(1840,7584047121),(1841,655389),(1842,14942159963120948396050),(1843,14942159963120948363279),(1844,41376906820845164063382367047682039826),(1845,4026941469),(1846,409629),(1847,1085473625216540847),(1848,18777373889420711876228171802628988962),(1850,10884029392041627942946),(1851,96768768688143),(1852,1089998118115131558),(1853,113812742193240),(1854,7584055313),(1855,1121528813869506649),(1856,12415672380),(1857,1515585),(1858,7583834159),(1860,26391433551910),(1861,1085495067438227601),(1862,544965794837422121),(1864,2029367053930761338907),(1865,247607957051759260403119644678),(1866,30225580708308929479000098),(1870,67792777975494571154230079913749659658),(1871,2434136767347830231678982132613144),(1872,1085481871217492028),(1873,1237083),(1876,103916131229862),(1877,6107553839),(1878,2028404388097315963414624241598479),(1882,9150404801458388541468),(1883,136354072559709),(1884,66497856833793073716871316),(1886,932341891634348167),(1887,75264229273503114548084790),(1888,5839020054),(1889,96768164479022),(1890,3288653839),(1892,932341341543014539),(1893,66497856824778177679360139),(1895,927847080649941014),(1897,9187527987483609186358),(1898,1049431081818857606),(1899,3283912302273648320526),(1902,5301780497),(1903,864774697312247872),(1907,824254950418817166),(1908,262471398731836522570574807046),(1909,463901001410535438),(1910,247616118039010515035940519970),(1911,9150404794861318774800),(1912,119856431865872),(1913,6174761047),(1916,836881924263586380632608612425),(1917,6107439151),(1918,274745968703004686),(1919,2434178864865653283477311055216692),(1920,8121000024),(1921,981902378725490711),(1922,15571148995),(1923,6107537434),(1924,133051376877661),(1925,745559),(1927,1117021362126258219),(1928,30226576909058898680569862),(1930,138851822372180542020913183647253517320198),(1932,8634004053787322966044),(1933,1121529912375025817),(1934,463924643528040486),(1936,1080992567254687822),(1938,1080962878159519856),(1939,517967839324987442),(1940,517967839324987447),(1942,594245071879327059109264850984),(1943,1085496168627544240),(1944,128657491050589),(1950,1026919682966642856),(1951,4243233079294842822703),(1952,1053948425945301020),(1953,237582),(1960,1080992560945946667),(1961,1080963428250927248),(1963,113260167282738),(1968,981883686357368922),(1972,136354072559643),(1976,981890832175677456),(1978,136349911810141),(1980,131951865233501),(1983,8892393606851329228952),(1985,1117024662808887388),(1986,14631010392),(1988,1089975026022015142),(1992,927847636646879247),(1993,6789212565475876470904),(1997,8043649714780571410522),(1999,119860592492566),(2001,3154296849),(2002,131955220938840),(2004,113260167028758),(2016,745554),(2022,119860592238614)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2400012 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x158c0ca8e6500a5 0x974734885b11b6 0xb0c0f0830b0312 0xc4c19180fb1d82) (w 0x216c4d188569ccb 0x9cc12f80530ac6 0x143c19183131cca 0x268e185825d024e)) (q (w 0x2692732c6db1701 0x2eba6cbc1371b2e 0x365c5858a130246 0xd40e5824f051a) (w 0x1a3c4584e698162 0xc1c1818d411852 0x39b2347c0b1066a 0x1a7c6374e73854a))) (q (q (w 0x2294739837f1a76 0xbe43ef835f0db6 0xa041bd8563072e 0x229c05883350346) (w 0x229465689fa9ce7 0xa3445386990dbe 0x228416f8d2504ba 0x2c419a81c11a76)) (q (w 0x3496739868f01e6 0x179c2dd86df1f3d 0x33f436984190c1a 0x324c57b8b9505aa) (w 0xcd44d086bb050e 0xdfc06a887701e6 0x1b7444e4e878162 0x3a1c1cb8f891216)))) (q (q (q (w 0x2c419a8e731a4a 0x2fca692c68f01e6 0xa4a739cc970382 0x34444ee42938dba) (w 0x1b743c38a331ce6 0x158c07989a10db6 0x3a1e0588335072e 0x3e2469d82df05f1)) (q (w 0xcd42b183971d0e 0x31cc4944e878162 0x1bcc5d783a51616 0x24a605883351342) (w 0x2c2c734829b1599 0x1ad44948d9b1b2e 0x34ec125824f05f2 0x268401a82fd0396))) (q (q (w 0xa1c14680b1066a 0x269401b8d968537 0x24a40178cd89253 0x2e5416a8de7131a) (w 0xa6c1bf8d0b01aa 0xa6e14680b1066a 0x34ec12786b31ac5 0xa0414d8af706fe)) (q (w 0x1a3c6928e87050e 0x2c419a89a10d76 0xe8c1d2848a8537 0x122c22c8488874b) (w 0x1a3e36d8d0a88b3 0x2a6a14dc29b0265 0x395c6b2837f0832 0x248c54c4929856a))))) (q (q (q (q (w 0x2bbc181492383a6 0x24bc03b88211cde 0x34cc36f889d029e 0xa3c058833510ee) (w 0x1f7c03b8c009533 0x28cc64b837b13ba 0x2dc4699889d0dc2 0xcd42b18a990f0e)) (q (w 0xa6c099828f0162 0x2c2e702816a959b 0x320c2f4837b1935 0x16b40d58b0b0baa) (w 0x2b3436e88a91f12 0x158c4518b7106be 0x229414780b1066a 0x2a6614d81331532))) (q (q (w 0x2a640ce860b0fb9 0x4cc14780b1066a 0x2c254cc8770536 0x352c0bd4acd866a) (w 0x2adc09b8e3d1826 0xde40e483030c12 0x3aa47378b9705be 0xa3c566856312fa)) (q (w 0x30043be4b978162 0x4c0ab857b101a 0x155c2ac859d074e 0x2bcc069813c82af) (w 0x2b9c2bd83bb0a16 0x167636e8d830d6e 0x27440098e630ef9 0x2adc2ce86e10d62)))) (q (q (q (w 0x129c23e8c4302ae 0x19cc7bf8417091a 0x1dc04b80990136 0xdec11289dd0466) (w 0x34cc0588b97192e 0xa3c566856312fa 0x7043478e7282af 0x34cc0ab819f033a)) (q (w 0x4cc54c828f159a 0x177454d41578536 0x167625d85168537 0x2192347c1190a5d) (w 0x21ac431887109ce 0x31d443844e790da 0x2462370c86d10d6 0x10d42454a998a72))) (q (q (w 0x1692566c09b07da 0x182c33a4ae78a72 0x279e04a89e695e7 0x248a5c9c5cb1725) (w 0xcb43de4b97838a 0x200600288008f7b 0x3032600c00f1981 0x34cc5ad4c0d8d36)) (q (w 0x29ee34d8a7a96b7 0x2c5a1fbc63307ed 0x15541ef4b179bea 0x247606b891c87bf) (w 0x33e2549cf051525 0x61c5b441a98352 0x304e06e852896d3 0x2bf25dac3a71769)))))) (q (q (q (q (q (w 0xe7c6364afd8b82 0x31b62878db09887 0x284a334c39f0cd1 0xc145254a139bea) (w 0x1b2e36786ca860b 0x2b3a037c6bb00dd 0x3546094acf8346 0xc161f583049827)) (q (w 0x351263ac1171971 0x22c0294cb9850e 0x336611989b89983 0x229446f86a51a2d) (w 0x349622d844699f3 0x301269dc25d1cb5 0x20e42434d459256 0x1a44293483991fe))) (q (q (w 0x30761b78c1c8d23 0x1f0a59ecb3d1685 0x36d43ce4b4381f6 0x281418048ad915a) (w 0xcd435d8c411f26 0x103c14d4d658162 0x179c31789c68537 0x306c69c803715b2)) (q (w 0x72c6ce8c29131a 0x2e52207c0b1066a 0x33546b1899b1bce 0x103c35d8c410db6) (w 0xdfc18380d50266 0x266e05883351a72 0xb545ca8de30da5 0x103c19a82f9081a)))) (q (q (q (w 0x1036058837f0266 0x324456ccc9516e1 0x1aec6208d391336 0x103c2068929066a) (w 0x2c24cdc0b10266 0xa046664ad995b2 0x27c0ba877c9923 0x18dc6488ad916fa)) (q (w 0x1b6c54f876b0f0a 0x35420689291336 0x55c234837f060e 0x4cc20780b1066a) (w 0x330c53e829281ab 0x39cc59a837b0dba 0x1dc1278b7105be 0x31dc0ab86bb1882))) (q (q (w 0x4cc207833501aa 0x18dc5be42938162 0xa044ee8b70881b 0x70405889291aca) (w 0xa4c099840f01aa 0x24f42988a128527 0x6343b58015076e 0x1df667c88b4876f)) (q (w 0x4cc20782931b49 0x27ec3be492981aa 0x1ef44948469195a 0x97414683b71b36) (w 0x1ad4181839701e6 0xa4c59a88b105be 0x103c19a8c7702ae 0x4cc06a81c90162))))) (q (q (q (q (w 0xc0c07986988527 0xe5c14686df1162 0xa4c36d82f905be 0xcd420780d518ee) (w 0x55c23481330162 0x16a4731893a81ab 0x3cc6108a4e8527 0xcd417c819f02de)) (q (w 0x103e36e83b78162 0x1f223bec1570102 0x22cc0b9816f01f6 0x22ce20687e71163) (w 0xc1c16a87191669 0x14c408f8ab70606 0x1f842d48d5b06f6 0x1df44598c9f081a))) (q (q (w 0x2c00180b1066a 0x14c2348cad01aa 0x1c660ab808100d6 0x237c64f840f1169) (w 0x1b7c0ab80810e32 0x22c463d88ac8e33 0x11a465683b71b7a 0x1a4c6a043b782ae)) (q (w 0x55c2348303183e 0x35400180b1066a 0x1b6c59e8aa70efb 0x11a46568719076e) (w 0x55c040806b00a6 0x231436d8d928e33 0x55c0408469076e 0x31ec45b43b78e32)))) (q (q (q (w 0x1c641db840f11c2 0x55c2348cad0102 0x16a42f48d90876f 0x32b43d380b10ffe) (w 0x1b7c3d4815708d2 0x3cc3be879c881f 0x1e7c778890b1de6 0x1ac02983b7081e)) (q (w 0x70416f85b8876f 0x23c35d8c4118ee 0xcd41468b7101aa 0xe02207c3b70162) (w 0x103c75482510416 0xa340478b7102ea 0x4cc1db80d50162 0x179c50e85ba876f))) (q (q (w 0x324c57b8b9519fa 0x4cc2b184390502 0x11a41bf830701e6 0xcd435d8c4102ae) (w 0x354005800f0162 0x72c09940d5876e 0x1e9206ac3b701aa 0x393a099c99f148e)) (q (w 0x5ec1ef813318f6 0x12340598029007e 0x277411980770ce6 0x55c234819d06f6) (w 0x14c147856312fa 0x354058833500d6 0x4ce0798d108053 0x39bc05883350606))))))) (q (q (q (q (q (q (w 0x1ac029897d0702 0xa406a80b1066a 0xde465c8d648467 0x11a469c823302ea) (w 0x1ac029897d02ae 0xa4058833501aa 0x2cdc25880bc82af 0x8ce0078c4b00ae)) (q (w 0x8cc10a86df1f09 0x14c409b841b02f6 0xde416f8303156e 0x26740e48db71cde) (w 0xa40ab825904ae 0xa3c4be86bb1882 0xcd406a806b00a6 0x160c3e140298162))) (q (q (w 0x1ae2d485a70a76 0x2132058ca8b10c9 0x10a06ac7c301f2 0x28fa0abc13d02ee) (w 0x2ffa0bdc1d103d2 0x31fa119cbf703e6 0x53c6bb433581f2 0xede1068b2686ff)) (q (w 0x229a0f4c1e9150d 0x1640ac43df9d0a 0xff42df8e9e82b3 0x103e47c85d70baa) (w 0x106e002800b013d 0x23ba21cc2791285 0x12c642b886f062a 0x2d722c2c5850e7d)))) (q (q (q (w 0x1c6646485b9862a 0x1e5239fc0f702dd 0x1df643288611b6a 0x229a3cec2790715) (w 0x5dc3cf47e18116 0x22c608880de915b 0x56602a815902c9 0x2272459c36716ad)) (q (w 0x160c43248f98b06 0x24ee1458e329253 0xe324cdccdb04b5 0x6542d0899d863e) (w 0x28fe74f87470e92 0x43c60d82111335 0x266e6148d9d0396 0x28de05e8171146d))) (q (q (w 0x2a1e28088fd1631 0x20c641880290f81 0x2a2e437849310c1 0x14a2280c50114d5) (w 0xa2c5794a6b8aaa 0x2b661088d94956f 0x16942d484911c15 0x382c6b0827c95e7)) (q (w 0x1be257bc4910926 0x7843778bd5043e 0x2da258cc38b0712 0xd641ab804f0432) (w 0x1894366869c967b 0x1e1c3898bc3056e 0x2f0c15b84e10666 0x17fc5438b9e8c4b))))) (q (q (q (q (w 0x1fac1bb886e8d9b 0x21544ea88ea86ef 0xd94430471390da 0x11241da4a878fbe) (w 0x1f0c189886496e3 0x2e7e0a7884c96fb 0x234c44780af1845 0x1f6a5fbc86f1036)) (q (w 0xc6419187d90052 0x4d636e813497ff 0xf025ffcbff0f5d 0x3a2437c4c218cf2) (w 0x31de186831117ae 0x1752081c1031bd1 0x28e2648c1e703b6 0x34aa649c95f08c2))) (q (q (w 0x198a64ac3c713a2 0x153c2944c9f880a 0x332c42a4cb989a6 0x33361968c989997) (w 0x383a66ac1f71da9 0x1b744944cdb8676 0x33e624a85a89253 0x107c695c2030c45)) (q (w 0x16ac24589c700a6 0x328c43680950bce 0x356e01483ef039e 0x10443585ad1469) (w 0x21bc20f8bab0f72 0x5c43d940418052 0x130c2b487b90ade 0x104436843f10ca)))) (q (q (q (w 0x12bc0148871083e 0x2542458489091a 0x2e02020c0290ff6 0x1042b4c039006e) (w 0x10601488630ff6 0x21cc19d86b10dad 0x16a401485310a72 0x2eac3dc8a5d0c1a)) (q (w 0x24ac256848d1ab6 0xa4257885f10d2 0x1023d9c0290ff6 0x29cc1e18bc70db6) (w 0x1fec43180410f66 0x2a040294bc78052 0x10d443689c710ca 0xc245e383c7086e))) (q (q (w 0x12241f28039006e 0x21a402087b314e6 0x1fec04a886310be 0x130c51740418052) (w 0xa449485a687cb 0x1ad44c047b3891a 0x21cc52e833b0daa 0x14c429d85390f72)) (q (w 0x217c43489d10b52 0x14a494c48d0052 0xdac7494981890a 0xc241528e53198e) (w 0x25041338aa704c2 0x1fe442e886700fe 0xc26014886d002e 0x248c05787b31251)))))) (q (q (q (q (q (w 0x6ac0e781c50486 0x1e5411c82030612 0x1fec4c0802910da 0x15a424543098052) (w 0x21c42618575083e 0xa4432814f0db6 0xbc0188e648ad3 0x1fec18486df0ad2)) (q (w 0xa443180410052 0xc2603f8c228083 0xc222b4c0831585 0x35d4457430984d6) (w 0x17142df88bd11ae 0x22be03f87a88f67 0x1a494c9f10719 0x7240018cab1a36))) (q (q (w 0x3b9c0c040078136 0x1e04d8029000e 0xa415180bb1aa5 0xc1c0cf809b04b2) (w 0x6024c0c1c9065e 0x32ac014898117ea 0xc003809b0392 0xf1a003c1c919b6)) (q (w 0x4f46cc86d50a16 0x248c22c8d1b0ab2 0x1c19d81130012 0xe40e281cf0062) (w 0x28a20e2ccdb0056 0x2f645eb89819c76 0x1f3444788d31036 0x5c1c6826d14bb)))) (q (q (q (w 0x2b0e1858a8180a6 0x2f1e6d98a290f99 0x1d240b585691845 0x2f7c3e287b10f76) (w 0x14cc29b83e90a76 0x16a42468b048ad3 0x1eec5e98d86960b 0x15a45ef87c50f62)) (q (w 0x2c122b4c3e90a76 0x5c1c285691a72 0x20c400180050082 0x15a60e2800700a6) (w 0x15a46f28a5d0715 0x1402080171502 0x14c0e288310006 0x140208ac3000e))) (q (q (w 0x1c0e288310006 0x1f162ff85108ad3 0xc0028e830081 0x109436e83d694bb) (w 0x29dc182851287af 0x10940e780030532 0x14442f48840860b 0x14c00180050082)) (q (w 0x1f141eb8305000e 0xc140e28831178e 0x26aa53bc7c507ae 0xc2c4994a819a72) (w 0x10453b848d1502 0x1c0298003000a 0x2f1c3e283d7060a 0xf5c1828831038a))))) (q (q (q (q (w 0x3bec46243058f8a 0x1f16742805287af 0x270a494c30b1251 0x248c18389c3805e) (w 0x29cc21f87b50c16 0x10fe52e8007060a 0x2e0436d8d2513d5 0x10418283391246)) (q (w 0x10fc0038003000a 0xc1a21fc9c314e6 0xc144e1843f172e 0x3bec4604305800e) (w 0x30142aa8180887f 0xc1601483051776 0xc142468a791775 0x14ec63087889247))) (q (q (w 0x14c2d484af1062 0x248c0208007038a 0x140018305091a 0x6ac5568246860b) (w 0x27c426e85a5060e 0x2eec298811b141a 0x137618282390ad2 0xf1c4b984a30f45)) (q (w 0x29cc26e8513086a 0x46c6188009091a 0xc142b48bbb0aa2 0x15a45dd85310b52) (w 0xc1411c8929060a 0x1e8e182856889bb 0x30c46a2893311a9 0x2418587a30236)))) (q (q (q (w 0x2f2a3d1c4dd060a 0x15a62b480950236 0x13742b487a31341 0x2e424444dd860a) (w 0x46c1f689a50076 0x72412c80071776 0x14a003c3050136 0x1e52003c00709ba)) (q (w 0x30c42988d45127a 0x1044378bbb0236 0x14001800710d2 0x1e18280290012) (w 0x2e60e285551775 0x7163ca893d10dd 0x3422182c0030909 0x8543ee800317fa))) (q (q (w 0xa3c65f8b27044a 0x1964060448592fa 0x251226ecb090b4e 0x1afc712456984da) (w 0x351a3d1c3890b4a 0x1842491c5e303ea 0x20ea0fbc41d03ee 0x1b0439b441d8a72)) (q (w 0x1272308c31d0642 0x399c70947378226 0x24a610189411262 0x1c5c73383b90b61) (w 0x98c13486f9032a 0x24a61018dfd1252 0x38ec5e98e5d0df1 0x3a5463482ed02d2)))))))) (q (q (q (q (q (q (q (w 0x25ce12481b3035a 0xba442788451b01 0x9d41618187018a 0xe241ad835902d6) (w 0x21b24d0c3671612 0x1de24f8c7a704f2 0x2afc1e3840b0d22 0x2b2c54b83c7097a)) (q (w 0x34546998c93166e 0x35f4632440b8bfe 0x19ac6b344bd940a 0x1a461f588151872) (w 0x30f457280351795 0x11641e34a059872 0x182c2db86d8941b 0x15342698a7a8b6f))) (q (q (w 0x3a143fd4a5d877e 0x31245064a778ed6 0x2acc2698a0d87d6 0x93c6a684769503) (w 0x8ac598424f80ee 0x35ac40b422b844a 0x3422556c1870316 0x89410a895103de)) (q (w 0x2c7c4ee41ef9662 0x330c2d34ac392fa 0x12347504acb8aca 0xde4661835f1596) (w 0x301c6998ac3192e 0x25f40148f2f03de 0xc6e141ef8aca 0x17fc1158b27042a)))) (q (q (q (w 0x25f479781ef197e 0x123453241ef8052 0x17fc59882290ce6 0x7bc6998b2d0052) (w 0x8ae3c08dea83df 0x187c64485a10cfa 0xd9c637863718d2 0x8ae2d0822a8f03)) (q (w 0x1d22561c30d16b9 0x30422885a1093e 0x3bfc32f4acb9586 0x187c64487810cfa) (w 0xd9c63784f718d2 0x2b9631b80c108a2 0x1144572840315ad 0xe1c4fd865f0622))) (q (q (w 0x3041b38c6f09ee 0x2944184ad78c6e 0x19ec23985171156 0x146a30dc6790c36) (w 0x132c37d8477003a 0x28d42b380cb085e 0x17b4472861b0d12 0x208c3a483ff080a)) (q (w 0x13dc32a88db112e 0x18dc060836718de 0x159e3b18759040e 0xeb459085ad14d1) (w 0x1684060865b0ace 0x9cc0ca86370456 0x159e46d82771046 0x16ec2b38acb0ffd))))) (q (q (q (q (w 0x8ac33c82ad13c2 0x225c4118ad70f02 0xd9c63784f711b6 0x2b0c47586370182) (w 0x5ac03d8e3a8acf 0x253c388461b82de 0x1c5c2d8861f030e 0x17ac13d872b0e5e)) (q (w 0x1ffc10e81e50b82 0x187a13dc63713f6 0x10ba388c1870316 0x160c2c68e0b1c1a) (w 0x38b42d447178eb2 0x16e442c472f8cb2 0x2b0e5ec8e928f03 0x23a2565c6d511e1))) (q (q (w 0x5dc3e74ad78dbe 0xa442c8e2915cb 0x375c3d54b05918e 0x2c16463883f160a) (w 0x3e8a5cbcf431c3d 0xa442c883f01f2 0x2b8e571816e978f 0xa442c8de11c4d)) (q (w 0x2b965728bc70f56 0x23a4101807f0771 0x216441f88e30dbe 0x2b943d58b050052) (w 0x207c1018972978f 0x1fc56b88d71126 0x2c140148859107e 0x2f1c2e78ae50f56)))) (q (q (q (w 0x2b5e1c280c892e7 0x2b9643888d716ba 0x25cc582cb0910e1 0xd9c4968b5c978f) (w 0x80c5e3825f04ca 0x25cc474887111ae 0x1b7c3e7892d907e 0x30c631a8d56978f)) (q (w 0x2f1c3e78e29118d 0x2f7c1b18a3e9893 0x9b44998de50636 0x20fc46b8893103e) (w 0x151c2a1897310e2 0x304c5a54a3f8a92 0x29fe3828a7f0daa 0xc2c4b98b5d10e1))) (q (q (w 0x23b425785b714fe 0x152445c88f1147e 0x1f3c66285311a0e 0x28fe6248859178e) (w 0x2d2e4b9836310e1 0x16a42bf84910e91 0x304e3258b6b0b4a 0x20fc12f8b4b0715)) (q (w 0xe225a5c97310e2 0x207c37f831b06e6 0x2d2c44988d71826 0x2f1c51f88a9118e) (w 0x28fe4b988710f9e 0x28fc4cec2651339 0x25cc43887cf107e 0x2dac22b80ac947f)))))) (q (q (q (q (q (w 0x2b62d385a9025a 0x15fc46386df1259 0x12845b587470b4a 0x1bfc0ca80ad0936) (w 0x207c4d8831b1696 0x1eac13588d71126 0x2b641f897310e2 0x4b62c186df118d)) (q (w 0x2b651f80ad0f9d 0x2b418f89b10f55 0x21c441f87cf147e 0x3a1443840ad92e6) (w 0x5aa22bc83f12e6 0x2b2a496c149131e 0x22e401685390a16 0x1da44f38c05078e))) (q (q (w 0x231c39c84351772 0x225446c80bf125a 0x12bc243841f0912 0xc2c056845711da) (w 0x14c44b98871071a 0x224c2c58bbc805b 0x103a2c5c0ad11ae 0x1c144718375035e)) (q (w 0x1514202853711e2 0xb437e858b075a 0x169c2d4853109e6 0x2b422b88ed024e) (w 0xe341c582c70616 0x224c61180870106 0x25cc43888d7103e 0x1bc42c4375907e)))) (q (q (q (w 0x152c1f583ed062a 0x49c4b988711172 0x1abc37443ad815a 0xec422983ad15ce) (w 0x11a4200859f094a 0x16942c1871e875b 0x16cc11086208763 0x175c2e98241035e)) (q (w 0xec445c83eb11c6 0x114425283af0806 0x1d943af83ad0b4a 0x43b6877f0eb6) (w 0x11a40538e670de2 0x12241e48487083e 0xb1c22b88ed095e 0x21c041838d0716))) (q (q (w 0x235c40f88931846 0xdd441f897310e2 0x22e4080851a8443 0x231c39c8769180a) (w 0x88405f892d005a 0x12241e48487083e 0xb622b88ed095e 0x23a400080831bd9)) (q (w 0x231c2678ce90ebe 0x20fc46b8893103e 0x13bc2c1897310e2 0x146c28b8101020e) (w 0x169424483c914ce 0xdd65e780ac8443 0xeb63b48997078d 0xdd44638739086a))))) (q (q (q (q (w 0x88445c83ed07c2 0x121c44a88d90b4a 0x23b425780ad0912 0xf841d6422188ae) (w 0x2b444a88d907da 0x17a405c8d2c875b 0x1ed463188e3130a 0x22e429c88f11472)) (q (w 0x33a421a88e9075a 0xf24243883f0e72 0x2e625780ad0912 0x231c1ba81430ae5) (w 0xb412e82210172 0x12bc0568487083e 0x1fb2016c45711da 0x2b605681711e86))) (q (q (w 0x2b2016c02d00ee 0x20fc01688a90116 0x224c40f8308805b 0x25cc438883f11ae) (w 0x2932016c02d0f56 0x1b0457a40ad883e 0x326a05cc1e7080a 0x158c42c41438496)) (q (w 0xe2412e830b062a 0x8861b3802d1612 0xb412b81f906b5 0xdd63f6814106e2) (w 0xe541c9859101c1 0x236458488711ac6 0xdd40a0825d005a 0x1dc7a140e18fda)))) (q (q (q (w 0x1da2070c7ed01c2 0x5b21bac15302aa 0xd9c1ad439380ee 0x5cc5d387ce872b) (w 0xeb6070802910b2 0xe561d6839510e1 0xc0a1d6c19d0d59 0x40423843af8676)) (q (w 0xa3c62f43b1898a 0x103e0168871191a 0x115e5a284931dad 0x3382238c2cf12d9) (w 0x95a252c48b00c6 0xe52262c02d163e 0x1316262814f03f2 0xe222c5cc2716d5))) (q (q (w 0x16841b98c6f0592 0xdd475c8b2686e7 0x31bc5c58c8f06be 0xb6c1a2850b1172) (w 0x1b6450f8d070d3e 0x17ec2e78ba50da2 0x15f4298802d0d76 0x398c3f684c5118e)) (q (w 0xa470187750bd2 0x1014705837310e2 0x79444985a70b52 0x235c47489fb0ffe) (w 0x20472c4345903e 0xf2440a827b1152 0x1af42f088b918de 0xd144788d5d0a72))))))) (q (q (q (q (q (q (w 0x10140f28e0b06e6 0x23a43ff89fb0bd2 0x235c449881f0b76 0x169c2d4802d0472) (w 0x9ee26288c70dbe 0x21c2096c12d0b4d 0x17fc71f434582e6 0xff40108f10898b)) (q (w 0x8a433785e90bae 0x6ac46b8893103e 0x95c0fc839504b2 0x2b5a2fdc02d00ee) (w 0x2d745848c1d03c2 0xa41fe8871178a 0xb040ea85d705ca 0x326c6478dcb0bd2))) (q (q (w 0x6ac26288e30bf6 0x1dc12b825903f2 0x1aec47488d71126 0x13cc2c6812d197e) (w 0x9ec476802d0b52 0x87c56b45fb8b4e 0x2c2434f86eb03c2 0x21c436a836716ba)) (q (w 0x7541728029065e 0x323c10a80031a12 0x1ab60fc802d11ae 0x303445c851502dd) (w 0x14c40d585d70792 0x1af628a8d108d5f 0x279460789d11655 0x22e4296852709a2)))) (q (q (q (w 0x225446c83c90d7a 0x2ce059802d0a62 0x22a44e8847d1739 0x1abc12c80b308ee) (w 0x19cc33781650bd2 0x8a4112820b044e 0x7e41ca813f0d5a 0x15f4298889511b2)) (q (w 0x398c3f6812d197e 0x9ec476802d0b52 0x17ec2d38583118e 0x185c57240b391c6) (w 0x175434f8c1d0dd6 0xc2c05c81e10daa 0x21c41b38b5d1612 0x2c9c0d582e50052))) (q (q (w 0x224c47180b304a6 0x32fc474853111ae 0x16a4279858d025a 0x169c13d88ed005a) (w 0x326c28582348167 0x2a5c1e383751e5e 0x324c66985ff12be 0x225446c83c10166)) (q (w 0x23b42d4857d0a62 0x4b42dd802d04f6 0x160c4638e630fda 0x8841a240b38b4e) (w 0x127205cc5490f9e 0xd12096c06f022e 0x2e409688590b72 0x14e42a488b90f9e))))) (q (q (q (q (w 0x398c3f680b311e2 0x17d2059c5a9005a 0x323c33186610582 0xa3c140828711da) (w 0x9740168893103e 0xe2c2c7838c8173 0x207c70580b910e2 0x169c27988d71126)) (q (w 0x16a42a280b304ba 0xcfc50c40b991e2 0xa1c4768c8f0cc6 0x14c4016828f0502) (w 0x2e4059825d0b52 0x2ce059825d160a 0x12341e4846b1975 0x352c3d540b9883e))) (q (q (w 0xb424984a31152 0x25942d2412d891a 0x128424d81951c06 0x25c16087ab04e2) (w 0x76412982591726 0x235c449881f0356 0x19cc31a8ab70d76 0x1234584825d005a)) (q (w 0x126c5cd42258166 0x325401287ab09d6 0x116c6888393012e 0xf241fd84830912) (w 0x224c40f82250bae 0x19cc44a88d911ae 0x19d42f48a3911c6 0x974059848d005a)))) (q (q (q (w 0x137c66242259612 0x3cc296852f0a62 0x23c049876902de 0x18844744227805a) (w 0x89c12b81f917f2 0x2e41e9846f1172 0x18d451c88e30792 0x2c2412e802d0ce6)) (q (w 0x8943f888a9091a 0x1cac57b40b98166 0x2e8437886fd043a 0x5b40b780510046) (w 0x24c1608769017e 0x342412c84791726 0x6ac0ec8ec504a6 0x125405c85d70ba6))) (q (q (w 0x17a411288a90fe2 0x28e4339867511c6 0x235c449881f156e 0x974059848d0472) (w 0x1ba05cc02d1612 0x24c2dc88590442 0x89605c88f1005a 0x380c3a385410b49)) (q (w 0x9c4250849b032a 0x1ba113c1bb123e 0x1e040e4c1c90396 0xb412e822504b2) (w 0x2e447882270f56 0x224c46b80b31612 0x88411540b9903e 0x72c5ae8859061a)))))) (q (q (q (q (q (w 0x9640d585d711c6 0x22a43d583c9012e 0x128c32c865b025a 0x97405c88ed0926) (w 0xb446b881f1612 0x5d407040b98166 0x4b605c88710f56 0x2cb44be837901c1)) (q (w 0x19cc59882291726 0x23b433a8ab71472 0xb446c812d0946 0xa4059840f091a) (w 0x2f32070c0b910e2 0x21c40bb81751e12 0x38607088f10172 0x1f3a096c0b30fe2))) (q (q (w 0x344c244422192ba 0x1dc5cb422584b2 0xb40148675044a 0x19d411280770442) (w 0x3843d584a311da 0x103c0148859025a 0x2cc24680b910e2 0x89433a402d805a)) (q (w 0x17fc23f85e08167 0xd4417840b99472 0x93a070c16b0712 0x53c0b4412d8bd2) (w 0x88601486df10ca 0x1b7c112c90b10c9 0xa44b680f3044f 0x125c0968662846b)))) (q (q (q (w 0x3ec66b412d84ba 0x93e01488630dbe 0x32ac03b80fb0441 0x2c1c15e8c990016) (w 0x14c429f8873172a 0x218c11a81cb049e 0x3c9c43242218052 0xcec49185ab0dbe)) (q (w 0x21a41598d0b1276 0xb411a82a50396 0x1a12127c0291052 0x328443985ab0d42) (w 0xcb456c899b186e 0x93c15e81910346 0xa940e5885f1866 0x1cdc0168863046a))) (q (q (w 0xa441482210f72 0xb3c19b8d30849f 0x1ee4127856304a6 0x8d40e588690442) (w 0x34a2110c0291052 0x158c1298cd303ea 0x2e02127c1cb0052 0x21a409082b3154e)) (q (w 0xa436d82350396 0x4b4430427180ee 0x1e543a780dd1496 0xa0c68582bd10de) (w 0x262413881a3050a 0x30cc01482350396 0x339c5c0412d8db6 0x4b41088f3d0566))))) (q (q (q (q (w 0x72c01488691866 0x2a3a096c6db046a 0xb3c10681210c5e 0x884096856304a6) (w 0x72c43482350db6 0x19ca096c0291052 0x72c4918cf108fe 0x2de423b42218ac6)) (q (w 0x72c491822110c2 0x16ec03b8cf10792 0xa44148563025a 0x11e43f98c9c8443) (w 0x21b40e588611942 0x20a467883c9025a 0x2d6443142358052 0x1ee411a82719872))) (q (q (w 0x72c110833b0d9e 0x16ec62d807712c2 0xa44148563025a 0x316c69182150332) (w 0x72c42f824d00b6 0xa4414812d0b76 0x72c67e8b948443 0x14c45ca423599e2)) (q (w 0x8d461c88630a36 0x4b42dd8cf10792 0x3cc01488290396 0x121c76e8860846b) (w 0x351c148866b0f2a 0x18c5c080f3046a 0x9644e38f3d0016 0x72c43483c50442)))) (q (q (q (w 0x20a409685bb12c2 0x43c50842218052 0x8d601482150332 0x20a411081331311) (w 0x9c4430424d8052 0x1e5419d87b91cb2 0x24ec141886f1246 0x30a44b682cf1932)) (q (w 0x94c1198077049a 0x33c41e482211312 0x20a40e588690b76 0x25b2110c029025a) (w 0x2643fd82b7154e 0xa441482210136 0x9366a4851a8467 0x564138ca3d0fb5))) (q (q (w 0x312c36e813510ca 0x3475482d9065a 0x106c04f8d09050a 0xa4017886110d2) (w 0x24ec34b824e84f7 0x7d413d896d059e 0x8cc096886d10d2 0xa441481cb0442)) (q (w 0x1b740ac80b083eb 0xcb44b68c4b026a 0x3415a8ea905b2 0x27c2ef8d09050a) (w 0x21a40fa89870066 0x20a40e582210836 0x24ea058c0290466 0x5666ce8563056a))))))))) (q (q (q (q (q (q (q (q (w 0x88441488690162 0x27643fd40b18052 0x88441481cb1a12 0x17a463e41f58052) (w 0x3962127c79510de 0x97412789870792 0x2184058886f1052 0x7d401487950466)) (q (w 0x71a058c2330836 0x884151815d03e2 0x2c412c89890446 0x71e01488290396) (w 0x2c00189ff023d 0x4d40bc41f580c6 0x327431141358052 0x4d465085ab0dba))) (q (q (w 0x17c02b81f510c2 0x3aa40fc886d0006 0x564196812d05b2 0x326415a896d10d2) (w 0x262411181c70516 0x8840e580b104b2 0x2c44e380291052 0xa409688290396)) (q (w 0x2c6040886080af 0x4d601481f11999 0x3674694869702b9 0x964111811f026a) (w 0x884697800b0006 0x15c03b89890396 0x576014812d1052 0x8844b681e91a51)))) (q (q (q (w 0x20a40e582591312 0x34bc001815d0052 0x72c02b8077025a 0x2c20aec0291052) (w 0xa40f9898707d6 0x5e60e5807704b2 0x25b40c781f50161 0x5e464c82b50e1a)) (q (w 0x262412c822302ba 0x217c3ca805700ee 0x88401488290396 0x21946b5886080af) (w 0x7e403186dd13fe 0x21b414c808f1312 0x248c2d5896d025a 0xad46ce832f0396))) (q (q (w 0xa0c1448c990442 0x15c01488290522 0x14fc12686c88163 0x1ee443980b110c6) (w 0x3cc1858135065e 0x326415a896d1b3a 0xa441482830512 0x21ba058c0570442)) (q (w 0xcbc5c9895f1c82 0x7e42b1886d046a 0x32842d5896d025a 0x8843fd82b7031e) (w 0x25c42f82531a12 0x2c452c81cb04b2 0x329c014882900ae 0x20a409680b10ac6))))) (q (q (q (q (w 0x1b6c01640578052 0x4b636e802c8163 0xa3c797834b1935 0xd9c2cb41358052) (w 0x2045508edc82bb 0x14c45b78cf482f3 0x71e651802c831f 0x7a62bf858112ed)) (q (w 0xab4623823b06ad 0x7d61568c8883e7 0x24a2111c2031d29 0x88c15682a70556) (w 0x1e4c04088488467 0x1eb404088aa846b 0x1f3407e8856849b 0x94e2be85a2849f))) (q (q (w 0x14c3c98dd510a9 0xa1e3b885fc84f7 0x3a2a15ec6930a51 0x26ec1ab432d8bd2) (w 0xda41548358866f 0xd1614f8d56867f 0x1eb21a5c07717d9 0x2bb42b84375851a)) (q (w 0x3bec44e439386b2 0x87c32243959a86 0x53c1b383588783 0xec60a483b0881f) (w 0x784156830d1679 0x11f61428d6e88d7 0x125e2208b67139d 0x3ea224dc40d0fcd)))) (q (q (q (w 0x5dc04587bf01f2 0x142e0148d1f02ea 0x31e22c7c4210db1 0xad4016450b8a16) (w 0x165e359802c856b 0xb22d1c69d0059 0x19e435b45b58b6a 0x16ee33c85ba8beb)) (q (w 0xb22fdc6950059 0x134c01646178d2e 0x135e26b802c89a7 0x139226dc4db0059) (w 0x19e427444e58cf2 0x1386270802c89d3 0xaea15fc679057d 0x1ac401642bb8cf2))) (q (q (w 0xade15b802c8c5f 0x287a32dc67913c5 0x19e459246938cf2 0x1a5e5e1802c8d2b) (w 0x30fa091c6790245 0x19e45c0469d8cf2 0x1abe33c8a128d5b 0x2c5a358c67918ad)) (q (w 0x19e459a46b38cf2 0x1af633c8cc88d6f 0x3612360c6791af1 0x19e453046db8cf2) (w 0x18b633c862c8dbb 0x29217cc67905f1 0x19e425a40a58cf2 0x17de33c85f6896b)))))) (q (q (q (q (q (w 0x1b8a386c6790fa1 0x19e441946e38cf2 0x144e33c85128e9f 0xf120a8c67902a1) (w 0x19e457843c58cf2 0x1d9633c8b648eb7 0x30ca3b4c679159d 0x395c01647718cf2)) (q (w 0x1e0633c8d828eff 0x139a3d5ce5f0059 0x19e46d344e78cf2 0x1b8633c86e08f9f) (w 0xb23e8c6791c71 0xccc01647ed9466 0x1b2e365802c8667 0x1b32312c6250059))) (q (q (w 0x19e43d946cd8cf2 0x127633c849c8f67 0xb239bc6790e6d 0x19e453f47f19502) (w 0x166e2cd802c903f 0xb2414ccb90059 0x2974016440b8816 0x88633c82209067)) (q (w 0x39e20acc1590059 0x3c6c01646798cf2 0x45c2aa82bc805b 0xaf619d89711032) (w 0x20b241fc2790719 0x20b60058013000a 0xd6a42cc19d1369 0x5142c383711caa)))) (q (q (q (w 0xa24141800c828b 0xa2602f8eca8507 0x187a431cd731091 0x228c45288698b5a) (w 0x224e29c88c890e3 0xa3c6848bfd1935 0x1baa44ac0030052 0x21ac64483670cfa)) (q (w 0x193430f85ad112a 0x7e431a82150426 0x36ba33ec2290c52 0xf0c27248a98c52) (w 0x18a432889b90af6 0x22e602f800b0452 0x18a411482151152 0x230c75181509153))) (q (q (w 0x231e1b386ea82a3 0x193444a86a110da 0x8a410982150c6a 0x1cfa46bc6290cfa) (w 0x206437e87cb0112 0xabc2c488551d3a 0x322406082a5055a 0x1934224889510da)) (q (w 0x222c46785651372 0x8540238213102e 0x21c446f88a90452 0x23ac315863503f2) (w 0x544314867d11ae 0x854001800b1152 0x18ac11486290cfa 0x199c5ca8d7e82a3))))) (q (q (q (q (w 0x96435685231726 0x72c4b08cf1078a 0x84c02d800b0b76 0x35c202dc6290452) (w 0x92c262467d8616 0x7d442d473f98ca 0x50e0a185e283eb 0x7d60fa86a1118d)) (q (w 0xd5c1858d7110e5 0x20661568c47138a 0x210c362867d0dd5 0x7d440c8d8910b6) (w 0x17a43338d090356 0x16c25d873f0286 0x194432688b90af6 0x18ac0fc86351b5e))) (q (q (w 0x84c02f81510b76 0x178a02dc6290452 0x4720a8cd230cce 0x42417a41f58aaa) (w 0x35cc464462b855a 0x18a402d82148cfb 0x9c4430405b8452 0x35cc3ef427190da)) (q (w 0x1bbc2c3c5871b52 0xb64144827106ce 0x329c5c982d70ca2 0x18a411482150426) (w 0x15ba138c63503f2 0x12ec2b7cadf1e32 0x161c68485db0b46 0x2254147833d026a)))) (q (q (q (w 0x19340fc863504e2 0xb3c4dc83c30d72 0x85432882d90512 0x84c6538b9305ae) (w 0x9c602d86290452 0xdc419ecdbb06b5 0xb6414482710fc6 0x7e46538b9305ae)) (q (w 0x18a410a86510426 0x9c602d812d0452 0x2e4c4a882b5080d 0x8542e585df02b2) (w 0x8a4314864d0426 0xb5e12e889a8513 0xb6644a8865070e 0x3cc1b8c52d1061))) (q (q (w 0x1b2417985350a62 0x17a40d58d130eda 0x173c0a181510b62 0x213430f85ab05b2) (w 0x18d443e88bd1186 0x1934109821503f2 0x18a411489b90892 0x16c1388289025a)) (q (w 0x101e431885485b3 0xa940798ca90b45 0x14c420382ef05e6 0x4b436286c90d3e) (w 0x6ac68985db0016 0x18d42f486671a12 0x854326821303f2 0x18a411489b90786))))))) (q (q (q (q (q (q (w 0xb6402d82710512 0x35cc1c3886084e3 0x97414785359bf6 0x7e431a82711936) (w 0x8a4314864d0426 0xb5c29a427185b2 0x18d416c8271112a 0x1934109821503f2)) (q (w 0x21b2138c2290c52 0x254a16bcd351ae6 0x36a42b742d99ae6 0xde42d184bb05b2) (w 0x2e4c2ed8e6f05be 0x342464d83ad17fa 0x193410981f90c6a 0x8a431482150006))) (q (q (w 0xa3c02d812d06be 0x101c18a82d712fa 0x193410981f90c6a 0xc2c14486290452) (w 0xcf216bc05b04e2 0x1f0c4be817306be 0x213418a831910ca 0x9c4185828905ae)) (q (w 0x1934109812d03f2 0x9c6314822900b6 0x9c4455867d11d5 0x4b431481f90c6a) (w 0x1e1c3f6427180b6 0xc2c29a42898f56 0x13146a78dab04ba 0x2e4c2cb873f0bfe)))) (q (q (q (w 0x26e42308213156e 0x16c114864d04e2 0xb5e31a81f90c52 0x9743338b8d0a69) (w 0xb5c44a81d51a46 0x85400181f90c6a 0x2adc5c982890b2e 0x9c44dc84610426)) (q (w 0x16c09682290c9a 0x2e341c742d78c52 0x348c1b3825d0cce 0x1cfc44a81d510ca) (w 0xb5c461861f0b56 0x2adc5c985970512 0x1934001846104e2 0x4b410a82131372))) (q (q (w 0x18a40fc863500b6 0x129c67f405b8452 0x16c11486291372 0x1fa467587e68427) (w 0x193c2308cfe84e3 0x18a4114805b0426 0x394c166868680b7 0xf241b842138552)) (q (w 0x2cdc5b8875e8453 0x332a16bc8310996 0x127c73842d9855a 0x210c15686e085bf) (w 0x21b479f8842867b 0x5d43ec437190d6 0xe3e5a2884886f3 0x1f3442b83131821))))) (q (q (q (q (w 0xab466343ad90de 0x14c452d87d8880f 0x57e1de815e88c3 0x256a29acb4510ad) (w 0x35622b7cc93051e 0x26bc51645878b22 0x33da2cbc53110b6 0x25646e345b1809a)) (q (w 0x1b7c5cf45db81e6 0x1936096884c8c53 0xc541c4464f829e 0x257c1428dbe8ca3) (w 0x2c3c4724667833a 0x1ae603f8eea8cfb 0x1cfe4ea879510d6 0x1b123b6c20b1c55))) (q (q (w 0xe1c43947ab862a 0xbc470c82ee8fbf 0x1f9e497884c8fc7 0x214c4b481730ab9) (w 0x18dc74288691086 0xef436f88551b92 0x10d423088270786 0x256c4b4855a9033)) (q (w 0x54c3fb4863894e 0x291428f84970af6 0x29cc36f85bb10c6 0x165421a84a70ce2) (w 0x214442383bd0786 0xf74361486388c2 0x211c59b885b1b12 0x27a21eec53110a2)))) (q (q (q (w 0xf744f7841f1b92 0x218c36f885510a6 0x1dd458d48638472 0x1b0c2018b4090e3) (w 0x16942d484510b12 0x173c4ad885b1b12 0x215c2988845109e 0x3914431489b8b76)) (q (w 0x14c442b86df1136 0x14c472248638472 0x28a41a98c6e9153 0x107c51a86210cf6) (w 0x2e3c3fb81530af6 0x22a431b85cf1c46 0x128c3c986df10aa 0x162424f89770e82))) (q (q (w 0x211442785a908a2 0x15643db8b370f82 0x21441e384f9092e 0x16942be8461108e) (w 0x10ba33dc4690a62 0x332c434861d040e 0x159433d88b990a6 0x1d4436f88550c6e)) (q (w 0x11442c4849f12ee 0x11a429885a90b4a 0x215233dc845109e 0x1d4431b88b99172) (w 0x20d44ab897710ae 0x211442783bf07f2 0x16ec42a8849108e 0xf644c0897687f3)))))) (q (q (q (q (q (w 0x3b4c66585d3079e 0x215c55f85e90bfe 0x212436f83f90cf6 0x22a442287f5109e) (w 0x2cdc3e085a908a2 0x211c42885590f6e 0x297c42685a50b12 0x371c68b43f98a62)) (q (w 0x19ee29887c110a6 0xa7c185838d1085 0x19ec51c8d4f04ba 0x2cdc45483c70a06) (w 0x215c42388510ab2 0xfe424a87930926 0x3bb233dc5310b52 0x209c421838b133a))) (q (q (w 0x28e44f68b3304ba 0x1d4642287f5109e 0xf4c55286df1995 0x19ec20c875110a6) (w 0x215c3c987470eea 0xfe424984950922 0x213c52f8589109a 0x169422888a9108a)) (q (w 0x1f0435d85310b52 0x21442ac87b7166e 0x13dc34143f9908e 0x30744a54419897e) (w 0x28b434286c30586 0x214c66584191b12 0x169422888450fea 0x215442d85310b52)))) (q (q (q (w 0x3bb416383248587 0x1cec3ba8b1b1022 0x1b0c20181e70e8e 0x213c2c48d89145a) (w 0x114429888450fea 0x130c5c741e790b6 0x380c6c48870864b 0x106642d8845109e)) (q (w 0x20540f381270abd 0x1b7c2f488550b76 0x297c6c4884d0d86 0x16a42d288490b9e) (w 0x12fe1fc885b0a62 0x19ee2988a5f1099 0x128c42b86df07b9 0x245c2cb81750f26))) (q (q (w 0x19ec2308851108e 0x14c42d483f91152 0x12fc36f82c287bb 0x157c0b88793092a) (w 0x19ec23083dd0f82 0xb0e1fc85310b52 0xb0c0af817108c1 0x49c2d681e687bb)) (q (w 0xed43af8b4702be 0x16a442d86c30806 0x16244228449109e 0x14c452f8d890b4a) (w 0x2fa4161855b0a1e 0x79e2988a5f109a 0x21341618819071d 0x14c42d4848d14be))))) (q (q (q (q (w 0x1b7c44d8cca871f 0xe3c2988a5f109a 0x226c5ba885287f3 0xfe40f386bb10aa) (w 0xed43af8e030eea 0xe3c43188490922 0x16a452f884d104e 0x14c42d28589109e)) (q (w 0x79e42282c30892 0x79c21d864708cd 0x212424a879300e6 0x12341c7885710c6) (w 0x16942d4884d0afa 0xb0c230853114be 0xa4464941e7904e 0x124c24a88570f26))) (q (q (w 0x5c43c9438f9092 0x5543fb43b5892a 0xed42d443f982a6 0x41c5e943b58a62) (w 0x128428d816d0e92 0x1e4c1e480770b12 0x10d44888483090e 0x1fd442783b51092)) (q (w 0x79c2248461108a 0xb0c1e183bd0aba 0x1f042d4848d0b4a 0x371467b443b8a62) (w 0xfec012810112ee 0x269c497857f029e 0x16a421d884d18da 0x213c29887c10b4a)))) (q (q (q (w 0xb0c22488450fea 0x1a0431188548877 0x21241ae85750f22 0x214025804d0f26) (w 0x24bc03b814f00f2 0x304c0f18c1488cf 0x3d423386fd0de2 0x24bc485857f01ee)) (q (w 0x1fd442785a50b52 0x8e41618531108a 0x10ec2aa87b703ce 0x12345a6838e8943) (w 0x21437e8af2871f 0x5c56680f51092 0x4fc1fc816d02d6 0x118442287f5109e))) (q (q (w 0x15543db81e70586 0x14c4250884d0876 0x9544aa80bc897f 0x1b7c1488af9042a) (w 0x1e4c42b80730126 0x2b344248cf9168a 0xf0c1de88470006 0x275a049c5a9091a)) (q (w 0x2adc36f829103aa 0x212421a8910817b 0x2f605e8857168a 0x212421a8b770905) (w 0x24c05e8793092a 0x16a4246838f097e 0x1554250884d0b2a 0xb0c23085310876)))))))) (q (q (q (q (q (w 0x147c560409383ce 0x2b34241848707f2 0xed44248137086a 0x57c2ad81e708c2) (w 0x12342d2857d0586 0x2f629880930b52 0x12341ee84870469 0x213449780770b52)) (q (w 0x57e2988093017a 0x107c0f1892d0de1 0x741ee815f0f26 0x24bc48584670afe) (w 0x16942d480bd109a 0x1fd442785310126 0xaea049c2c3108a 0x14d442440bd85a2))) (q (q (w 0x78e2dd8a9282bf 0x1c1454b82db0979 0x280a0f3c28b050a 0xa3c51c425586ce) (w 0xb460b987c68587 0x152416842db8fca 0xe3e05888d085a3 0xed6584825d1a65)) (q (w 0xd221eec6df11a1 0xed464c413b8276 0xd260d381a50342 0x12721dac3150839) (w 0x10ee034841d8236 0x382a08dc11b0a25 0x16f431b837314aa 0x326413b8881101e)))) (q (q (q (w 0x23540d281a70342 0x160c45f83dd0692 0x235464c84dd1612 0x69c0d281a10692) (w 0x69c0d281a11b9e 0xd243e288d487bb 0x6940d381a11932 0xc2c369856088c3)) (q (w 0x68464c85cd05de 0x178c0d581a7034a 0xab442885c70b92 0x171c230896110a2) (w 0x22fa1eec3dd0b92 0x23544fa8583025a 0x68464c83670692 0xe3c1ee81a5034e))) (q (q (w 0xcec4b1434987ba 0x4b452f88be871f 0x37d416888dc87bb 0x5143f283dd0a62) (w 0x23441a4812d117e 0x390c1a441458162 0xc642c382da85a3 0x514428830b1882)) (q (w 0x37ca16dc3490052 0x29540ff86851c06 0x234431b8bc90b5a 0x16f42c188bf0dbe) (w 0x5141568881101e 0x6ac2f18dcf0362 0x6840d285c70b92 0xd240148851034e))))) (q (q (q (q (w 0x65406386fa87bb 0x1aa41b782070d12 0x2c8c4fa8bc90b5a 0xab4440880f0b7a) (w 0x11861a4802910a2 0x1b7c45f84c11be9 0x6c41ee846111a2 0x17240d585e31b9e)) (q (w 0x304462380230b8e 0xa40a2885105b6 0xd240d381a50342 0x23743608d8c87bb) (w 0x6ac2f18dcf07ba 0x17242e382db188e 0xa40d2814510a2 0x5160d081a70692))) (q (q (w 0x234436f8a65117d 0x14c5bf8dcf161e 0x34cc168848d04ba 0x171c0a288d50cda) (w 0xa442885cb0b92 0x69c0d281a10692 0x68613786b8828b 0x209436a82fb0fa1)) (q (w 0x69e688848a834b 0x28c43f842d181e6 0x60216dc5cf0fa2 0x36821a4c1170052) (w 0x30ac25780531266 0xa43fd830b0912 0x35c2908bbb074e 0xf761a480f31a22)))) (q (q (q (w 0xb6c27e88250271 0x122449584af095a 0xbec2908bbb074e 0x18422083490122) (w 0xf760a282d107ba 0x1b5c6d985e91ca1 0xb6c029816b00d2 0xa41d380f304b6)) (q (w 0x13f424685211776 0x4e636b813885b7 0x69405244619536 0x14845dd82db08c2) (w 0x12b426985bb09fa 0xe9c244892b095e 0x11041a4809107ba 0xb4403080630886))) (q (q (w 0x2eec1ee8a9f028a 0x69606b83a70a42 0x1c4188cfb0a31 0x35c25d80f3023e) (w 0x1834538411f834a 0x12bc256829509fa 0x5424485191256 0x12ec0b7830900ee)) (q (w 0x60c3ab81970082 0xe9c0cd81990e7a 0x34446154197828a 0x5bc27c8df08333) (w 0xbfc0cc8053032e 0xe9c079811f0226 0x44e0a281a501ae 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14794586003383372562438),(3,136903090692231),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(12,2028458857761755621914343507148810),(13,1188999232510689289),(20,1581239),(22,1121515066619011186),(31,117112015798416),(32,7896138809285666750528),(41,1425454),(43,127005874454574),(45,1941675),(52,1117024664419754118),(53,119856968687696),(54,1058459725174284427),(55,126456119214201),(56,72845898136035275971076235),(58,40047192331988312521137636160897663115),(62,58830449360907),(73,119309226369078),(80,72846193301957052319776911),(81,117659959230615),(82,74962256293718162583183475),(86,13623844890),(87,1080969473349263407),(88,1925234),(89,72845455409661261185933454),(90,72543260780689007853240461),(92,75264524642109966758838415),(94,103916064104563),(96,7248511041),(100,282280554316423092120041373736),(102,136349911810098),(104,14631010326),(106,981884784526180375),(112,35737886449686),(116,73752592536779443454320793),(119,113812541128848),(129,47832447107091),(134,118477903405421912725274630),(137,69521020086194269775388810),(141,8043748803868984664179),(144,1026919683100868776),(145,9187460451637516640371),(150,1794162),(151,66528171884636),(152,117270269065080568549752849),(153,1237135),(154,74962293200720405942624408),(156,4949482416990514381026684281503878),(157,8006751720835441393832),(161,596757829656330454279812120747),(162,229),(168,72846525442441667669254310),(171,4381495708741934918596408827347078),(172,72846304054465343981478002),(174,136903693926465),(175,1080977172481114166),(177,119856431489046),(188,972895722381369361),(189,72846414748439485005226118),(193,80273610948643),(198,873790146729820294),(199,70124781907120297960218711),(200,873796743799586950),(201,124804368777350),(202,14905419600110310195234),(208,508963386433069073),(210,7933050325029224898711),(211,113813011087382),(212,8412526041763293757582),(215,2089335797133173826439968242941962),(221,8120705077),(222,10847144907794660253702),(223,10847144912192706764806),(226,1080969473349582912),(227,1058472919313989746),(228,100617059360889),(230,1040455773166362759),(232,819750800968704134),(233,1035923583082487942),(234,1035927981128999046),(235,1035927981531652230),(238,9150670557827942441133),(241,70730720777155183646457971),(243,75264524642111066874454191),(244,14315123812294747291714),(247,616566985978876829631472066651),(249,4243021383720856068143),(250,75263639126312641648279686),(251,136355549880457),(260,10994736874783114616842),(263,74962256293718162583183510),(265,517972786523054127),(266,128654404575370),(272,1040432126954569774),(273,32342455320773887665758242),(274,119859652853782),(275,129205501689878),(276,118757322833991),(277,2434171436923296868805242958258210),(279,1121528813870252205),(280,136354072559704),(281,34156102457741298341634082),(282,927841588460568591),(283,72846267097939996992471174),(294,1117005966950203407),(295,8855256894083166822423),(297,14831779920),(298,12886179901),(312,70730646652354481600380956),(317,8633895977295427321904),(321,8412526042863006523531),(323,117270232225656509930209318),(324,75264524655616365983866994),(329,117658214400080),(332,1022435325195247754),(333,131957033328807),(334,1121528812259319953),(336,1085496716705276043),(344,11289920813158069854226),(346,100617462112370),(347,100617327632498),(348,9187564043226314367183),(349,100067639189619),(350,136903627563161),(351,100067571810419),(353,9187564043225106227375),(357,8855238887383789076534),(360,113813011087511),(361,282280555275775397087943393303),(363,2776753150794938897744038860400423874519908370),(364,8634112154473641828403),(367,2292159898610926715681485860773922),(380,75264487744095128357601395),(386,1053956124540526727),(388,3689646088054599073809),(402,807171665994927526810191773768),(403,614054529363309102598229131288),(405,6752183927553227538483),(406,1085481322602963049),(408,120408805597319),(409,8523364149785433104498),(410,43434400669721),(411,2028404386586269346840033517191174),(414,70730646814520904912887872),(415,63225475604506),(417,869296444452053046),(418,1085497266461483153),(421,8486322025257252208655),(422,7718191139),(440,579425458704555252495883436079),(441,1012669108237898805615666724898),(442,9150454352606544199696),(443,1080969474155085872),(444,869294793371861020),(445,869295894897729693),(446,12886450332),(447,58829979664463),(451,4362534960),(455,1121523864993980569),(456,986403780672307280),(457,517964540789882906),(458,981897972826890266),(466,13893132430),(470,72542633546340757733769238),(471,1121496924475826326),(472,50033618182163),(474,544997683157803063),(475,71032878224385271357874344),(476,463901001343385614),(480,277331515939561726011110653986),(482,1040455771018829939),(485,16617114724944771795730637837180223498),(490,4243215057748501389391),(491,1080983764853071919),(493,584378731421040985658298343599),(495,1080977165501603887),(498,63228026216522),(500,1080981568514555993),(504,8855473083357954695207),(505,963883583378350214),(506,1035941177416278150),(507,8486466158589753508040),(508,8080493645739030790198),(515,517972784711065626),(517,9187564043225575850098),(518,7584178205),(519,6107439154),(520,972895723186774042),(521,1080983221607956624),(523,8892123369431062618246),(524,5030488226640663987570376501166134),(525,113259563843727),(526,968374536943755379),(528,128100017422374),(529,7584047169),(530,1040455772629557383),(532,2028466290842674116885172300431366),(534,58829979664395),(535,12175256455500821782538),(536,12175328513094859710474),(537,12175328519691929477130),(540,4464621021529241034769),(541,74962256289208513494114419),(543,1035947767908278319),(546,1053955576194228362),(547,1053962173263995018),(554,277331515939638287204440408098),(555,508954591950462990),(556,113813212414094),(562,1810649),(565,2332739577933814436714841536602158),(568,8523229028602338467990),(573,1085464275340427320),(574,1085496714558021798),(578,5050916749138848312389522993627311),(587,564566854351322172346376364171),(589,1035913683786358886),(590,824254949143666803),(594,8634058125027579355278),(596,579421832554398342737652990090),(597,1121528814205788361),(600,9150666030035837517881),(601,8855491117547673845839),(602,74962256307231153776885810),(603,1035934027704221720),(604,15704358979),(606,75264524642111064458494120),(610,9187564044875917033643),(613,12470404365078758055954),(614,1085463728873414795),(615,12470512453668838203410),(617,118211795902578),(618,596757829213554544521375858793),(619,120410819158130),(621,117112149532786),(622,7584055361),(624,118211661160562),(625,981902380739747986),(626,963886882650996851),(627,579425459663930101848791842866),(628,981902380672106611),(637,1053948426213736464),(640,9187559539076595622088),(642,69823804902845401920643094),(645,113262650056719),(648,1044962121035997319),(670,3357699279667998572614),(684,9187505488733100589209),(689,1040432681274704047),(691,9150638968851023798327),(692,544997682688041007),(694,247614002861602096447494873094),(695,616566985978867840576105488566),(706,450409994945576989),(707,8121114653),(709,2028461336664185536115473922473990),(711,9187451427388851273766),(716,75264524651112766155096154),(717,986407080079573106),(718,116004383023174),(720,123616834470152191827386402),(721,1099002567986659442),(727,194620672491619),(728,4243161012349788348427),(729,194621209395299),(730,129208120270962),(731,1121528812863619241),(732,8120705079),(733,15705333875),(744,118761685434439),(749,8523368653384993406999),(751,1085468127255666827),(754,96768768434215),(761,544992186337779753),(762,134704402956403),(763,828762948495548531),(764,13282160193960348811304),(765,15235440754),(766,108807751488354105707266086),(774,1080992019110232232),(775,1117020816129196200),(776,164715941687832997718625112885712858325026),(778,945861484931391577),(779,15235178610),(781,1751936541212721169),(786,8634044614227690414194),(788,129204830519323),(789,63227757518886),(790,9150665987699942031416),(791,136905641074802),(793,13960339651),(800,7584153677),(802,277331515939561726010775109666),(805,6107553869),(806,100063209275446),(807,100063208980507),(808,66524816048183),(809,8855495627750747005067),(813,1103499570611110003),(819,75264524664630714949877933),(820,2332724718724998253256490438705158),(824,72846193301955953345216706),(827,1058442681200550027),(828,1040451923734741107),(830,74961886858871698073452591),(837,8855491117546331652156),(838,1121528812863414441),(839,968389381894627475),(840,72846304045475188767637681),(841,1121523865061326963),(842,8043753311868605218931),(843,972895729294139506),(844,119860593033238),(845,14497276099),(846,69519986919880963575038067),(850,1053959970750283865),(853,118203674746906),(854,824250001341431923),(855,75264487744112722489966707),(856,69519986919880963575111795),(857,1121523865396904051),(859,75264487744095128156168307),(862,648584874647511056),(869,616564567832022154393968590962),(870,616566985868173862585851461747),(877,1080930438875078768),(878,1121523313761656947),(880,70730646814484620961644594),(881,69521019978094682364231795),(883,7315521597),(888,14351864145614343323654),(889,8486466158039661658246),(890,14499438098204019736582),(891,14647012050793696149510),(892,14315123789751604543522),(893,14942159955973048975366),(894,15089733908562725388294),(895,15089887040847405711394),(897,2203913),(898,1121528813870317752),(899,3350797),(900,100609676509210),(902,70730646814484068185931814),(903,2028399433919380983149711151349784),(904,7248633891),(905,9150639008438073245744),(906,14499591248083033849922),(907,123314898163169108592967690),(908,1117012560395640887),(909,3186983),(911,102158438020457321854566470),(913,3350823),(916,556721062227269493118264945847412707393570),(918,2271877479334687806636249575604240),(919,299615645683153614034453200930),(920,8855202846491604951089),(923,824254949344993395),(924,1085487920612253835),(926,80273610948675),(927,69520318826150352499638319),(928,3187015),(929,981864992377716758),(930,3219787),(932,15052993570294320398402),(933,3318091),(934,5838921742),(935,950360137830416499),(937,3318099),(941,1121528811319795827),(942,3187027),(944,1035908187906162790),(946,9187564043225643245683),(948,9187564043223495450739),(949,1080944184179867760),(950,932341891634405515),(952,824256050333294707),(956,1085494518957662409),(957,8486466157489234174016),(958,981897981350510656),(959,1121515067424546930),(960,134704335847539),(961,1116972981198831736),(962,1053922586415644778),(963,15705358563),(967,119859652853787),(968,1058459725644046478),(974,62126769537041),(977,544986138554146876),(981,544999333566095415),(985,119861129666661),(986,1085496168627699915),(990,100617461899411),(992,14362787926),(994,11677868097),(999,1121523862913581171),(1000,69823399115032921807872115),(1002,64685206127272410331078795),(1003,19109802629869004883880630917278482466),(1006,75264524646595972656660652),(1007,1116998268757671984),(1008,1080977167783157775),(1009,88859811129698100147765288),(1011,119858981683214),(1014,9187496482082192269426),(1017,986407080079843475),(1019,819735405792378934),(1021,864771402066083904),(1023,62129588469840),(1024,8486488680436113793171),(1026,927821796849270862),(1027,1049465170840576134),(1028,515041091275998237371667669128),(1030,981864992377716826),(1032,544998784414605372),(1034,1044962122311327951),(1038,4362469421),(1039,5050916743698128676759985917853811),(1040,596758131740044746872449204366),(1042,9187577558973267247304),(1044,968391028141899890),(1046,75264155693711646371971219),(1047,1040449725315375251),(1048,1753174),(1049,9187514494833447780466),(1050,1121523315976560841),(1051,100067437764751),(1052,71637267482341324170477710),(1053,544997683224911928),(1054,594280738807008908822534692914),(1055,62126769504273),(1056,508963937866752047),(1061,14351864157160289263626),(1068,1085496165473321129),(1076,517973337956999210),(1085,14497112150),(1090,66528171745345),(1097,1117012560395837527),(1098,72846414743941932758958219),(1104,927840490828922958),(1110,981890831907242000),(1111,1080943082922696719),(1112,64987511238522682488291475),(1113,8120926273),(1116,54835401479482462687466212170622664758),(1117,4746628607068213612759861215674510),(1126,122105197422659253173608482),(1145,1819518574713471015),(1146,62127709175878),(1147,116010826260627),(1148,119860592615502),(1149,16616688715104353277841031299877453839),(1150,1026942225639678146),(1151,113813011112078),(1152,6107619383),(1153,62125561430033),(1154,1117019161626460249),(1155,972895729294188615),(1156,1117024659184681049),(1157,745494),(1158,8633895967393782816794),(1159,9187564043225576104141),(1160,932357836364963985),(1161,35738154885145),(1162,8120885328),(1163,8412692696941886718105),(1164,544999334170386520),(1165,126458467762203),(1166,70730278001249820706267283),(1168,105563586011200),(1170,972895730972352647),(1171,8523422700980246069390),(1173,8412670175645416308881),(1174,6107512851),(1175,745486),(1176,463901001410535466),(1177,62126769504303),(1178,1080969474155085885),(1179,113805359767574),(1180,981890282352754744),(1182,7584022545),(1183,8412683683694915035271),(1184,58827093696526),(1185,4464621021529241034800),(1186,544997682688041008),(1187,7637848342013284106256),(1188,70726329902555008782991400),(1189,2454431560583041301546289728946210),(1190,1085481323408703627),(1191,8121057333),(1196,1040450275608486038),(1197,75264524655623515695136942),(1198,3691192334),(1199,1121528814205984944),(1200,1044962122311065775),(1201,1121523864993988761),(1203,8560329705967686451255),(1204,1040449725382910154),(1205,70730204160229230425260170),(1206,1040432131183337622),(1207,1117010367546597430),(1208,1121530462063755417),(1210,2434136759790973803798492227059736),(1211,14315123807345938333762),(1212,7932924192900087103622),(1213,14430003350),(1214,1085473625686343855),(1215,968388282987126926),(1217,1080983771161509969),(1218,1035945575462789254),(1219,1044962120432017583),(1220,1040432130981970062),(1221,819734304602464310),(1222,15503745190),(1224,127008761258150),(1225,72846340956976084891861126),(1226,972895731307700371),(1227,118211795427475),(1228,9150670557827942449320),(1231,126454307012635),(1232,819713960415805457),(1233,571954594684755767989782126610),(1234,8855414550312466382990),(1235,517963990832963606),(1236,131955691233424),(1237,1040445877024571527),(1238,58827899002906),(1239,1116998272919207993),(1240,35737886384145),(1241,132502963200105),(1243,8486484158686758821927),(1245,247607957162471252242194317318),(1246,131956093091946),(1247,66528238559257),(1248,58827026513934),(1249,114363102060679),(1251,1053938531213361290),(1252,8855301943827094438029),(1253,1121523865262686420),(1254,1085473625417785500),(1255,8117553796212875042955),(1256,8892357580805304344770),(1257,1058466322848465038),(1258,66524816007216),(1259,8892384600201830457510),(1261,63228495937591),(1262,103915594293390),(1263,96218677321870),(1264,63225945579546),(1266,118761685377159),(1268,517972787932512298),(1269,132506990542913),(1272,8633940996796946661425),(1273,1080943079768596527),(1274,62129588371516),(1275,129205501902912),(1276,47834057793561),(1277,62129588273200),(1278,960678044181140015910979174434),(1279,1040449725315760270),(1280,7121262953905865769094),(1282,571997215260460429914624344232),(1283,1085485721589465289),(1284,119860592492571),(1285,113812742193227),(1286,571993285735001815661434486886),(1287,981890832175677464),(1290,8634112159971199967296),(1291,517963990832963654),(1293,124801751007279),(1294,1058442130840707094),(1296,75264634746043277766869014),(1297,977398780709625990),(1298,9187577545776375971992),(1299,819750799357165583),(1301,8486322008206566809616),(1303,6107578442),(1304,127007620407462),(1306,62129588420682),(1307,515043206896254627164032450700),(1308,1121528813870252208),(1309,12175256457150223441930),(1312,571997214079711165617330774162),(1313,544997684231733304),(1314,8486488679886492393677),(1315,5301813265),(1316,237590),(1317,1040449725517127830),(1318,6107512858),(1319,1121523862846480534),(1320,262466865186225991416331452422),(1321,1058460275534569670),(1322,62129655570505),(1323,62129655578703),(1325,720925),(1327,745560),(1329,1712220),(1330,745552),(1331,48384350666807),(1332,297137347494716228791800496162),(1333,1121514518809354390),(1334,544983387359035417),(1335,118761685926023),(1337,114363102478471),(1338,932356186828890247),(1339,8855301926782650859567),(1340,1777744),(1341,8486475169637500305608),(1342,7584055375),(1345,72845861242548224036495458),(1346,5838921754),(1347,927847086824210493),(1348,8412692695292820635790),(1349,1080977173152145472),(1350,75264192600716640590872729),(1352,1121523315976364201),(1353,8560329705974331482318),(1354,1040455772629491847),(1356,544999334170386519),(1358,136904701403248),(1359,7158165463545855164550),(1361,277331515939597768003812868140),(1363,1237006),(1364,1121530461929537689),(1365,47832514355250),(1366,128648968003619),(1367,508963388580814922),(1368,8523220017002955939900),(1369,1040450275608510671),(1370,1121528814205984976),(1371,1121528812326477993),(1372,75264524556531677361733805),(1373,66499000698578623949652111),(1374,8634058125577939419334),(1376,544759813907237043329574289551),(1377,2028404388097020774969900947152902),(1378,981871040697942032),(1379,15089828501748159987722),(1380,123616354697178089397747746),(1382,8080642292017880490119),(1384,66528171753532),(1385,12507189738243388162054),(1386,1450049),(1389,11878801468),(1390,1121528813869301825),(1392,986402681496641678),(1393,7674777839166848057366),(1395,8120926295),(1396,96768432914478),(1397,8633724811370449133616),(1399,1237018),(1401,1837523629454778434),(1404,9187564032778806075537),(1405,2353036844632617677339224235900994),(1406,277330306866150144393750085666),(1407,1121523865060548665),(1408,109413756493959),(1409,2068998919981883390543564107759622),(1412,532528),(1413,101167351169050),(1414,6107578397),(1415,481941788668854319),(1416,14462706768234112671750),(1417,282280555275775397087943393298),(1418,1085481323207401670),(1420,14315123811743246549026),(1422,126454307012669),(1423,1171547),(1424,58830449516621),(1427,8486322025807343861928),(1428,123615579938415747535069194),(1430,75264044855604722401665196),(1431,1121523315976626377),(1433,1085495067505336465),(1435,9187505488733838868674),(1436,972895730301067417),(1437,51132592922694),(1439,1012659133566734209357168435218),(1441,981868287690989591),(1442,7584022607),(1443,102158511920029105136517204),(1444,108809485518330779562426408),(1446,8523382168583667310797),(1447,99740291233318485568880710),(1448,569511057688933808552142848134),(1449,1121523865061171369),(1450,463919145969926223),(1451,66526628028476),(1453,1085489020795371696),(1454,532536),(1455,1085496168560591049),(1456,118761684885527),(1457,134704335314994),(1459,8412710713539151020189),(1460,262473513392659557448776220682),(1461,15052993573043099418649),(1462,63779392602131),(1463,75264192533143952200892568),(1465,62129588469839),(1469,247614909260764835951730171910),(1470,8043645190834743615543),(1473,1085496168560664777),(1474,1121523315238314134),(1475,16710860865),(1476,8523269560994420498492),(1480,63227757641747),(1481,130304208887976),(1482,1121515066753458342),(1484,1040450275608289415),(1487,119858981683227),(1488,29922832695026112912244742),(1489,968375087236817043),(1490,1121523865061171353),(1491,3691200537),(1492,1121530462130856089),(1493,5839126553),(1494,116009685147786),(1495,576949579437753854169768378502),(1496,6174761042),(1497,1121515068766748853),(1498,75264524628593670587252920),(1499,932325396946477102),(1501,972895730905047175),(1503,616566985978854322080776290498),(1504,1116992773347090489),(1506,297140974714950986839901093940),(1508,517976086736068650),(1509,8412683685340961161351),(1512,66524816048153),(1513,1842008533760172038),(1514,6174548021),(1515,117269494144196338226946082),(1516,4362510361),(1517,122105197422654854925770786),(1518,7121294492848293650486),(1519,7583932464),(1520,1085463728873414798),(1521,1058457524674879630),(1522,43985767284783),(1523,932356186829086859),(1524,120408737923126),(1525,981904030141407378),(1526,8486322025257252274310),(1527,262466865186225991416331493382),(1528,896312544523829383),(1529,1053939081573400742),(1530,1085463728604979342),(1531,8855301925681393688590),(1533,70730204160228680669446282),(1534,1049465169229701254),(1535,702645112874147868),(1536,96768768565387),(1537,571997215002192502084613578894),(1538,968388282986668167),(1539,1085496168560468137),(1540,1121523865061097589),(1541,12212194965348715659298),(1542,972895730300936330),(1544,63225677144086),(1545,15052993574142812373017),(1546,1582191371073917348503010435743750),(1547,70428415436174596618125454),(1548,8855378513267701153960),(1549,873796744135131270),(1550,7785504813),(1551,8486470663288824971398),(1552,1121528812863561843),(1553,30225580753343826241011726),(1554,7583834129),(1556,1040432681274695830),(1557,7158124910807975280774),(1558,35737819283481),(1559,8523413684433464967302),(1560,1085481321462112365),(1562,1040455773166289031),(1563,9187564043223428407462),(1564,1040455773166624934),(1565,109408319979558),(1566,69823804979453883109982342),(1569,2028471242300489109506482273075206),(1570,8855432564711244300430),(1571,63225677144102),(1573,117657945956491),(1574,8412692696942356586638),(1575,1121514518809747640),(1576,111611906711650),(1577,128107534688406),(1578,8855491076861381099534),(1580,118207567044679),(1581,127008760782983),(1582,66528171851832),(1584,4362461201),(1585,1085496166949920910),(1586,1121528813870399654),(1587,8117553800061904306330),(1589,1053962165612306475),(1591,63779258589244),(1592,256731570193645609),(1593,1035947225669755014),(1594,9187559539076192723097),(1595,960671696029278924051814072354),(1597,463918595744325646),(1599,5301985302),(1600,119859653050432),(1601,113260167282715),(1602,131951865233435),(1603,62127709175822),(1604,4362485802),(1605,927847080649941007),(1608,56631425966121),(1609,1121528813870227632),(1611,8412526042313250930856),(1613,1085496168627437740),(1615,508955691529609264),(1618,8523382168583599734931),(1621,788225053686874250),(1622,131955220938833),(1623,9187564045425672847533),(1624,297137347494716231541116469282),(1625,1117012564556595289),(1626,16949685328359529442341665865445228578),(1627,14361845782),(1630,481935193277063238),(1631,1121528814071316649),(1632,11677589519),(1635,58827227914266),(1637,8634112154473641828406),(1639,7969961829223346929810),(1640,1040445325188653191),(1642,128102769434758),(1644,130307833036989),(1646,8892357580805304238225),(1647,62569069330520607659778214),(1648,8634058125027579117706),(1649,59380809351215),(1650,1121523315976298665),(1653,517972787932479526),(1654,118761685573767),(1655,1117024664621293736),(1656,1040455772025577647),(1657,517964540790104090),(1658,136349643120727),(1659,517963990765748250),(1660,5906227217),(1664,6752183951195412414550),(1665,616567892931419408538531381442),(1666,96768433111086),(1668,96768768655499),(1670,128104850071694),(1671,517972787999858726),(1672,1171478),(1673,128106460790951),(1674,136905372786883),(1675,463919145969901590),(1676,5050914270840438401461761145094198),(1678,1080977172481056822),(1679,927841582420713487),(1680,119311374590104),(1683,8560329705974331457736),(1685,58830449360943),(1687,1053938531213328399),(1690,9150512907648506642489),(1691,1058442131310518414),(1693,96218407903247),(1694,4746653365566915461945481910894726),(1695,1117021360918298671),(1696,75264635363083714307678358),(1697,5301985306),(1703,1121530463808970936),(1704,7181254691),(1706,828762948898177171),(1707,1085497266461343889),(1711,9150639029324163661929),(1713,8412584591307564245134),(1716,131951865233458),(1718,819740354534367366),(1725,579421832443605242671085830170),(1727,74962256293718160435437736),(1728,2170465435548075678556735379030034),(1731,15052993573043837698114),(1733,1121502422705234089),(1734,544999334170386488),(1735,123615100178949695544115210),(1741,968375087236792467),(1742,1040432681274720431),(1743,114363102224523),(1745,1237021),(1750,1121521114201645228),(1751,15705260147),(1753,131956025983003),(1755,1026919682631098536),(1756,8486430115490425069607),(1757,14631010331),(1758,14631010318),(1760,11476148274),(1763,117659959230487),(1764,1053942371987087403),(1765,8633868956249298886791),(1766,810742502202146832),(1768,63225609928730),(1769,16710852673),(1772,1085495067438088337),(1773,508942495175229478),(1774,47832514355238),(1775,136123914136696357036982884273683326713862),(1776,3691225113),(1778,62126769537071),(1783,1121523315305357481),(1787,30226060373202688702545954),(1788,8634112154469145108494),(1791,16616688747294118882158346824367292422),(1792,3154329617),(1793,1824012830908153922),(1795,19940793260981850140194676532354359330),(1796,292764215637532713),(1797,1837523629790265410),(1798,8120819785),(1800,828762948831068275),(1802,544999332492484681),(1803,16949685320931284596141119062757670946),(1805,74962256293718159898493070),(1806,123617129618052973334986786),(1808,114363102445583),(1809,1040445877024596103),(1810,7785373756),(1812,6107357209),(1813,932341891634380939),(1815,8043613682685285965914),(1816,932345739992227975),(1818,70730203750352729691340850),(1819,8855301942176216121404),(1821,1751936541212762118),(1824,62129588420650),(1826,1712216),(1827,97309933518862),(1828,30239925387271),(1829,13960241230),(1830,32989174489114),(1832,8633940979753912238127),(1833,58827899027503),(1840,7584047121),(1843,14942159963120948363279),(1845,4026941469),(1846,409629),(1849,70730572987011117943742636),(1850,10884029392041627942946),(1851,96768768688143),(1853,113812742193240),(1854,7584055313),(1855,1121528813869506649),(1856,12415672380),(1857,1515585),(1858,7583834159),(1862,544965794837422121),(1864,2029367053930761338907),(1870,67792777975494571154230079913749659658),(1871,2434136767347830231678982132613144),(1877,6107553839),(1878,2028404388097315963414624241598479),(1882,9150404801458388541468),(1883,136354072559709),(1886,932341891634348167),(1887,75264229273503114548084790),(1888,5839020054),(1889,96768164479022),(1890,3288653839),(1892,932341341543014539),(1895,927847080649941014),(1897,9187527987483609186358),(1902,5301780497),(1903,864774697312247872),(1907,824254950418817166),(1908,262471398731836522570574807046),(1909,463901001410535438),(1911,9150404794861318774800),(1912,119856431865872),(1913,6174761047),(1916,836881924263586380632608612425),(1917,6107439151),(1918,274745968703004686),(1920,8121000024),(1921,981902378725490711),(1923,6107537434),(1925,745559),(1927,1117021362126258219),(1930,138851822372180542020913183647253517320198),(1934,463924643528040486),(1936,1080992567254687822),(1938,1080962878159519856),(1940,517967839324987447),(1942,594245071879327059109264850984),(1944,128657491050589),(1950,1026919682966642856),(1951,4243233079294842822703),(1952,1053948425945301020),(1953,237582),(1960,1080992560945946667),(1961,1080963428250927248),(1963,113260167282738),(1968,981883686357368922),(1972,136354072559643),(1976,981890832175677456),(1978,136349911810141),(1980,131951865233501),(1985,1117024662808887388),(1992,927847636646879247),(1997,8043649714780571410522),(2001,3154296849),(2002,131955220938840),(2016,745554),(2022,119860592238614)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2400012 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13a41e181c712d5 0x135c1e3411f89c6 0x270c22c85bb1462 0xbc2f383a713a6) (w 0x64c017811f028a 0x69406b81130bce 0xbec09c4113975a 0x262412d8ec9182e)) (q (w 0xefc5f580030faa 0x35c0d284e309fa 0x44c030805d00c6 0x3440b8816280c3) (w 0x3cc030811f80a6 0x1860d281131896 0x2f9c09cc16300a5 0x3cc03080d102e2))) (q (q (w 0x1860d281131896 0x44c030844105a1 0x44e1e28d7e80c3 0x12ec079851d1061) (w 0x18603085250792 0xbc01b85790915 0x65e03080d7024a 0x1e4c3d28f3f0f4d)) (q (w 0x66e7d187a68333 0x111a0d2c91510e5 0xdc001848b0162 0x13a40308125005e) (w 0x35c0cb84e30786 0x160c53189c2806f 0x6041478be2832f 0x71e06b811d005e)))) (q (q (q (w 0x71c02980f302c5 0xbc492848b1352 0x1a5406b8061023a 0xdc29085250162) (w 0x203422181a6805f 0x344424441a79216 0xbc08a81a6838f 0xdc29280d701e6)) (q (w 0x3cc08a8742805f 0x1f0a08ac03701ae 0x21f440588bd16f6 0x169c2d481970b1a) (w 0x123400b80f302d6 0x45408e802f180a 0x1b401b80d700c2 0x1b7c01b8525005e))) (q (q (w 0xdc29282d0805f 0x129412d406d8af2 0x2642528e2a822b 0x65e2dd8c3d0d22) (w 0x2640d3c4a517d9 0x65e606819703ae 0x65c4d4817101a1 0x3cc01a811d157a)) (q (w 0xf0c01780d700c2 0xdc29085250d2a 0x26408a403580da 0x3cc001811d023e) (w 0xd4036852501ae 0x456030802f006e 0x1e143b085ad13b5 0x4542238a750fee))))) (q (q (q (q (w 0x1a541e180d70976 0x30e403685210a4a 0xbc2dd8037006a 0x3cc0e3403580c2) (w 0x58c0d38052822b 0x47e001816f00ee 0x283420a85fb1029 0x24ac08f85cf0132)) (q (w 0x4e40a284d3074e 0x1b407981151256 0x149401a84d3005e 0x51403083a7006e) (w 0x1865d8879e806b 0x3cc0b7807719c1 0xd4017806d0a4a 0x1394096402f806e))) (q (q (w 0x1034437403589c6 0x146201bc7db10da 0x128c4fd406d99ea 0x148c2a78a88822b) (w 0x1e1c2d1411f828a 0xc50041398162 0x8ec48141978052 0x182c4b141a787e2)) (q (w 0xa560a283c6838f 0x24fa168c145122d 0x51452042db828a 0x460a2801085f7) (w 0x2efa006c1450019 0x51459b42ff828a 0xe9e0a288fc8693 0x15621dfc14516cd)))) (q (q (q (w 0x5145e543c7828a 0x10560a2892687bb 0x3132090c1450241 0x5144e84447828a) (w 0x119e0a28c9688c3 0x36da250c1451ac5 0x51433844ad828a 0x13060a28820897f)) (q (w 0x6a2271c14519b9 0x51459641a9828a 0x144e0a28bb489d3 0x24aa290c1451e79) (w 0x5147394523828a 0x2860a280a08a6b 0x300a2acc1451071 0x514366455b828a))) (q (q (w 0x157e0a28a048abb 0x56225ec1450979 0x51424b4159828a 0x15860a2882c892f) (w 0xb5a141c1450505 0x5140f342d7828a 0x32fc26281d4828b 0x2b4c26741e78052)) (q (w 0x345c28e84ed0196 0x5ac024808907a6 0x13dc70340cb82de 0x31bc4fa83890716) (w 0x133e28f8c72898b 0x2a40b6815b00cd 0x18e43a4870700cf 0x13cc33085c30c76)))))) (q (q (q (q (q (w 0x24f42d3826f193e 0x9bc10282448153 0x6c381806682b7 0x5bc49e85a70252) (w 0x91c48181fd0156 0x56c13780a90756 0xbac1c6401b80ee 0xe74695805280cf)) (q (w 0x42476040a98742 0x2acc01789588157 0xd2428288968253 0x15ec09684350b76) (w 0x242c3dd8d6d10fa 0xe64079802f026e 0x4de09483eb05ca 0x24bc39e8ca510f9))) (q (q (w 0x4dc20a80770132 0x21e41cc812916b6 0x4de1478cd10156 0x188c0fc8e7708f1) (w 0xa3c09b887502b7 0xe841ce839b0152 0xe6c0ad41378c26 0x225a0adc3a1073a)) (q (w 0x123431a89d5156a 0xe6c23984b903fb 0x4dc42e8613073a 0x7f20adc15b04ba) (w 0x11e423984b9047a 0xe841ce839b0c46 0x56c029885d0c26 0x4a20adc875026e)))) (q (q (q (w 0x81648781fd8692 0x21f2137c3511555 0x11645a68077125e 0xfac1cc82d1094e) (w 0x1dc4ae43998252 0x21e41cc87bb0757 0x60225cc15b0156 0xfac25c8489095e)) (q (w 0x56c05588790732 0x1b7c43e40ab826e 0xe7c1d089da826f 0x2ac058888a82b7) (w 0xe7c1ce8a2e8157 0x2ae0ad80aa8733 0x17620adc15b0161 0x258c65b44b9836a))) (q (q (w 0x17642e982eb0bd2 0xc5418988970f76 0x2ac44383a10736 0x19bc12e83870616) (w 0x18d41cd85d30bd2 0x56c44583a10c3a 0xbae1ce80ab110e 0x19bc175828f10b9)) (q (w 0x174c30e85e90c6a 0x222c1d0839d0736 0xbae055888702b6 0x221c17584b91055) (w 0x2ae1d0839b0156 0x222a175c09b07b9 0xe841ce815b146a 0x962055c0ab111e))))) (q (q (q (q (w 0xe6443e415b8516 0xe8434444b9825a 0xa941cfc4b9073e 0x14161b28e6a89ef) (w 0xe7c42e83510715 0x147e05588450052 0x97411f82591055 0x1dc2ec81ab0a3e)) (q (w 0xe841cd816f02d6 0xe7a28fc0f3110e 0xe6c443851f0656 0xcae05588450742) (w 0x25a209bc399026d 0x222a1ccc129074e 0x2a609b82390152 0x4de1c38d3b02dd))) (q (q (w 0x1dc4478bf50f2d 0x11cc23c88f5092a 0x21140e5839d0736 0xcac054882b0156) (w 0x20ac27b896c8737 0x2ac422832b0152 0x30e43e88298873b 0x3b040b7887900ee)) (q (w 0xe6c43a839d01e6 0x12e4054882b0396 0x2a619580ab108a 0x2ae042814d02d9) (w 0x53605480f51b1d 0x5ac0b781491651 0x1ee460980ab029a 0xa6605487f910ce)))) (q (q (q (w 0x188a0adc1c302b5 0x19ca195c613142a 0x350c430439b89c6 0xf2425d852a873b) (w 0x33021cfc5d30d12 0xe8603b88051856 0xeda25cc1750f51 0x310c28c43b7833a)) (q (w 0xfac53387c089ef 0x464652451f8792 0x215c2dc88ee8a57 0x12c41c4457590de) (w 0x34d449945959bca 0x213c6114597914e 0x22c123818500ce 0x5b2033c0a918fe))) (q (q (w 0x212c7338249009e 0x3141628bd717b6 0x16544ea883d05e6 0x206c469823907e2) (w 0xe0c25888ef10ae 0x16ec27042478152 0x254291876b14a6 0xfac27c82d10122)) (q (w 0x83c3e68959082a 0x3cc07c87c11496 0x215c448816f0e9a 0x212c16286f8841f) (w 0x8fc04182f305de 0x97c4f98265041e 0x206c469859513aa 0xe0c25888ef10ae))))))) (q (q (q (q (q (q (w 0x1052107c0a9048e 0x84581424781e6 0x147429b80490292 0x130c4d3816f02d6) (w 0x6e451045958152 0xff436145a3820a 0x15ea2dec5f10ba6 0x16fc2e945c78e9e)) (q (w 0xa1455c45c98b82 0x62c78e88128b97 0x212c0f445cd830a 0x16a42d284910156) (w 0xff465e45f18152 0x17ee054859f03d2 0x11e437a84911621 0x2a40b7810508ea))) (q (q (w 0xf2e05483ca8c3b 0x20c2336cd551c21 0xf661e483d90d1e 0x1bc43b981310bf9) (w 0x6ac2ec83d90dea 0x2a405f88f70cda 0x149c04884128263 0x27fa1ecc48b0906)) (q (w 0x1554052441397f6 0x24d41c445d98252 0x37843f545fd90de 0x54c1568d688ce3) (w 0x8f47a1467b90ae 0x24d43f5837706b6 0x14c0a9813f0d03 0x78447d8f428d1f)))) (q (q (q (w 0x17f41bb82a90432 0x206c0b5835906b6 0x2a449a87eb11a6 0x2fc014812d0d23) (w 0x23ba34ac153027e 0x6c4623831714d6 0x12c45b86f10df2 0x5ac7a18a85020a)) (q (w 0xdb41b48ba70f9a 0x2fc15683591ba2 0x34c09f88d31036 0x23840a987eb01b6) (w 0x4b4054869510ae 0x34c4b6867a81b7 0x229a0d8c0db01b2 0x4246a188b7105e))) (q (q (w 0x4b40d8816b00a6 0x36c09f802910ae 0x17f417483588363 0x25b442b893502d6) (w 0x34c09f81b10d1e 0x34e0a980db01b2 0xe2c1c481e10191 0x3660b887ea8193)) (q (w 0x36e28d846f0b51 0x1f3407d816f07d2 0x32141ac41b1916e 0x31ea174c029126a) (w 0xda645388e1195a 0x2c1b481cb1955 0x7046e0825a86d3 0x106c04083691e4a))))) (q (q (q (q (w 0xa9417481710f52 0x21bc15988b7114e 0x141406c42b38052 0xacc02987e117ee) (w 0x366014886f054a 0x229c3d481091db9 0x29243f542b390ae 0x4241b4c17105d3)) (q (w 0x22dc06c88570566 0x1b54511867881b3 0x29b447782f507e2 0xa94002805303a2) (w 0x36412788570f9a 0xaec167819f116e 0x33e43d441d1825a 0x229c1cb828d07d2))) (q (q (w 0x93c16781d1075a 0x22dc09680bd0576 0x34bc23c41d181b2 0x18646a083cb05ee) (w 0x1bbc35388ef0c7a 0x206c05f86ed15a2 0x2c0098c1b11a6 0xa44378367000a)) (q (w 0x3502127c8e7040e 0x209425a42b39d02 0xef41f98cf11a42 0x93c2be857b088a) (w 0x34c36f85bb1912 0x374002800b054a 0x36445b88a7025a 0x7460e8802910de)))) (q (q (q (w 0x1f340e889f900a5 0x74645388b701b2 0x3d440298d191afd 0x1b7c2dd83c51912) (w 0x20043f9886f0b9e 0xa9409682e50052 0x1400580131836 0xbde258862c849f)) (q (w 0xbdc2aa89130f99 0x215c294853106ce 0x3e9217bc12d0706 0xe5c294828d0a62) (w 0x391a1e5c2f710de 0x1b7c1cb8f510a16 0xf2c02982f710de 0x93c05e82bb059e))) (q (q (w 0x2c0098c1b03a2 0x74609680dd000a 0x10d420182530af5 0xb5c1e483490ba6) (w 0x14a429784b50a62 0x143c2b288d3017e 0x16b4342868909e2 0xa944738ca511c2)) (q (w 0x37406981d10dbe 0x1400580131836 0x1bea129c0a9025a 0x2aac17a88f30372) (w 0x1a4216bc0a90212 0x4b405f82f7990a 0x271c1df8aba8797 0x72c6788d7f0c0a)))))) (q (q (q (q (q (w 0x2c00983c512c2 0x12d21f8c6df0b76 0xf2c09683f10566 0x21bc1b38e5300a6) (w 0x4c60d82a511ce 0x74436f80050016 0x1d320e8c0dd01a6 0xda43e642b380ee)) (q (w 0x95c12e82a3185a 0x67c0d182150566 0x74442b82bb0212 0x21bc1b38e5300a6) (w 0x239c00582a5025a 0x74612988b70dbe 0x96c159c1ab05e9 0x22dc0848d110212))) (q (q (w 0x32121b4c02910ae 0x14c7a9840702ea 0xb3c10a839706d2 0x215c05e82bb0346) (w 0x239c12981d10052 0x2c152812d0dbe 0x72c24089c6817b 0xacc4e341d199e2)) (q (w 0x215c156810904a7 0x1b7c2bc86f312da 0x4b4005800500ee 0x35c26f88b701ba) (w 0xebc36d88ee8567 0x1a0c0b780fb0f9a 0x25b44de88e10b5a 0x22dc06e84bb025a)))) (q (q (q (w 0xb3e15980d709be 0x215c08482b302dd 0xace26f88b7059e 0xb3e15988af00a5) (w 0x1b7c029894111cd 0xacc02980af06d3 0xacc1b4441b859e 0x6cc71d4369859e)) (q (w 0x84c20386f91382 0x98413386df11ce 0x106c014885706d2 0x234c40d87a9059e) (w 0x4b415980530976 0x42416542138152 0xf244e0851d0356 0x15e4243848300ee))) (q (q (w 0x3ab412142cb8976 0x239a167c0a91382 0x22dc06e80d70596 0x148c159805309be) (w 0x1b7c00984d90426 0x206c05f82ce81af 0xaa436f88e711a6 0x4b4014886f1912)) (q (w 0x6ac74183008427 0x21bc64482a50426 0x1b7c0298f510052 0x234c40d82228427) (w 0x84c42b82ad0152 0x1b7c473812d00a6 0x1be47248e3a8427 0x234c40d8311061a))))) (q (q (q (q (w 0xab45ae80a910de 0x1b7c47381ff10de 0xab4079835906ae 0xace4378367025a) (w 0x4b405e82d50575 0xaee1898b5c817b 0xacc06f80e30f9a 0x35c17280bd10de)) (q (w 0x304409642b381a6 0x37c07187cd01f2 0x34c06b82e5017a 0x3c940b08d8a8597) (w 0xc2c18c88ef06f6 0x39c07187cd0596 0x2f406b80d301be 0x37e10982b305ca))) (q (q (w 0x1584293848117d9 0x8542bd84350692 0x23bc627837b077e 0x143e680a30632) (w 0x35c36f800b0026 0x84c15982e501a6 0xacc0b9830b01be 0x4b406f80f31822)) (q (w 0x7e41a58f428147 0x42452440df86ba 0x16ec06f85d9116e 0x1fac15682e50dbe) (w 0x28c64286710f9a 0x28e109812d000a 0x28c42b80290795 0x95c628848a81bf)))) (q (q (q (w 0x33ac3d483c9012e 0x337c0a581ab0262 0x9740f0830b1616 0x206c009838b0712) (w 0xa4437836711a6 0xfc447388e10b5a 0x84c051885701be 0x4b406980d70dbe)) (q (w 0x93c06c81b08147 0x2f605188a7017a 0x229a06bc6df0b75 0x2cec2d340d98362) (w 0x361c0de848f07a6 0x36c37d86fd0e42 0x5ac0b7814b0112 0xbd40ed80a918fe))) (q (q (w 0x234c40d80bf05e2 0x4b415680a3114e 0x2fda06fc8b70212 0x39e02987e102e2) (w 0x39c4b683af00d1 0x215c014810f05ee 0x2fc00280d901be 0x1605e812d0146)) (q (w 0xa44378e831b35 0x1faa06cc005017a 0x378476e83ad0972 0x37e42b87cd01f2) (w 0xbdc52381770f51 0x37c45880e3190a 0x229c06980bf01b2 0x137c05e812d0146)))))))) (q (q (q (q (q (q (q (w 0x2a1442b4005800a 0x34e0888528817b 0x206cc0a90ded 0x2a437d40018152) (w 0x38e05486fc81bf 0x25da073c0a9158d 0x2a43a441318152 0x6c6054871482c3)) (q (w 0x1bd2109c0a90de1 0x2a459f424f8152 0xb2e0548bc48567 0x2f4a16ac0a90fad) (w 0x2a40d743018152 0xd2e054894a835f 0x380a1b4c0a91545 0x2a46ef437b8152))) (q (q (w 0xf2e0548e0a875b 0x399a1f8c0a91d39 0x2a4425441b8152 0x120605489ba88df) (w 0x2bea25cc0a91c75 0x2a461145058152 0x15860548b6a8a17 0x37fa2bcc0a91b01)) (q (w 0x2a400c45fd8152 0x18660548df68033 0x361a316c0a91d3d 0x2a42c246718152) (w 0x19ee0548c148b0b 0x2bca16fc0a905bd 0x2a4184468f8152 0x184605486108613)))) (q (q (q (w 0x2b0a348c0a91825 0x2a438b46958152 0x1b06054872e8d73 0x8ca30dc0a90c35) (w 0x2a419b42338152 0x7a605481e8866f 0x88a2c5c0a90b15 0x2a406542238152)) (q (w 0x26410780528153 0x105452584e10ed6 0x1b3604c876a8197 0x65a36bc02917b9) (w 0x372c5f941978016 0x185601486148de3 0x12120bdc17b03ad 0x59c4e041d78052))) (q (q (w 0x72c1b38053135a 0x1b7c35688e70356 0x2fda242c02910de 0x122c02980770122) (w 0x121428d83c917ce 0x22dc05180290882 0x1dc04a8bf68deb 0x1c0fb80530076)) (q (w 0x73c1f78511093a 0x28c01486f50ed6 0xfa40b882f68077 0x24424583c91722) (w 0xec2428fa30f52 0x28c22088b70052 0x23fc24b82e88077 0x22447d187a90122))))) (q (q (q (q (w 0xec01780f30882 0x2567a187da8077 0x5b40fbcefd0715 0x3424335848685d3) (w 0xbde0e5809912c2 0x24842988765139d 0x6942d385a90aba 0x1234418800f18c2)) (q (w 0x110447f848713fe 0x1c3a1f4c12d0052 0x1b1431a853f129e 0x17a435086730d86) (w 0x178c439883108fe 0x2e44338c390bce 0x98413381ab030a 0x9144e0825d04d6))) (q (q (w 0xa417283e900ee 0xbdc0298203025a 0x318443640b98882 0xbdc02980b90052) (w 0x2e6220812d0b76 0x20c424b84bb0a39 0x26443c580270046 0x6ac0a080df1872)) (q (w 0x1dc4a089c117b6 0x1e843c68047001e 0x14dc1bd40278e72 0xe2c2d385a917b6) (w 0x122c2438947091a 0x26b415482af004e 0x1e843d383671ca6 0xa405c87950f1a)))) (q (q (q (w 0xbdc02985cf0e72 0x9e220812d0b76 0x1bcc04c81330d39 0x110400580030a1e) (w 0x3cc35840b9825a 0x1dc04c813382de 0x986013812d0016 0x9741858c01103d)) (q (w 0x15ec1c583890d1a 0x169c2be89211eea 0x29e4014800300de 0x125c014825509a2) (w 0x121c246846109a2 0x20c4503812d001e 0x98422080270172 0xe2c38640278dbe))) (q (q (w 0xf24329825d0356 0x2f9c4c48c0104b6 0x9c09680290882 0x1a0202cc05900be) (w 0x14c09f80271bca 0x2e6014825500b2 0x26b4130c6df10d9 0x16402980b90052)) (q (w 0x16609f802904aa 0xddc0148de50129 0x24404c8053015e 0xa412a802700ee) (w 0x121c24689fa812b 0x2bc6f280b990da 0x3422133c02904aa 0x386c548820b0546)))))) (q (q (q (q (q (w 0xbde01489890396 0xa8e01487710545 0x6ac138814106b5 0x7e410582a31a12) (w 0x272471542718792 0xbdc138806513be 0x16ec014844117ce 0x38da138c12d0dbe)) (q (w 0x1104138805304ce 0x1b7c0148255004e 0x169a133c059012a 0xec2468de51242) (w 0x4b422089ff090e 0x9c029802904aa 0xc3794271812a 0x140403442f78882))) (q (q (w 0x148c1bbc4d10af6 0x9c417b88ff090e 0x25401384410006 0x9c6133800f00b2) (w 0x1104001837705ed 0x34221bbc00f052a 0xddc11081cb15b6 0x9c411c891111fe)) (q (w 0x95402c809504ce 0x9c09680290882 0x1344357806880b3 0x1d3c0e582f7099e) (w 0x2f9c47f8497005e 0x110400780030132 0x25602c8027025a 0x125c1de83e107b1)))) (q (q (q (w 0x1b8a133c441001e 0x4b40018267005e 0xbdc03b813284cf 0x4ce096800b04ce) (w 0x20d42418cef0bc1 0x24462a426787c6 0x250c787427180ee 0x14c05780b90486)) (q (w 0x5c467a40b9891a 0x177428b86d10172 0x9c424584870792 0x196c3a784f90356) (w 0x125c25d802f09ca 0x16ec1e2803b04ce 0x2c00788310dbe 0x14c09680290882))) (q (q (w 0x9c02c80950266 0x16ec2ec81808077 0xec4ff80910dbe 0x110402c80950266) (w 0x9e013812d0052 0x210a01dc19d03a9 0x2fb202cc38b13c2 0x11044ff800300be)) (q (w 0x1f7a02fc0270132 0x1acc171830b15a2 0x15f41d385070a12 0x125c2bd825506fa) (w 0x19ac44a84d1095a 0x121c47f84610516 0x4b436f800b057e 0x3c02f8bed0416))))) (q (q (q (q (w 0xc22089ff004e 0x311204ac25d0132 0x26422084870176 0x2bac24d8d5e8173) (w 0x169c7bc8f750cc6 0x17b42f789488267 0x242448286610cc6 0xb042d385a909e6)) (q (w 0x99e12e84a102e6 0x99c2ba89fb0e25 0x133c29186af0266 0x25405c857b09a2) (w 0x123447f8be70006 0x27fc09686df090e 0x264220805f004e 0xe4204ac25d001e))) (q (q (w 0x17c243848d09a2 0xe2205cc0990882 0x4f412a870d135e 0x3c61c080f1072e) (w 0xe2c1c482791ddd 0x4ce2ba870d06ce 0x24141568ceb10a9 0x5cc1af85a906ae)) (q (w 0x133c0788133072e 0x148c22f857b005e 0x326c35b80b9052a 0x344c0f681eb033e) (w 0x25468481ab03aa 0x1b7c5f681f90416 0x3c001805f025a 0x2f9c1e488ff0016)))) (q (q (q (w 0x11044ff8487091a 0x210a02fc0270132 0x1f6204ac8571316 0x16205cc855081a) (w 0x4b40aa813f04aa 0x166600825d004e 0x169c7bc8a850171 0x300402c828f0f82)) (q (w 0x9c09f81550dbe 0x110404c8487091a 0xd42bd405980be 0x121c00589a9188a) (w 0x17c220809901e3 0x5dc149413380b2 0x121c246813302ea 0x67e02f80990882))) (q (q (w 0x1db40f5cd131935 0x9c0cf828f1a12 0x67e22086df17ce 0x210a0f5c1eb1a11) (w 0x26ba0f6c3871bba 0x1d940f6830b027a 0x125c076802f09f2 0x50c2f180750356)) (q (w 0x340f5825d0cd6 0x16ec01387c117ce 0x121c23086df025a 0x17c379815b0086) (w 0x1ce40cf800311fe 0x3c04c844100b2 0x10c142876c8087 0x82c11680648087))))))) (q (q (q (q (q (q (w 0x1944ef80b480eb 0x319a05ac09900ea 0x181c60c40ed874e 0x2d412585e31c36) (w 0xc379848700ea 0x110409685bb00be 0x67c04c80590dbe 0x63c28d40758086)) (q (w 0x2d63e081711b8e 0x5f407580b70279 0xdc1c4830b024a 0x148c07680b504aa) (w 0x67c36f84870792 0x2f9c0138d130086 0x2c68482fb0386 0x95c001805f0de6))) (q (q (w 0x264220805900ea 0xde0218133001e 0x143c021c44101e1 0x1abc33e871280b3) (w 0x15ec04a84470e7e 0x23fc2438c451352 0x1643e089ff025a 0x2bc36f80270882)) (q (w 0x5fa02cc03700a6 0x3c22088ff077e 0x21b42dc88ea80bf 0x31743d6407590aa) (w 0x4f418581a51362 0x1d942f48cd50302 0x13443e082f70bc6 0x17c2bd802f09fe)))) (q (q (q (w 0x4b4076817b0b76 0x164243848d08c2 0x14c01384410006 0x16600786df006e) (w 0x23ba02fc9030db5 0x1eb202fc05f1206 0x1a1a02fc05f0d7a 0x7e402f868305b2)) (q (w 0xa54357846300ca 0x27fc268844708c2 0x121c36f803700a6 0x9c096844111fe) (w 0x33202fc4bb001e 0x5cc18582ad18ba 0x371c28b815712de 0x13fc3e084bb0a3a))) (q (q (w 0x3b42f187650bd2 0xd417b8c0702f6 0xc017805f0086 0x121c02c80370016) (w 0x122c1e486df0b76 0x9c096844111fe 0x121c2468391001e 0x298c24340358882)) (q (w 0x10e220857b0afa 0x1b542f483471ca1 0x24547bc8f75151a 0x5c42dd80530b4e) (w 0x1f0417b851d1b8e 0x148c07684fd09a2 0x122c24383c9091a 0xd439c80270882))))) (q (q (q (q (w 0x12ec00786df006e 0x237a01ac12d0086 0x22e421781b50c42 0x8ec01180e30eb2) (w 0x175c46f4043830a 0x5b406180431382 0x28aa021cdf902de 0x1660488271034e)) (q (w 0x18d42f484490085 0x19cc33a83c9052a 0x16423084bf140e 0x16ec61e8df904ba) (w 0x159423484d10dbe 0x9c023800f0006 0xd403b803700a6 0x14a2021c441025a))) (q (q (w 0x97402c8b5b154e 0x1b7c2bd83991bf2 0x9c220800f0086 0xd403b803700a6) (w 0x17e23f82368087 0x15f4359812f1a7d 0x3b458a857b092e 0x199431a800f097e)) (q (w 0xc12e805f0906 0x1dc6fc80590882 0xd436f8043025a 0x196013803700a6) (w 0x1b440b289151a7d 0x19432d857709fe 0x154005866519b2 0x3c25f80ed129a)))) (q (q (q (w 0x16402f8483091a 0x1f040968df904ba 0xdc0298077004e 0xc01a80430dbe) (w 0x21644e640658882 0x144c1a38292812b 0x1b204ac0950c1e 0x5940b98dc7144a)) (q (w 0x196c2bb84ff012a 0x1f0409686df0976 0x66413583710722 0x1234032866f0bd2) (w 0x2c54241894d01da 0x97402c805f097e 0x2c00780031bf2 0x1dc01b80530882))) (q (q (w 0x1b7c01a80550122 0x1560138043025a 0x19cc12e874d04f5 0x10c3e0809100ee) (w 0xdc02a8c2f08fe 0x1b7c2dd80270006 0x6a02cc035025a 0x1e4c42b88550946)) (q (w 0x24403b80530e9a 0x188435c812e8037 0x21546e4885b01ce 0x18d43a687f5109e) (w 0x15400d895b00b2 0x11c36f812d0b76 0xd403b803700a6 0x6e01380430f82)))))) (q (q (q (q (q (w 0x380451384070f4d 0x4b401ac05302da 0x1b7c00d813f004e 0x4fc4864043806e) (w 0x1b7c013801b02aa 0x21b2013c03700a6 0x1f2c4f0836502ee 0x9c07c84070fd2)) (q (w 0x4fc021812d02d6 0x1b7c01b805302aa 0x87457e401b8036 0xe241c68491059a) (w 0x9e48a86c70d92 0x1e0201bcc5908ed 0x72c61b404385c2 0xfec2288c4280ab))) (q (q (w 0x1694024802100b3 0x14644ae8a851756 0x19fc178405f81fa 0xe52032c3150d8e) (w 0x10ac03e406d829e 0xd5c027835880fb 0x25620a88308123 0x1efa057c20310d9)) (q (w 0x1be205ac8ab0632 0x6ac12440b78426 0x14c24585e700ee 0x24bc40640c399e2) (w 0x14dc2998428819b 0xf5426183b10a7a 0xec4e340eb87a6 0xf4c23c403b842a)))) (q (q (q (w 0x1b242f4896681db 0x215a078c3190b76 0x10146584125855a 0xe2c1c38b45058e) (w 0x17fc3b487dc8267 0x11c461441439a2a 0x5ee23781e882b7 0x15c402684c914a1)) (q (w 0x5f640188f9149a 0x38a0bfc49f03d1 0x5bc0b580890292 0x1fd44278691029a) (w 0x11342d3418f8156 0x84a0ccc48f08ea 0x5bc0b580890292 0x14a0cfc0ab029a))) (q (q (w 0x69e12e8bdb0ac6 0x14a0e1c0f501bd 0x84c0f441ed930e 0x11cc23a802107fa) (w 0x52605581490ad6 0x224086c24f0219 0x8b6055892f1216 0x11bc2f885410261)) (q (w 0x350c02942378156 0x73e0e78c348477 0x1a1410985c50df1 0x61c15681fb0402) (w 0x47c094424b9742 0xf9c14a411f882a 0x186778806084cf 0x1482138c9c700a5))))) (q (q (q (q (w 0x7c612c825b03e2 0x96e26f81530af5 0x342213dc5310251 0xa2e0ad81cb0506) (w 0x14a09cc62f0271 0x1bfc0b04293812e 0x1b6414d86ac857f 0xa6e08b8b390676)) (q (w 0xb2a16cc29100a5 0x1e8c5ea849109ea 0x299452f8e250726 0xb2e78383670b06) (w 0x142a01bc0371689 0x111c29742e184da 0xfbc25442e38a5a 0x3d0217bc0031c46))) (q (q (w 0x114c31684ed161a 0x297c53286e90802 0x230c7988127119e 0x1a7c35d850f025a) (w 0x15c217dc34712e2 0x65c3f4436596c2 0x3cc0888a490f0a 0x1a1c25d852914de)) (q (w 0x25c434f82fb055a 0xa442a8555068e 0x1c9c74682088223 0xdb423780df0df2) (w 0x37444f0833f0096 0x3d0c0a0810501fe 0x205c7a082ad1492 0x23ac0148855119e)))) (q (q (q (w 0x1d5421941118222 0x39b47a042fb81b2 0x16940968f30867f 0x53c208436d8222) (w 0x14c409688c31e62 0x8da088c11106da 0x5aa1b6c90b0c96 0x169c2c08149046e)) (q (w 0x22945a284930a8a 0x52647388cf102e 0x215408889011169 0xcfa088c8c30052) (w 0x8de0148855055a 0x19c428d83fb0b51 0x4b219fc58d0796 0x271a088c111046e))) (q (q (w 0x8de0018ced13ca 0x5841bbc0890601 0x2294224816f02d6 0x1e14629801b052a) (w 0x333c26889cb023a 0x3e444688cf102e 0x94a1bec7cb10aa 0x2c129c16f00ee)) (q (w 0x151c2a180f906fa 0xa442a812d055a 0x1f2c2a488eb046e 0xdf629881110d4a) (w 0xa3c3b28b5103d5 0x166c2968b4511ce 0x22941be888d199e 0xa4001811d0036))))))))) (q (q (q (q (q (q (q (q (w 0x4b20f5c1110016 0x237c2ff82c303c6 0xdf45a28d1711ce 0x3e40f1c8b5114a) (w 0xa408887cb10aa 0x2ff20f5c01b03d6 0x4b4684813501e2 0x4d60018029051e)) (q (w 0x215409a8b4511cd 0x22941be81110f96 0x4d601488eb0036 0x2d4444a41eb83d6) (w 0x2d14473828f0ade 0x22341a4812d0b76 0x2c001837d0052 0x4d40f5801b114a))) (q (q (w 0x4d400d81e28007 0x1f2c00188b501fa 0xe01488550222 0xc09ac2ad04a5) (w 0x4443e588b501fa 0x3f6096802910aa 0xa34473893d0f4d 0x13ec3f441e3851e)) (q (w 0x16a452d84a303d7 0x149a161c37d11ce 0x8dc268803b08fe 0x19bc33986cf08c2) (w 0xae40eb8b2700b6 0x1d6c14785bb0052 0x296c0f541d7825a 0xb0c0eb88a519f2)))) (q (q (q (w 0x3f4001837d111a 0x290c23d88e68007 0x23ac18c88df03c6 0xa442a81110f96) (w 0x4b4078837d0006 0x1f2c00188eb06fa 0xe01488550222 0x230a02fc05f14cd)) (q (w 0x2152078c00314be 0x4443e580290756 0x19bc5c98b2681fb 0x36bc0f7840b0efe) (w 0x230c014828f197e 0x67c0f441d791d6 0x229424986910b4e 0x151c46188cf102e))) (q (q (w 0x1f2c2a481d711ce 0x3c429881110d4a 0x2d4c0ea419f8006 0x7560148ced17fa) (w 0x9641468e610f4d 0x67c09480fd03aa 0x152447581d711ce 0x1f2c07885310d4a)) (q (w 0xe00188c30222 0xfac0fe83ab08b1 0x1f2c0148855111a 0x38a43e540f18222) (w 0xa446188550222 0xc2c1e4858e81fb 0x3cc01782f30a4e 0x137c1f68784833f))))) (q (q (q (q (w 0x67c00d85290a5a 0x29cc12d8784833f 0x169424687e90afa 0xd2421a85a914b6) (w 0x6d4446819f0a62 0xc02980f111be 0x3f400d802910aa 0x233c40b805e81e3)) (q (w 0xa445a87cb10aa 0x17e08880f10d4a 0x1f2c014833510a9 0x14c02f88a50222) (w 0x5d40cd405f8006 0x3e43f4800300a6 0x4443e5802910aa 0x23ac2a48a5a8007))) (q (q (w 0x4443e5800300be 0x7c0108cea8007 0x13c028862281e3 0x3f60f08c70809f) (w 0x44608085150565 0x23020cdc28500a5 0x62054c80b0152 0x36c0b740198092)) (q (w 0x67e1b18cb481b7 0x5b2032c0650a31 0x114427b404f809e 0x16941fd80210092) (w 0x16a428d816b02de 0x7564d3880b117a 0x16a444f880300b1 0x12401080db0b4a)))) (q (q (q (w 0x8628c816b02de 0x5ac0b78b7d0031 0x202c45e8865109a 0x1661b38b888033) (w 0x146a0ebca7700a5 0x1d040f441e38042 0x16a450b83fb064a 0x1d7409841e98b4a)) (q (w 0x1624248871f03d7 0x7be2d285a91676 0xa060148281076d 0x3b2142cab700a5) (w 0x19a4042816d00a2 0x41c59d849116aa 0xf4c68b85a50b52 0xb0e06f87208573))) (q (q (w 0x2fbc0b64319837a 0x11aa192cf0719ee 0x52c0b44335870a 0x6f438e824f010a) (w 0xab460882f5062e 0x212467c879282d3 0xc5e2f486c8837b 0xb521bec0050ed5)) (q (w 0x2abc53e8493089a 0x40408380e28723 0x7a42ca8f070ce2 0x1fd415c884883d3) (w 0xe66084884f0212 0xe9e4518b4511c1 0x78a1d5c5cd0571 0x170409841e38732)))))) (q (q (q (q (q (w 0x16b404485d30426 0x2cec5c8842b18f6 0xf4c55784930722 0x343a1ccc5cd14fa) (w 0x7e40d588691366 0xede612879e8763 0x2d721e2c0df17b5 0x3a141eacb09066a)) (q (w 0x61c0c2824887b3 0x7a42d8892e8493 0xf86261834d173e 0xd341f081090b29) (w 0xf863e084c30f66 0x35ea1f4c1730fb1 0x16143ec43ef950a 0x424781884f0fea))) (q (q (w 0xfee6dd883102d6 0x1312200c1f11851 0x10a6461841186ce 0x1f6442a840d10ad) (w 0x6f64b781bc8857 0x93429c802114cd 0x20c40de81090e9a 0x215420888568043)) (q (w 0x6f6421884f0fea 0x110653e8ae71155 0x19c2223ce750fc5 0x97c064444d8222) (w 0x114e58482030193 0x117e2d980e30edd 0x236a231c1bb17ad 0x56c200446b9e02)))) (q (q (q (w 0x1614426415b8396 0x100642787f50fb2 0x11b62d3846d0ae5 0x11c603b8bf50499) (w 0x5b4079807702b5 0x11d60a7847382d6 0x23ac2f8846f0bf5 0x11ee05588db10b6)) (q (w 0x120e0b6858308d9 0x14a0bcc53102f1 0x1eac0df44859d56 0x58438e85f90d46) (w 0x8c071824f0eee 0x24b4109424f84ca 0x213c42a8131084e 0x53c24140ab8156))) (q (q (w 0x21341bd81a6884f 0x2d5c70681bb0616 0x2c241b383890ca2 0x202c45e88651192) (w 0x11c455341a7884e 0x2782238c1cb1562 0x21cc42d848386ce 0x126e0798ab0892f)) (q (w 0x242a24ec74f0c29 0x1f0a24dc3670936 0x2872250c8c917a2 0x30a4336819101e6) (w 0x21fc71787371b3a 0x11f41b384a10396 0x1dc123447d8396 0x33dc1a68ee8848f))))) (q (q (q (q (w 0x20c42618cf30202 0x1dc0418087082a 0x53c485892f01e6 0x11cc1ca80528953) (w 0xe560d388611412 0x184c23a84a900a5 0x20c21cac395034e 0xe546d7427b84f6)) (q (w 0x22ac2dc8848872b 0x91c49744ad90c2 0x12b4123c3e11216 0xe560d385cf072a) (w 0x12fe77d849b00a5 0xac6158841b0e65 0x3ba262c18d1871 0xac2077c633095e))) (q (q (w 0x2182264c2c5018a 0x34d41c444cf897e 0x69c4308367099e 0x2642528988899f) (w 0x342415b8190894b 0xe1c079825d12da 0x64a0c8c1cb026e 0x12961828cf1094a)) (q (w 0x13961f58b1f0911 0x11842698aef1495 0xe54267814f09ca 0x134e7858830872b) (w 0x33c40774395872a 0xe921d4c3a90746 0xe562678395163e 0x12240d580771381)))) (q (q (q (w 0x11f46d744cf8bce 0x153c0508a5288fb 0xfac250811f05a2 0x1baa050c87f0252) (w 0x1a841b389eb0c6a 0x123448a44a19192 0x28441888c90942 0x8c0b740a186ce)) (q (w 0x139620d84b90943 0xaa45ed8bd7059e 0x394c58489ad055e 0x14c05088c30406) (w 0xd9c45e880b08fa 0xfac19984a48143 0xc1418581908667 0x284058887f02b2))) (q (q (w 0x114c0294191913a 0x28405888c30322 0x227445e82e506ce 0x2861ca8865034e) (w 0x4a440a8531062d 0x69e2dc884c8323 0xe5443288c90142 0x53c23a823a8143)) (q (w 0xc5e23980528477 0xe5610184311259 0x127218bcd43062d 0x14c41881170396) (w 0x2d142b489151966 0x227446488c50926 0x1b423a805288a7 0x229c47c84dc80db))))))) (q (q (q (q (q (q (w 0x284036845288eb 0x114e23786f880db 0xdb61b685450be1 0x5b473e807902f5) (w 0x2a1c2a281710f36 0x278441d82f10f7e 0x212469a82ad174e 0x229c44f88031156)) (q (w 0x284036814f084e 0x32cc562893882f7 0x27545a2831504f2 0x227446488c5109a) (w 0x1b6050806d02f6 0x23140bdc87f00b1 0x9e4251894488fb 0x10540f48830893b))) (q (q (w 0x14c07980770106 0x173c497890b08e6 0x208c0f4c14f08d2 0x234c0f444a591b6) (w 0x62465a44f59036 0xd8c3d98cc70406 0x105413684a9063a 0x3cc02989331bca)) (q (w 0x24bc485847300ee 0x53c17284690b9e 0x1b405084a509ea 0x1294050847c894b) (w 0x11a42e78246894b 0x20ea123c4a500da 0x21341da831504f6 0x91c13dc8c9118a)))) (q (q (q (w 0x1b6252806d0142 0x242c18b836d1085 0x219443387f910c2 0x1dc08f42478f1e) (w 0x173c1f084a5925e 0x210c5d387b908d2 0x219443387f903d2 0x1b443982470f1e)) (q (w 0x215c1b6890a80db 0x234c40d88a7062e 0x2846d988ef118a 0x124c099866286db) (w 0x56e0ad80528267 0x106a254c23b1155 0x65470b874b072a 0x20c18e832106c6))) (q (q (w 0x14c4998de504da 0x282449784731e0e 0x12a411d889f1006 0x203211dc2e50b9e) (w 0x1a5c08b879f0516 0x10e441880531732 0x24542b485311966 0x260c464889d168a)) (q (w 0x2c423d423b8476 0xdfc0a4428b9046 0x14a455684bb0156 0x383448a88310162) (w 0x29f429884f30516 0x53c2498b451e0e 0x242c079892f0112 0x284036836d0476))))) (q (q (q (q (w 0x2294216867a8157 0x7405880ff1626 0x24bc4858f07107e 0x15142a08803113e) (w 0x165c69a83b51076 0x2ac50488ab1092 0x284036836d0476 0x2ac0d388c88157)) (q (w 0xdb403680a10476 0x17042e1865e8157 0x28425f847c8293 0x104c005811c834f) (w 0x25c17b8415023e 0x47e03680b08017 0x32a11dc96f1075 0x242c4d280f30136))) (q (q (w 0x14c09483eb0016 0x2f4418400b841e 0x2ac03680a10016 0x2e0a7811f034e) (w 0x1dc07981090129 0x216c036c92f1216 0x20ec2528bc0812b 0x15e205ec1290a62)) (q (w 0x127c08081611592 0x24544858f070afe 0x213c3fa88551de6 0x53c18a831d0642) (w 0x32c480823a8197 0x2c04a80bd1062 0x2e08f81a70156 0x9ea04ac09b0d99)))) (q (q (q (w 0x28405581a70016 0x2c12388728017 0x1dc57784148137 0x5fc77940ab925e) (w 0x4041098867034a 0x24bc48580870106 0x1fe402b80ab1062 0x2c437878f10ca)) (q (w 0x210a050c09b0142 0x219404d80a100da 0x16342d3400b8016 0x1584347406d891e) (w 0x26e036831b0dfe 0x1a3a050c31b1199 0x2845ae40ab8b16 0x2861b380f701be))) (q (q (w 0x2f6154809b064d 0x200c25c84631611 0x32e0458087113e 0x6ec56884550dd5) (w 0x99412f83670d42 0x47e065824903ee 0x1c9a0bfc46f0c35 0x16a20d3c20901be)) (q (w 0x1254010817982f2 0x47e08f8d428043 0x2db2107c0e30795 0x5840b580c70d46) (w 0x1be437f84b90426 0x127c043808306c6 0x379418e83210932 0x91e499856905c2)))))) (q (q (q (q (q (w 0x184213dc4930ad1 0xc5435f884f0fea 0xd8413b84468517 0x12e44fe42f786c6) (w 0x97c2358249004e 0x350c174810704ca 0x9e29c808b01b6 0x224180806d0ce1)) (q (w 0xdb60b780db02d6 0x9e29c8b45004d 0x9dc04280890bf9 0xe5630c816f04e6) (w 0xb82099c81d0265 0x3be41bd43b58116 0x16245eb8bdb0eba 0xe245848b57063a))) (q (q (w 0x104e29c8367122a 0x2a032c10900c9 0x2b4469f442d8dbe 0x974185856300a6) (w 0x10b412a838b0712 0x2b4424b44398afa 0x9541c48eb50282 0x270212ac57d0872)) (q (w 0x2b9c45588eb0116 0x20c44b081ab00a6 0x16ec3bc86011322 0x115645988988873) (w 0x216c231c10906d9 0x12b457388db1046 0x16ec3bc84391062 0x154c59c4439885a)))) (q (q (q (w 0x23ba1f3c3e71f06 0xf9c4188ae70882 0x12b453e857487cf 0x11541df843907ce) (w 0x9562be800b04aa 0x1d3a1f3c0230219 0x2841f344398a4a 0x14c0458c7f1382)) (q (w 0xd9c0a5814708e2 0x208c45588eb062e 0xf9e28782e511b6 0x18e4c48063138d) (w 0x111414883c30735 0x544031805d013e 0x72409f84390af6 0x16ec0e7847319e2))) (q (q (w 0x8c16181be813f 0x2504124815183b2 0x31fc4e0814b028e 0x173c08f83170116) (w 0x1284167411f85ca 0x2f5c15780cb0972 0x2c240dd8c8906b6 0x200c452820306ce)) (q (w 0x14a065c11f113e 0x19541f380cb013e 0x27e216800b04aa 0x39c08fc6710d1d) (w 0xdb4036814b02ce 0x208c455831704ab 0x2c041f942af91b6 0x3174029830b19e2))))) (q (q (q (q (w 0x349c2f482af0196 0x16ec32a809f1062 0x32c029409f885a 0x27c1d1889919e2) (w 0x27e21685bb0caa 0x1de43008a9316bd 0x27e21685bb013e 0x7fc39680a70041)) (q (w 0x394c64481e1061a 0xab430c836716ba 0x195446d882310b6 0x27c2168075095a) (w 0x32e24a81788043 0x213c3fa83210e59 0x16e45ae81bb183a 0xecc5a341798d42))) (q (q (w 0x93c3af85c50b7e 0x8c0a581470002 0x27046a182490332 0x32c0bc808b18fe) (w 0x84584850f1c1a 0x15942e784ad00ea 0x10b404f86550016 0x245424a81788047)) (q (w 0x1d40108b09004e 0x27c0118831095a 0x8621685cf0caa 0x22ac477826d0265) (w 0x2702011c0531046 0x9b446988e7049e 0x9240cc814b028e 0xc5c63f8e0d05d2)))) (q (q (q (w 0x229a013c5cf0116 0x27e44f8803048e 0x44c0298023004e 0x8421685bb0b9e) (w 0x216c2b388ee8047 0x12e46a187e2804f 0x4140ec86f90e36 0x384623836306c2)) (q (w 0x12c409289d50ca2 0x229c40d88d310ae 0x17042e18a56824b 0x13cc1458b5c82f3) (w 0x4947068a7d168a 0xab417b42478b9e 0x21242cb8389070e 0x91c44f88031a6a))) (q (q (w 0x8c01385cf024a 0x2ac2010c42d0042 0xda2011c3671b46 0x205c1074125843e) (w 0x5444e0420f919e 0x31fc0a581471282 0xb9411083171916 0x54643087f90b9e)) (q (w 0x1de41df85870fb5 0x217c2be8ae71062 0x5842a0868e848f 0x1f8a127c06d1c1a) (w 0x38743628c4703be 0x3074111824f0e46 0x210c0efc2ad0d42 0x21cc436886102a2)))))))) (q (q (q (q (q (q (w 0x173c21687f910ce 0x268c19340218042 0x14c729825f0552 0x97418581e10ac6) (w 0x20c41b38b0916ba 0x10943c180bf0a56 0x2c00d85bb05ca 0x1e0a145c42d11d6)) (q (w 0xbd454a80f3194a 0x30e430181ab0abe 0xabe42d801b102a 0x17f41b181ff06ad) (w 0x2aac0a5801f0622 0x20c43158a850e9a 0xa2c42d82ad055e 0x2c46d882311d6))) (q (q (w 0x6fa145c42d0b76 0x21c20d83ad0e42 0x30e4295818c837f 0xe2a157c4250036) (w 0x4920dfc2e9037e 0x162436186eb0806 0x11441b386a11612 0x4fc2ce857a824b)) (q (w 0x33c423981d10792 0x3c5416741d18036 0x80c190831d037e 0x6fc0c48c88837f) (w 0x2e4428d810716ba 0x14c26782030792 0x12342be812503a2 0x14e448a8ae708d6)))) (q (q (q (w 0xa2c17286550b9e 0x841d482af1062 0x496005842d0b76 0x4a404983150321) (w 0x1a8470a8418837f 0x2454573853900ca 0x6fc41886550b9e 0x10b414581250b76)) (q (w 0x1f141be41258042 0x2c00d84250226 0x10b42dd8021024a 0x13ac16f8b088227) (w 0x18cc29c846b0ab6 0x14a0dfc915091a 0x6fc03b809705c2 0x8ec24e831d0f26))) (q (q (w 0x11ac03287f510ae 0x20c408980270a72 0x16ec0058125014a 0x2a7a013c021085a) (w 0x1b0a032c1cb0cda 0x2484350815309aa 0x133c1e485170976 0x14e424685a5048e)) (q (w 0xabc3fd8831122a 0x6c2dd8221084a 0x2d32089c86d10be 0x26bc2d482d1091a) (w 0x49609481910a62 0x1d34246851f1c41 0x49441881a50a72 0x8421685bb0016))))) (q (q (q (q (w 0x9c421887310be 0x2c0108113024b 0x44e013842d10e6 0x19a4041814b02d9) (w 0xf2428d8517020e 0x123424f8499099e 0x14e443387f9034a 0x21bc2dd822110e6)) (q (w 0x294418812510da 0x16ec01080270226 0x2e005812d085a 0x206a010c10502dd) (w 0x5aa013c1851bb6 0x38a052c16f06ee 0x44e052810501fe 0x208c45583b511dd))) (q (q (w 0x12e45eb412591b6 0x5b40fb82490323 0x6fe74287e0834b 0x156a0e8ce8506f9) (w 0x7e412841f7812e 0x9ec6d9422180a6 0x350c04f423b9412 0x22f437c409f8476)) (q (w 0x5b211dc14f0972 0x11bc25c8247810a 0x4141c483610df2 0xe5419a827304ee) (w 0x20c421d885b0c32 0x22ac092839100a6 0x23bc472882311b6 0x27e04f8052824b)))) (q (q (q (w 0x1baa128c14f0595 0x53c1c9427b8782 0x1b7c145c8c91d6e 0x151428242c386ce) (w 0x160c5328a5f0a82 0x87c405864485a3 0x1bac71283210b1a 0x2c245ae81bb16ae)) (q (w 0x1be217bc6a106ce 0x1b7c17b43358972 0xb0e32a86130586 0x9740928e3100d1) (w 0x2c242c1805310b6 0x23bc26e8e8507b2 0x2464462406991b6 0x27a092ce251182))) (q (q (w 0x2c037843b0236 0x23141ec884c813f 0x27c442811b917a 0xd9c09285391062) (w 0x1b7c00580690d42 0x1a12034c2c30c26 0x208c46d8c1d017a 0x7fc31f861e813f)) (q (w 0x26c3548326817b 0x27e41188db013e 0x1bfc41880fb067d 0xaa46cd8327024b) (w 0x236c34286ed054a 0xb0e172830b1046 0x15e425c80f70c35 0x1aa419386f90e5a)))))) (q (q (q (w 0x38c43c180bf0586 0x97441188db0472 0xb3a161c2e503c2 0x52c0a382a9035e) (w 0x14c78789ad1ca6 0xbde475882311b6 0x27c455801b0585 0xd9c1c481e105ca)) (q (w 0x5fc396409f9612 0x125c186814b0df2 0xbdc11c809f10b6 0xa2c1c481e1017a) (w 0x239447585ad1612 0xd9c32a88db1046 0x9ea04fc00b00d2 0xe242c6831d0642))) (q (w 0x205c1b38b0916ae 0x7240ee8bf282ff 0x51c0c480b683bb 0x14c4d68e530296) (w 0x170c10f817f03ba 0xc7419086eb0c6a 0x5c584838904ba 0x7761b3865500de))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1805962143481282566),(1,15705055338),(2,131956093378672),(3,136903090692231),(5,16644890816),(6,98967590600843),(8,98967590600851),(10,657604719695413264),(12,539799892283066741513970196502),(13,14698537099),(16,3691102215),(17,1040432130981109789),(19,1080899647851282467),(20,1581239),(22,1121515066619011186),(23,14161666199),(26,8633895977295427821594),(27,7932775553766989094926),(29,579425458335588876613177131142),(31,117112015798416),(32,7896138809285666750528),(33,134704335593587),(39,58830448869387),(41,1425454),(42,9187564043223428407471),(43,127005874454574),(44,1040438178832326721),(45,1941675),(47,136904902713450),(48,119856431775760),(49,70730683757549201948721294),(50,571986937841323070591821987955),(51,819698567253196847),(52,1117021913089990721),(53,119856968687696),(54,647245),(55,126456119214201),(56,72845898136035275971076235),(58,1117021363334725738),(62,58830449401867),(72,4026941451),(73,119309226369078),(74,8855369496720516964464),(77,247611886540346902858967564313),(79,9150670533631304163393),(80,247607654635791871765381267466),(81,1080984320984899696),(82,224855429758998),(84,69521277921717156292714518),(85,8275470730176827604649721171361798),(86,13623844890),(87,1053947870216314923),(88,1925234),(89,72845455409661261185933454),(90,9150512885651294593079),(91,247603725516224686323537100806),(92,1053942378832732214),(94,7181451309),(96,7248511041),(97,69823804943422338385764394),(100,282280554500904043656354586666),(101,14429052945),(102,981864992377716750),(104,14631010326),(105,972895731106128019),(106,981884784526180375),(107,15235506291),(108,1787947744971800582),(109,48384350740502),(111,1823976541990764550),(112,35737886449686),(113,1841990940500246534),(115,1842020078632157194),(116,73752592536779443454320793),(117,284757342565251230070105980934),(118,463918595677175822),(119,132505044279470),(120,517972787932028935),(126,31339235852329),(129,47832447107091),(134,212942008510136900825406062598),(136,123615948967898106762117143),(137,1842015681995096074),(138,62129588011025),(141,72543592777012249061179457),(143,1837523629387669580),(144,98968060395688),(145,9187460451637516640371),(146,529868563390961732468733132825),(148,127008090284239),(150,1794162),(151,66528171884636),(152,1747451636638908488),(153,36271944012010130663407650),(154,8633864432304880279574),(155,788221198617477142),(156,9187514493733734596722),(157,8006751720835441393832),(161,9187564043223495475315),(162,9187564043225642967215),(164,7584129072),(166,1841990940970115082),(168,69823067006094944662020160),(171,4381495708741934918596408827347078),(172,8892371076209278574706),(173,1040432129304018990),(174,136903693926465),(175,1080977172481114166),(176,1837523629186318408),(177,119856431489046),(180,20106906165914918848272833110343827462),(188,7584129103),(189,8523377647385477595201),(190,36225641346275558708252070395592695814),(191,8633621225830173458497),(193,80273610948643),(198,873790146729820294),(199,819705165262536729),(200,247607654820326878592253517830),(201,124804368777350),(202,14905419600110310195234),(203,106113409409163),(204,5302231054),(205,132503030833198),(207,138851822372197874692804943452522389258274),(208,508963386433069073),(210,3689641577308145958918),(211,262457192598933338477446643718),(212,810744151738220686),(215,255045873156951779398740230154),(216,1769969634775760968),(221,8120705077),(222,72544183117895438619787318),(223,1080977164629041167),(225,14942015835837506338822),(226,1080969473349582912),(227,9187564034427402395801),(228,100617059360889),(230,1040455773166362759),(231,1040455773166428295),(232,8855423519574274351151),(233,1035923583082487942),(234,981847946591658006),(235,8855301942176350552198),(238,614091105900292552781542096961),(239,299616250072438601031080140834),(241,7600878276729348227159),(243,616566985978696676300192800902),(244,69823103859013311032680482),(245,1526775254897754184),(246,1044962120432017454),(247,34458075613204024203534406),(248,833264898855452814),(249,4243021383720856068143),(250,75263639126312641648279686),(251,69823546711526053099462801),(254,9187518998432672481474),(258,9187564043225576104130),(260,10994736874783114616842),(263,70726071576073782117351430),(265,1751918947952836614),(266,128654404575370),(272,792724803412148267),(273,3948053621976506687522),(274,119859652853782),(275,129205501689878),(276,118757322833991),(277,2434171436923296868805242958258210),(278,27506235592027551425560594),(279,1121528813870252205),(280,136354072559704),(281,4169446100797760069666),(282,927841588460568591),(283,1053961074490335367),(285,65888375828561331933634566),(291,5301813259),(292,3154403342),(293,19108768100696337102432719334520471558),(294,1117005966950203407),(295,224308493058127),(296,6107553857),(297,8633864432300853706774),(298,450407796794736667),(301,8117553798961654112403),(304,120409409011776),(307,8523364152535621886146),(311,391846706444427291),(312,1053933581800390702),(320,1058472369222705325),(321,810745251450986635),(322,1121528812326428718),(323,117270232225656509930209318),(324,75264524655616365983866994),(329,113809185431598),(330,116561924391106),(332,864774697446400064),(333,616566683083258069028239982707),(334,1121528812259319953),(336,1085496716705276043),(337,72542301482442081034174579),(343,69823804997472681343860919),(344,282266651374322593258453221391),(345,123615616890470482393096210),(346,100617462112370),(347,100617327632498),(348,34760417793608120028225570),(349,4362526745),(350,136903627563161),(351,247613398103517349159771635746),(357,50033081196570),(359,2170465435245549053231000375803922),(360,4464634544974251982939),(361,282280555275775397087943393303),(362,2332739578841431260239334828769314),(363,2373296965571504171608923126775818),(364,132503030603822),(365,968386083359498375),(367,279804675123404139547209375778),(368,4169414556358378012686),(369,968387732626915470),(372,35737349513230),(373,968387731083411591),(380,75264487744095128357601395),(381,262470491963684835303855570950),(383,75264524655613069059784898),(384,224852409802758),(386,1053956124540526727),(388,450395700019347473),(395,127005874577434),(396,252553672137058329290067755014),(402,2332739575214543080373316076322822),(405,69520318695538267999698986),(406,1085481322602963049),(408,120408805597319),(409,579425761895389517356614410354),(410,30225064149929771279802374),(411,247606143773710304001529036806),(414,70730646814520904912887872),(415,1837523629790388246),(417,869296444452053046),(418,1085497266461483153),(420,1121515618656944322),(421,299613227610234533879222730786),(422,7718191139),(434,7969961764346052952087),(438,450407796794736662),(440,579425458704555252495883436079),(441,1012669108237898805615666724898),(442,9150454352606544199696),(444,869294793371861020),(445,222657816272968),(446,1080984316354281584),(447,58829979664463),(451,4362534960),(455,1121523864993980569),(456,284760365101215240372890492962),(457,517964540789882906),(458,34155844108748124477210646),(460,4665238969204874673735353804382280),(461,8892393609601316421777),(462,927847080649941018),(463,534855082268629758326092873778),(464,7600932336969656090639),(466,13893132430),(467,1080990368231374936),(469,69517477842903873849319503),(470,16616587303057544092882480982233595910),(471,1121496924475826326),(472,72844274655902706757886055),(474,4169414564056167473186),(475,981863891188006977),(476,463901001343385614),(479,995415927595483293),(482,2028401908288117789427740214116358),(483,1121515617918664857),(485,224307083714632),(490,4243228573493642059822),(491,1080983764853071919),(492,4243260101991917428791),(493,584378731421040985658298343599),(494,968387729405624455),(495,1080977165501603887),(496,65894353195179198655455310),(498,63228026216522),(500,869294793908731932),(503,70730204155713530599497754),(504,8275485592711739642850351551971338),(506,1035941177416278150),(507,8486466158589753508040),(508,8080493645739030790198),(509,119861130215580),(512,119858982518838),(515,517972784711065626),(517,9187564043225575850098),(518,7584178205),(519,6107439154),(520,36271980955053269495324706),(521,299615947582675229998559125538),(522,1040449725315334286),(523,8892123369431062618246),(525,1823983689890152463),(526,968374536943755379),(528,128100017422374),(529,7584047169),(531,745551),(532,4746623625383600260052933352628258),(533,1080992565644460086),(534,136355214319808),(535,12175256455500821782538),(536,12175328513094859710474),(537,12175328519691929477130),(540,7933050320630171615347),(541,74962256289208513494114419),(543,1035947767908278319),(547,16949685325883951595234815622439567394),(550,247614909666656280710423527447),(553,247604632505755320172889169930),(555,508954591950462990),(556,113813212414094),(559,34458297014635613919461382),(560,1085484072456282306),(561,450407796794908706),(562,1810649),(563,810744701695393960),(565,16643825752),(566,414381198798962703),(567,1751930493898776586),(570,1080983771161411649),(576,30225174861921610354475014),(577,63226281123866),(578,11677687887),(589,1040432130981322817),(597,1121528814205788361),(601,8855491117547673845839),(602,74962256307231153776885810),(603,1035934027704221720),(604,213857293524998),(606,9187564043223227007144),(608,72846451475293346767110286),(610,571996610391686217032166097030),(612,282268767068293895154347204623),(613,12470404365078758055954),(614,1085463728873414795),(617,1753179),(619,120410819158130),(621,117112149532786),(622,7584055361),(624,118211661160562),(625,1085484072456175761),(626,122418091014561175215235090),(627,579425459663930101848791842866),(628,9187347845152077373612),(645,3689641575109122867214),(655,8523328116590300037175),(656,98967926169768),(657,954878033860771985),(666,8633900484195738050732),(684,8744711567872341065870),(688,1837523629521862681),(694,247614002861602096447494873094),(700,264949393766405242576064167954),(707,8121114653),(709,247614909260620715815583432710),(716,75264524651112766155096154),(720,123616834470152191827386402),(721,9187577483647861055495),(727,194620672491619),(729,194621209395299),(730,129208120270962),(731,1121528812863619241),(733,15705333875),(734,544999333499256905),(739,544759813427500077683198574707),(740,6913040454),(741,75264524556531677361725613),(742,126449676312611),(744,118761685434439),(748,72544072590571531473723507),(749,8523368653384993406999),(751,1085468127255666827),(754,96768768434215),(761,544992186337779753),(762,134704402956403),(763,828762948495548531),(766,2028401909194627655172777406709766),(774,1080992019110232232),(778,945856537129066585),(779,15235178610),(780,3689704634850291875874),(781,213857293484049),(782,2069018729138242771878409905750026),(786,8634044614227690414194),(788,129204830519323),(789,63227757518886),(790,297135835857889432578000748568),(791,136905641074802),(800,7584153677),(802,277331515939561726010775109666),(805,6107553869),(806,100063209275446),(807,100063208980507),(809,8855495627750747005067),(819,75264524664630714949877933),(820,2332724718724998253256490438705158),(822,828762947891388531),(824,1837523629521952844),(827,1058442681200550027),(828,1040451923734741107),(829,193132550029904561722414415878),(837,8855491117546331652156),(839,224307083673679),(841,1121523865061326963),(842,247607654525138433868958998534),(844,119860593033238),(845,14497276099),(846,69519986919880963575038067),(853,118203674746906),(854,824250001341431923),(864,36574175498424140867895330),(869,616564567832022154393968590962),(875,869298643206905910),(878,1121523313761656947),(880,70730646814484620961644594),(883,7315521597),(888,1053939081573400711),(889,8486466158039661658246),(892,14315123789751604543522),(898,1121528813870317752),(900,100609676509210),(904,7248633891),(908,1117012560395640887),(916,556721062227269493118264945847412707393570),(918,2271877479334687806636249575604240),(920,8855202846491604951089),(930,3219787),(934,5838921742),(937,3318099),(941,1121528811319795827),(944,1035908187906162790),(949,1080944184179867760),(950,932341891634405515),(957,8486466157489234174016),(958,981897981350510656),(962,1053922586415644778),(963,15705358563),(967,119859652853787),(968,1058459725644046478),(974,62126769537041),(985,119861129666661),(986,1085496168627699915),(990,100617461899411),(992,14362787926),(994,11677868097),(999,1121523862913581171),(1011,119858981683214),(1014,9187496482082192269426),(1017,986407080079843475),(1019,819735405792378934),(1021,864771402066083904),(1023,62129588469840),(1024,8486488680436113793171),(1026,927821796849270862),(1027,1049465170840576134),(1028,515041091275998237371667669128),(1030,981864992377716826),(1032,544998784414605372),(1044,968391028141899890),(1048,1753174),(1049,9187514494833447780466),(1050,1121523315976560841),(1051,100067437764751),(1056,508963937866752047),(1076,517973337956999210),(1085,14497112150),(1097,1117012560395837527),(1098,72846414743941932758958219),(1104,927840490828922958),(1110,981890831907242000),(1117,4746628607068213612759861215674510),(1145,1819518574713471015),(1148,119860592615502),(1155,972895729294188615),(1157,745494),(1162,8120885328),(1164,544999334170386520),(1165,126458467762203),(1166,70730278001249820706267283),(1175,745486),(1176,463901001410535466),(1177,62126769504303),(1179,113805359767574),(1182,7584022545),(1184,58827093696526),(1188,70726329902555008782991400),(1191,8121057333),(1197,75264524655623515695136942),(1199,1121528814205984944),(1200,1044962122311065775),(1204,1040449725382910154),(1206,1040432131183337622),(1207,1117010367546597430),(1208,1121530462063755417),(1210,2434136759790973803798492227059736),(1212,7932924192900087103622),(1213,14430003350),(1214,1085473625686343855),(1215,968388282987126926),(1217,1080983771161509969),(1218,1035945575462789254),(1220,1040432130981970062),(1222,15503745190),(1225,72846340956976084891861126),(1226,972895731307700371),(1227,118211795427475),(1228,9150670557827942449320),(1231,126454307012635),(1232,819713960415805457),(1237,1040445877024571527),(1238,58827899002906),(1239,1116998272919207993),(1243,8486484158686758821927),(1247,66528238559257),(1248,58827026513934),(1253,1121523865262686420),(1254,1085473625417785500),(1259,8892384600201830457510),(1262,103915594293390),(1264,63225945579546),(1268,517972787932512298),(1272,8633940996796946661425),(1274,62129588371516),(1275,129205501902912),(1284,119860592492571),(1285,113812742193227),(1286,571993285735001815661434486886),(1287,981890832175677464),(1290,8634112159971199967296),(1291,517963990832963654),(1293,124801751007279),(1299,819750799357165583),(1301,8486322008206566809616),(1306,62129588420682),(1307,515043206896254627164032450700),(1308,1121528813870252208),(1309,12175256457150223441930),(1314,8486488679886492393677),(1315,5301813265),(1316,237590),(1317,1040449725517127830),(1318,6107512858),(1319,1121523862846480534),(1322,62129655570505),(1323,62129655578703),(1327,745560),(1329,1712220),(1330,745552),(1332,297137347494716228791800496162),(1333,1121514518809354390),(1340,1777744),(1341,8486475169637500305608),(1342,7584055375),(1345,72845861242548224036495458),(1346,5838921754),(1349,1080977173152145472),(1356,544999334170386519),(1358,136904701403248),(1363,1237006),(1364,1121530461929537689),(1365,47832514355250),(1370,1121528814205984976),(1371,1121528812326477993),(1372,75264524556531677361733805),(1376,544759813907237043329574289551),(1382,8080642292017880490119),(1384,66528171753532),(1386,1450049),(1390,1121528813869301825),(1392,986402681496641678),(1393,7674777839166848057366),(1395,8120926295),(1396,96768432914478),(1404,9187564032778806075537),(1407,1121523865060548665),(1412,532528),(1415,481941788668854319),(1420,14315123811743246549026),(1422,126454307012669),(1423,1171547),(1424,58830449516621),(1427,8486322025807343861928),(1431,1121523315976626377),(1433,1085495067505336465),(1437,51132592922694),(1441,981868287690989591),(1442,7584022607),(1444,108809485518330779562426408),(1447,99740291233318485568880710),(1451,66526628028476),(1454,532536),(1457,134704335314994),(1460,262473513392659557448776220682),(1463,75264192533143952200892568),(1465,62129588469839),(1470,8043645190834743615543),(1473,1085496168560664777),(1474,1121523315238314134),(1475,16710860865),(1480,63227757641747),(1482,1121515066753458342),(1487,119858981683227),(1489,968375087236817043),(1490,1121523865061171353),(1492,1121530462130856089),(1495,576949579437753854169768378502),(1497,1121515068766748853),(1499,932325396946477102),(1501,972895730905047175),(1508,517976086736068650),(1515,117269494144196338226946082),(1516,4362510361),(1517,122105197422654854925770786),(1519,7583932464),(1520,1085463728873414798),(1522,43985767284783),(1524,120408737923126),(1526,8486322025257252274310),(1528,896312544523829383),(1530,1085463728604979342),(1534,1049465169229701254),(1535,702645112874147868),(1540,1121523865061097589),(1541,12212194965348715659298),(1544,63225677144086),(1550,7785504813),(1551,8486470663288824971398),(1552,1121528812863561843),(1554,7583834129),(1557,7158124910807975280774),(1560,1085481321462112365),(1565,109408319979558),(1569,2028471242300489109506482273075206),(1571,63225677144102),(1573,117657945956491),(1581,127008760782983),(1584,4362461201),(1585,1085496166949920910),(1586,1121528813870399654),(1589,1053962165612306475),(1591,63779258589244),(1594,9187559539076192723097),(1595,960671696029278924051814072354),(1597,463918595744325646),(1599,5301985302),(1600,119859653050432),(1601,113260167282715),(1603,62127709175822),(1604,4362485802),(1605,927847080649941007),(1608,56631425966121),(1609,1121528813870227632),(1618,8523382168583599734931),(1623,9187564045425672847533),(1631,1121528814071316649),(1635,58827227914266),(1637,8634112154473641828406),(1642,128102769434758),(1648,8634058125027579117706),(1649,59380809351215),(1650,1121523315976298665),(1653,517972787932479526),(1654,118761685573767),(1656,1040455772025577647),(1660,5906227217),(1664,6752183951195412414550),(1665,616567892931419408538531381442),(1666,96768433111086),(1670,128104850071694),(1671,517972787999858726),(1674,136905372786883),(1678,1080977172481056822),(1679,927841582420713487),(1691,1058442131310518414),(1694,4746653365566915461945481910894726),(1697,5301985306),(1703,1121530463808970936),(1704,7181254691),(1707,1085497266461343889),(1734,544999334170386488),(1742,1040432681274720431),(1743,114363102224523),(1750,1121521114201645228),(1751,15705260147),(1753,131956025983003),(1756,8486430115490425069607),(1757,14631010331),(1758,14631010318),(1763,117659959230487),(1764,1053942371987087403),(1766,810742502202146832),(1768,63225609928730),(1769,16710852673),(1772,1085495067438088337),(1778,62126769537071),(1783,1121523315305357481),(1792,3154329617),(1796,292764215637532713),(1800,828762948831068275),(1806,123617129618052973334986786),(1812,6107357209),(1816,932345739992227975),(1818,70730203750352729691340850),(1824,62129588420650),(1826,1712216),(1827,97309933518862),(1829,13960241230),(1830,32989174489114),(1833,58827899027503),(1840,7584047121),(1846,409629),(1853,113812742193240),(1854,7584055313),(1855,1121528813869506649),(1856,12415672380),(1857,1515585),(1858,7583834159),(1862,544965794837422121),(1864,2029367053930761338907),(1886,932341891634348167),(1887,75264229273503114548084790),(1889,96768164479022),(1890,3288653839),(1895,927847080649941014),(1897,9187527987483609186358),(1902,5301780497),(1903,864774697312247872),(1907,824254950418817166),(1909,463901001410535438),(1913,6174761047),(1917,6107439151),(1921,981902378725490711),(1923,6107537434),(1925,745559),(1936,1080992567254687822),(1940,517967839324987447),(1942,594245071879327059109264850984),(1944,128657491050589),(1953,237582),(1960,1080992560945946667),(1963,113260167282738),(1968,981883686357368922),(1972,136354072559643),(1976,981890832175677456),(1992,927847636646879247),(1997,8043649714780571410522),(2016,745554),(2022,119860592238614)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2400012 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x213c3fa85bd057d 0xc8460e8ccb10a6 0x16342c48315063a 0xd9c5ab838902fe) (w 0x27c35081dd0d42 0x27e00580690caa 0x18dc0bfca550795 0x23bc4fa81dd86e6)) (q (w 0x236c41188e511d6 0x239c40b86c084f7 0x3cb42d685bc8517 0x87c145881111c2) (w 0x2d5c375858d0b12 0x78413d86a10376 0x27c1b38b0916ba 0x187a034c0690016))) (q (q (w 0x5b204fc1ff043e 0x3d434a80df00f2 0x1be4396861b01ee 0x6ee0f0831b032a) (w 0xd6406282a90af1 0x974110421f82d6 0x210c48385d68443 0x1ee40ca8e1d03b6)) (q (w 0x1524418837b0796 0x1b0c29885390a8a 0x16241b7834b0d8a 0x4bc375894f0b1a) (w 0x4be35088670ff2 0x1a8443382d113ed 0x1954309806910e6 0xa2e36f878e84f7)))) (q (q (q (w 0x2eec02984b90739 0x210c037843b002e 0x190c09881611c3a 0x19042a085451062) (w 0x219c3fc8a99025e 0x24642988d8d0bd6 0x1a84005886b10de 0x9ee13d806910e6)) (q (w 0x52c1a88c4315a1 0x1b0c2c4834a857f 0x5ac07986150b4a 0x1bc31e8017057e) (w 0x21ac43387f9025e 0x12ec15486a1183a 0x21ac2de886d067a 0x9ec3708a150d06))) (q (q (w 0x2c03488730d42 0x38608480e080d3 0xa52097c1c9060d 0x1f24414852312fe) (w 0x214c3d280f90f22 0x14a0e4c0f312f6 0xc14029427b85d6 0xb0e034812c857f)) (q (w 0x38a168c0690161 0xbde037824f002e 0x1bc2098e3100a5 0x14a182cb0904ba) (w 0x1bc0978017078a 0xc7419187c3022e 0x22f458483890616 0x52c0a388c91016))))) (q (q (q (q (w 0xd9c3848367029e 0x52c17b406f8016 0x53c45e880b028e 0x45c1828a08822f) (w 0x53c464880b117a 0x1bc41883670e12 0x1aaa037c0690016 0x53c38c41178b06)) (q (w 0x8b4426412f973e 0x314025801d0cf6 0x5b44d68e4d0312 0x26840b5835906b6) (w 0x2d744d78127025e 0xb4403a850f06ce 0x3c2c426412780de 0x20c40978a85045b))) (q (q (w 0xbea037c06f024e 0x31ec23c844b00a2 0x1be161806e824f 0x4be2e285c30dd5) (w 0x24ba137c26f1509 0x15c2168c86108da 0x3c2c2a2854105a6 0x242c4338c810b06)) (q (w 0x21cc03488651e0e 0x1a6161806f0f1e 0x58431c84510cb9 0xa5456a8c9280df) (w 0xb4e56a8a388587 0x29e417bce830e09 0xb4e03482d3091a 0x142a17dc25d070d)))) (q (q (q (w 0x126c24243058492 0x229c43b8058862b 0xc7613b83868637 0x1f1218ac3151189) (w 0x2240b743218936 0xc8e0a58301029a 0xc6c18a832102f5 0x260c156840e82f7)) (q (w 0x120c42b43159a3a 0xc3411d43219b66 0xe2413b8273020a 0x21344f08619072a) (w 0x5e41b38a651016 0xc9c532889c864f 0xb4c0bd83150642 0x10143ff8b4e82f7))) (q (q (w 0x6c63a281b107fa 0xc72128c25108e9 0x22401043158622 0x1aec05884288043) (w 0x231445e880b00d2 0xb4c0bd8251063b 0x9461978ba282f7 0x53c1b385830725)) (q (w 0x2adc57c846685a7 0x37343cc85ca864f 0xbf4365434b956e 0x19d44eb887b12f6) (w 0x20c41a58291064e 0x291c24282fd8512 0x2282193c0b1029e 0xd2e43b8ab70b96)))))) (q (q (q (q (q (w 0x22941a589ad00a5 0xa241b3814f064e 0x2c43c38a630162 0x3c2c2c188311066) (w 0xb4e034817b05a6 0x8e40dd82bd0f85 0xc9e45e880b0caa 0x85c4068ba308cd)) (q (w 0x17dc193841d0cee 0x14b2193c30b04ba 0xe3c2aa8017100e 0x3cc04d87c3021a) (w 0x31fc12f814b028e 0x1e7c19380531a86 0x202c172850f0196 0x2c240f0889d117a))) (q (q (w 0x167c0ae432796ba 0x20c41d582d50a62 0x22f44058613064e 0x36bc44e88c100da) (w 0xb56169817b00d2 0x6be0a58147035d 0x21fc3cf84e305f9 0xc9e053818085fb)) (q (w 0x143c03482bd05fa 0x2ae18080aa85fb 0x22c10180c90489 0xb9441982fd00a6) (w 0x1e1c1b3889d117a 0x5ec16a80b11186 0x442122c2d300d2 0x1b40ae81610b3e)))) (q (q (q (w 0x7bc29885370a66 0x91441880a907a6 0x202c45e889d05aa 0x1a40bd82d31182) (w 0x7be0a7811682bb 0x19c41d383cf142d 0x7408080e302c2 0x24bc783857f009a)) (q (w 0x53c77983e51216 0x20c426187b3069a 0x9160ae817b03de 0xfc41fe82b30149) (w 0x52c0a3809b0a96 0x1c2413b82730ece 0x2c245ae806d0362 0x22f440586bb06ce))) (q (q (w 0x184c2d485a709e6 0x6c640586130722 0x31bc5ae85e915fd 0x230c159c3670ffe) (w 0x23142d485310362 0x9144608983113a 0x6c60ae806902f6 0x29f425942458162)) (q (w 0xd9c4fa42d38b06 0xb4c45288a711f2 0x6a2122c15d048a 0xc720d4cd371dce) (w 0x5760ae81b1048a 0x2d74045830d0349 0x227442683d50042 0xb2c0be41a5917a))))) (q (q (q (q (w 0x24bc0a7801d1e0e 0x57430981a51216 0x2a678180a882fb 0x20c20bec17d0161) (w 0x53c1f781a5822e 0x3fc00c87c28363 0x340c26585310aaa 0x12ec426887f0a1e)) (q (w 0x20c426382d68033 0x1a7c27887630032 0x27c71a86890226 0x186415685ad00fa) (w 0x22f444e884d1186 0x1a40d888c11016 0x18b42f6839e8033 0x2c840798f030212))) (q (q (w 0x3e42d6853109e6 0x16a42d382ad072a 0x227442688c50236 0x230440588bd1306) (w 0x1a435d80190362 0x660be815d02f6 0x3d8203ec1ef09a5 0xb40e3823b042e)) (q (w 0x3934188830d0aaa 0xaec5ae87c30616 0x2274010880b06ce 0xb40548830805b) (w 0xb603e889d109a 0x202c45e84291189 0x5f400c802d00fa 0x5740bd80690d76)))) (q (q (q (w 0x15ea016c6df0033 0xc2c0a1407d8afa 0x27e5848b5d04ba 0x15f453e40a980d2) (w 0x15ec03b80628237 0x1fac0aa83bf02de 0x1dac356802301e6 0x160e58605000a)) (q (w 0x22ea011c49308ed 0x8c03b898900c6 0xf2421c80050236 0x16ec0e5841d19e2) (w 0x73c1be400580d2 0x18e07a80a08047 0x11c15e87cd02de 0x16ec40d88d30046))) (q (q (w 0x14029808b00d2 0x28600c80a9005a 0x14c05084931081 0x2a400c85e9000a) (w 0x18c63f4005805a 0x234c01187cd008e 0xc12011c5bb1036 0x124c13688410b82)) (q (w 0x14c1c7808b0046 0x75a011c5bb12c2 0xe8c007801319e2 0x16ec01180050012) (w 0x2a400c8069005a 0x206c4698254800b 0x8e418831700b2 0x2a7467883b500a5))))))) (q (q (q (q (q (q (w 0x8c1d187fd1106 0x1a4002802d0b76 0x1aa416f40058152 0x1418d40238b12) (w 0x1600c812d0152 0x1334148805b0735 0x29ea016c7a50ec2 0x15dc2d285311842)) (q (w 0x153453d40598afa 0xc9c016406389a2 0x1544610402d80c6 0xb601680688143) (w 0x175c6878025041d 0x1c40068a4f0bd2 0x16a42d2848d0922 0x6ac0e0843d0a62))) (q (q (w 0x51c35689790a5a 0x5bc0b680f30296 0x2022012c6df083a 0x26a038c4e30522) (w 0x2c245ae80bd03c2 0x1e843c687890b5a 0x177c02280710f4e 0x32c01280770742)) (q (w 0xaf402c83f5005a 0xa54400841d0dbe 0x6400280a100c6 0x233c34a402580d2) (w 0x5c0d5810d1382 0x97c124869d0d5a 0x52c0a380f304ca 0x22c6a18c7f05d2)))) (q (q (q (w 0x200401286df00a6 0x6400282e50a1e 0xb6465811e804b 0x33ac20f81ab0b8d) (w 0xb41e980ed024e 0x4fc1808b870afa 0x5b40798101020e 0x17342b2819902de)) (q (w 0xdb40b38708805b 0x1662e688cb06ce 0x172404dc6710571 0xf4c59d8b9101c6) (w 0x2240428b8700b2 0x20c4016c5cd005a 0x140348019004a 0x3b619c85f6804b))) (q (q (w 0x237c2d08a6900dd 0x1f2436f8bd90a8e 0x13cc13b82730536 0xe9c0998a7d0a62) (w 0x1aec465881311c2 0x1744675406f9002 0x29f42d288e70a62 0x7941648f2c81eb)) (q (w 0x162405e8683079a 0x33ac6878b0916ba 0xda08dc8e70b5a 0x6ac07a811b0926) (w 0x307c35686df0976 0x20040cc816f01e6 0x12e43844037883a 0x206c46983671632))))) (q (q (q (q (w 0x12e439540f594fa 0x2f438481e104fa 0x16b41b38b0916ba 0xf2a08dc81b11ce) (w 0x2f642a38b090b42 0xa6c15988170f96 0x124c5a281790a62 0x1b7c07a80cb0236)) (q (w 0x200411c80370112 0x64002802500de 0x3dc34a403780d2 0x99412f88d30f9a) (w 0x31fc12482e904da 0x14c63a808b1a86 0x140128069006e 0x1be22b816e806f))) (q (q (w 0x26a02cc8e100b2 0x1bc083830111a6 0x3d60cc816f02da 0xd9c036812f0135) (w 0x3d4044808501c6 0x173402c83d31722 0x1401280371062 0x16b405e81ba804b)) (q (w 0x22943df8b0916ba 0x227c11c86df057a 0x6ba01bc6551006 0x229472989c10552) (w 0x5b412f86df06ce 0x228c01b805305d2 0x64202cc069113e 0x8f4644835b0552)))) (q (q (q (w 0x16404383671612 0x227c451803700a6 0xc1a01bc0691006 0x39c07987771692) (w 0x12e4143405982de 0x52c02c80f11d8a 0x16b4384830b1922 0x22941b38b0916ba)) (q (w 0x20c432a88030dbe 0x1a400c86bb006e 0x3a0418140379146 0x12ec34482a506a2) (w 0x5bc0b680f3183e 0x1c240a3867a81eb 0x3d40788367184a 0x11c36f88a50b5a))) (q (q (w 0x228c11c841d100a 0x11e40088a71006 0x1a540ca81c302d5 0x20c18f836106c6) (w 0x24cc6f287bf010e 0x11c0298c7505c2 0x200c44f801900d2 0x1022023c037114e)) (q (w 0x19c41e785ed093e 0x9dc2c683cb007a 0x1c045848c2509ba 0x41c07d84b90602) (w 0x227c451816f02da 0x1ca201ec8a71006 0x59c33d833f01e2 0x1c24139814b028e)))))) (q (q (q (q (q (w 0xd9c5848c2509ba 0x200c44f8239007a 0x20c401b88a71146 0xf60028025008e) (w 0xf402981bf05c1 0x227c4018037114e 0x1a3a012c005004a 0x340429880f3014a)) (q (w 0x3c004802d10f6 0x21dc44187fd0026 0x140348019004a 0xbda002c019025a) (w 0x27043d3400f8126 0xb0439640259456 0x2f46488af91d7e 0x1e4c66586931612))) (q (q (w 0x1fd4049885516ba 0x8e432a8853109e 0xde186872c805b 0x2d742d680bd03c2) (w 0x1e843c687a71612 0x233c1ea403d8f4a 0x78410c8036808f 0x2c245ae8c89025e)) (q (w 0x18d4023871106ce 0xab401e82910736 0x8e432a86df005a 0x25ec0fa869a805b) (w 0x28da004c0090026 0x1cc30588070066 0x24c3ec86930a5a 0xd9c2c48b188067)))) (q (q (q (w 0xde46f88cf07e2 0xdc01ec2031911 0xcc156811308de 0x3cc124802509c6) (w 0x22c12e81410296 0x14c0338d4318fe 0x11242b280cb005a 0x18c00482950dbe)) (q (w 0x1a7c4b840258142 0x1a143df830b005b 0x16b415682bb16ba 0x9445288a31092) (w 0x4bc1b640258dbe 0x38a019c10906ce 0x2e440838301048e 0xf4c036836d0ce2))) (q (q (w 0xcc429884f03c6 0x36e411040378b9a 0x2c2464480770356 0x2124156874d0c56) (w 0x2a40128831006e 0x96002801900d2 0x234a01bc2790265 0x292033c6190266)) (q (w 0x472039c62d029a 0x1344294891d02e2 0x2dca054c3bf052a 0x2a41e186930bd2) (w 0x73436f88550172 0x3a1402980d7165e 0x24c42b80370f26 0x6435d88490fea))))) (q (q (q (q (w 0x1400485cf004a 0x51c05b403780d2 0x244188830d0432 0xd9c5ae8c8913c2) (w 0x206c46980670153 0x11a033c2ad0042 0x5e424983b50566 0x62c720881681af)) (q (w 0x14c406b40f1830e 0x1b7c0338b4501e2 0x9401b85cf0d76 0xaca033c0690032) (w 0x1efc186855505be 0x13745848b5d0b12 0x200c45382bb07b2 0x9401b8067113e))) (q (q (w 0x1b4226403780d2 0x1fd40af8d1d06da 0xca033c849109e 0x19ea019c62b030a) (w 0x51c1b3879d003e 0x200c453862b037e 0x1d3454280490066 0x1401b883100ce)) (q (w 0xacc5f44033804a 0xde04988571a3a 0x206c46980a90c31 0xf62033c2ad0042) (w 0x5e45a285310566 0x19e01b80670926 0x772036c37302fd 0x2a626e8b09062a)))) (q (q (q (w 0x227c40188a707b2 0xde01b80671146 0x6403480250066 0x4b400c4025800a) (w 0xc62033c0250067 0x34206bc1db030a 0x29c068c90b1ee2 0x5dc03040f58d32)) (q (w 0x12ec1bf80d50196 0x18607980290a52 0x14c42aa8a5f01a9 0x12ec7e0889c8237) (w 0x17c08d852900c2 0xa407a80f30162 0x20c408480f480c3 0x294127406180c2))) (q (q (w 0x227448588bd1016 0x296030890b1192 0x93c0898301048d 0x109c464880b117a) (w 0x282408b411d820a 0x294030811d113a 0x224c06d889c814b 0x29441881091216)) (q (w 0x5dc3db406180c2 0x5dc11a40a58f26 0x21240c7892f0f6e 0xa4030811d909a) (w 0xd1c0f780d480c3 0x12ec343869f0daa 0x3cc014811b0a52 0x424418811f855a)))))))) (q (q (q (q (q (q (q (w 0x5a207ac06101ea 0x28240a3880b003e 0x242c7e682f51ed2 0x49e156816f02d6) (w 0x227406a80cb1159 0x49c084883103de 0x3d403085cf0052 0x3d6014811c80c3)) (q (w 0x12542ff8b330f25 0xa4424848d1a3a 0x18603080f4823b 0x82412687a103bd) (w 0x36412b8725051a 0x7e410d804b00ee 0x37444f0816d030e 0x3d6029810501fe))) (q (q (w 0x171424886a70261 0xd3434384770972 0x14a429684bb0792 0x1f4c0b987b0824f) (w 0x4c418083ca8263 0x16a42d2846b0922 0x5040cc81270a62 0x3cc2e780f502ce)) (q (w 0x32c15680f9020a 0x9fc0bc823281eb 0x27044a081ad043a 0x1cac30e84331ca6) (w 0xc0425c814b0eb2 0x22c1248d430332 0xab406580f50117 0x4242b285cf0706)))) (q (q (q (w 0x424418810501fe 0x134413340f580c2 0xdd2093c5290a5a 0x6ac0c2825902d2) (w 0x2240a3805305ea 0x5ac63f80770102 0x3d42e782ad02de 0xab40b98f568103)) (q (w 0x22604080f90f7e 0xbc464181730169 0x204156808902d6 0x14a2040c061025a) (w 0xd1c2aa897116c6 0x5d40b987888113 0x3d673687ae816b 0x25c4294804302ad))) (q (q (w 0x2d407a83470aaa 0x1b7c36e85bb039a 0x22c0294043970a 0x173c1c182ad0086) (w 0x20c406580210aca 0x3cc08480ff01f2 0xbd2021c08100c2 0xab4608814701ae)) (q (w 0x5ac63f80850117 0x173c010804302de 0x20c404487be8043 0xab4079810901f2) (w 0x7c7c8808a8087 0x5ac17a80491906 0x84156804302de 0x18409680810b9e))))) (q (q (q (q (w 0xa42c383788043 0x216c42480cb0f26 0x5dc3c940438052 0x20c46e38915092a) (w 0xa442d88490086 0xde411a40438042 0x84021816f1492 0x2dcc76940438052)) (q (w 0x1b7c42a89cb0bd2 0x49c1e185cf0052 0x2060148849108e 0x14540888b3b02c1) (w 0x169c2d485330a6e 0x18407980811062 0x24c3fa884f1092 0x840148043023a))) (q (q (w 0x247422e81648113 0x65c3fb80cf04b6 0x1f641fc86d7077e 0x16ec11b8b2f1492) (w 0x24c6f788470dbe 0x31fc02940b58052 0x21240308081016a 0x8401480430126)) (q (w 0x14ec05240438112 0x10c41880db1dba 0xa401088490112 0x352010c061025a) (w 0x1dc014892f02e6 0x1dc6de80f3082a 0x42441880f3082a 0x64c26240438042)))) (q (q (q (w 0x184018867880c3 0x1054021801b194a 0x42441883eb12f6 0x39ea018c02101e6) (w 0x10e09483eb0a62 0x10c418853903a9 0x5bc0b580771ed2 0x39ea030c0310042)) (q (w 0xfac040c16f00ee 0x22601081290a62 0x29600d86df0269 0x82040c51f0101) (w 0x2d60188061014a 0x106c163873b0651 0x80c4118e5301fa 0x14ec1568c11028e))) (q (q (w 0xc04088310a72 0xe0c0b7816b0dbe 0x18404480210052 0x18605a80530062) (w 0x155403b892f01a9 0x4244188129082a 0x2f7c338408981e6 0x22c18088c5047e)) (q (w 0x18ac185801f0e0a 0x75440585311822 0x10c41887b307c2 0x5bc0b580770092) (w 0x11a42e780290112 0x2832021c0610042 0xe942e781290a9a 0xc40528042816b)))))) (q (q (q (q (q (w 0x1cd419440a58042 0x6140ed82c70426 0x30440a3862b1ca6 0x2940298087055a) (w 0x20c402f80810a76 0x1b7c2dd8835016a 0x5bc0b580770092 0x18435d80430062)) (q (w 0xc601080290706 0xa4021c3e11099 0x5dc03c87928093 0x1a7c36184030cd2) (w 0x145c26c80e50a1a 0x10d41e483e3052a 0x26ac24384890fee 0x1fd4427884700ee))) (q (q (w 0x123400d80290126 0x17c7a183e880bf 0x2454573857d08a2 0x41c2ed804912de) (w 0x4a441884690b9e 0xa442d80210126 0x25bc49b405f8062 0x24c094883100be)) (q (w 0x17e01480310042 0xa42e780b91da5 0x2e9402481730dbe 0x4a423485cf0bb6) (w 0xc4049805f0042 0x14ec49b40498052 0x29243ec81730f6e 0x24c09488310092)))) (q (q (q (w 0xc601080290062 0xc409680290459 0x2c7c42640499062 0x3cc024812d082a) (w 0x12601480310042 0xc4024864f02d5 0x18bc55440498052 0x186018812c80bf)) (q (w 0x8401485390101 0x242c46480490212 0x124418810900c2 0x316c50d8052814b) (w 0x174497880d05d6 0x25a403b84e1083e 0x123420a8a4b0006 0x2042d480f30162))) (q (q (w 0x18402480310052 0x8405281290a62 0x14ec0a78a0e8063 0x4240b58dbb0102) (w 0x12401080291062 0x2240b7405d80c2 0x240fe845900ee 0xa4024806107d6)) (q (w 0x86010803100ba 0x23243e186a1137d 0x1260b98dba8063 0x81202ec90b1099) (w 0x15545d240619a2a 0x215c6e48e40814b 0x88a05ccccb10aa 0x3a440c281b51196))))) (q (q (q (q (w 0x2e4067c2ad080e 0xc01080290406 0x35e46582328173 0x36e13482630901) (w 0x3d602980b90259 0x242c66384c91359 0x2e7c42687f50fce 0x14c05c80030052)) (q (w 0x22f411940b981ea 0x3f60a78db31016 0x36c2e085bf0ba9 0x80c121818901ae) (w 0x41e08b88c481af 0x414176808301ae 0x5ac663816d1062 0x8405c80fd150a))) (q (q (w 0x2e607a80530006 0x1a244fa84bb00f9 0x28d41aa8353083e 0x4fc4298ccb1792) (w 0x215c001812d00fb 0x2fb206bc0290042 0x10aa07ac48b17e2 0x107c07a823502ea)) (q (w 0x332c5e48a3503f2 0x215c42980b90006 0x4b403b80210052 0x2da06bc0d702da) (w 0xe7c06382cd0bde 0x3cc1ac86890d0a 0x162c0b987b6816f 0x5d43c9893d00f2)))) (q (q (q (w 0x1f9c4858f07003a 0x215c3fa884f0802 0x35c063cb9f109a 0x12dc4cf40d78052) (w 0x132a088c02101fb 0x476344868509e2 0xc043b181110b5a 0x53c084810501f2)) (q (w 0x44607882ad028e 0x23cc31d81ff10d1 0x37c04585ad0d0a 0x5bc60882f5003e) (w 0x52c11c80f10222 0x2088c2ad028e 0x13c4265875f0b46 0x1a2434282d70d3e))) (q (q (w 0x206c25a85ad017a 0x84156811111c2 0x4b40a3814b029e 0x44606b80b90006) (w 0x27d4265858d03d5 0x2f41a984f105ae 0x16b45e48e350d12 0x202c0a3814b055a)) (q (w 0x18dc52a814f117a 0xd4c51d8620824f 0xf2c34585a714fa 0x4ce31b88bd0eb2) (w 0x4140b7807b01a1 0x18dc52a81330602 0x44448d8db31016 0x35c001814f0296))))))) (q (q (q (q (q (q (w 0x12dc58e407b8042 0x43af811d0b5a 0xab46e88187040e 0x62b2812d13c2) (w 0x8c2088c1171181 0x1be4298811b0be6 0x11bc2e282cd016e 0x16b410d82070d0a)) (q (w 0x4144f082ad1ba2 0x39f404640b782d6 0x38c38583cb14fa 0x12c310408d81b2) (w 0x295445e808d009a 0x3c40b68637022e 0x41407f82390006 0x4088810702d6))) (q (q (w 0x20c407f810501f2 0xc03d8a8502d6 0x601080d70172 0x246a03dc44f085d) (w 0x2e600080210dbe 0x198a06bc6df0001 0x3b14251808d0bda 0x5bc17a80d1003e)) (q (w 0x3461568239023e 0x202c06881730061 0x2e40a3814b117a 0x53c06b8dbb1b66) (w 0x14dc00f808c8173 0x3c0c0ea874d0c56 0x202c45e80b91062 0x53c11c80d71b66)))) (q (q (q (w 0x18a401481470296 0x405880010052 0x12c10d81a6811b 0x27846e880ff030e) (w 0x694426404b803a 0x8e40b5816d0096 0xc9205cc0290c26 0x213405c810101d6)) (q (w 0x12c429884f0fea 0xa40b5816d003a 0x8e400086130042 0x405880d7011a) (w 0x1e7c0bb80d4811b 0x36cc4db81a105ea 0x14c014814f1236 0x1be205cc2ad0042))) (q (q (w 0x10c452640d19d1a 0x38e47788c917be 0x47c0718e8d0495 0x3646238755058e) (w 0x61c0fd8241047a 0x3fc08280831062 0x5b454289e11ba2 0x35c05c8d4302d6)) (q (w 0x14c0008613055a 0x36c49840b9811a 0x17a405240d786aa 0x16cc18785d51ed2) (w 0x9a43b782ef0476 0x3bac180835503f6 0x41478180d50772 0x844db891b02ce))))) (q (q (q (q (w 0x2960a7880b0052 0x5bc17a808701ad 0x36cc4db88bd014a 0xa40a7814b1236) (w 0x45c44e40878042 0x35e0c5845e814b 0x30ea052cd430149 0x2940e482e3036a)) (q (w 0x1dc041883101ae 0x2a1407980ff020a 0x21c700816b02da 0x184c01480b9025a) (w 0x8404680530002 0x21c36f80c6810f 0x3f2000c0290002 0xc043b1811d0b5a))) (q (q (w 0x42408280f90262 0x53c0a082ad0042 0x179417a4087828e 0xab4147808704a6) (w 0x2360008003010f 0x95c052c1f906b9 0xab4046816d00ee 0x1582046c001051e)) (q (w 0x8d40cc8cf90646 0x1e4c3fa884f1092 0x21a403d86228173 0x1d643b1811d06aa) (w 0x52c0a780fb029a 0x282c311407b828e 0x96401d81f90072 0x1ec0b7807704ae)))) (q (q (q (w 0x1edc05c84690036 0x5045cf87d902e6 0x332c3fa8853051e 0x15b201cc0210052) (w 0x13ac22783ff0a2a 0x188c6758d0f0b52 0x6ac246846110d2 0x95c12c80b303f2)) (q (w 0x291c03b801d046a 0x1e4c01c816b02da 0x214c423884f1996 0xc0108029011a) (w 0x35200ec001051e 0xe6014812d0092 0x25f44ee88950429 0x9640d582f30616))) (q (q (w 0xa3c0b7807704ae 0x740a780390042 0x1b3c4cc403b8002 0x2ff4686897d19da) (w 0x16c1ad866f06be 0x1dc12b825903f2 0x5ac084816d1062 0x126010828f0052)) (q (w 0x193a01dc0010076 0x5cc1fd405b8052 0x4b442681171b8e 0xec02d816b0052) (w 0x2945f0401d803a 0xab4043816d00ee 0x2fd41d88be08077 0x5d43ec8f4300ee)))))) (q (q (q (q (q (w 0x84014803b10a6 0x79c3f7403b851e 0x5dc4ee8bff0de2 0xbcc185897d02ea) (w 0x1dc5fa8be10356 0x2ca03dc28f02de 0x1ea043c4af012e 0x1240a0814f0072)) (q (w 0xa409684008073 0x7401d803902ea 0x33a00ec0030002 0x230201cc0210406) (w 0xee0b3812d0772 0x53c01d812d02c5 0x14c01c80210406 0xf2421089928093))) (q (q (w 0xb8c1ee825d1052 0x20c403b82430f12 0x1e943cd80f301f2 0x5ac542816d05da) (w 0x1246638d431c02 0x14c01c80210406 0x31fc0968a088093 0x80c01c814f0076)) (q (w 0x18d4571407b8042 0xec03d84af1aae 0xe40108203029e 0xf24171403b853e) (w 0x45c460889d0bae 0x1cac10e827f03ca 0x20c2378243025a 0xbb4079883100ee)))) (q (q (q (w 0x5ac542816d0312 0xec6638d43135a 0xe0c01c8049014e 0x14c10180210caa) (w 0xaa41b58e528073 0x347c1968a268077 0x14c01489c11a1e 0x26c2c5810c8093)) (q (w 0x1d642178c7f0d1e 0x53c0a581470602 0x21a422787f5109e 0x84014820310a6) (w 0xd41a2884880f7 0x1240db807b1a86 0x332c43486230c6a 0xe442980530406))) (q (q (w 0x16a01ac0290042 0x5b2024c0350072 0x5ac06282c50562 0x12402dccc7135a) (w 0x14c01c87f5006a 0x40148003003a 0x13a47cd897c8007 0x5cc018828f0eb6)) (q (w 0x53c01082811b76 0x2c400180010dbe 0x12c0b6401d8006 0x8e4001861302d6) (w 0x7600180b1003a 0x7400180290c51 0x24c2c183648063 0x1b7c426890b0052))))) (q (q (q (q (w 0xa4018801d0006 0x105c0158ebc806b 0xb74523813d1092 0x5cc14789cd0702) (w 0xd0c0bb879312fa 0xa40798dc70052 0xac36f805c8057 0xa040008093006a)) (q (w 0xa4010801d0006 0x7600180b10062 0x132c27684ef0b49 0x7840ca82c90d0e) (w 0xee47758c4703f6 0x4742df85af036a 0xc0406f876f0ec6 0xab408281670492))) (q (q (w 0xae0a3814b029e 0x14c17a86df136d 0xc4084802a8063 0xab40298613029e) (w 0xc636f811e8057 0xa7c3d687a101a1 0x311c18582c7072e 0x38040b6846f0482)) (q (w 0x61c10081fb06be 0xc41568dd113c2 0x402981091062 0x84001801d0056) (w 0xa4015816b0052 0x2c4010801d0006 0x2b424340218006 0x1dc36f84af109a)))) (q (q (q (w 0x38040b688490f26 0x8402986291a86 0xc0148001003a 0x5b40288c868003) (w 0x137c0694003810a 0x861088052803b 0x272014c20d00a5 0x72c029402b8472)) (q (w 0xd604c80528063 0x14a01cc08f00a5 0x8e40e940498416 0x14661580528097) (w 0x14a02ec98900a5 0xf6c029407b975e 0x21632980528107 0x14a046c33100a5))) (q (q (w 0x8e44ad408f8bbe 0x2666728052812f 0x14a04dc4c100a5 0x2c9c029409d92da) (w 0x29e29a8052814b 0x14a056cd9d00a5 0x56402940b3959a 0x3160a280528173)) (q (w 0x14a063c28300a5 0x4dc02940cf8eda 0x34e151805281a3 0x14a02ac05500a5) (w 0x94c02940d583e2 0x1c6038805281af 0x14a06cc23901dd 0x2540294087810e))))))))) (q (q (q (q (q (q (q (q (w 0x36e0d48052812b 0x14a06fc0ed00a5 0x3d4029406580ca 0x3ae199805281c7) (w 0xa52029c1f700a5 0x3ca42da40ed8c12 0x4b464040ef8b56 0x3ee000806881eb)) (q (w 0x3f6000828b1509 0x40c0c3810b0759 0xd3c0da893105ea 0x17142df868481ff) (w 0x7c0c283348203 0x4163a6862b150a 0x175c34385e91811 0x14b429483c90976))) (q (q (w 0xc82083c2f501e6 0x1554083410d9d0a 0xab408083d4820f 0xf5a08ec6130237) (w 0x2994432411f9d0a 0x191406041319516 0x21943c781168267 0x3f43e086df026b)) (q (w 0xbd209bc00105ca 0xc34048818708a6 0x32240da825f04ca 0x10fc5848b5d06ce) (w 0xab4080811d0dbe 0xc4407f411d826e 0xe2c1c68931058e 0x47608e80b081ff)))) (q (q (q (w 0x38a09bc3ed05b5 0x38e22180350042 0x129c21b80830ce5 0x2c7c40640838c8e) (w 0x4de4cb813700a2 0x1b5436c86b50b31 0x5061dd87c3078e 0xf1c02f80ed0db1)) (q (w 0x21e16c808680bf 0xd2461080630529 0x1fe4231886080c7 0x1e3c2c182d081db) (w 0x111a0a2c00110ca 0xd8c1b081d9030a 0x4041c4838d188e 0x7cc1c3414d855a))) (q (q (w 0x10b408e415586ce 0x3bc43241578002 0x3f2077c11d0002 0x1f0207ec6130236) (w 0x407e811b026a 0x3f636f861305ca 0xb940008089044d 0xb940868157023a)) (q (w 0x4041ec88c48113 0xc34099410d855a 0x160c40d81fb04ca 0x192c6448b0902aa) (w 0xab41ef810d1d0a 0x22430980010262 0x2b72086c6df01fa 0xd045b7411b8b06))))) (q (q (q (q (w 0x14c42db8705097a 0x21945328a5f091a 0xb94000809f0bfe 0x43436f8157023a) (w 0x3f436f80888263 0x1f0458480ee8113 0x32bc030866704ba 0xb9404486df0c92)) (q (w 0x226098811d02ae 0x1d640b083fd169d 0x3f6001811281df 0x1a4c2fa813b1a9d) (w 0x8bc6578297007e 0x4044810d0bfe 0x68c08e815705ca 0xfe0588131033a))) (q (q (w 0x2cc01783490a4d 0x1e12044c27b07da 0x1d843b581830152 0x155400e40a98ff6) (w 0x30403687c8803b 0xc5431b82bb1612 0x3c41568101008e 0x1ee407c80d680db)) (q (w 0x2a4051801d00da 0x2404482ad0202 0x3ec01f82e50002 0x7fc4f440098036) (w 0x1bcc2fe808b083e 0x18ac03b814b003e 0x1f04084874d150a 0x76156810105ca)))) (q (q (q (w 0x12e435481db0df1 0x2f4542862b1556 0x1fe44368a15067a 0x1b6156810105ca) (w 0x22c2fe85ad0179 0x4243a68a850296 0xc54044c2ad0202 0x222051c04701e2)) (q (w 0x206c5848c891c12 0xab403680470146 0x1b408580d680db 0x6c00487c1055a) (w 0x2601f82e50002 0x18dc07e817f14f9 0x21ac437886110da 0xb9401b406d8ff2))) (q (q (w 0xab4080806d01f6 0x260048001007e 0x1e3c43680b709cd 0x43fc886b10de) (w 0xde156803f05ca 0x3c41728127016d 0x246c088406d807e 0x5c051406d80da)) (q (w 0xc5403687c1003a 0xdc023832101e2 0x5e004803f05ca 0x2400b80190289) (w 0x30943d240098002 0x2c3c32b8ce2802f 0x21bc4368a1506e2 0x311a00cc2e510d6)))))) (q (q (q (q (q (w 0x394c0da8b0f070a 0x400c401d855a 0x239a00cc009007e 0x64004803f1d0a) (w 0xf6156803c806f 0x260048019006e 0x2d429882930389 0x7c04540198252)) (q (w 0x4243a68a850296 0xde3e0801f8c56 0x1e22005c0010015 0x14c43e68293127a) (w 0x2cbc09485d9016a 0x44c20283ca808f 0x295c5a28a7d0006 0x21bc3fc801910c2))) (q (q (w 0x1a400f87c1165e 0x4437886d0c6e 0x242e785bb05ca 0x6601f82ad0202) (w 0xda00fc00100cd 0x16ec172801f008e 0x173c0a68313007e 0x2600480190016)) (q (w 0x219c437823310d9 0xfc00480010ff2 0x6611188e68017 0x62013c187004d) (w 0x9c15681011d0a 0x2601f80090016 0x2e000812d0269 0x1f04084812d0449)))) (q (q (q (w 0x400482e50016 0x155c26b80e88033 0xde029862f0b26 0x237c0dc83d10bad) (w 0x2da419b89490cae 0x9cc11584110b12 0x4bc58480f109ba 0x2d74188830d06ce)) (q (w 0x14e0968db2808f 0x2d74726814b008e 0x3ec35d800906ce 0x3c82023c03f0032) (w 0x1e9c2d4803701de 0x223479887e90f96 0x16242c1858d0cb2 0x8ac2d084110b22))) (q (q (w 0x1aec07884dd0f3a 0xde1b3812f1612 0xe2400480531c99 0xc3401b801906ce) (w 0x3ec02383670712 0xfc00c82bb0012 0x2474280188013 0xaac17382ce806f)) (q (w 0x206c6448389054e 0x239c7a8836711a6 0xfc0048019006e 0x6609688648013) (w 0x3fc10983850121 0x41c3e0810b0206 0xbd440b87cb18ee 0x40417281b5003a))))) (q (q (q (q (w 0x76189830b055a 0xde43986a10dc1 0x1ee2023c079009d 0x3cc07c87c114d6) (w 0xab41728c111556 0x5ac0a384ca809f 0x65407c8e290ea6 0x13c6488975020a)) (q (w 0x1aa405e86890976 0x1b844358a150d4e 0x40435d87f910da 0x32fc052404f855a) (w 0x2c24644825d03f2 0x394c3728ce280a7 0xab443686e1142a 0x237c00e815480cf))) (q (q (w 0xab40278036803b 0x3ea01bc03f0002 0xdc00482e500a6 0x1d201bc03f055a) (w 0x4033803d003a 0x7601b803f05ca 0x6201bc19b1571 0x400587c11e16)) (q (w 0xfda005c01d05ca 0x18d422d86eb005a 0x17c1de84a70ce6 0x640968b7c8033) (w 0x2400080330616 0x53c584825d003a 0x665ae83671c9a 0x53c00c812d10fd)))) (q (q (q (w 0x741b38b5d1c9a 0xbfa005c00b01f6 0x230a00cc461148a 0x1564430401d9ba6) (w 0x123424a8ab50f6a 0xb6441b85a90f2a 0x353c0a185310a06 0x6ac623830b0e0a)) (q (w 0x2a7417285bb18ca 0x1baa016c5ff0caa 0x123431a85a91cfe 0x3d201eca3912be) (w 0xf601e80c50a62 0x102c09682d90ef9 0x2c07d802d00c2 0x13e000803f0012))) (q (q (w 0x20418585310e09 0x1f04076810904de 0xb94016803d009e 0x24433800b01f6) (w 0xcda016c001007e 0x1340d681b30dce 0x123412e89410486 0x188c31a8ab512be)) (q (w 0x80c2d580bd19c6 0x219c436802d012e 0xfc00482e50002 0x27c016c0fb0016) (w 0xf607d800b0012 0x97420580e10f81 0x2c00482e5071a 0x13601e802d01f6))))))) (q (q (q (q (q (q (w 0x353c5c1862f0585 0xfc026830b0e0a 0x2432a80fb153a 0x2601e802d0016) (w 0x210c42b84231099 0x1b7c005c0090002 0x1e3c08b84d2805b 0xe3201ec00110ca)) (q (w 0x4418580290e62 0x46452787cf01b6 0xfe00383a500a2 0xa4c49783b71189) (w 0x183401f404d80ee 0xfe04286df0246 0xb043de82df00d5 0x2c2426e80db0b12))) (q (q (w 0xf94462880b076e 0x20c43d986f3083e 0x1341d28051007e 0x1b7c06f8007007a) (w 0xfe01680fb010a 0xd9c03e8c91043d 0x4421800b16ba 0x215442b884f0fea)) (q (w 0xfc00488531996 0x10d472284868017 0x1443f985310692 0x2c07d80070036) (w 0x3cc426e404f874a 0x13c6d7405391ce 0x1194560404f807e 0x219202fc4df0fe6)))) (q (q (q (w 0x4fc680805f009a 0x5bc497816d01e6 0x143c0278077006a 0x3ec00580070002) (w 0x21b450a8a34809f 0x8540d182f880bf 0x2d7412e830b15d2 0x6c1be805f1612)) (q (w 0x107c6d780070002 0xfc00580070de6 0x39f2030c04f01f6 0x17c3ca842f0b1a) (w 0x19e4f88b0880bf 0xd9c26e812f02fd 0x17c00b80670c6e 0x24bc07880e70eb2))) (q (q (w 0x231200bc16d0296 0xd4497801706fa 0x20c403080770526 0x1c2348001009e) (w 0x2e07d803f0016 0x3ec35d802d0379 0x5e00480010016 0x29a016c00b0161)) (q (w 0x4543ca403f819e 0x13e0008b0910da 0x40278b0910dd 0x14401f825d018e) (w 0x4b43f683a50c4a 0x2c0168787000e 0x4ba027c01701f6 0x17e6a8841106ce))))) (q (q (q (q (w 0x14c02f8f0b1189 0x1bcc20f803d1062 0x1aec016812d009e 0x3ec0058017000e) (w 0x20347308014802f 0xb601a8293012a 0x5c096804d0079 0x8c637400b8016)) (q (w 0xd9c58484dd0566 0x213c3fa86df10aa 0x4a4021809310ae 0x2400088430126) (w 0x2c2e780fb08d2 0x14841978064802f 0x37c02e8ec30042 0x3412010c031131a))) (q (q (w 0xb4008802905f6 0xcbc36f80570062 0x8401a80650616 0xc44c680df000e) (w 0x8607d800b002e 0x1246cf80bb01a5 0xc402e82711d86 0xd474180648047)) (q (w 0x15c4c680210046 0x2c00b80070062 0x1aec0de401781f6 0x3ec00b80b10002) (w 0x185c04c40218012 0xcec05682b50242 0x17413880491896 0x2c409680eb02b6)))) (q (q (q (w 0x5c00580210062 0x3cc068402381f6 0xadc056809d0616 0x15c0038023005a) (w 0x3ec0188017025a 0x3382005c00b0042 0x24bc5a140179a7a 0x4ac5ae402182de)) (q (w 0x160c09b85a50f6e 0x28442682951216 0x211c00580690dbe 0x8e00480011086) (w 0x2134014c4c31f81 0x20c01188310dbe 0x2c407180090016 0x2c00780b08047))) (q (q (w 0x8c00480011086 0x302a011c00100d2 0xd5c31e842f0552 0xb605e88690c46) (w 0x32fc01681f90149 0x26840f0825d029e 0x11c5ae8b0906ce 0x213c3fa88431996)) (q (w 0x1a4004885310aa 0x193c4d0402d8002 0x11a40438793005a 0x215400088430016) (w 0x1a2011c0230012 0x4421800b001e 0x1932007c0230012 0x210c005802d8236)))))) (q (q (q (q (q (w 0x24034800f0046 0x2ecc14a400f8002 0xa52011c0a10692 0x10e0508349132a) (w 0x1b4c36c85030529 0x18c4313807b0956 0x26c19780230de6 0x8e0418007074a)) (q (w 0x1dc00380430199 0x24bc43f4049806a 0x3c024800a809b 0x3354072813c8093) (w 0x1ef408787cf0bea 0x13e19d83c71752 0x1c014880d0042 0x20c02680491062))) (q (q (w 0xd414980770dbe 0x3c07d80df0046 0x13c0c040218016 0x261424484af0047) (w 0x14463180010086 0x2c07d8daf0036 0xa60078021057e 0x36bc01484a715c1)) (q (w 0x1ab2014c00b0042 0x6c15f818d154e 0x1dc00780211b5e 0x8e0008022806b) (w 0x6401b82510021 0xd401183c3094e 0x37c15f80290526 0x2c07d80211b5e)))) (q (q (q (w 0x16443d4019801e 0x11c13a830b0a62 0x16b424680770b52 0x541b38b090712) (w 0x222472583a5176e 0x4c3fe885f111a 0x195423480010032 0x36bc00d86bb057e)) (q (w 0x3c00580fb0042 0x340cd803e8033 0x142006c00b011e 0x5e1d280170c4a) (w 0x42010c4db0271 0x842308037050a 0x4b41448013056e 0x5c03b80cd0162))) (q (q (w 0x2c40968289001a 0x2c00c80fb000e 0x66c657400d801e 0x37c63284bd0b76) (w 0xc400580fb00aa 0x8ba008c00f001a 0x36b40f680d508fe 0x3ec2ff805518ca)) (q (w 0x3401880110172 0x2ba005c00b001e 0xd840cf400d8002 0x3e1368de51266) (w 0x40058e851085 0x2132008c00910ae 0x210c00586df1df6 0x355a009c0090002))))) (q (q (q (q (w 0xc243c98b0904ba 0x213c3fa88690c6a 0x2e7c1ad401790a6 0x210c00b812d06ce) (w 0x21540058dc90002 0x25a00bc0090026 0x4c00b802d0b76 0x2400088430016)) (q (w 0xf2008c01101f6 0x1b7c08f40138dbe 0x219200bc0130016 0x43fc886703d2) (w 0x47c00540198022 0x21b40068bc88043 0x2c00b800110d6 0x4407d800706fa))) (q (q (w 0x3a1400540238036 0x1c1be80230053 0x8e00d801101f6 0x8601180210079) (w 0x1fe4436878f00b5 0x8e00580090002 0x5c005812d023e 0xebc76f40218042)) (q (w 0x12ec01780dd0a2e 0x54c061857b0792 0x18843ed841f077e 0x20c40208637081a) (w 0x6441a82af0036 0x217c01080110b76 0x4006886d10de 0x6607d800b002e)))) (q (q (q (w 0x5c00c812d0045 0x1c00d81d08033 0x3a016c0fb0016 0x9b40a481e918d6) (w 0x3e2e7800b0012 0x3c46981e91189 0x3e0058027005a 0x16c6d9801b06f9)) (q (w 0x9c007802911ce 0x2c07d80070012 0x4400b80210032 0x5043548124801f) (w 0xa5437786eb0086 0x182431a86470c92 0xa846ec8d57101a 0x202c45e830b0f3e))) (q (q (w 0x974135825f04ca 0x1c5848efb0712 0x3c00580d90022 0x1b7c01e836701f6) (w 0xa74025866c802f 0xc245ae87a70616 0x21b446788170f0a 0x3c00880070002)) (q (w 0x6607d800b0036 0x129c01580430de5 0x8606c8007095e 0x2a0c33980771c8d) (w 0x21a420f86350042 0x21ac50a832b0ff6 0x52013c01b000e 0x31843d2401598c2)))))))) (q (q (q (q (q (w 0x54010841f13d2 0x861018007095e 0x2c24434825d1861 0x561018761002a) (w 0x1dc339825d05d1 0x16b44348a830c6a 0x13944d640298406 0xd9c5ed82cf17ae)) (q (w 0x204c465803b1612 0x8400a80bf0052 0x400c8203004e 0x3ec0078011000e) (w 0x1e00d800b002e 0x21a412e8c310f3d 0x10fc5848efb18c2 0xf4007801d0406))) (q (q (w 0x3ec0058017000e 0x9746ec8794800f 0x344e0824300fe 0x27c005800110da) (w 0x17fc2dd8c650356 0x3c003801701f6 0x322006c0b1000f 0x80c1b38b09025e)) (q (w 0x4b40048023003a 0x3ec0058007001a 0x2e0198842800f 0x2400080251085) (w 0x4002400d800e 0x3e009800d000e 0x1c00480010015 0x3e00780b08017)))) (q (q (q (w 0x1bc07985310451 0x21847678b4517ca 0x4600380011916 0x29541cc80730795) (w 0x13cc001863714ca 0x28542d485a71642 0x219c3fc805710d6 0x2a2c436886110de)) (q (w 0x403486bb000e 0x44378a8b0022 0x14003800f001a 0xe0038001001a) (w 0x1c002812d0079 0xe001800b0002 0x4645892f10c9 0x2e54708400b800e))) (q (q (w 0x1b642f485d70356 0x512006c2b90a62 0x20c43bd800d025a 0x210c435833b057a) (w 0x43fc886710c2 0x7a006c0070012 0x3ec006800f800e 0x11401c8070801b)) (q (w 0x2843ca87fb0786 0x234065880100c6 0xa64432812d01be 0xc0038861001a) (w 0x3ec00480011086 0x20c429d82b88007 0xa64432812d0006 0x1ee443088670ff2))))) (w 0x44358007001a 0x3801e 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,193),(1,15436628014),(2,113262584062017),(3,207),(4,55),(5,14630256687),(6,1884313),(7,65),(30,1785920),(43,127005874454574),(85,2028436577862219205364061137092614),(150,1794162),(168,69823067006094944662020160),(204,5302231054),(304,120409409011776),(1605,927847080649941007),(1697,5301985306),(1895,927847080649941014)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2400012 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (w 0x66407b814b0155 0x219c3fc8ecf1a86 0x1ee40038c8b10c2 0xc007800d0002) (w 0x402b88428007 0x98401e400d8012 0x1c004884302a2 0x4600780030002)) (q (w 0x2a006c00f0019 0x44006800f025a 0x1c00240038006 0x442f8009108e) (w 0x6 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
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
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [41, 49] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1756 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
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
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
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
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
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
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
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
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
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
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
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
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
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
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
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
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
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
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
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
  intro h15 h29 h31 h48 h55 h59 h62 h79 h80 h112 h125 h126
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u93 := (R u29 Z1447 29)
  have u34 := Z1712
  have u98 := Z1713
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u125 Z3248 125) 127)
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u95 := (R u127 (R u125 Z3256 125) 127)
  have u64 := (R u63 (R u62 (R u48 Z3267 48) 62) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u48 (R u15 Z2392 15) 48) 63)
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
  have u136 := (R Z3392 u206 206)
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u143 := (R Z3465 u213 213)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u164 := (R Z3652 u206 206)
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
  have good : Claims4 f s2400012 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3992,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u29 Z1037 29),(R u34 Z1810 34),Z2679⟩,⟨⟨(R u15 Z309 15),Z4088,(R u15 Z309 15),(R u15 Z309 15)⟩,Z1210,Z1997,Z2932⟩,⟨(R u15 Z525 15),(R (R Z1389 u95 95) u123 123),(R u98 Z2154 98),Z3351⟩,⟨(R (R u80 (R Z828 u79 79) 80) u112 112),(R (R Z1551 u93 93) u126 126),(R u48 Z2331 48),Z3849⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4012,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z1094 18),Z1854,(R (R (R Z2724 u55 55) u61 61) u181 181)⟩,⟨⟨(R Z350 u79 79),Z4107,(R Z350 u79 79),(R Z350 u79 79)⟩,Z1231,(R u48 Z2029 48),(R u62 Z2966 62)⟩,⟨(R Z561 u79 79),Z1412,Z2200,Z3505⟩,⟨(R u82 Z909 82),(R u34 (R u1 Z1669 1) 34),(R (R (R u48 (R Z2456 u47 47) 48) u64 64) u176 176),Z3910⟩⟩,⟨⟨⟨Z172,Z4032,Z172,Z172⟩,Z1141,Z1893,(R u62 Z2767 62)⟩,⟨⟨(R u1 Z411 1),Z4127,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1288,Z2070,Z3091⟩,⟨(R u29 (R u15 Z621 15) 29),Z1436,(R u48 Z2235 48),Z3633⟩,⟨Z948,(R u98 Z1737 98),(R u34 (R u18 Z2557 18) 34),Z3929⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4067,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1185,(R u98 Z1943 98),(R (R (R Z2883 u55 55) u64 64) u184 184)⟩,⟨⟨Z459,Z4154,Z459,Z459⟩,(R u82 Z1334 82),Z2106,(R (R u125 (R Z3175 u93 93) 125) u126 126)⟩,⟨(R u80 Z709 80),(R u29 Z1501 29),(R Z2274 u112 112),Z3704⟩,⟨(R u18 Z981 18),Z1777,(R (R Z2641 u119 119) u123 123),Z3950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3996,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1046,(R Z1824 u164 164),Z2690⟩,⟨⟨(R u15 Z318 15),Z4092,(R u15 Z318 15),(R u15 Z318 15)⟩,Z1214,(R (R Z2009 u111 111) u119 119),(R (R (R Z2938 u59 59) u61 61) u185 185)⟩,⟨(R u15 Z531 15),(R (R Z1393 u95 95) u123 123),(R u98 Z2161 98),Z3382⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R (R (R Z1629 u16 16) u31 31) u64 64) u160 160),(R u62 (R u48 Z2341 48) 62),Z3895⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4019,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z1109 82),Z1867,(R u125 Z2735 125)⟩,⟨⟨(R (R Z377 u16 16) u136 136),Z4111,(R (R Z377 u16 16) u136 136),(R (R Z377 u16 16) u136 136)⟩,(R u29 Z1242 29),Z2041,(R u62 Z2972 62)⟩,⟨Z574,Z1420,(R (R Z2219 u111 111) u123 123),Z3525⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 (R u65 Z1695 65) 98),(R (R (R u48 (R (R Z2460 u16 16) u47 47) 48) u64 64) u176 176),Z3914⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4038,(R u1 Z205 1),(R u1 Z205 1)⟩,(R (R (R Z1155 u31 31) u55 55) u151 151),Z1905,Z2783⟩,⟨⟨(R u1 Z423 1),Z4131,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u18 Z1303 18),Z2083,(R (R (R Z3096 u59 59) u64 64) u188 188)⟩,⟨(R u15 Z631 15),Z1441,(R u48 Z2242 48),Z3641⟩,⟨Z960,Z1746,(R u98 (R u82 Z2583 82) 98),Z3934⟩⟩,⟨⟨⟨Z275,Z4072,Z275,Z275⟩,Z1189,Z1958,Z2901⟩,⟨⟨Z498,Z4159,Z498,Z498⟩,Z1344,Z2116,(R (R (R u62 (R Z3198 u61 61) 62) u64 64) u190 190)⟩,⟨(R (R (R (R u15 Z746 15) u16 16) u47 47) u143 143),(R u29 Z1506 29),Z2283,Z3756⟩,⟨(R u82 Z997 82),Z1781,Z2647,Z3956⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4003,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1065,(R u98 Z1829 98),Z2699⟩,⟨⟨Z330,Z4096,Z330,Z330⟩,Z1218,(R u48 Z2016 48),Z2946⟩,⟨Z542,Z1399,Z2172,Z3489⟩,⟨(R u82 (R u65 Z864 65) 82),(R u80 Z1644 80),(R u62 (R u48 Z2345 48) 62),Z3900⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4023,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1119 82),Z1875,(R u125 Z2746 125)⟩,⟨⟨(R u80 Z387 80),Z4117,(R u80 Z387 80),(R u80 Z387 80)⟩,Z1259,Z2053,Z2994⟩,⟨(R (R Z590 u16 16) u140 140),Z1425,Z2223,Z3553⟩,⟨Z926,(R u34 Z1723 34),Z2512,Z3920⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4043,(R u1 Z212 1),(R u1 Z212 1)⟩,(R Z1176 u95 95),(R u34 Z1916 34),(R Z2804 u126 126)⟩,⟨⟨(R u65 Z440 65),Z4144,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u82 Z1319 82),Z2091,(R (R Z3118 u123 123) u128 128)⟩,⟨(R u29 Z637 29),(R u29 Z1453 29),Z2257,Z3661⟩,⟨Z964,Z1756,Z2597,Z3938⟩⟩,⟨⟨⟨Z283,Z4076,Z283,Z283⟩,Z1196,Z1971,(R Z2908 u119 119)⟩,⟨⟨(R Z510 u66 66),Z4165,(R Z510 u66 66),(R Z510 u66 66)⟩,(R (R (R Z1364 u31 31) u59 59) u155 155),(R u34 Z2125 34),Z3317⟩,⟨(R u80 Z814 80),(R u62 (R u29 Z1510 29) 62),(R (R (R Z2299 u47 47) u61 61) u173 173),Z3793⟩,⟨(R u82 Z1007 82),Z1792,Z2655,Z3981⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4008,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u18 Z1077 18),(R u98 Z1839 98),Z2710⟩,⟨⟨Z342,Z4100,Z342,Z342⟩,Z1225,(R u48 Z2025 48),(R u125 Z2957 125)⟩,⟨Z554,Z1404,(R (R (R Z2193 u47 47) u59 59) u171 171),Z3496⟩,⟨(R u82 Z902 82),Z1659,(R (R Z2378 u112 112) u126 126),Z3905⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4028,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1129,Z1882,Z2756⟩,⟨⟨Z398,Z4121,Z398,Z398⟩,(R Z1282 u93 93),(R Z2063 u112 112),(R Z3017 u126 126)⟩,⟨Z607,Z1429,(R u48 Z2229 48),Z3585⟩,⟨Z937,(R u98 Z1731 98),Z2538,Z3925⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4047,(R u65 Z231 65),(R u65 Z231 65)⟩,(R (R Z1180 u95 95) u119 119),(R u98 Z1932 98),Z2875⟩,⟨⟨(R u65 Z449 65),Z4148,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u82 Z1328 82),Z2097,(R (R Z3122 u123 123) u128 128)⟩,⟨(R (R Z670 u79 79) u93 93),(R (R (R (R u29 Z1470 29) u31 31) u61 61) u157 157),Z2269,Z3670⟩,⟨(R u18 Z971 18),Z1766,(R (R (R Z2620 u55 55) u59 59) u179 179),Z3944⟩⟩,⟨⟨⟨(R u15 Z302 15),Z4081,(R u15 Z302 15),(R u15 Z302 15)⟩,Z1202,(R (R (R Z1984 u47 47) u55 55) u167 167),Z2912⟩,⟨(R u15 Z518 15),Z1370,(R u98 Z2145 98),Z3323⟩,⟨(R u80 (R Z824 u79 79) 80),Z1538,(R u125 Z2319 125),Z3813⟩,⟨Z1023,Z1799,Z2670,Z3987⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3993,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u29 Z1038 29),(R u34 Z1811 34),Z2680⟩,⟨⟨(R u15 Z314 15),Z4089,(R u15 Z314 15),(R u15 Z314 15)⟩,Z1211,(R (R Z2005 u111 111) u119 119),(R (R (R Z2933 u59 59) u61 61) u185 185)⟩,⟨Z528,(R (R Z1390 u95 95) u123 123),(R u98 Z2157 98),Z3353⟩,⟨Z830,Z1606,(R u62 (R u48 Z2332 48) 62),Z3854⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4013,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1103 82),Z1855,(R (R (R Z2726 u55 55) u61 61) u181 181)⟩,⟨⟨(R Z351 u79 79),Z4108,(R Z351 u79 79),(R Z351 u79 79)⟩,Z1234,(R u48 Z2031 48),Z2968⟩,⟨(R Z563 u79 79),Z1413,Z2205,Z3506⟩,⟨(R u82 Z910 82),(R u98 (R u65 Z1689 65) 98),(R (R u48 (R (R Z2457 u16 16) u47 47) 48) u176 176),Z3911⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4035,(R Z190 u66 66),(R Z190 u66 66)⟩,(R (R (R Z1151 u31 31) u55 55) u151 151),Z1894,(R u62 Z2768 62)⟩,⟨⟨(R u1 Z417 1),Z4128,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u18 Z1290 18),Z2076,(R (R (R Z3092 u59 59) u64 64) u188 188)⟩,⟨(R u15 Z622 15),Z1437,(R u48 Z2236 48),Z3635⟩,⟨Z950,(R u98 Z1739 98),(R u34 (R u18 Z2560 18) 34),Z3930⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4068,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1186,(R u98 Z1944 98),(R (R (R Z2884 u55 55) u64 64) u184 184)⟩,⟨⟨Z486,Z4155,Z486,Z486⟩,Z1337,Z2112,(R u62 Z3194 62)⟩,⟨(R u80 Z711 80),(R u29 Z1502 29),(R Z2275 u112 112),Z3706⟩,⟨(R u18 Z982 18),Z1778,(R (R Z2642 u119 119) u123 123),Z3951⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3997,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1052,(R u98 Z1826 98),Z2691⟩,⟨⟨(R u15 Z320 15),Z4093,(R u15 Z320 15),(R u15 Z320 15)⟩,Z1215,(R (R Z2010 u111 111) u119 119),(R u125 Z2943 125)⟩,⟨Z532,Z1394,(R u98 Z2163 98),Z3385⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R (R (R Z1630 u16 16) u31 31) u64 64) u160 160),(R u48 Z2342 48),Z3896⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4020,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1113 82),Z1868,Z2736⟩,⟨⟨(R (R Z378 u16 16) u136 136),Z4112,(R (R Z378 u16 16) u136 136),(R (R Z378 u16 16) u136 136)⟩,(R u29 Z1247 29),Z2043,(R u62 Z2977 62)⟩,⟨Z575,Z1421,(R Z2220 u123 123),Z3545⟩,⟨Z917,(R u34 Z1715 34),Z2488,Z3915⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4039,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1156,(R u34 Z1906 34),Z2795⟩,⟨⟨(R u1 Z424 1),Z4141,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u18 Z1305 18),Z2086,Z3111⟩,⟨(R u29 (R u15 Z632 15) 29),Z1444,Z2247,Z3642⟩,⟨Z961,Z1751,(R u98 (R u82 Z2586 82) 98),Z3935⟩⟩,⟨⟨⟨Z276,Z4073,Z276,Z276⟩,Z1190,Z1959,Z2904⟩,⟨⟨Z501,Z4160,Z501,Z501⟩,Z1349,Z2117,(R (R (R u62 (R Z3199 u61 61) 62) u64 64) u190 190)⟩,⟨(R (R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47) u143 143),(R u62 (R u29 Z1507 29) 62),Z2285,Z3765⟩,⟨(R u82 Z998 82),Z1789,Z2652,Z3957⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4005,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1071 u93 93),(R u98 Z1836 98),Z2700⟩,⟨⟨Z332,Z4097,Z332,Z332⟩,Z1222,(R u48 Z2019 48),Z2948⟩,⟨Z546,Z1400,Z2174,Z3491⟩,⟨(R u82 (R u65 Z866 65) 82),(R u80 Z1646 80),Z2362,Z3901⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4024,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1120 82),Z1877,(R Z2749 u119 119)⟩,⟨⟨(R u80 Z388 80),Z4118,(R u80 Z388 80),(R u80 Z388 80)⟩,Z1264,Z2056,Z2995⟩,⟨(R u80 Z592 80),Z1426,(R u48 Z2224 48),Z3560⟩,⟨Z934,(R u34 Z1726 34),Z2513,Z3921⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4044,(R u1 Z213 1),(R u1 Z213 1)⟩,(R (R Z1177 u95 95) u119 119),(R u34 Z1917 34),(R Z2805 u126 126)⟩,⟨⟨(R u65 Z443 65),Z4145,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u82 Z1322 82),Z2093,(R (R Z3119 u123 123) u128 128)⟩,⟨Z651,(R u29 Z1455 29),Z2258,Z3663⟩,⟨Z966,Z1763,(R (R (R Z2615 u55 55) u59 59) u179 179),Z3941⟩⟩,⟨⟨⟨Z288,Z4077,Z288,Z288⟩,Z1197,(R (R (R Z1979 u47 47) u55 55) u167 167),(R (R Z2909 u119 119) u128 128)⟩,⟨Z512,(R (R (R Z1366 u31 31) u59 59) u155 155),(R u34 Z2128 34),Z3318⟩,⟨(R u80 Z815 80),(R u62 Z1513 62),(R (R (R Z2300 u47 47) u61 61) u173 173),Z3794⟩,⟨(R u82 Z1009 82),Z1794,Z2656,Z3982⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4009,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u18 Z1081 18),(R u98 Z1840 98),Z2719⟩,⟨⟨Z345,Z4103,Z345,Z345⟩,Z1226,(R u48 Z2026 48),Z2958⟩,⟨Z558,Z1406,(R (R (R Z2195 u47 47) u59 59) u171 171),Z3498⟩,⟨(R u82 Z903 82),(R u34 (R u1 Z1663 1) 34),(R (R Z2379 u112 112) u126 126),Z3906⟩⟩,⟨⟨⟨Z139,Z4029,Z139,Z139⟩,Z1130,Z1886,Z2757⟩,⟨⟨(R u80 Z399 80),Z4122,(R u80 Z399 80),(R u80 Z399 80)⟩,(R Z1283 u93 93),Z2064,Z3071⟩,⟨(R u80 Z610 80),Z1430,(R u48 Z2230 48),Z3586⟩,⟨Z938,(R u98 Z1732 98),Z2539,Z3926⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4048,(R u65 Z232 65),(R u65 Z232 65)⟩,(R (R Z1181 u95 95) u119 119),(R u98 Z1937 98),Z2878⟩,⟨⟨(R u65 Z450 65),Z4149,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u82 Z1329 82),Z2100,(R u127 (R u125 Z3161 125) 127)⟩,⟨Z680,(R (R (R (R u29 Z1471 29) u31 31) u61 61) u157 157),(R Z2270 u112 112),Z3689⟩,⟨(R u18 Z972 18),Z1768,Z2624,Z3946⟩⟩,⟨⟨⟨(R u15 Z305 15),Z4082,(R u15 Z305 15),(R u15 Z305 15)⟩,Z1203,Z1985,Z2920⟩,⟨(R u15 Z519 15),Z1375,(R u98 Z2148 98),Z3325⟩,⟨(R (R u80 (R Z825 u79 79) 80) u112 112),Z1540,(R Z2324 u111 111),Z3816⟩,⟨(R u29 Z1025 29),(R u34 Z1800 34),Z2671,Z3988⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3994,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1039,(R u34 Z1813 34),Z2681⟩,⟨⟨(R u15 Z315 15),Z4090,(R u15 Z315 15),(R u15 Z315 15)⟩,Z1212,(R Z2006 u111 111),(R (R (R Z2934 u59 59) u61 61) u185 185)⟩,⟨(R u15 Z529 15),(R Z1391 u123 123),(R u98 Z2158 98),Z3375⟩,⟨(R u18 (R u1 Z833 1) 18),Z1617,(R u48 Z2333 48),Z3866⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4014,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1107 82),Z1860,(R u125 Z2731 125)⟩,⟨⟨(R Z352 u79 79),Z4109,(R Z352 u79 79),(R Z352 u79 79)⟩,Z1235,Z2034,Z2969⟩,⟨(R Z564 u79 79),Z1415,Z2211,Z3521⟩,⟨(R u82 Z912 82),(R u98 (R u65 Z1692 65) 98),(R (R (R u48 (R (R Z2458 u16 16) u47 47) 48) u64 64) u176 176),Z3912⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4036,(R Z191 u66 66),(R Z191 u66 66)⟩,(R (R (R Z1153 u31 31) u55 55) u151 151),Z1901,Z2776⟩,⟨⟨(R u1 Z420 1),Z4129,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u18 Z1293 18),Z2077,(R (R (R Z3093 u59 59) u64 64) u188 188)⟩,⟨(R u29 Z628 29),Z1438,(R u48 Z2240 48),Z3637⟩,⟨Z951,(R u98 Z1742 98),(R u34 (R u18 Z2561 18) 34),Z3932⟩⟩,⟨⟨⟨Z244,Z4069,Z244,Z244⟩,Z1187,(R u98 Z1948 98),Z2897⟩,⟨⟨Z489,Z4156,Z489,Z489⟩,Z1341,Z2114,(R u62 Z3195 62)⟩,⟨Z722,(R u29 Z1503 29),Z2276,Z3725⟩,⟨(R u18 Z983 18),Z1779,(R (R Z2645 u119 119) u123 123),Z3954⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3998,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1053,(R u98 Z1827 98),Z2696⟩,⟨⟨Z323,Z4094,Z323,Z323⟩,Z1216,Z2011,(R u125 Z2944 125)⟩,⟨Z536,Z1395,Z2166,Z3424⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R (R (R Z1631 u16 16) u31 31) u64 64) u160 160),(R u62 (R u48 Z2343 48) 62),Z3898⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4021,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1114 82),Z1872,(R u125 Z2743 125)⟩,⟨⟨(R (R Z379 u16 16) u136 136),Z4114,(R (R Z379 u16 16) u136 136),(R (R Z379 u16 16) u136 136)⟩,(R u29 Z1248 29),Z2044,(R u62 Z2978 62)⟩,⟨Z585,Z1423,(R (R Z2221 u111 111) u123 123),Z3546⟩,⟨Z922,(R u34 Z1719 34),Z2499,Z3916⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4040,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1158,(R u34 Z1910 34),(R Z2801 u126 126)⟩,⟨⟨(R u1 Z426 1),Z4142,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u18 Z1306 18),Z2088,Z3113⟩,⟨(R u15 Z633 15),Z1446,Z2252,Z3644⟩,⟨Z962,Z1752,(R u98 (R u82 Z2587 82) 98),Z3936⟩⟩,⟨⟨⟨Z277,Z4074,Z277,Z277⟩,Z1191,Z1962,(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z504,Z4162,Z504,Z504⟩,Z1355,(R u34 Z2119 34),(R (R (R u62 (R Z3200 u61 61) 62) u64 64) u190 190)⟩,⟨(R (R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47) u143 143),(R u29 Z1508 29),Z2294,Z3773⟩,⟨(R u82 Z999 82),Z1790,Z2653,Z3958⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4006,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R Z1074 u93 93),(R u98 Z1837 98),Z2706⟩,⟨⟨Z333,Z4098,Z333,Z333⟩,Z1223,(R u48 Z2020 48),(R u125 Z2955 125)⟩,⟨Z547,Z1401,Z2179,Z3493⟩,⟨(R u18 (R Z900 u2 2) 18),(R u80 Z1649 80),Z2364,Z3903⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4026,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1121 82),Z1880,Z2753⟩,⟨⟨Z395,Z4119,Z395,Z395⟩,Z1265,(R Z2058 u112 112),Z3007⟩,⟨(R u80 Z597 80),Z1427,Z2226,Z3581⟩,⟨Z935,(R u34 (R Z1729 u2 2) 34),Z2525,Z3922⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4045,(R u65 Z221 65),(R u65 Z221 65)⟩,(R Z1178 u119 119),(R u34 Z1922 34),Z2859⟩,⟨⟨(R u65 Z446 65),Z4146,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u82 Z1323 82),Z2094,(R (R Z3120 u123 123) u128 128)⟩,⟨Z653,(R u29 Z1464 29),Z2259,Z3665⟩,⟨Z967,Z1764,(R (R (R Z2616 u55 55) u59 59) u179 179),Z3942⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4079,(R Z299 u66 66),(R Z299 u66 66)⟩,Z1199,(R (R (R Z1982 u47 47) u55 55) u167 167),(R (R Z2910 u119 119) u128 128)⟩,⟨(R u15 Z513 15),(R (R (R Z1367 u31 31) u59 59) u155 155),(R u34 Z2131 34),Z3319⟩,⟨(R u80 Z817 80),(R u62 Z1515 62),(R (R (R Z2302 u47 47) u61 61) u173 173),Z3799⟩,⟨(R u82 Z1011 82),Z1795,Z2664,Z3983⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4010,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z1087 18),(R u98 Z1841 98),(R (R (R Z2721 u55 55) u61 61) u181 181)⟩,⟨⟨(R Z347 u79 79),Z4104,(R Z347 u79 79),(R Z347 u79 79)⟩,Z1227,Z2027,(R Z2962 u123 123)⟩,⟨(R Z559 u79 79),Z1407,(R (R (R Z2196 u47 47) u59 59) u171 171),Z3500⟩,⟨(R u82 Z906 82),(R u34 (R u1 Z1666 1) 34),(R (R Z2381 u112 112) u126 126),Z3907⟩⟩,⟨⟨⟨(R Z162 u2 2),Z4030,(R Z162 u2 2),(R Z162 u2 2)⟩,Z1132,Z1887,(R u62 Z2761 62)⟩,⟨⟨Z402,Z4125,Z402,Z402⟩,(R Z1286 u93 93),Z2065,Z3085⟩,⟨Z615,Z1432,Z2231,Z3613⟩,⟨Z940,(R u98 Z1735 98),Z2541,Z3927⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4065,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1182,(R u98 Z1938 98),(R (R (R Z2880 u55 55) u64 64) u184 184)⟩,⟨⟨(R u65 Z452 65),Z4150,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u82 Z1331 82),Z2102,(R u127 (R u125 Z3162 125) 127)⟩,⟨(R (R Z694 u16 16) u142 142),(R (R (R (R u29 Z1473 29) u31 31) u61 61) u157 157),(R Z2271 u112 112),Z3697⟩,⟨(R u18 Z973 18),Z1769,Z2630,Z3948⟩⟩,⟨⟨⟨Z307,Z4083,Z307,Z307⟩,Z1205,Z1988,Z2921⟩,⟨Z522,Z1381,(R u98 Z2151 98),Z3327⟩,⟨(R (R u80 (R Z826 u79 79) 80) u112 112),(R (R Z1549 u93 93) u126 126),Z2329,Z3823⟩,⟨Z1027,(R u34 Z1801 34),Z2673,Z3990⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3995,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u29 Z1043 29),(R u34 Z1814 34),Z2682⟩,⟨⟨(R u15 Z317 15),Z4091,(R u15 Z317 15),(R u15 Z317 15)⟩,Z1213,(R (R Z2008 u111 111) u119 119),(R (R (R Z2935 u59 59) u61 61) u185 185)⟩,⟨(R u15 Z530 15),(R (R Z1392 u95 95) u123 123),(R u98 Z2160 98),Z3380⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R (R Z1628 u31 31) u64 64) u160 160),(R u62 Z2339 62),Z3868⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4017,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z1108 82),Z1866,(R u125 Z2734 125)⟩,⟨⟨Z353,Z4110,Z353,Z353⟩,(R u29 Z1236 29),Z2040,(R u62 Z2971 62)⟩,⟨Z565,Z1418,(R (R Z2217 u111 111) u123 123),Z3524⟩,⟨(R u82 Z914 82),(R u98 (R u65 Z1694 65) 98),(R (R (R u48 (R (R Z2459 u16 16) u47 47) 48) u64 64) u176 176),Z3913⟩⟩,⟨⟨⟨Z194,Z4037,Z194,Z194⟩,(R (R (R Z1154 u31 31) u55 55) u151 151),Z1903,Z2782⟩,⟨⟨(R u1 Z421 1),Z4130,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u18 Z1299 18),Z2080,(R (R (R Z3094 u59 59) u64 64) u188 188)⟩,⟨(R u29 (R u15 Z630 15) 29),Z1439,(R u48 Z2241 48),Z3639⟩,⟨Z952,(R u98 (R Z1745 u66 66) 98),(R u98 (R u82 Z2577 82) 98),Z3933⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4071,(R Z272 u2 2),(R Z272 u2 2)⟩,Z1188,Z1955,Z2898⟩,⟨⟨Z491,Z4158,Z491,Z491⟩,Z1343,Z2115,(R u62 Z3197 62)⟩,⟨(R u15 Z735 15),(R u62 (R u29 Z1504 29) 62),Z2281,Z3726⟩,⟨(R u18 Z985 18),Z1780,(R (R Z2646 u119 119) u123 123),Z3955⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4002,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1059,(R u98 Z1828 98),Z2697⟩,⟨⟨Z329,Z4095,Z329,Z329⟩,Z1217,(R u48 Z2013 48),(R u125 Z2945 125)⟩,⟨Z541,Z1398,Z2170,Z3488⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R (R Z1632 u16 16) u64 64) u160 160),(R u48 Z2344 48),Z3899⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4022,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1115 82),Z1874,(R u125 Z2744 125)⟩,⟨⟨Z386,Z4116,Z386,Z386⟩,(R u29 Z1254 29),Z2047,Z2989⟩,⟨(R (R Z588 u16 16) u140 140),Z1424,(R (R Z2222 u111 111) u123 123),Z3547⟩,⟨Z924,(R u34 Z1720 34),Z2511,Z3918⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4042,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1161,(R u34 Z1911 34),Z2802⟩,⟨⟨(R u65 Z434 65),Z4143,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u82 Z1316 82),Z2089,Z3117⟩,⟨(R u29 (R u15 Z634 15) 29),(R u29 Z1452 29),Z2253,Z3651⟩,⟨Z963,Z1754,Z2594,Z3937⟩⟩,⟨⟨⟨Z281,Z4075,Z281,Z281⟩,Z1192,Z1965,(R (R Z2907 u119 119) u128 128)⟩,⟨⟨(R Z509 u66 66),Z4163,(R Z509 u66 66),(R Z509 u66 66)⟩,(R (R (R Z1363 u31 31) u59 59) u155 155),(R u34 Z2122 34),(R (R (R u62 (R Z3201 u61 61) 62) u64 64) u190 190)⟩,⟨(R (R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47) u143 143),(R u62 (R u29 Z1509 29) 62),(R (R (R Z2297 u47 47) u61 61) u173 173),Z3774⟩,⟨(R u82 Z1000 82),Z1791,Z2654,Z3959⟩⟩⟩,⟨⟨⟨⟨Z88,Z4007,Z88,Z88⟩,Z1076,(R u98 Z1838 98),Z2707⟩,⟨⟨Z336,Z4099,Z336,Z336⟩,Z1224,Z2021,(R u125 Z2956 125)⟩,⟨Z548,Z1403,(R (R (R Z2191 u47 47) u59 59) u171 171),Z3495⟩,⟨(R u82 Z901 82),(R (R Z1654 u95 95) u128 128),(R (R Z2376 u112 112) u126 126),Z3904⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4027,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1126,Z1881,(R u62 Z2755 62)⟩,⟨⟨(R u80 Z397 80),Z4120,(R u80 Z397 80),(R u80 Z397 80)⟩,Z1277,(R Z2059 u112 112),(R Z3016 u126 126)⟩,⟨(R u80 Z598 80),Z1428,(R u48 Z2228 48),Z3582⟩,⟨Z936,(R u98 Z1730 98),Z2537,Z3923⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4046,(R u65 Z226 65),(R u65 Z226 65)⟩,(R (R Z1179 u95 95) u119 119),(R u34 Z1923 34),Z2872⟩,⟨⟨(R u65 Z447 65),Z4147,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u82 Z1325 82),Z2096,(R Z3121 u123 123)⟩,⟨(R (R Z665 u79 79) u93 93),(R (R (R (R u29 Z1469 29) u31 31) u61 61) u157 157),Z2265,Z3668⟩,⟨Z969,Z1765,(R (R (R Z2619 u55 55) u59 59) u179 179),Z3943⟩⟩,⟨⟨⟨Z300,Z4080,Z300,Z300⟩,Z1200,(R (R (R Z1983 u47 47) u55 55) u167 167),(R Z2911 u128 128)⟩,⟨(R u15 Z517 15),Z1369,(R u34 Z2134 34),Z3321⟩,⟨(R u80 Z820 80),(R u62 Z1516 62),(R u125 Z2308 125),Z3800⟩,⟨(R u82 Z1012 82),Z1796,Z2665,Z3984⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4011,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z1089 18),Z1852,(R (R (R Z2722 u55 55) u61 61) u181 181)⟩,⟨⟨(R Z348 u79 79),Z4106,(R Z348 u79 79),(R Z348 u79 79)⟩,Z1228,(R u48 Z2028 48),Z2965⟩,⟨(R Z560 u79 79),Z1411,Z2198,Z3503⟩,⟨(R u82 Z907 82),(R u34 (R u1 Z1668 1) 34),(R u48 Z2446 48),Z3908⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4031,(R Z165 u2 2),(R Z165 u2 2)⟩,Z1135,Z1892,(R u62 Z2762 62)⟩,⟨⟨Z406,Z4126,Z406,Z406⟩,(R Z1287 u93 93),Z2067,Z3087⟩,⟨Z618,Z1433,Z2233,Z3632⟩,⟨Z941,(R u98 Z1736 98),(R u34 (R u18 Z2551 18) 34),Z3928⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4066,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1184,(R u98 Z1942 98),(R (R (R Z2881 u55 55) u64 64) u184 184)⟩,⟨⟨Z455,Z4153,Z455,Z455⟩,(R u82 Z1332 82),Z2103,(R u127 (R u125 Z3164 125) 127)⟩,⟨(R u80 Z700 80),Z1500,(R Z2272 u112 112),Z3703⟩,⟨(R u18 Z974 18),Z1770,Z2636,Z3949⟩⟩,⟨⟨⟨(R u15 Z308 15),Z4084,(R u15 Z308 15),(R u15 Z308 15)⟩,Z1208,Z1991,Z2922⟩,⟨(R u15 Z524 15),(R Z1388 u95 95),(R u98 Z2152 98),Z3328⟩,⟨(R (R u80 (R Z827 u79 79) 80) u112 112),(R (R Z1550 u93 93) u126 126),(R u48 Z2330 48),Z3848⟩,⟨(R u29 Z1032 29),(R u34 Z1802 34),Z2678,Z3991⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
