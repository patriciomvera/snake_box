import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1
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
private def s2386399 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 13087653934) (lf 90119) (lf 90119)) (lf 15906349229) (lf 43435743043599) (lf 1810621)) (node (node (lf 3154239499) (lf 14362124374) (lf 3154239499) (lf 3154239499)) (lf 1482805) (lf 14564368533) (lf 3473719)) (node (lf 100615582834835) (lf 136902151184553) (lf 1585320401323098192) (lf 3424615)) (node (lf 56628540153895) (lf 98530627489893313900199942) (lf 132507057627309) (lf 10939990040))) (node (node (node (lf 4764852231) (lf 12214599734) (lf 4764852231) (lf 4764852231)) (lf 96768768688270) (lf 62128917192783) (lf 3350935)) (node (node (lf 927837190347636870) (lf 868453) (lf 927837190347636870) (lf 927837190347636870)) (lf 9002857885867424759956) (lf 118761685926038) (lf 3375425)) (node (lf 14563877015) (lf 4362575901) (lf 1941733) (lf 3309933)) (node (lf 8486322024707362447522) (lf 5973286983) (lf 132507057660081) (lf 10469269532))) (node (node (node (lf 1006739467) (lf 12885770304) (lf 1006739467) (lf 1006739467)) (lf 97318524526737) (lf 132505178579089) (lf 3490077)) (node (node (lf 10403111059) (lf 136355548954736) (lf 10403111059) (lf 10403111059)) (lf 35737953558581) (lf 66526963769369) (lf 3359055)) (node (lf 19193315342) (lf 1441222253865304112) (lf 62129454243913) (lf 3375481)) (node (lf 12416524425) (lf 7181279307) (lf 66528305913909) (lf 136349911810076))) (node (node (node (lf 24740957921293) (lf 16107044931) (lf 24740957921293) (lf 24740957921293)) (lf 8855301943827497320616) (lf 117661972979906) (lf 3309863)) (node (lf 1237015) (lf 94298575369917379513745432) (lf 190221686292554) (lf 3391835)) (node (lf 1466531) (lf 1646787) (lf 9150634525732254580904) (lf 10939924496)) (node (lf 95668988559498) (lf 5436448781) (lf 13872528070709319761976) (lf 1876003)))) (node (node (node (node (lf 1204359) (lf 11677769774) (lf 1204359) (lf 1204359)) (lf 26941189349415) (lf 1504245711217672206) (lf 8658034785)) (node (node (lf 5301723143) (lf 131955757547606) (lf 5301723143) (lf 5301723143)) (lf 4094107701) (lf 1761367) (lf 3277113)) (node (lf 118209782161559) (lf 9150449853405433594024) (lf 1859683) (lf 3178857)) (node (lf 88858040197222780681601030) (lf 127007486189767) (lf 70926084186217) (lf 10201096216))) (node (node (node (lf 11208302727) (lf 12214681654) (lf 11208302727) (lf 11208302727)) (lf 35737416622125) (lf 53331750395921) (lf 3514795)) (node (node (lf 97316511015053) (lf 933989) (lf 97316511015053) (lf 97316511015053)) (lf 31339772698647) (lf 53332287348821) (lf 3522881)) (node (lf 10470252690) (lf 106115557138589) (lf 1612345848116297798) (lf 3457393)) (node (lf 3288670247) (lf 7047159881) (lf 132506990543024) (lf 105563585773596))) (node (node (node (lf 5033517067) (lf 13826023502) (lf 5033517067) (lf 5033517067)) (lf 132503030849705) (lf 1080978823225868432) (lf 3440927)) (node (lf 14161240211) (lf 35737953558553) (lf 119311441764505) (lf 3490127)) (node (lf 12953264273) (lf 12953526449) (lf 66528037642281) (lf 3219847)) (node (lf 1400875) (lf 7181262859) (lf 16712114357) (lf 12215148598))) (node (node (node (lf 95118293049483) (lf 16643981379) (lf 95118293049483) (lf 95118293049483)) (lf 3691421747) (lf 6241820755) (lf 3408175)) (node (lf 1677910023) (lf 101717107974297) (lf 1810525) (lf 3539291)) (node (lf 1417379) (lf 1745097) (lf 58830516477995) (lf 13087408144)) (node (lf 7315234859) (lf 14832738507) (lf 136904835801273) (lf 15436374118)))) (node (node (node (node (lf 1335435) (lf 131953073193006) (lf 1335435) (lf 1335435)) (lf 1360113478899417102) (lf 114363102478478) (lf 8657838145)) (node (node (lf 96216999387275) (lf 1876064) (lf 96216999387275) (lf 96216999387275)) (lf 93091568025198314593337364) (lf 1540279456911474710) (lf 3440955)) (node (lf 963853893275631750) (lf 172627352502314) (lf 125359560868002) (lf 3342697)) (node (lf 127005338443943) (lf 118211393151111) (lf 70926084153393) (lf 10201333784))) (node (node (node (lf 13355835527) (lf 12885450816) (lf 13355835527) (lf 13355835527)) (lf 62126769446959) (lf 62127843385361) (lf 3162383)) (node (node (lf 14027202705) (lf 15435907174) (lf 14027202705) (lf 14027202705)) (lf 1396146124410372118) (lf 53332287348761) (lf 3227973)) (node (lf 1279072875734867988) (lf 12953559197) (lf 128108608413863) (lf 3391859)) (node (lf 7046832169) (lf 13490512009) (lf 63228563054643) (lf 117658213859356))) (node (node (node (lf 10403045515) (lf 1597536) (lf 10403045515) (lf 10403045515)) (lf 106114751766673) (lf 7718215763) (lf 3178789)) (node (lf 46732801122323) (lf 66524279136281) (lf 136903762026649) (lf 3359063)) (node (lf 12886147216) (lf 614467) (lf 136905372803303) (lf 3408255)) (node (lf 3154468875) (lf 112163810721930) (lf 2039929) (lf 1335363))) (node (node (node (lf 918828891648401546) (lf 13825253454) (lf 918828891648401546) (lf 918828891648401546)) (lf 63225475784723) (lf 5973385237) (lf 3522863)) (node (lf 3691175955) (lf 136902151184567) (lf 53332555767837) (lf 3473761)) (node (lf 1876137) (lf 1876181) (lf 1630361895557480490) (lf 9664503824)) (node (lf 7315365933) (lf 15906513101) (lf 1121530463204868280) (lf 16107462768)))) (node (node (node (node (lf 873787397950750854) (lf 12214362166) (lf 873787397950750854) (lf 873787397950750854)) (lf 97318524510351) (lf 53331750412365) (lf 3227907)) (node (node (lf 113811198697611) (lf 933984) (lf 113811198697611) (lf 113811198697611)) (lf 16443154611) (lf 119311441649815) (lf 3178813)) (node (lf 48932092846089) (lf 21072592938) (lf 893029) (lf 3506539)) (node (lf 127005875364007) (lf 8486430125394151096454) (lf 13577380161132188794928) (lf 10201415704))) (node (node (node (lf 92918464454791) (lf 12885688384) (lf 92918464454791) (lf 92918464454791)) (lf 62126769446953) (lf 114912858316945) (lf 3162391)) (node (node (lf 3422740499) (lf 16107044970) (lf 3422740499) (lf 3422740499)) (lf 101167352135830) (lf 53332287332377) (lf 3162439)) (node (lf 19193315342) (lf 35738222010417) (lf 127558852591782) (lf 3277173)) (node (lf 11342766217) (lf 14564270217) (lf 1666395090623021106) (lf 126454307012636))) (node (node (node (lf 13624369291) (lf 15435874371) (lf 13624369291) (lf 13624369291)) (lf 132504104607913) (lf 63227757748243) (lf 3309861)) (node (lf 117108525703317) (lf 35737953443865) (lf 1117012018962530456) (lf 3490135)) (node (lf 417827) (lf 1663171) (lf 136904835915945) (lf 3539327)) (node (lf 90068884478223274941366282) (lf 7315497035) (lf 66527500640313) (lf 14362001443))) (node (node (node (lf 1140973575) (lf 131955220676686) (lf 1140973575) (lf 1140973575)) (lf 92487031301390908245950482) (lf 16443416787) (lf 3391797)) (node (lf 5838659591) (lf 106115288703129) (lf 121510263619740) (lf 3162467)) (node (lf 1026919682631073954) (lf 56630687899719) (lf 13429720636300764741676) (lf 9664610320)) (node (lf 12685025453) (lf 1695823) (lf 2007261) (lf 16644333688))))) (node (node (node (node (node (lf 155655) (lf 113261375242286) (lf 155655) (lf 155655)) (lf 15906218125) (lf 1504246261309063238) (lf 134156258083004)) (node (node (lf 5301723147) (lf 15369683030) (lf 5301723147) (lf 5301723147)) (lf 3825639475) (lf 14832803989) (lf 3506487)) (node (lf 118207768879251) (lf 136902151184537) (lf 1585337444088905816) (lf 3457383)) (node (lf 30239724199943) (lf 98531217785703672605851654) (lf 15906480301) (lf 95667712540696))) (node (node (node (lf 2617434119) (lf 12214640694) (lf 2617434119) (lf 2617434119)) (lf 96768768655502) (lf 53331750412305) (lf 3416479)) (node (node (lf 44533509398543) (lf 1876074) (lf 44533509398543) (lf 44533509398543)) (lf 1499191) (lf 118761685827734) (lf 3440961)) (node (lf 14563877013) (lf 4094074909) (lf 2007269) (lf 3342701)) (node (lf 8486285992611741450374) (lf 7047028807) (lf 132506789224625) (lf 10940022812))) (node (node (node (lf 5033271307) (lf 131954281152576) (lf 5033271307) (lf 5033271307)) (lf 132503030849709) (lf 132505178546321) (lf 3522845)) (node (node (lf 12013723795) (lf 16643981426) (lf 12013723795) (lf 12013723795)) (lf 31339772813337) (lf 66526426767385) (lf 3408207)) (node (lf 10537345169) (lf 1441222253865271344) (lf 62129454243881) (lf 3424633)) (node (lf 15637881001) (lf 7181295691) (lf 13724904574675183108148) (lf 11677319203))) (node (node (node (lf 9887797121271134789642) (lf 16107724912) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 8855234388183685070992) (lf 116562394103954) (lf 3244331)) (node (lf 1677910035) (lf 94300641405253634983526424) (lf 23220420690) (lf 3440987)) (node (lf 1859747) (lf 1679555) (lf 9150666052578913616040) (lf 95667175669776)) (node (lf 1417261) (lf 7315628109) (lf 136905641238745) (lf 1335397)))) (node (node (node (node (lf 1335431) (lf 15369355310) (lf 1335431) (lf 1335431)) (lf 26941189316623) (lf 114912858267791) (lf 8658034753)) (node (node (lf 43433863536647) (lf 14362230870) (lf 43433863536647) (lf 43433863536647)) (lf 3825639445) (lf 48934106587159) (lf 3326265)) (node (lf 118209782145171) (lf 9150418326558640242840) (lf 63229100089443) (lf 3211625)) (node (lf 88859811084653856798556166) (lf 113812943986823) (lf 62129722695761) (lf 13087473688))) (node (node (node (lf 13355786375) (lf 131953610063926) (lf 13355786375) (lf 13355786375)) (lf 26941189365777) (lf 62127843418129) (lf 3547567)) (node (node (lf 11879456911) (lf 1876082) (lf 11879456911) (lf 11879456911)) (lf 1396146674501828646) (lf 66526426882133) (lf 3547567)) (node (lf 10470252682) (lf 12953559221) (lf 1612345848116297766) (lf 3482023)) (node (lf 3825541159) (lf 14027399367) (lf 132506722107568) (lf 10469531676))) (node (node (node (lf 9597722763) (lf 14362001475) (lf 9597722763) (lf 9597722763)) (lf 106114751783057) (lf 1728595) (lf 3473695)) (node (lf 14161436819) (lf 66524816023607) (lf 136903762043081) (lf 3539279)) (node (lf 10470228112) (lf 106115490054320) (lf 108807456308923179341512744) (lf 3416479)) (node (lf 3154485291) (lf 99740291179273090748661770) (lf 136905641074869) (lf 12885426211))) (node (node (node (lf 95118293082253) (lf 16644595832) (lf 95118293082253) (lf 95118293082253)) (lf 63225610018867) (lf 7852433491) (lf 3440943)) (node (lf 3691192343) (lf 136901614297269) (lf 6510321749) (lf 3318163)) (node (lf 1482915) (lf 1876169) (lf 1630362445917470794) (lf 113259361976336)) (node (lf 4094042157) (lf 15906480331) (lf 136905574121688) (lf 868387)))) (node (node (node (node (lf 1597579) (lf 11677876270) (lf 1597579) (lf 1597579)) (lf 1360113478899384334) (lf 114363102445710) (lf 3162371)) (node (node (lf 113809185431691) (lf 15435874400) (lf 113809185431691) (lf 113809185431691)) (lf 12416622771) (lf 1540279456911376406) (lf 3473723)) (node (lf 1253401) (lf 172627352502314) (lf 1876069) (lf 3391851)) (node (lf 100616656707719) (lf 127007486173319) (lf 62129454063665) (lf 10201374744))) (node (node (node (lf 11208417415) (lf 13087801408) (lf 11208417415) (lf 11208417415)) (lf 62125695688721) (lf 62128917192721) (lf 3244303)) (node (node (lf 7674638247921714299016) (lf 131956831289446) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 101717107957927) (lf 66526426882121) (lf 3260741)) (node (lf 1279072875734867980) (lf 12685058205) (lf 127558852821190) (lf 3424627)) (node (lf 7046897705) (lf 14564335817) (lf 1666395641519816786) (lf 10469769244))) (node (node (node (lf 11476787339) (lf 1876035) (lf 11476787339) (lf 11476787339)) (lf 132504104607917) (lf 63227623530515) (lf 3195173)) (node (lf 10182981059645284720658) (lf 35737953542169) (lf 136903761928345) (lf 3408215)) (node (lf 105563586494608) (lf 680003) (lf 132506789404873) (lf 3441023)) (node (lf 7181033515) (lf 1679437) (lf 66528306077785) (lf 1597603))) (node (node (node (lf 1171471) (lf 15369617486) (lf 1171471) (lf 1171471)) (lf 3691405331) (lf 7852499029) (lf 3211569)) (node (lf 5838659603) (lf 101717107875993) (lf 53332555702301) (lf 3490145)) (node (lf 1482925) (lf 1026937276964864194) (lf 1941613) (lf 126453501706256)) (node (lf 11879686315) (lf 14027432077) (lf 136904768684216) (lf 933923)))) (node (node (node (node (lf 1105927) (lf 13087719478) (lf 1105927) (lf 1105927)) (lf 97318524477583) (lf 62127843434573) (lf 3260675)) (node (node (lf 113811198697607) (lf 16643981408) (lf 113811198697607) (lf 113811198697607)) (lf 12685090997) (lf 118211661586583) (lf 3244349)) (node (lf 10330573028832560988180) (lf 1548349) (lf 958565) (lf 3539307)) (node (lf 127005338427527) (lf 8486466154191170060422) (lf 13577380161131920359472) (lf 131951596797976))) (node (node (node (lf 900812294115631238) (lf 12885729344) (lf 900812294115631238) (lf 900812294115631238)) (lf 62126769446929) (lf 132505178595529) (lf 3211543)) (node (node (lf 5570224147) (lf 933994) (lf 5570224147) (lf 5570224147)) (lf 101167352037526) (lf 66526426865689) (lf 3211591)) (node (lf 2342934) (lf 1441187618913452080) (lf 127008761233574) (lf 3309941)) (node (lf 15637749927) (lf 15638012041) (lf 2007157) (lf 10469851164))) (node (node (node (lf 13624500363) (lf 15436636262) (lf 13624500363) (lf 13624500363)) (lf 132503030800529) (lf 7718199315) (lf 3326245)) (node (lf 117110136348821) (lf 66524816023593) (lf 1117012018962432152) (lf 3539287)) (node (lf 811043) (lf 1728707) (lf 136905372803273) (lf 83572547584016)) (node (lf 96218878664843) (lf 5167996941) (lf 13872528070710125199448) (lf 14362632278))) (node (node (node (lf 3154255887) (lf 13825359950) (lf 3154255887) (lf 3154255887)) (lf 100617462112403) (lf 14295916693) (lf 3359031)) (node (lf 5838921751) (lf 136902151184565) (lf 53332555800657) (lf 3309923)) (node (lf 1368103) (lf 56630687948871) (lf 13429734148748914294828) (lf 136349106503696)) (node (lf 11879686285) (lf 44535523139655) (lf 2007229) (lf 100067235512366))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 117659421818926) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 8707709976289488486540) (lf 1504246261309063182) (lf 3129472)) (node (node (lf 43433863536651) (lf 126458199326806) (lf 43433863536651) (lf 43433863536651)) (lf 4094074931) (lf 16443416725) (lf 3522871)) (node (lf 100615582834823) (lf 136901614182553) (lf 1585337444088905808) (lf 3506535)) (node (lf 56628540203047) (lf 98531217821732469624815622) (lf 1080994217999302828) (lf 100065759117336))) (node (node (node (lf 4764917767) (lf 15369420854) (lf 4764917767) (lf 4764917767)) (lf 96218677297294) (lf 62127843434513) (lf 3449251)) (node (node (lf 10035389090457605750796) (lf 16107044965) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 31339772796967) (lf 118211594469526) (lf 3473729)) (node (lf 14564139161) (lf 4094009373) (lf 1892455) (lf 3285391)) (node (lf 8486322021408760414342) (lf 5973352521) (lf 132506990739664) (lf 95667980976156))) (node (node (node (lf 2885804043) (lf 12885835840) (lf 2885804043) (lf 2885804043)) (lf 106114751783081) (lf 1080978823360118984) (lf 3359007)) (node (lf 14161207443) (lf 66524279136309) (lf 103972048106303450790821912) (lf 3440975)) (node (lf 12953297049) (lf 12953559225) (lf 66527500755017) (lf 3449251)) (node (lf 15637749897) (lf 5302214667) (lf 13724918087123332661300) (lf 11678277678))) (node (node (node (lf 86321394720907) (lf 933955) (lf 86321394720907) (lf 86321394720907)) (lf 8855301943827363070096) (lf 1744981) (lf 3309867)) (node (lf 30238247673875) (lf 94300641436780481642561560) (lf 23220420682) (lf 3473755)) (node (lf 10773348927599370633250) (lf 1745091) (lf 59930565173323) (lf 100065222246416)) (node (lf 3288703019) (lf 6241755149) (lf 136905641238713) (lf 1876131)))) (node (node (node (node (lf 1597575) (lf 126455514972206) (lf 1597575) (lf 1597575)) (lf 25841409253391) (lf 114363102478534) (lf 8657969249)) (node (node (lf 5301985295) (lf 136353804124246) (lf 5301985295) (lf 5301985295)) (lf 7852204085) (lf 48934106488855) (lf 3359035)) (node (lf 118209782145159) (lf 9150449853405299277976) (lf 106993846205060452603936802) (lf 3260777)) (node (lf 88859811120682653817520134) (lf 127008023060679) (lf 62129722695729) (lf 113259898847256))) (node (node (node (lf 10134610055) (lf 12214747190) (lf 10134610055) (lf 10134610055)) (lf 35737416622121) (lf 62128917192777) (lf 3383707)) (node (node (lf 14026940559) (lf 16643981413) (lf 14026940559) (lf 14026940559)) (lf 1396146674501828630) (lf 53332287348809) (lf 3178821)) (node (lf 10403070090) (lf 106115557073053) (lf 1612345848116068390) (lf 3506545)) (node (lf 7046766631) (lf 14564270279) (lf 1085497268139327664) (lf 13087506460))) (node (node (node (lf 11476770955) (lf 14362894422) (lf 11476770955) (lf 11476770955)) (lf 132504104607919) (lf 5839167571) (lf 3490079)) (node (lf 7748434236364146507923) (lf 31339772715033) (lf 119311441666201) (lf 3244369)) (node (lf 12886179992) (lf 1597507) (lf 108807751456828358694338600) (lf 3359103)) (node (lf 58827026571307) (lf 113813212455051) (lf 16443416757) (lf 12886237248))) (node (node (node (lf 112710479126669) (lf 117661569302606) (lf 112710479126669) (lf 112710479126669)) (lf 3557187603) (lf 6241853525) (lf 3457327)) (node (lf 5838675991) (lf 106115288719529) (lf 6510321741) (lf 3375457)) (node (lf 1417385) (lf 1745101) (lf 1630362445917470762) (lf 117657408552976)) (node (lf 3288702989) (lf 13758980237) (lf 136905574121656) (lf 1335402)))) (node (node (node (node (lf 1335443) (lf 136351119769646) (lf 1335443) (lf 1335443)) (lf 1360112928808026126) (lf 113813011087502) (lf 3187075)) (node (node (lf 113809185431687) (lf 868448) (lf 113809185431687) (lf 113809185431687)) (lf 12685058227) (lf 1540278906820018198) (lf 3506491)) (node (lf 48932092846103) (lf 21072674866) (lf 827491) (lf 3441003)) (node (lf 127005875314855) (lf 127008023044231) (lf 13577380161132188991568) (lf 15369175064))) (node (node (node (lf 13355901063) (lf 113262583201856) (lf 13355901063) (lf 13355901063)) (lf 62126769446957) (lf 101553901283135817486237712) (lf 3490065)) (node (node (lf 1204243) (lf 15435972710) (lf 1204243) (lf 1204243)) (lf 101717107859607) (lf 66526426882073) (lf 3293509)) (node (lf 14832345229) (lf 12684992669) (lf 127558852821158) (lf 3506547)) (node (lf 11879653543) (lf 15638077641) (lf 1666395641519816754) (lf 10469810204))) (node (node (node (lf 13624270987) (lf 1597541) (lf 13624270987) (lf 13624270987)) (lf 132503030833297) (lf 7718232147) (lf 3227941)) (node (lf 86321931657363) (lf 66524816023605) (lf 1117012018962530504) (lf 3424599)) (node (lf 319523) (lf 811075) (lf 132506789404841) (lf 3473791)) (node (lf 58827026554891) (lf 5436448843) (lf 66528306077753) (lf 13825064995))) (node (node (node (lf 1140973579) (lf 126457662455886) (lf 1140973579) (lf 1140973579)) (lf 7717969971) (lf 14564368595) (lf 3162419)) (node (lf 47832446984211) (lf 136901614297257) (lf 14832803997) (lf 3514795)) (node (lf 1876141) (lf 1630279) (lf 62129722712141) (lf 9664544784)) (node (lf 12684992683) (lf 15906611405) (lf 1121530463204868280) (lf 1335410)))) (node (node (node (node (lf 1543626759) (lf 113261912113206) (lf 1543626759) (lf 1543626759)) (lf 792729753094504590) (lf 53331750412361) (lf 3293443)) (node (node (lf 783705509597364358) (lf 15435874405) (lf 783705509597364358) (lf 783705509597364358)) (lf 12416622741) (lf 118761685926086) (lf 3309885)) (node (lf 101715094462613) (lf 4362575925) (lf 1876195) (lf 3178861)) (node (lf 127005875298439) (lf 1646665) (lf 132507057856721) (lf 10201481240))) (node (node (node (lf 900812294652502150) (lf 15369502784) (lf 900812294652502150) (lf 900812294652502150)) (lf 91882494582086001678942224) (lf 114912858284177) (lf 3277079)) (node (node (lf 10134659219) (lf 16643981418) (lf 10134659219) (lf 10134659219)) (lf 100617260679318) (lf 66526963769417) (lf 3162443)) (node (lf 2342926) (lf 11806492703664571351088) (lf 1908841) (lf 3342709)) (node (lf 12416589993) (lf 1663051) (lf 66528306159701) (lf 131951865233436))) (node (node (node (lf 7453250302387237781643) (lf 868419) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 132504104607889) (lf 102158438002440724053245970) (lf 3162407)) (node (lf 810733705035423890) (lf 66524816023577) (lf 1117012018828214424) (lf 3211609)) (node (lf 1368227) (lf 1859779) (lf 136905372803241) (lf 85771570872336)) (node (lf 95669055742114) (lf 6241787981) (lf 13872528070710125199416) (lf 786467))) (node (node (node (lf 5301739535) (lf 136353267253326) (lf 5301739535) (lf 5301739535)) (lf 98968060313746) (lf 14832836821) (lf 3408183)) (node (lf 47832446984199) (lf 136901614280857) (lf 70925010313297) (lf 3342691)) (node (lf 30239724216359) (lf 56630151012359) (lf 16175177933) (lf 85772107743256)) (node (lf 15906250925) (lf 44535523139599) (lf 1941725) (lf 105564793733166))))) (node (node (node (node (node (lf 1138823) (lf 11677728814) (lf 1138823) (lf 1138823)) (lf 1433647) (lf 1504246261309030414) (lf 8658034801)) (node (node (lf 3154239495) (lf 14362165334) (lf 3154239495) (lf 3154239495)) (lf 7852171315) (lf 9003002018649834406036) (lf 3211577)) (node (lf 118207768879239) (lf 7084382990303170461848) (lf 1585337444088873040) (lf 3539303)) (node (lf 56628003266567) (lf 118211393167559) (lf 1974385) (lf 105563317338136))) (node (node (node (lf 4765048839) (lf 126456051843126) (lf 4765048839) (lf 4765048839)) (lf 1450033) (lf 62128917192781) (lf 3482023)) (node (node (lf 10035389090457605734408) (lf 16108003440) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 31339772796951) (lf 1777753) (lf 3506497)) (node (lf 7969822186296669536392) (lf 11658630518499183001628) (lf 56631493189671) (lf 3375473)) (node (lf 1384489) (lf 7047094345) (lf 132506990739632) (lf 100066027552796))) (node (node (node (lf 5033287691) (lf 136352327729216) (lf 5033287691) (lf 5033287691)) (lf 97318524493969) (lf 941365585509941392) (lf 3408159)) (node (lf 12013756563) (lf 35737953558569) (lf 136903762043093) (lf 3457359)) (node (lf 12953297041) (lf 12953559217) (lf 66527500754985) (lf 3187075)) (node (lf 8560118009301034123400) (lf 58829174300683) (lf 16712114389) (lf 12214255651))) (node (node (node (lf 112709673787531) (lf 1597554) (lf 112709673787531) (lf 112709673787531)) (lf 1466419) (lf 5973385299) (lf 3359023)) (node (lf 47830433718291) (lf 106115288719541) (lf 23220338762) (lf 3490139)) (node (lf 1384611) (lf 1679561) (lf 59930565173291) (lf 105562780467216)) (node (lf 4094009387) (lf 14027432139) (lf 136905641107641) (lf 15435874339)))) (node (node (node (node (lf 1204363) (lf 11677810734) (lf 1204363) (lf 1204363)) (lf 1360113478899417126) (lf 936862535504150670) (lf 8657969217)) (node (node (lf 81605370723237347941498886) (lf 827488) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 7852236853) (lf 1540279456911474758) (lf 3391803)) (node (lf 819738705199775878) (lf 4094058539) (lf 106994141352965631956762658) (lf 3309929)) (node (lf 100617059377319) (lf 127008023109831) (lf 62129722499121) (lf 117657945423896))) (node (node (node (lf 11208351879) (lf 136351656640566) (lf 11208351879) (lf 11208351879)) (lf 35737416622097) (lf 53331750363153) (lf 3244301)) (node (node (lf 14026940553) (lf 16644874360) (lf 14026940553) (lf 14026940553)) (lf 1396146674501730326) (lf 66526963769431) (lf 3195205)) (node (lf 1286173) (lf 12953559213) (lf 1612345298024710182) (lf 3539313)) (node (lf 3825606697) (lf 15638012103) (lf 64329148424243) (lf 113260167282716))) (node (node (node (lf 13624254603) (lf 786499) (lf 13624254603) (lf 13624254603)) (lf 132503030849681) (lf 63227757764691) (lf 3522847)) (node (lf 1220629) (lf 66524279136297) (lf 136903762043033) (lf 3162451)) (node (lf 12886179984) (lf 581699) (lf 108807751488355205353373736) (lf 3383707)) (node (lf 7181017131) (lf 927853687049044106) (lf 1117027413064843444) (lf 1597475))) (node (node (node (lf 112711552966797) (lf 13825212494) (lf 112711552966797) (lf 112711552966797)) (lf 7717953587) (lf 7852466261) (lf 3506479)) (node (lf 47832447000599) (lf 106115288719513) (lf 6510321693) (lf 3440993)) (node (lf 1482921) (lf 1876173) (lf 1630362445917274154) (lf 9664462864)) (node (lf 7315267629) (lf 14832771277) (lf 136905573990584) (lf 16107044899)))) (node (node (node (node (lf 1597587) (lf 105565330604086) (lf 1597587) (lf 1597587)) (lf 97318524510375) (lf 1712209) (lf 3195139)) (node (node (lf 113811198713999) (lf 16107044960) (lf 113811198713999) (lf 113811198713999)) (lf 12148170901) (lf 119311441748167) (lf 3522875)) (node (lf 48932092846101) (lf 21072674858) (lf 860261) (lf 3457387)) (node (lf 100617059360903) (lf 7896134315035445444742) (lf 13577380161132188991536) (lf 126454038577176))) (node (node (node (lf 13356032135) (lf 117660629778496) (lf 13356032135) (lf 13356032135)) (lf 35737416572945) (lf 132505178595533) (lf 3277077)) (node (node (lf 5570207763) (lf 136354877866086) (lf 5570207763) (lf 5570207763)) (lf 101167352135846) (lf 66526963769429) (lf 3342661)) (node (lf 8117414155484147122316) (lf 1581121) (lf 1044962122311188646) (lf 3178869)) (node (lf 12416524455) (lf 15638143177) (lf 1666395641519685682) (lf 15369207836))) (node (node (node (lf 11476885643) (lf 1876163) (lf 11476885643) (lf 11476885643)) (lf 106114751733905) (lf 5839151123) (lf 3260709)) (node (lf 99516339658901) (lf 66524279119897) (lf 977398781112287384) (lf 3473751)) (node (lf 352291) (lf 1630403) (lf 136904835915977) (lf 3506559)) (node (lf 7181000715) (lf 6241755211) (lf 66528305946681) (lf 13825761358))) (node (node (node (lf 25839664226315) (lf 13825294414) (lf 25839664226315) (lf 25839664226315)) (lf 7717937171) (lf 14832804051) (lf 3309875)) (node (lf 3691175943) (lf 136901614297241) (lf 14832738461) (lf 3539297)) (node (lf 1876149) (lf 56630151028807) (lf 62129722712109) (lf 131951059927056)) (node (lf 15906218155) (lf 8707854109071898132620) (lf 2007277) (lf 16643981347)))) (node (node (node (node (lf 2617368583) (lf 117659958689846) (lf 2617368583) (lf 2617368583)) (lf 96768768688294) (lf 44535523123217) (lf 3326211)) (node (node (lf 927820697673220230) (lf 15436914790) (lf 927820697673220230) (lf 927820697673220230)) (lf 16443187381) (lf 972895731106496662) (lf 3350935)) (node (lf 12416393367) (lf 4362575917) (lf 1908965) (lf 3244397)) (node (lf 6715398561535624495238) (lf 5436416071) (lf 132507057856689) (lf 136349643374616))) (node (node (node (lf 1138699) (lf 126456722931776) (lf 1138699) (lf 1138699)) (lf 106114751783085) (lf 132505178595473) (lf 3375385)) (node (node (lf 12013707411) (lf 16107061360) (lf 12013707411) (lf 12013707411)) (lf 1515577) (lf 53332287234073) (lf 3342667)) (node (lf 19193315342) (lf 1441222253865304120) (lf 66528037642343) (lf 3252619)) (node (lf 15637815465) (lf 5302231115) (lf 66528306159669) (lf 10469916700))) (node (node (node (lf 15944059559947) (lf 1597546) (lf 15944059559947) (lf 15944059559947)) (lf 7084346957107568115856) (lf 118211795902611) (lf 3211559)) (node (lf 954848893111279762) (lf 66524279021593) (lf 6241804363) (lf 3359067)) (node (lf 1400995) (lf 11953940565911115726914) (lf 8855486620552901755048) (lf 9663963152)) (node (lf 94569476931722) (lf 7315529805) (lf 13872528070710125068344) (lf 1335392))) (node (node (node (lf 43433863553039) (lf 14362083414) (lf 43433863553039) (lf 43433863553039)) (lf 100067571941522) (lf 16443449557) (lf 3424567)) (node (lf 84023517546404981246148614) (lf 106115288604825) (lf 12987084341976316444752) (lf 3408231)) (node (lf 56628003282983) (lf 56630687883271) (lf 16175177901) (lf 10200834072)) (node (lf 12684992653) (lf 44535523106831) (lf 1941693) (lf 11677491246))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23163b78233100d 0x1ff2463c5190af1 0x1d9a464c2330476 0x232646487630462) (w 0x21f4465c4210805 0x14a2466c8c11136 0x14aa467c34f06aa 0xdca468c15502b6)) (q (w 0xeac20848d38766 0x1d3c32248d5882a 0x4ec46bc6a10c8b 0x236e3a2866a91b3) (w 0x14fc44d48dd8e02 0x13043cb48df9126 0x238e3a786a091c3 0x230444b84c10f35))) (q (q (w 0x239e029809c91cb 0xd0c354c62b0d51 0x22dc470889291d3 0xd0c31486a691c3) (w 0x1d143a148eb8c9a 0xdca351c6a30e87 0x1d3c33344cd899a 0x23b629f85da8ccf)) (q (w 0x4fc477c6450dd9 0x1d3430248f18a0e 0x1d3c376462d8c5a 0x23d6477850691e7) (w 0x1bb447bc74f0e99 0x23ee28388f98c0a 0x1dca346c74f0d19 0x196247ec8b30866)))) (q (q (q (w 0xd7c0b286b50dd6 0x2406313870291ff 0x23d409d49038a5e 0x241603d877291eb) (w 0x181447bc8f70e81 0xafc15c490791da 0x242e0dd85629213 0x234a486c02d0825)) (q (w 0x2446209890f87ce 0x1d34489c74f0e4d 0x10e421e8372922b 0x10f6315864e8873) (w 0x18143ac8917827a 0x1ac439f871e9233 0x18d22bcc35f0af2 0x61410746358dea))) (q (q (w 0x247633387269237 0x1ef248fc2310685 0x1d5c302492189de 0x181431587589247) (w 0x1cac325464f8c9e 0x3ec09d49258cda 0x24a619087bc924f 0xae2495c3750825)) (q (w 0x10cc283492d81c2 0x24464888414925f 0x24c645981951055 0x166a499c1d30421) (w 0xd0c28389358bb2 0x24de35086ed0e4e 0x9e432887470ce9 0xb2c155467582ca))))) (q (q (q (q (w 0xebc29885609273 0x24f61e6840c9277 0x24fe2d583f10b4d 0x128a4a0c0290079) (w 0x68a4a1c3ab0766 0xdca4a2c037071a 0x251e1d58399086e 0x4fa492c9250279)) (q (w 0x1a34350494981d6 0x25360a288389297 0x14d24a7c5510b4d 0x20fc2a889518332) (w 0x211c42187fd102e 0x255626785f292a7 0x255e42687db0031 0x1a9c4acc6f50de5))) (q (q (w 0x1b1a4aec50512b7 0x1bd436446c78e56 0x19fa4afc66f0d93 0x23bc28246258c4a) (w 0x1b7e3a786de92c3 0x18a434a49638dda 0x259e3a5868e92cb 0x259437349698c8e)) (q (w 0x25ae4ae834092cb 0x1f3641987cd0031 0x1f7e3ef88510031 0x59431b87250cad) (w 0xe3c20640d381a6 0x1d4e3a986048c6f 0x19b2266c4c90999 0x3c094496d8c4e)))) (q (q (q (w 0x1f9400c41298256 0x1d3c33d412b86e6 0x25be31486828fcb 0x192436ac7450da9) (w 0x1b424b9c49312e3 0x189432446d18e9e 0x206c3e4801892eb 0x25de39587548f93)) (q (w 0x19c24bcc6050cda 0x1b5436246718c56 0x207c165888c92f7 0x66415e497d906e) (w 0x260636886ec92ff 0x17ba4c1c6290c99 0xb2c44d4985899e 0x194a4c3c8211072))) (q (q (w 0x26260b286870e92 0x193410986290cdd 0x220c3ed81788c53 0x1f6e356835e8c9b) (w 0x18860b286210cb5 0xaf232dc95b0681 0x12924c5c15d02c2 0xd2a4c6c35706b6)) (q (w 0x259c33e498f849a 0x264e3a786c09323 0x1d2c37049958dda 0x2666363864a932f) (w 0x183444d499b880e 0x1824423499d8c0e 0x182c44d499f9072 0x20ba4cfc99f0c22)))))) (q (q (q (q (q (w 0x49a4d0c8210c12 0x236c33f49a38206 0x21e44cd813e8cff 0x189c325813e91b7) (w 0x15404e466d8cda 0xe6a4cdc413081a 0x25cc09f49a586ae 0x1b163a286c492e7)) (q (w 0x16c4d3c1990449 0x26420984110736 0x26ae22a88b49353 0x18141a088e30e99) (w 0x26b619087b891c7 0x14ea4d7c3210f7d 0x14b24d8c35706ba 0x23ac09f49b38a7e))) (q (q (w 0x22b44c482e291d7 0x1f14400801885c7 0x26344c580188f8b 0x21243eb80189313) (w 0x262e28588948faf 0x26d64498609116d 0x16aa336c66d0425 0xcd409b4947928e)) (q (w 0x117c25049b789ee 0x5740d149b98992 0x169c1da85608347 0xa6413e49bb8b52) (w 0x1d5e37a8756937b 0x2302327c64f027d 0x26fe4ce88970c12 0x270628f85230bd9)))) (q (q (q (w 0x270e1d983b70b55 0x10541d983e70891 0x189c39449c58826 0x20142578814938f) (w 0x272e1c984129393 0x165a4e6c22f0685 0x1d14399491d923a 0x97a4e8c691139f)) (q (w 0xd6c24f49d3837a 0x1d2c33e449f86ae 0x275e3a085e093ab 0xc524ecc4170825) (w 0x277619f89db9296 0x19444efc7470c25 0x7544f0c165000a 0x16f42ef41cd839a))) (q (q (w 0x278e3a5873083ab 0x279645e82cb1081 0x184e30a86130009 0x1bfa30ac3ab1349) (w 0xd420949e792ce 0x27ae4b6820e93d3 0x185620a86150821 0x19a24f6c1f303bd)) (q (w 0xb2c3cf49ef8e96 0x252c18b49f18592 0x6860ae81a093e7 0x1ff24fac1d31029) (w 0xdca4fbc7fb0596 0x9d418c49f98876 0x18ae315869693f7 0x1a0234bc1850a5d))))) (q (q (q (q (w 0xb2c1a149fd8c4e 0x1b0648986c093ff 0x189e39486270d49 0x244e29f84330b35) (w 0x21aa4c8c9910555 0x16ca500c8330596 0x24741084a038ba6 0x281623f85ce923b)) (q (w 0x1c5a398c9ef0e61 0x27be34987178e56 0x281e0fa81f90441 0x1c0a504c1b50441) (w 0x9d418a49fd93fa 0x28360e9856e9417 0x19f4389c74b0e25 0x284621f8152941f))) (q (q (w 0x104a509c2ed0695 0x16842c24a158876 0x28662858570942f 0x188c18d868f062d) (w 0x1ccc3a287148c47 0xc4a50dc5710e67 0x89c2d54a1d8c56 0x1b3e3a386ce943f)) (q (w 0x1d1c35e4a218d5a 0x204411787768d7b 0x289610382311447 0xae2511c8c91445) (w 0xb444234a2784ce 0x1d163a287009453 0x28ae0d181b70571 0x1042516c38f0829)))) (q (q (q (w 0x11f41b94a2f80a2 0xfbc4a184a11463 0x28d61d684a09467 0x16942d481bf0ac1) (w 0x28e61c884a4946f 0xaf24eac9d50dc1 0x11dc1b94a3b84ce 0x20fc2858840947b)) (q (w 0x290629e85f2947f 0x17ac2f781c30abd 0x29162dd85dc9487 0xaf2523c7170add) (w 0x1e0400c4a2b9456 0x277c35647818f16 0x2782356c35f000a 0x62134c26904e6))) (q (q (w 0x14f42f6416782ce 0x29261d6839693bf 0x196e308865b0a05 0x17ba396c6f50e59) (w 0x1292525c5eb0386 0x1ec3b24a35946a 0x23bc2814a4d8ff6 0x3b409d4a4f8276)) (q (w 0x294e13d82b894a3 0x177a52ac74b0c8d 0x140a47bc60511ee 0x265c3a848f991f2) (w 0x296630284e114af 0x9d427189d50559 0xf1435649d588aa 0xeac29c43bf877e))))))) (q (q (q (q (q (q (w 0x25a418b43c5876a 0x16ec2ed4a5b94a2 0x297e12c85a694bb 0xae01583b10079) (w 0x15442d541c18382 0x1b8652a86e094c3 0x1ab252ac4e50276 0x16aa226c457089a)) (q (w 0x17841138a638a7a 0x1392532c2dd0686 0x76c0bc4a678786 0x29a60cd81910032) (w 0x270c2d3858106e5 0x29b61c784a494d7 0x266a504ca090449 0x28ba537c413005e))) (q (q (w 0x258c2814a2f80b2 0x1a7c35f4a7189c6 0x1afe00283cb0c3e 0x1b62379c72d0de5) (w 0x25d4156472d92de 0x16524bac13b12df 0x155429a4a738842 0x10742834a75832a)) (q (w 0x29e60da81a294ef 0x1d5e30287570db1 0x1d443024a7b8926 0x64c17982ba8ea3) (w 0x1ade35b835e85e7 0x14a430289770e05 0x19ea381c8110a7e 0x105c282467b91e6)))) (q (q (q (w 0x29f62ce85ea92ef 0x1d343a786ed0a09 0x23cc27f474f8c0a 0x1bd436c474d8e9a) (w 0x23ce07d8a7a8db3 0x181418c862b0eb1 0x2a0627488f894ff 0x1d64342c6ab0d09)) (q (w 0x1ff2541c605055a 0xd42504a8594ca 0xc42064a87893a 0xe6424e4a898822) (w 0x10842824a8b950e 0x1034544839a951b 0xae401981a28737 0x1d142944a8f856e))) (q (q (w 0x1cac37885069523 0x1812394c5950e52 0x14fc294472b922a 0x2a4e06282b8922b) (w 0x156429a81b70be5 0x2a5e0ca8534952b 0x1ac41af4a998ab2 0x14d401b83968d63)) (q (w 0xe4c29d4a9b8a66 0x14cc485853a953b 0x1a3c3a587509217 0x17aa54fc3170d1f) (w 0xbc2094aa18aa2 0x2a960dd855e9547 0x1372553c0ed0f05 0x2aa624e84a50212))))) (q (q (q (q (w 0xcfa35ac6b506bd 0x15e2555c7fd05ba 0x6b42a74aad83de 0x1812557c5290a5e) (w 0x28841af474d8e9a 0x1b9e37a86e69443 0x2032558c9071021 0x2ac440647038e06)) (q (w 0x1a3e34783149563 0xd2a362c6c50e01 0x295c27147018636 0xdec2014a578c0a) (w 0x2ad61bd88ca9567 0x169255bc38f0939 0x1f409e4ab98aa2 0x2af61ba84069577))) (q (q (w 0x17ba55fc2c90685 0x6e44a04ac185e2 0x9f60b0827c8373 0x173a0cfc15d033d) (w 0x58c28845cf8a46 0xe5e1ab83968a23 0x772231c35b08c5 0x57c0ef41dd82be)) (q (w 0x11861ad846083bf 0x9fa0d2c15d0349 0x147c49d427f82c2 0xe661ab83989277) (w 0xf420f0c15f03c1 0x14842c243d186b2 0xf3e1ac83ce8b0b 0x157a487c359121d)))) (q (q (q (w 0x147c2b1455f8a3e 0x158628f85608ac7 0x288a4a0c1611379 0x148c50249bd866e) (w 0x27b60af89ec940b 0x762511c3571491 0x5744a241d982ae 0x23b630388ec928b)) (q (w 0x170a2a5c5170a95 0x184428345c38a36 0xe161a783849493 0x15321e5c3510795) (w 0x145c2a7454d8a2e 0x171628d85c48a9f 0x62213cc15904f1 0x14642bd418982aa))) (q (q (w 0x11761a9845c8af7 0x62a0c6c1550319 0xd3c1c1418b82aa 0xe061a783808707) (w 0x1432287c15b0a1d 0x40c4dc450d82b6 0x26de03789b69373 0xbca50bc521142d)) (q (w 0x183449742f3820a 0x19d60ac8674925f 0x28ca171c7f705c5 0x57c5344a33931a) (w 0x1afe1a886be94d3 0x7324d4c0131351 0xd441df41cd82ae 0x11361a9844c877f)))))) (q (q (q (q (q (w 0x24da4a3c357128d 0x187400249378c16 0x187e30f80048c3b 0x1230bc6170009) (w 0x186c00246198c32 0x186e3288164800b 0x592328c65302c9 0x195c0b246538caa)) (q (w 0x59632c81648cab 0xd7a148c6790521 0x1acc1af46578d5e 0x19663ac860486bf) (w 0xa42302c7550c09 0x1bd432042918e96 0x190e35586428c83 0x1ae233cc7470df1))) (q (q (w 0x1d1c31846ab8e8e 0x18e63a386388c63 0x185a32ec7470cb9 0x1d2432846178e92) (w 0x195e3a486568ca3 0x194a30cc73f0c31 0x1cfc35846538e7e 0x1ac6392870c8d5f)) (q (w 0x1952002c7250009 0x1c941af46558e4a 0x1876375861c86bf 0x1a2a359c6eb0d69) (w 0x1a7c30f468b8d3e 0x5760ae80188c3f 0x620b5c16b0031 0x57c00c416382c6)))) (q (q (q (w 0x5860b0801882bf 0x620b4c1690031 0x1f8c00c469f8fa2 0x1ae63f480188d6b) (w 0x62375c7f50031 0x1e8c00c46f58fe2 0x1c363fc80188df3 0x62392c7ed0031)) (q (w 0x2c0bc40198ec2 0x4600881788017 0x5e200ac01502f1 0xd5428741798fa6) (w 0x14361aa850c8a1f 0x1432287c5150a1d 0x1474288450d8a2a 0x1cfe0dd893a8a23))) (q (q (w 0x1a7a0b1c35d02c5 0x215435a469f869a 0x5e642b81788d6b 0x1ae23a3c3f1142d) (w 0x219c37546b990b6 0x1bd643186f48dd7 0x1c3237cc7ad0df1 0x217c392470d90d6)) (q (w 0x663b480188e4b 0x1d423a4c0071351 0x265c273474b932e 0x2aca3acc7510eab) (w 0x265c36147618786 0x1e8e4b383148ed3 0x1eb6008800b02c1 0x29623e8c321067d))))) (q (q (q (q (w 0xfd42d447d38786 0x15142a388fe8fc7 0x240628a2a8fd3 0x1fc631686a08fdb) (w 0x28da3d1c7a30c8d 0x266409e47f58afa 0xf4242bc4090ff3 0x104c206893b80aa)) (q (w 0x285e38b86049353 0x3e452cc0f30c3d 0x1d2c2724ab3827e 0x2b0e3f883428e97) (w 0x200a562c1b10c41 0x2b1e1de83c30c6e 0x14f41a186a30bc1 0x1a8e2d485a5044e))) (q (q (w 0x2b2649189830275 0x4400a800b0f89 0x2b363fc84049597 0x1cc09e4acf80fa) (w 0x2b4e133890895a3 0x1f12380c2bf0e01 0xada56ac10b021a 0xe542524ad7836a)) (q (w 0x2b6e22d83be95b3 0x138256ec4e309ca 0xdd420147698ed2 0x2b86373870495bf) (w 0x202c17d83011595 0x2b963f8833e95c7 0x104a573c6e109c5 0x2ba602a8007134a)))) (q (q (q (w 0x25d2575c39b07a2 0x3845644aed84ea 0x1272578c4a115df 0x2bce22584df15be) (w 0x124257ac0e10945 0xbc0ae4af781de 0x2bee133892c95f3 0x1c3a57ec5bb0b65)) (q (w 0x3cc1df4aff8d66 0x1944385854a9603 0x15ac38b86d69607 0xf0c1bd850b091e) (w 0x1543e24b0588aa 0x124c039892a960f 0x2c261908ae49257 0x1282585c6e709cd))) (q (q (w 0x189c2cd4b0d8896 0xbc42f946278686 0x1fb606587ec961f 0x1292588c9cf0dc5) (w 0x14f42d24b138062 0x15ac0f4857a962b 0x2b2a58cc571162f 0x288422e4acb9016)) (q (w 0xe1601083849443 0x152a3a6c4210e99 0xcfc3fe4b1b8366 0x13d427b8372963b) (w 0x2c863108722963f 0xf0c27d8af309cd 0xc6c1988aaa95e7 0x11fc26486030f06)))))))) (q (q (q (q (q (q (q (w 0x1ff446489369557 0x1e943c181450286 0x141428384ef0982 0x2c96225849c9647) (w 0x6a40b24b2786ea 0x18b44ac8b229653 0x2c8e40a84211246 0x128c24e80c508c5)) (q (w 0x4f400e8adc9657 0x2b763e188091592 0x2b72596c5530a65 0x1b9c4c184bd096e) (w 0x2b7647c88151246 0x203a597c109033d 0x248c36486e715e6 0x2bce4e484a715ba))) (q (q (w 0x50c0a38a850f05 0x141c20b84230ec6 0x1d0c40a892312b2 0x1e9432c87530d52) (w 0x2c8c4088add09de 0xe342994a8595e6 0xebc1d585a495bb 0x16a41da85a695e7)) (q (w 0x2a1654288129647 0xe1620283850805 0x140a598c25d0b55 0xa342e14b3392b2) (w 0x2a9a146c5db0bc2 0xf5c2014aa7828a 0x7430f4b3587ba 0x2cde2038403008e)))) (q (q (q (w 0x1aca1e7c3eb079d 0x2c6c2ef4b39883a 0x195c38585df8bb6 0x2cee21088fa9637) (w 0x2b6259ec4210a0d 0x38409d4ad9821a 0x166c1f18aac967f 0x128a556c53f0b2a)) (q (w 0x2d0e2948b4186ea 0x2d161f183d70ad5 0x14d25a3c6210e21 0x14a25a4c53b075e) (w 0xc8432d4b15962a 0x2d361ca84a29697 0x1f125a7c9610275 0x3325a8c1070206))) (q (q (w 0x3e41df4b5381aa 0x2d5e1bd848e96ab 0x2d661b483ab1655 0xe361b4838d1655) (w 0x201a5adc0e11619 0xf0c3a54a85950a 0x26664cc84048e97 0xcfa5aec6210e79)) (q (w 0x16ec2f64b5f857e 0x194c33181d896c3 0x2d8e13b85b68cc7 0xd2a5b2caff0a99) (w 0xdc0cf4b6785e2 0x9f25b4c5350a66 0x2dae15e82bb0526 0x2db615f84a70bdd))))) (q (q (q (q (w 0x243a5b7c2bf0685 0x156c1b94b7188ea 0x132c263837296e7 0x2dde2ab853296eb) (w 0x2d3256ec55715b9 0xeb454d4b4d821a 0x1aa45b74b798a66 0x134c268837296df)) (q (w 0x11f41f788d289a7 0x2d960d88b6491a7 0x2dee25185310575 0x2df62e482eb0bd9) (w 0x2ca5bfc4690d6d 0x273c2d94b8180e6 0x14f42994b838ea6 0x2e1e54a8aca970b))) (q (q (w 0x15645c4c2f50be5 0x2e361de84e69717 0x2b2a5c7c45509cd 0x2caa5c8c333066a) (w 0x20145c886030b8e 0x13a427787a5171e 0x13945c9c3751026 0x108446585950ae6)) (q (w 0x2a142a885591022 0x1c9c29e88070786 0x248c37386c90c5a 0x116c30f4b95901e) (w 0x13ac35b84e703ae 0x1f0c3ff880909da 0x2c943e94b978ae2 0xdf41bb8805172e)))) (q (q (q (w 0x142c294837506f6 0x1d143898b95101a 0x248c3a987510dce 0x201c40783c31026) (w 0x15fc5c34b958a7a 0x16541d18b64970f 0x204421088cb0b32 0x1ffc4048573170e)) (q (w 0x2b7a5b2c5250ba2 0x2b7e2d28533082e 0xdd45c981b70a6d 0x2d9456f88111196) (w 0x13b42f585f30b92 0xbc458e453789d6 0x16d418782750ff6 0x17ac2f985bb057e))) (q (q (w 0x14dc406850b0ae2 0x1b2437389cf0e26 0x1d4c3a886a10e4e 0x1444409862d1246) (w 0x201c40783c31002 0x204229bcb95150a 0x1d2c4074adf95be 0x2b6a29bc537163b)) (q (w 0x2e443014adb88a2 0x13bc2b987a516cb 0x10843a6859509d2 0x156431688110e4e) (w 0x129c29e85e30aa2 0x2b7a3a6ca850a6e 0xdd456588cb0b06 0x2dd45be85331532)))))) (q (q (q (q (q (w 0x14dc542880b1002 0x2a1649186c90e9a 0x1d3429b83f916f1 0x16aa29bc8010a22) (w 0x232c2018811082e 0x14d45b48375036a 0x1b2429b8a850a66 0x1d3440085111246)) (q (w 0x14dc1e1880e8a6f 0x11545ab4537900e 0x1bb428188068e9b 0x2e5a542c4a70c5a) (w 0x142c1e1837d06ee 0x107400f8b9695bf 0x2b7c20184090a5e 0x203c1e1850b163a))) (q (q (w 0x1b2437387450e26 0x203449187530ea2 0x14de40988070a6e 0x16a23abc7570e99) (w 0x2a545b44adf882e 0x2e1e12a85ac963b 0x17ba5c9c0eb0275 0xe3c2994b9585ee)) (q (w 0x10341d6839a9733 0x2e7628585289737 0x18dc5cfc375101a 0x2e7c24e4ba1881a) (w 0x10425cfc44b156e 0x112c2714ba395a2 0x8f43288672974b 0xe4448684a2847b)))) (q (q (q (w 0x24362e38a428ce7 0x2e841de8b9f09c1 0x2b2c0f18620973f 0x1fec2a082f50d6e) (w 0x169413782751022 0x1f0c3ff88090bee 0x11441e985c90a7a 0x16cc2da8373035a)) (q (w 0x142c1ba83870a5e 0x16ec2e3880d1656 0x14f42f585f31732 0x20044078511173e) (w 0x1b9c29b88031016 0x1d4c4e787451246 0xda448641ad9026 0x6b420b874e921b))) (q (q (w 0xf2a0d6c807150a 0x68a542c7db0d7a 0x17125d3c55d0aa2 0xa1e2d985b9050e) (w 0x204c5d4c45514ad 0x2bda0d6c1ad100a 0xbdc58e4af78962 0x2c1c2094b1d8be6)) (q (w 0x2c1e1c786370ce6 0xe0a5d5c6f30b31 0xe0e248848f004a 0xe3c58380c50945) (w 0x272447c4b07956e 0xda41c38b2a975b 0x128c5a88782975f 0x17825a8c4a70982))))) (q (q (q (q (w 0x138437187431212 0x2b54554844b0196 0xf443e2819f06da 0x129c1db8055005e) (w 0x2c1c31b8413158e 0x14f440781ad102a 0x2e641c7853b0376 0x14dc40188010a22)) (q (w 0x1334555814a89c3 0x202c4008ab711a6 0x1b7c29b8803174a 0x13fc37b86ed0d52) (w 0x167420b8815100e 0x242c21b8373087e 0x13841da81ad071e 0x14dc40185111732))) (q (q (w 0x2cba270c8011016 0x2d442518783000e 0x138427fc4a70982 0xe3c5cc853b0376) (w 0x14440d68815100e 0x2eb429b88031002 0x1282270c1ad100e 0x16cc484c44b167e)) (q (w 0x129c5cf85d31557 0x142c29b880311f2 0x1d1449186e71306 0x20544068753139e) (w 0x18b437689771026 0x165c0f2856c92ef 0x1acc0d581650aee 0x16f42df85e10a56)))) (q (q (q (w 0x2ac429f842d084e 0x1f0c3ff88091022 0x18b43a087270a16 0x1d4438987530e8a) (w 0x25dc5d64ab1901a 0x195c35d4977901e 0x201c2708976958f 0xcac56541ad835a)) (q (w 0x8e431044e1865e 0x6042954977846a 0xef420841818a8e 0x2c1e017819e95ab) (w 0x1042518c3e91461 0x42c2504b2f80e6 0x2e7e1f585a496a3 0x2e9621b85510c6e))) (q (q (w 0x16aa4fcc43713f1 0x24ec2094bad837a 0x135249dc38f0c6e 0x26a226ac36706da) (w 0xef420a4bb1870e 0x28f61f48a3c9767 0x2e625dac6b30e75 0x155427f4bb78aa2)) (q (w 0x20541c78b990a76 0xe9c58d44ff976e 0x1bb43a085070bb6 0x2ede0eb85709637) (w 0x104a54ec19d1539 0x141c20b8bb995a2 0x18b449186ed1306 0x118a5ddc5371006))))))) (q (q (q (q (q (q (w 0x2eec4034bbd88ea 0x201429b8803071e 0x14ac01385289777 0x137c2b58b970b16) (w 0x20342858ab1050e 0x278c38989230dce 0x1cec3a987450ea2 0x2024408842d0d66)) (q (w 0x201c27684eb0ffe 0x1bb4283880f035a 0x187a558c8070c5a 0x14a4391845b004e) (w 0x15ec27381d70a56 0x15c42d281e90a7a 0x26a41de857d0ad6 0x13b43e187ff081a))) (q (q (w 0x2efe407850b0b0e 0x15ac5e0c3bd1745 0x14a429e85a50ae6 0x141c20b8bbf06ea) (w 0x260c37387130e8a 0x248c3a887530dda 0x2ac4407850b0c5a 0x201c4098bbb101a)) (q (w 0x2ac629b8803035a 0xcc0cf82b50bdd 0x128c23c890b0376 0x14ec29984ff1656) (w 0x202c1c78ab7071a 0x16ec55544ff894e 0x14a440a853d0bd6 0x260c28584a70e06)))) (q (q (q (w 0x1d143a889e31246 0xa1a381c80d0ea6 0x9c295853f164a 0x1acc355873b0702) (w 0x1c0c1ba83a10fb6 0x13b43ff88091022 0x201440381ad09d6 0x278c28584a70a6e)) (q (w 0x20343a987450ea2 0x2aae59f84a28e07 0x137c58c4b25894e 0x1c8455785d30b66) (w 0x14a41d486b30e1e 0x1c0c2c38b2506ea 0x260c38989e30e8a 0x142c49187510ea6))) (q (q (w 0x203c28884ff101a 0x202440088051562 0x13b429b88030ffe 0x201c0d6881309d6) (w 0x14cc1db890a89ff 0x1f6c35583828e07 0x1cd636c87349563 0x1b64283842d1561)) (q (w 0x204431689230dda 0x2c6629b87ff1012 0x7f45658b7d033d 0x105c2d585a5036a) (w 0x123c36a86ef0a0e 0x14cc29a83750726 0x1b7c27343938aa2 0x2e4430185bb1636))))) (q (q (q (q (w 0x10342aa857d077a 0x1ffc40485331352 0x161c29288010a22 0x2f042734b1b902a) (w 0x1b6c369843d132e 0x13a458d8375091e 0x2c641c984ef0f4a 0x6b427684eb0a4a)) (q (w 0x204c22a88010a22 0x14dc401880709fe 0x6542ce8b648da7 0x2a9c4fb853b0a66) (w 0xe8c2f085db0b76 0x12442478ab106ea 0x1bb437786d10e86 0x1ffc40484170a0e))) (q (q (w 0x200c1c988150a4a 0x14dc2928b190da6 0x1e9427584ed09d2 0x115440381ad09de) (w 0x2004288881309fe 0x2e5c1e4861e8727 0x941bc80b90d6e 0x278c248848f0b72)) (q (w 0x1d4436c86e70e26 0xe4c406850b1246 0x1f0c3ff8809101e 0x201c0d684eb09da) (w 0xe4e40984ff08aa 0x139a29bc3050be5 0x278c2ca82870aca 0x248c3a887270dce)))) (q (q (q (w 0x6b427588110c5a 0x154429e880f100e 0x204c4008511163a 0x1d444f182868da3) (w 0x1b44406880f0a16 0x12c435987830e76 0x13ec25789c9095a 0x122422a8393094e)) (q (w 0x202427684eb09fe 0x204c0d688070ffe 0xe261c48b76835b 0xa1a1c9c1b5033d) (w 0xfc41b944ff976a 0x1b4e1b685848da3 0x141c2f085930685 0x18b44ac87430d42))) (q (q (w 0x166a377c9230ea6 0x115424846f38de6 0x1f0e22a848e8f4b 0x26a24b2c965062d) (w 0x16924e4c367075a 0x178c30149f78bfa 0x2a9e2d485a5068e 0x2b8c2f6859f0695)) (q (w 0x2ac62fb857f0bfe 0x140437686df09c9 0x2ac42538aa709d2 0x18443fe8609102a) (w 0x17ba58cc60d1022 0x2c645718b1b8b92 0x97456587630846 0x16a42d281bf04a6)))))) (q (q (q (q (q (w 0x1ff440783c31562 0x204430488150c22 0x17242fa4b198c1a 0x15fc12c8ae31596) (w 0xd2a2fac5a50b56 0x168c2f4855d09c2 0x2b2c2e48602963b 0x169c52f825309c2)) (q (w 0x202c40088d3163a 0x3ac52a4a5f9562 0x180c3fd878309d2 0xd2c2f282f10606) (w 0x2ac42d1855d09c2 0x2956401880f0786 0x169c2f9825315c5 0x2c645588a5f14aa))) (q (q (w 0x205430887fd1006 0x201c30688110c12 0x2b2c2e485ec94ab 0x2c66129825915c6) (w 0x27524b1c9630a01 0x1da43b049d581de 0xf0c56747698786 0x2c963648718963b)) (q (w 0x2a9a52aca550359 0xfd42d24aa79562 0x1ce42e24b6586e6 0x114421785b506be) (w 0x1fec271850104ea 0xaec373895913c6 0x68c24c87050dfe 0x2a242068b9b1742)))) (q (q (q (w 0xa0428583d307d2 0x2b2c3b1880d06e6 0x97429e85510ab6 0x16940df834904a6) (w 0x203c55888130b52 0x200455384e908fa 0x1ff43ff88091016 0x204430488150c22)) (q (w 0x1ff452f84a70c1a 0x204430488150c22 0x2c6c56547638c1a 0x15742d4825315c6) (w 0x180a2fac5f51562 0x13865588a4b09c2 0xdd415689fd0a51 0x1ffe519849d01c2))) (q (q (w 0x9d43ff89d51009 0xc0c28587fb0f06 0x203c29e82bf05e2 0x202c2f585ef1026) (w 0x2034270847709d2 0x10ec1b985c71542 0x20443b185f5086e 0x182430687fd102a)) (q (w 0x6b440588010c22 0x14ca0d6c80714aa 0x187439d44e18aa2 0x1d8e2f185a48beb) (w 0x24ba3c1c2270695 0x141a3ffc4331756 0xfb403848098de6 0xfb64c385dc80e3))))) (q (q (q (q (w 0x202e01980c502b9 0x34a406c3910945 0x45c238828b016e 0x4c427181af03da) (w 0x1b7c19f83410266 0x1bdc37686a90c86 0xb7441740b78642 0x45e55e84a281a7)) (q (w 0x24420f6c1c90441 0x28e41c884a308ea 0x203e26088f88517 0x2046114822d0c35) (w 0x2d2a4fec3df0af5 0xb4c19f4a5589de 0x8b40b24a5f863a 0x443e44aa78452))) (q (q (w 0x1882558c825002a 0x86c1c94abd85b6 0x13bc5384393805e 0x2ac60058ab09697) (w 0x8825bbc24f0441 0x6941124b918486 0x11c35f4b979412 0x88c4f682249743)) (q (w 0x2eae0ef821e93db 0x14d24b9c0ed12e5 0xf9c1e84bbb8322 0x2f064ca8404977f) (w 0x136626c836909b5 0x2ac226dcbb50519 0x18444914ab1904a 0x2f0e04b8222976b)))) (q (q (q (w 0x87a5e2c1bb0349 0x7e42d44bc78322 0x2f2e23c85ce9793 0xb244c384cf0f21) (w 0x2c564808b14979b 0x1c545e7c7450a55 0x17c62dd85f097a3 0x202e24e880b0945)) (q (w 0x26ea5e9c2750559 0x8825eac16d0486 0x5ec5e84bd78b46 0x27ce4f9834097a3) (w 0xe4451c8bbd0945 0x2f6e061816097b3 0x128a5dfcbbf0825 0xe625b8c41316e2))) (q (q (w 0x2f7625284a1075a 0xaea5efc1e713c1 0x5741124be18332 0x16c5cb4be382be) (w 0x2e5e2098411071e 0x67a5f2c5a30bd5 0x67e299853b0376 0x20825f3c1d3041d)) (q (w 0x10fc3b74bcd979a 0x8c4117889717d3 0x26464c8831497d7 0x67a5f6c38f0a75) (w 0x9f415c419f871e 0x2dac0d1816f036e 0x61c0bf89e097df 0x2fce13a85b697e3))))))))) (q (q (q (q (q (q (q (q (w 0xe025fac9c1115d 0x1122563c34f158e 0x278c2db444987de 0x2fe6338820e97ef) (w 0x227a5fdc2750555 0x2ff628e851f1732 0x29b255fc231157d 0x2dc61c78a2d16e2)) (q (w 0x2ffe23a84971221 0x30061aa851513c1 0x300e1db83af0945 0x30165f7802f16d5) (w 0x14ea5a0c4a71681 0x22fa603c02f0062 0x13742504c098866 0xd9c4a18bb09817))) (q (q (w 0xe2e1c58a149763 0x83a50ac5510a69 0x105c5314c0d82f6 0x28ee0bd8a3a94c7) (w 0x2692607c3e907a1 0xeb44d24c11875e 0x17c03089e09827 0x18628585b480bf)) (q (w 0x247260ac55b0b49 0x1daa48ec60f0462 0x101a60bc08d00f6 0x10942cd4c1986f6) (w 0x183421087289837 0x3076046864e8e53 0x18342108bc10a0d 0x308607d8490983f)))) (q (q (q (w 0x29ca59ec60d1679 0x287432c4a738c1a 0x308e0468834943b 0x30963bc824b1089) (w 0x22ac008800b0dd5 0x91411f800a984f 0x91411f87ac9853 0x30b62d4882a9857)) (q (w 0x2c0af815d043d 0x2be2617c1790022 0x2be6110821f00a2 0x118a617c015185d) (w 0x543e64c3188ee 0x30ce41e800b0022 0x30d60cb81050579 0x20da61bcb49072d))) (q (q (w 0x87a61cc83f06f6 0x2f5261dc1bd036e 0x10cc43c4bd58afe 0x65c1124c3d8846) (w 0x300e6018560987f 0x1012620c3c30805 0xc040054c438786 0x4dc0a94c4585f6)) (q (w 0xdb42318c0a988f 0x142c4134c0b86ce 0x1284543810e9893 0xb401982229897) (w 0x17bc1db8aa4989b 0x14c0ef4c4f8bda 0x6dc0b68c3b0446 0x14fc2cb4c3b837a))))) (q (q (q (q (w 0x100a629c23118a3 0x23e262ac48f12f6 0x15745d64c578c22 0x31662e38a4a975b) (w 0x1724301829b0bd9 0x3176221837298b7 0xe62474c22711d1 0x317e2318b2b0012)) (q (w 0x17a40e183b70ac5 0x318e0e9856c98c3 0x2f12632c5590a69 0x31600480c50572) (w 0x26a2633c0590259 0x31a61cd89a507d2 0x13bc52888ef0a01 0xcd430148ef8962))) (q (q (w 0xbc415b4c6b963e 0x18441648ac298db 0x142c481860498df 0x31c601b880a9207) (w 0x12d625784b50f21 0x12d43cf84b11135 0x21fc260878e98e7 0xa64065827c98eb)) (q (w 0xed45eb855e98ef 0x31cc63a888c97af 0x1e34258886c98e7 0x31ee14c82b698f3) (w 0x2a2a63ec98912ad 0x226263fc49d075e 0xd2a640c79d0962 0x87a641c23f065e)))) (q (q (q (w 0x30c13e4c8580a6 0x180a643c2bb056e 0x2645cb4c898b0a 0x32166428222972f) (w 0x11543d287350b71 0x6fc0dd82228e6b 0x30445eb84129917 0xd9c1e888d497af)) (q (w 0x4400a8724991b 0xc0417d88a3188a 0x129c2f98c72988b 0x147c26b85ea991f) (w 0x32461b5852306e2 0x324e12c82531561 0x325641584211039 0x325e35b80810c3d))) (q (q (w 0x14424b5c32112d5 0x7f43a3451186ba 0x30c60648c308e8f 0x2a92038c04f00e1) (w 0x12d463a4aa58a3e 0x28c61ac8a30896b 0x1eb251ec35b1479 0x10ec60a47ad802a)) (q (w 0x2f560ba8bd498eb 0x27225acc3b316b1 0xcdc5e649c98766 0x30060ad8c00979b) (w 0x314a546c60d1519 0x184419f4c538c0e 0x28861a98a209933 0x2a12486c3711219)))))) (q (q (q (q (q (w 0x1c5cb4a8586a2 0x2ffe1ad8bfe972f 0x31aa627c9c1189d 0x181c4834c6b82ea) (w 0x29ae0ba8a6a920f 0xa2a3ffc60d0ffd 0x5545f8428b801a 0x1fa628b87e897e3)) (q (w 0x2992351c60b0d45 0x5e43d64a658c16 0x326e2658bae8f5b 0x2c6255fc60f157d) (w 0x28245eb4b19849a 0x2ab63038aac9413 0x16125ebc32111c5 0x18cc0474c9d83ee))) (q (q (w 0xb45894c9f8c32 0x32860cb8b6a9627 0x14aa651c1f111fd 0x14c45e24ca58a16) (w 0x9c0c44ca7806e 0xb9c195834a9953 0x1eba656cc2f1957 0x77a657c75d0846)) (q (w 0x32ce02d8cb183ee 0x32c610f8c851961 0x30ba65ac2e70695 0x14b265bc2ed05ce) (w 0x5ec1114cb986f6 0xb9c5654cbb80e6 0x112c5ee4cbd85da 0x9f400481a2997f)))) (q (q (q (w 0x14842d34cc1990e 0x17fc2d34cc38a3e 0x331e205853a998b 0xaea664c3990945) (w 0x6646274ccb805a 0x323664689a4999b 0x313a667c05b0c29 0xaea668c5fb032a)) (q (w 0x15c57c4cd3999a 0x14d45a4856299ab 0x194434382e08ac7 0x335e04b84128d0f) (w 0x17b25a3cb470a99 0xde42264cd98aa2 0x1dbc212886e99b7 0x337e13d82b699bb))) (q (q (w 0x338645a853f1185 0x445f1c01517c5 0x8fc12281791852 0x4400a870c9853) (w 0x33964578ce38016 0x21fa61bcc370a75 0x139a673c8990f4a 0xf0c2b84ce98786)) (q (w 0x33b623c84a099d7 0xf24ccc3c31331 0x131c56043bb8776 0x33c621f814a99df) (w 0x284a679c0970165 0x42415c4a1384b2 0x33de22a85b299eb 0x58a67cc1bb190d))))) (q (q (q (q (w 0x14740058011002a 0x33ee0cc856282c7 0x4467ec01502b9 0x9141a54cff82f2) (w 0x142c48a4d018602 0x2e6c1ab840c9a07 0x341601b84129737 0xaea683c0e90c3d)) (q (w 0x25dc35b4d09806a 0x343624c81109a17 0x343e2e3847d0bdd 0x17ca665c02f1995) (w 0x158a1dac3b50766 0x42c15c4d11837e 0x14c02d84109a27 0x4400a87809a2b))) (q (q (w 0x345e3ca800b0f2a 0x54008800b0e49 0x2c0af4d199146 0x2c3eb4d1b802a) (w 0x347643980150022 0x347e43a81851039 0x17b2690c2590695 0x2f042804d238b3e)) (q (w 0x1f5c211807f0786 0x168c253840d0fbe 0x13a42f685ef10be 0x200400c8d230c06) (w 0xd5c009801706b2 0x279c2954019801a 0x1f2413a81850632 0x1ae4643850b03a6)))) (q (q (q (w 0x5ac3e286eb0e4a 0x1404211887a8f8b 0xdd43bc8899081a 0x2006295852d0a16) (w 0x22d44f3c1d313f5 0x259c3a289591002 0x2f9c334866b0cde 0x2f9c46e852a8cd7)) (q (w 0x19ac41688270a16 0x1dc1928bf08cd7 0x19c432189330266 0x5540bf818700be) (w 0xf0c2178ac680bf 0x1404294845508a2 0x1bdc38384e309ca 0x142c0c3805f0dd2))) (q (q (w 0x20644118765104e 0x17e41087a7105a 0x1cc03f841110e9 0xc64349896d1266) (w 0x22d444e81cd04ea 0x60c0be88590ee6 0x17e335805f030a 0x1144211842f1509)) (q (w 0x138c272850103a2 0x259c4cb89590632 0x21da0e6c6690cde 0x84c039807f0822) (w 0x22ec13a8185039a 0x22c44508829112a 0x37a02fc05f0eea 0x2c091c2a10246))))))) (q (q (q (q (q (q (w 0x6860d087c504fe 0x2d400a828100bd 0x17e0d684a70342 0x2400a8ba719bd) (w 0xaec082814a8343 0x18a6314813c839b 0x2a240e6817b182e 0x1f120e6c25d044e)) (q (w 0x17c0d081cd174e 0x168c29e84e9044e 0xf4c58f8a310aa2 0x2fd42f6855b06e6) (w 0x94c00c8d0f0ba2 0x17bc0d68d2104ba 0x17e4c7834b0c06 0x6865f781210295))) (q (q (w 0x440d0827f0245 0x2c7c02f8007001e 0x17b42f7855b0aa2 0x17443018d0f17ea) (w 0xd2c12e82530032 0xd2c691898f1a42 0x318c39985b48033 0xadc649405f8a16)) (q (w 0x17e13a805e8247 0x83a0d0c55116d1 0x6140e6c5b50e62 0x9d40d086b90a16) (w 0x58c11381230546 0x2b2c0e9817902ba 0x2c6138d1904a6 0x17243d680150022)))) (q (q (q (w 0x263c00c85bb0a46 0x661a582531a42 0x14ac2da853d16c1 0x142c0c28901139e) (w 0xc4c35c86930d22 0xa8c10381d30342 0x93410f412384ea 0xc6c68c81231596)) (q (w 0x5740b18c2702be 0x2fd400a80110016 0xcac19781790ba2 0xadc55841238032) (w 0x54005815d0246 0x17445fa80110f5a 0x64195832f02f2 0x9fe3d1813c8247))) (q (q (w 0x642ae85fb0bd9 0xf0c43740198246 0x190e1a485a68247 0x6146318a0f0555) (w 0x318c4f783188cd7 0x9d46178ae303a6 0x167c2a886b90a16 0x34641788ab10ae6)) (q (w 0x4400a800b0dd6 0xbec180857f0a42 0x2c6410f47318032 0x2c0af815d1596) (w 0x15fc00a81790022 0x6418082fb0a42 0x142c335415f8e62 0x2da435c866b84ea))))) (q (q (q (q (w 0x1bac398815f040e 0x4400a800b1a32 0x15cc2bf8ab102c6 0xbc417d82bf0a42) (w 0x2bfa0afc0190602 0x6c42a783d908d6 0x15c42dc85b50746 0x19ac107852b0a5e)) (q (w 0x24044b6850b03a6 0x19f44f186810e2e 0x1cc60c282750556 0x1ae4399cc27188a) (w 0x17442c386b50d3e 0xc041788ab1057e 0x1cca34fc01905f6 0x2ac415f85d10b0e))) (q (q (w 0x6417d830105e2 0x2c2898853113e 0x6418082fb0d3e 0x214c399889e8d3f) (w 0x161c34f80110a26 0xbc455882bf0ba2 0x1a7e00c82fb0602 0x227c45587311a31)) (q (w 0x1a7c00a851310a6 0x2ac415f85d10b0e 0x64178830105f6 0x58c17882070342) (w 0x1a7e00c82fb0602 0x2b2c1268cc3185d 0x6418082fb0d3e 0x88c056814a8d3f)))) (q (q (q (w 0x2400b81a518d6 0x5a40d28c848d6b 0x2a1c4ea88848e67 0x13e41b284770e66) (w 0x1ae23d1c82709d2 0x1e8c635800d0026 0x1cd23d1c8b50f2e 0x142c4ab84b101de)) (q (w 0x1f7c3e4849d04ea 0xd5c42f878b0dd6 0x6943998c8506b6 0x5ec0e4821e8e6b) (w 0x24044b3852b0632 0xab233ec6810cfa 0x221c285867d01d6 0x138a33ec9d504ea))) (q (q (w 0x208422a84b112c6 0x16e233ec67d103e 0x9d428584e31622 0x1e143cc878f08aa) (w 0x23bc445467d8cfa 0x1e2e44c87bf0f3a 0xdcc23b8a870cfa 0x1e8c39a800d18d6)) (q (w 0x169c29e8b2302ea 0x16a41f784e9082e 0x17a430181ad0d6a 0x2c8c2d485e50aa2) (w 0xc0c17882bf0b4e 0xcbc12980190602 0x1e3a33ec15f0d3e 0x78235ac0fb01d6)))))) (q (q (q (q (q (w 0x220439841e18026 0x1cd644388851096 0x1e643cb87930e61 0x1cd639a89d50f12) (w 0x207c40e84550ed1 0x1e2c39a8829104e 0x13e41b284771516 0x13a42c38147087e)) (q (w 0x81227cc3ef082e 0x78609a8c6b03c2 0x52a39ac1d31051 0x15442f481e109f2) (w 0x17e42d38b230b52 0xc0c17882bf0ba2 0x1a7c19782530032 0x78633e820702be))) (q (q (w 0x78430185e50b4d 0x57c34f8253065e 0x18243a740198032 0x20bc39888b682bf) (w 0x338c1738b6903c3 0x230c43488bd115a 0x13e615f85110b0e 0x19ac63189a1142d)) (q (w 0x1824407467d8a16 0x23844da88f88d3f 0x1a7c3ce47699126 0x1a7c3cc478b9132) (w 0x1da43c5867d112a 0x309c33e86b88ed3 0x4400a800b1a32 0x14445b4876905f2)))) (q (q (q (w 0x1da60d684f9057e 0x54005869f0fbd 0xbbc1738d170022 0x1a7e0d684f90ed2) (w 0x2c37c84ef0fbd 0x1ee23b4c011002a 0x13bc3df87bb0cfa 0x208433588928f47)) (q (w 0x2da43d188951132 0xafc288876905ce 0x2c3ef47a3835a 0x23ea3e2c011002a) (w 0x1f7c26087c98c12 0x4400a800b1a2e 0x226433e88929003 0x19ac3c2467d912a))) (q (q (w 0x1304335c7990f3a 0x2da433e87c911c2 0x1e8c0a2880105ce 0xafc288869f09f2) (w 0x1cc441744f9835a 0x230c43488bd115a 0x19ae470866b0982 0x21a445e88ad03c1)) (q (w 0x19f433587c91186 0xbfc17681b70a6a 0x14442c381ad09f2 0x260c5c941e1857e) (w 0x20bc13a82ab0d06 0xafc3e488c30f3e 0x2fec342865885ff 0x1824260879d0f0a))))) (q (q (q (q (w 0xdd4620887c89f3 0x31c2335c5331732 0x69433ec007001a 0x2fec34086c70cd6) (w 0x13e446188bd105e 0x144417f84a718e6 0x100a17fc17b057e 0x2e641ba886f0246)) (q (w 0x19f40d284038a66 0x88227cc4a718e6 0x19ae003802f03be 0x100c1ba87c310fd) (w 0x13e433581a50a66 0x1a0434186c70db2 0x225444c882117f6 0x30bc0bd82f905fe))) (q (q (w 0x78465b8c3b1962 0x15cc29082bf0a22 0x1e14076881e83c3 0x310c40e42ff8d6a) (w 0x105c0f044039052 0x190c2bf83490b56 0x249410841e18032 0x190e44887c489f3)) (q (w 0x4400a800b0d71 0x6145fd4681913e 0x83c33f8bfa8d3f 0x225444981d3030a) (w 0xd2a33fc8991042 0xc6235ac1e1198a 0x1e8e107866912ce 0x10123e2c015184d)))) (q (q (q (w 0x13e2400c21112be 0x257e0e9880f80f6 0x89c44a876f100e 0x258e35a824d04ba) (w 0x4f24dacbf90cb1 0x248c4c189d580f6 0x9d415b876493df 0x83c18c817b04ce)) (q (w 0x19c44f7877503a6 0x89c3a8865912ce 0x1de24fdc60904ba 0x1dea507c8bb12be) (w 0x283c4fd88bd12be 0x258c0d6825d044e 0x640f086b5049a 0x258e21f85aa83c3))) (q (q (w 0x84c107804517bd 0x283e463859693f7 0xcfa50bc2310681 0x9cc1584a878592) (w 0x2a262e4899e84e7 0x19b2571c08d10dd 0x11545f94aff811a 0x148c28f85ea9633)) (q (w 0x2894464884296c3 0x20a40c288b09193 0x2b0a512c2131266 0xbfc5764ba78596) (w 0x2c7c3d84bc1903e 0x213444184e912d6 0xb7464c496b8c22 0x165c2138ca297bf)))))))) (q (q (q (q (q (q (q (w 0x12f43594bf38b36 0x25dc39e4bf9896e 0x12dc14785c3184f 0x311619f85e10bba) (w 0x16543e4857517f1 0x19325fcc605138e 0x29da638c241048e 0x41415d4a77897a)) (q (w 0x32de0a1876c9927 0x338e4a881991a21 0x83c108801f0319 0x8e011818a9a23) (w 0x165c21381e9118d 0x16f42ed4d218b36 0x2af25f9cbf3096e 0xd0448f831f063a))) (q (q (w 0x322c2b14abd8462 0x63c3264d238a6a 0x186c32e8d109a4b 0x344423988ec9a4f) (w 0x19c425b865d11f2 0xc7c32c86b70c36 0xb541a081d3157a 0x272a55ec91f05b6)) (q (w 0x1cc56a49cb812a 0x2454654852a95ab 0x19740c54ca98a7e 0xf8c2bc418b8c36) (w 0x34a6277815e8af3 0x30da695c7170ad9 0x26c4f64d2d980e 0x6460c88c649a5f)))) (q (q (q (w 0x319612482430c99 0x2fea5afc6a916bd 0x8ec60d4d318d0a 0x244e489876c9a67) (w 0x4f418b807303d9 0x34de0bd821e9a6b 0x196421e862b1a69 0x34e617d85ee9a6b)) (q (w 0x342a69dc0f70c25 0x1b845334d3d884e 0x35060178bc49a7f 0xd026a1c4ef09c5) (w 0x20dc43f861113b6 0x89c40f888b04ea 0x11ae23585c493b7 0x184a6a2c65d0c35))) (q (q (w 0x29fc07880f7008a 0xb1c30d813b027a 0x19644c186a90686 0x212c43f8611176a) (w 0x222c13a87d91102 0xc7418f8227103e 0x184443f4d47906e 0x276e6a389da9a93)) (q (w 0x72409e80730441 0x248c53f89831a8f 0x9d441b8d491a97 0x276e4ed881f1116) (w 0x1a3a6a4c57f0c99 0x207c4458d4d84ea 0x207c13a888a9a9f 0x2f065e0888a9aa3))))) (q (q (q (q (w 0x3c407b80410c25 0x222a020c13b027a 0x282a6a9c81f1416 0x2f4a346c6a10d1a) (w 0x222c168892f0cf6 0x5143c782ff18e6 0x934444888d103e 0x19ee43f824b0eda)) (q (w 0x223433d8d290f61 0x92c3b6887f0866 0x104233dc24d1112 0x276a224c8d50892) (w 0x30ec6a4467b8cf6 0x222c13a8d4a9a53 0x21fc304867b103e 0x13bc599467b911a))) (q (q (w 0x1ffc43f4b338d2a 0x180c2b985ef094e 0x193419585c905f6 0x914125823f0eda) (w 0x1ffe00c8889044e 0x222443f860d1a69 0x276c33d831b0032 0x34d64ed867b0ffe)) (q (w 0xd2c15f83031781 0x19ec3ff8d351783 0x13bc3a747ff93b6 0x352618d8d529a6b) (w 0x13926a9c32f0c99 0x11242748d55877a 0x2aec09e886d00e6 0x1bdc376843d0dbe)))) (q (q (q (w 0x92c3b684330a0a 0x64444860d09d2 0xe943ed444990fe 0x1414238804107c2) (w 0x256409881330a06 0x3522020c6411306 0xcc43d880410d2a 0x1f64440884b0636)) (q (w 0x222430684e9103e 0x19ec3ff887f0032 0x19ec2248bc113b6 0x34e2020c7ff13b6) (w 0xe8c2a741318b92 0xdca099c52b0a5e 0xf862d489c307ea 0xb3e167817d0555))) (q (q (w 0x28721fac0f11a75 0x15f41b9444983a6 0x19062e389f888e3 0x11ae2da846b0b71) (w 0x19e433dc73d0a1a 0xb043ffc61b0c42 0x18446a749db858e 0x9a250ec83710fe)) (q (w 0x83c00e822d0102 0x24e4157830f042a 0x61432c86710d0a 0x29fa5e0c31f0c22) (w 0x16e405d861d03a2 0x29fa69cc75113c6 0x35262868d3b83a6 0x59430d86791a72)))))) (q (q (q (q (q (w 0x1a145fd82cf0306 0x222c13a86591506 0x1f64440884b1782 0x18440208805103e) (w 0x287418e831f10fe 0x25f64be888d106e 0x1714237847314e1 0x7430e80bb0b6e)) (q (w 0x83c109873d03a2 0xb1c19c81650c42 0x222c13a8bfb0562 0x19644f186710d0a) (w 0x220442581850ea2 0xc7c43f86110fb2 0x276a541c5d1063a 0xc7c155833917ce))) (q (q (w 0x352423549db84ea 0x186c31086790e7a 0x19c434289db02fa 0x9d43a8865913c6) (w 0x1f644408a831116 0xc7418f887f0c22 0x20dc50e897d0ba2 0x25f60208805103e)) (q (w 0x354a4edc1d3062d 0x16fc2da4a1d8656 0x1bee37d81650a1a 0x21fc44686091a9d) (w 0x22243068d4e9507 0x21fc4be8a830032 0x21c040861c9507 0x7ac0e5820e9783)))) (q (q (q (w 0x29fc0e883f497cf 0xac416782c50c36 0x19c43428be717f6 0x212c44686090cb2) (w 0xb1613a87d91102 0x10b438e86ab0701 0x14b42cd8d210842 0x3941724d498c1a)) (q (w 0x150c32a89fb0d12 0x614109801d1a92 0x29fc0e987830512 0x2f9c5fd82b1057e) (w 0x19c434287450e4e 0x183432c87530c5a 0xb142e880191112 0x212c0c2888b04ea))) (q (q (w 0x201440f87d91102 0x25f419b887f0082 0x222a172ca830636 0x201443f8a83058a) (w 0x29fa162c81f0082 0x1a2644582750c12 0x16dc37e85bf0c41 0x1bec69c80bb0a1a)) (q (w 0x18740a0875113c6 0x7440e5820d0df6 0x222c13a868903a6 0x278c162818302fa) (w 0x182449187511306 0x1f64440884b111a 0x21fc0208805103e 0x1bf433d414185ca))))) (q (q (q (q (w 0x34841fa871c841b 0x83431081af0366 0xa2453f81d303a2 0x212c5f382ab0562) (w 0x1d444f187d91102 0x1c9c32c86850ce2 0x29fa106c60d0c5a 0x2ec5e942c59aa2)) (q (w 0x143437e861f0512 0x1ffc14785b50b6e 0xb140e981d10396 0x222c106818302fa) (w 0x19644f186851aa2 0x1f64440884b0ea2 0xb942e88a83103e 0x22243068041100a))) (q (q (w 0x21fc4be81410032 0x50623e83e08083 0x19320c1c61115c9 0x13120e8c2eb05ea) (w 0x2dca106c6570dba 0xb162d485ab0b02 0xb14172c44118b9 0x13160e9831287c3)) (q (w 0x2f6a286c53d12a1 0x2f8415b8c85189a 0x105c47d45818332 0x22343c78c7314ca) (w 0x184431687410d42 0x2914635467b90fe 0x34a42d38b230a7a 0x89c33d82e90c9a)))) (q (q (q (w 0x1d0419083430f62 0x30ec3168ae50d42 0x21fc308884d057e 0x16e2174c88d0082) (w 0x221405d86898a16 0xae45f0861304ce 0x4f4070807500f2 0xc7c16d861b0276)) (q (w 0x238c1a1876d0502 0x212c113824f18ca 0x1a8402087d91102 0x278c32c843d0c5a) (w 0x351c2b640798ea2 0x10f40b789bb0ae6 0x142c3a887130cb2 0x1b746928c868dbb))) (q (q (w 0x1e42c0888517aa 0x220c17488871116 0x10443f8611109a 0x32145d54079911a) (w 0x20dc03c888885d3 0x2564277850480f3 0x1ec4190833f0d4e 0x2c8c2f2841718d6)) (q (w 0x319469485a70b52 0x213415f82eb03a2 0x238a36ec0410c22 0xc6c30146fb8636) (w 0x23e447186fd89d2 0x17242cf85ef094e 0x18441138c6516fa 0x2b2240fc0411112))))))) (q (q (q (q (q (q (w 0x184440f8d4b15f6 0x1e444486dd0082 0xd0a03cc83710fe 0x18443508741188a) (w 0x207e08089568dbb 0x30ec0cc85110ac5 0x351465449578082 0x142c11c8235063a)) (q (w 0x1b743a28343067e 0x14fc31687530d42 0xa8c3ec8881110a 0x1b7644686110082) (w 0x20dc15f888712ae 0x201403c858710fe 0x10b45f9888a92af 0x89c4bec8e3126e))) (q (q (w 0x1c9c3ec88811096 0x2916308862d0e82 0x21b404b81ed062d 0x5943b68bf90842) (w 0x212c11a823b0672 0x14fc40287d91102 0x196431582d505b6 0x29144be887f0c22)) (q (w 0xb6c16a87270e82 0x221436e853f0c5a 0x18443ec88811096 0x338a0f6c88d10fe) (w 0x161c42685810a22 0x255c44381ed0082 0x7b64028079106e 0x14ac29480270c39)))) (q (q (q (w 0x15b42b8858d0792 0x1cf42358277061e 0x297c11c897702ca 0x278c3a28343067e) (w 0x1d443a986a10e26 0x2214445850b0c5a 0x18443ec88811096 0x1e3c15f88870ba2)) (q (w 0x1040e881e305ee 0x271c286859a8dbb 0x1db435284330a22 0x18441138c710686) (w 0x10cc4b5450d8082 0x180c04b876d0476 0x2d2460385e5186e 0x32c40fa851112a2))) (q (q (w 0x6642868223043e 0xafc17581d10dba 0xedc2f7450d8082 0x1a965be85c90abe) (w 0x23ec47c842716fd 0x17cc13784a70c42 0x150c0f185b51706 0x19342dd853d0a82)) (q (w 0x5ec0c78c4f0a56 0x1f64440884b190e 0x278c44580410b0e 0x22143a987450ea2) (w 0x1b740b786a48dbb 0x104442888b0a16 0x1d2236ec58710fe 0xe5c1328bdb0162))))) (q (q (q (q (w 0x2d2429d8173006a 0xadc2888c871532 0x1b740cc8be10b02 0x161c0f688870a1a) (w 0x104426880500f2 0x1e641b887f0c22 0x1ec20f6c1c3152d 0x170a132c3210286)) (q (w 0x11be2ee85e108de 0xb6c286cb210af5 0x238c1a1831f063a 0x1aba2e1c62d0d42) (w 0x14a4436846506ee 0x10fc22083730e3e 0x2c8c3b6857b0a7a 0x8bc11485a70b52))) (q (q (w 0x15cc1ec85c3044e 0x222c2858c630ae2 0x220c440884b0b0e 0x74c446884d0fb2) (w 0x1d143a88713110a 0x170e43f86110ea6 0x24dc213842d1579 0x170c44482310dbb)) (q (w 0x212c31686a10e82 0x10415187d91102 0x221c446887f0c22 0x1d261ec857a8b87) (w 0x1e3e3898c630ae2 0xc741a182db1a4d 0x238c3508671063e 0x1f64440862d0cb2)))) (q (q (q (w 0x21fc30880410546 0x201629281d3111a 0xe438d8b5f038d 0xf141cb850918c6) (w 0x258c29a85390ae6 0x15540ca85a70b56 0x18ac13289da8073 0x8bc3b686590cf6)) (q (w 0x221c43f8611100a 0x8c447141c78b86 0x1a843a086dc84cb 0x222411886110c5a) (w 0x212c4468887038e 0x10415187d91102 0x71e03c887f106e 0x83c1ec817f0a19))) (q (q (w 0x1c4c4b68c630ae2 0x222c28587510c0a 0x2204471831f063a 0xe5e0e985870fb2) (w 0x18841ec87230af5 0x1c4c1378c630ae2 0x222c28587510892 0x74c2c387d91102)) (q (w 0xf161cb8229045a 0x222c285878f0ea1 0xf1418e86210e46 0x74c1cb822d0452) (w 0x1f644408885110e 0x19321cbc5870c22 0x253c3b6857f0072 0x2df44718227045e)))))) (q (q (q (q (q (w 0xe644380410aa2 0x2bcc54d864118d5 0x14cc326857f1572 0xc843d885111532) (w 0xe5c2a88b7d0072 0x21fc308884d1106 0x184437d40398082 0x1cf423543978462)) (q (w 0x2fc43108277078b 0x24cc10781ab008e 0x278c4b683430ae2 0x1d4430286a10e26) (w 0x212c445850b0c5a 0xc740e987d91102 0x174444288e3063e 0x142644388890462))) (q (q (w 0x14e6118861111c5 0xfac039841110d9 0x161448e872907e2 0x2c7c25386030ae6) (w 0x172429e85570bde 0x144454c864d16fa 0x74429c83210f62 0x221c0e9884d1106)) (q (w 0xe444483970a12 0x74643f86110082 0xeb426b892f196d 0x17b42f985c7094e) (w 0x25643508343057e 0x5ec107866f0cce 0x21fc30885350a66 0xe5e01c88890462)))) (q (q (q (w 0x21b4209807309f1 0x1c9c2cd84170842 0x5ec298820f0cce 0x155c63585e5190e) (w 0x184442683970a7a 0x2224118804110fe 0x25e21cbc1730072 0x2dbc64345c38c22)) (q (w 0x14d429e85970e5e 0x15cc2e1820f02f6 0xc843d88511072e 0x14240e881730a72) (w 0x2224118888703a6 0x10403c81c70072 0xe641b887f0c22 0x1e63a887130ae1))) (q (q (w 0xa6c15b41c78a16 0x23409e41d1852a 0x14261e18a0c872f 0x14d229cc18f190d) (w 0x18ba2e1c1d3181a 0x90c45f462f8c32 0x1b7630e8aa68cf7 0x1bee558855d1055)) (q (w 0xb1c3c7c2370685 0x3ec4b78926900b 0x255e0268136923b 0x80610081f9129d) (w 0x258e0d68c230c9d 0x25ae41385511055 0x30f43b584210eed 0x10cc25788c092fb))))) (q (q (q (q (w 0x193a4edc5050a06 0x50c3b74a0d80fa 0x2a0e2588786948b 0x17b423e83b709ad) (w 0x96c2d54a978bde 0x1e1255ec43f0aba 0x1e1a069c9f101a6 0x1eb24f8c9f11452)) (q (w 0x44415d4a2985ea 0x91c0c782229643 0x5e40088d1a848f 0x172417e85ee9693) (w 0x1b9c24584e296bf 0x2dce4b887a496df 0x1afa395c72b0b35 0x6d45b446bf87ae))) (q (q (w 0xf540438c9696ff 0x139409e845b08ce 0x265c1d2843d09c6 0x1d443a7865911f2) (w 0x21743f58bab89de 0x2f9e45d87bb1142 0x20aa5f9c3750f85 0x2b225fcc7650866)) (q (w 0x2dbe47c892316de 0x1f12527c4ef149d 0x16c1e747c59156 0x30360ae82b6879f) (w 0x30f641a807f0ecd 0x311604683c310ad 0x4f2626c6130e39 0x31962778c5d9a7e)))) (q (w 0x13ce27984f10d6d 0x1f4e1a987d310b9 0x217643f8611106d 0x176a638c195190d) (w 0x59264bc51b0a2e 0x1acc16a82db063e 0x1953 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,16712081601),(17,10847144907794660253719),(21,109412682498185),(28,14362869846),(32,14362787926),(47,35063092006408789804113967),(48,13651113095330943262770),(56,111611974123661),(60,576519582752784426),(91,874024357051469337052630499357),(98,70428415445186744212054163),(105,1116992773347090489),(139,100953275899617767240359950),(145,113256879095883),(148,1278107),(149,64080595611984007657504902),(152,136903694753973),(153,891425031574052344718489354278),(160,72846193342493847952310448),(174,873790146729820294),(175,66526963794000),(176,873796743799586950),(177,124806650757288),(178,14905419600110310195234),(179,873791246241448070),(180,873793445264703622),(181,873797843311214726),(188,107214464712872),(192,13208413748962376736809),(193,53330676514872),(196,10846928735012546469894),(197,2069053383298060412922936460328966),(198,10847144912192706764806),(200,1121523315976298665),(207,69823804979453883109982342),(208,75264524642109965081100456),(209,1035923583082487942),(210,1035927981128999046),(214,1425454),(220,109962371203209),(224,109413823348873),(227,4722884455657577725994),(230,287236849347309189185243791398),(232,103916131229862),(234,113643749955256794804297784),(236,10994736874783114616842),(238,11678351531),(239,11544125578),(240,16175136961),(246,1040455771153162409),(256,1121528813870096557),(262,2434136767347830231678982132613144),(286,2271877479334687806636249575604240),(291,824254950418817166),(306,576522879072960559),(308,2028404385074964498368057458114566),(313,1396146123604934675),(316,11289920813158069854226),(318,12081062034),(319,4026941454),(323,112443752355270242096283730),(325,8412683685340961161351),(326,931043344366741608341088960596),(328,126034796609696959604080660),(354,616566985757421333402327842989),(359,11437526291494759424041),(369,614054529363309102598229131288),(370,8892357580805304238225),(372,96768768704678),(377,100616656593031),(383,117659959230487),(431,14794739153262386675778),(448,12027664488512367419398),(449,846849518089030855946956030024),(450,827042477460455760500823244872),(452,1121523315976560841),(453,1085481323139809415),(454,127008090284233),(457,100067437764751),(459,19193782319),(460,1035941177416278150),(461,69521130771167260737863874),(474,136903225057464),(477,1049431082355728518),(479,247613398214211335395356065798),(482,123324084731801904668377138),(485,12175328513094859710474),(487,130305953980587),(488,13691871370),(496,616566985757421325704538464401),(502,7626800087267668160892827654226016),(506,14351864157160289263626),(513,12323352882822146080782),(540,8412670175645416308881),(542,3547423),(548,576519580202450991),(550,247614305056154502556540813318),(558,12470512451469814947858),(560,14363033811),(561,14228807826),(565,112443752355270242096021554),(567,931043344366741608341088698420),(568,8892398121998244970690),(591,118761685803158),(602,117657945710681),(610,1414189110893363247),(614,8412692696941886718105),(617,9187505488733100589209),(618,136354006221005),(620,136354006220952),(621,511805949951477851509452113648690531991618),(624,1121528813870399686),(633,123314123386407213708361757),(636,26391433527310),(639,61479228978961233119319965065135325250),(644,1630362445917315119),(646,277331515718200797126260490274),(647,194621209362531),(648,227),(667,1121523865060974745),(668,828762948831142057),(677,13282160193960348811304),(678,13282196222757367775272),(679,13282196226605859799080),(687,1080992019110232232),(688,1117020816129196200),(689,9150666051479267508390),(700,269902968788200383292715319340),(701,1639371844329504812),(704,8523269561548874842287),(706,131957301805228),(737,91282459710610469839831087),(738,1675405039931916340),(743,136355885252788),(751,7627077366491404415415201427030088),(760,1121523865061097589),(762,13761568335255637671942),(770,3473536),(777,14351864145614343323654),(778,8486466158039661658246),(779,14499438098204019736582),(780,14647012050793696149510),(781,14315123789751604543522),(782,14942159955973048975366),(783,15089733908562725388294),(784,15089887040847405711394),(785,27985944618),(786,3449143),(787,38689795660247138023440432),(788,26391433494542),(789,3547451),(790,3383424),(791,9924645567924050935814),(792,3186959),(794,3514641),(795,1040449725382910154),(796,3186967),(800,75264672261099652355055810),(801,98967590600800),(802,3383583),(806,963869287847886934),(807,8590114830),(808,14499591230488700059682),(809,14647165183078376472610),(810,14794739135668052885538),(811,14499591248083033849922),(812,3539072),(813,3579082729848245289008),(814,3186983),(817,2150183021712667094620374800023562),(819,3383599),(821,792729753228730503),(822,216198623187353614),(824,3547439),(825,972895730972352647),(826,282280554095039643588122443794),(828,3187043),(829,797233352922775664),(830,118761685573767),(831,8486321981818891796527),(832,1035926881885814886),(834,3547447),(835,2028399433919380983149711151349784),(836,13651108587333000773682),(837,3350841),(838,176479334268983),(839,8590426162),(843,13208332681418425950255),(847,11437499296285676986415),(849,72846488431799447537066040),(850,75264487744095128357609640),(852,3547457),(853,3187015),(854,2028448957264014187361744988487686),(855,14647165200672710262850),(856,3285353),(857,14942313105852063088706),(858,132506721984688),(859,15052993570294320398402),(860,1035908187906162790),(862,3187019),(863,262471398731836522570574807046),(864,3023183),(866,2941263),(867,3481935),(868,3514703),(871,3187027),(872,8744783628215627874498),(873,131957301878956),(874,3449175),(876,3514711),(878,16616688747293212372292601787174699014),(879,3383643),(880,2842911),(883,3514715),(885,80273610948722),(887,38690090848694061415014456),(889,13023977838920633810992),(890,1080944184179867760),(892,702641815480746012),(893,75264229273503114548084790),(894,134156257042493),(896,106114683740217),(897,74962256293719262833090758),(902,1116972981198831736),(905,3416427),(907,3481963),(914,80273610948714),(916,4169450606599229603919),(917,576522881690370096),(918,2810167),(920,19940752691209069401735408180477222959),(921,4665434584587745759659155688407174),(922,100059182391339),(927,136355079839911),(929,3449209),(930,3449191),(931,15906513073),(932,1639371844329496620),(933,70375925579855),(934,12618090917005236035663),(935,70375254491216),(936,3408000),(937,3440768),(938,27985068106),(939,4722884453457547944015),(940,8590606410),(944,12322906983028797079631),(945,9187582063123053093072),(948,8412526040113757782109),(960,684627416971264024),(961,106115490054193),(965,83571004817500),(967,11806492703664302792721),(977,225206372802052134),(978,1540294300385599510),(982,1026919683100868776),(993,1540294300385599558),(994,98967590600818),(996,66526963761232),(998,864771402066083904),(1000,1441222253865271325),(1001,70374918840387),(1003,927821796849270862),(1005,14315123807345938333762),(1007,80273610948704),(1009,1085489020191482032),(1010,3383607),(1012,2454431560583041301546289728946210),(1014,1035943925054292115),(1016,2629760),(1018,74962293182703809416765640),(1020,2744334),(1023,503637843795665278203456558679590902759458),(1024,24181431311148993462222862),(1026,11806492703664235683857),(1028,38689795660256485415977008),(1029,7969961822627082592394),(1030,972895730904776839),(1031,26391433527313),(1032,117269494144196338226946082),(1039,64684283546847403920375894),(1067,43435675926542),(1070,117660630130774),(1122,783705507583754289),(1123,1639370194860736556),(1124,8855301942176215605295),(1125,12322934001327489499206),(1126,100954456603859264345817158),(1127,196819561537603),(1128,196819561537571),(1129,1026942225639678146),(1130,113813011112078),(1131,2629919),(1132,2629654),(1133,72543149739883262246043662),(1134,2941231),(1135,1117019159009239136),(1136,1117019161626460249),(1137,70373106745392),(1138,1117024659184681049),(1139,783720353071489158),(1140,1950155954020950072),(1141,4722659247634971279374),(1142,13872496542763753201752),(1143,436896997979693081),(1144,4722803380417380663310),(1145,576509136654090295),(1146,576514084523606038),(1147,576527280542253112),(1148,70375254491224),(1149,70375254458448),(1150,8855473062466563088465),(1151,2028448957264014187371642338213922),(1152,3481959),(1153,4722884455657577693222),(1154,1035907085977903119),(1155,544999334170386520),(1156,157244660047955),(1157,74962256293719262832951494),(1158,1121528264047395029),(1159,1026940026280878283),(1160,68916778559838786648817806),(1161,61148828598326733016084066016172884016),(1162,13208413754460270772294),(1163,3547150),(1164,1048590),(1165,11142297321521979711530),(1166,47832514355250),(1167,11806492730053185962031),(1168,1080949679992873053),(1169,3506304),(1170,2482190),(1171,19193847863),(1172,1080949679992610877),(1173,103370832354878964826816527),(1174,101167352135703),(1175,1585329197751664657),(1176,8855198355534348337206),(1177,1360145914559586318),(1178,911162559004888571988586995760),(1179,124523824041332732282282032),(1180,11437526296992653131814),(1181,1040449725382910156),(1182,936862535705477259),(1183,132506722082992),(1184,16443138194),(1185,118211527385238),(1186,7933005284633293947047),(1187,596757225119620152176533700742),(1188,157233853964302),(1189,2629947),(1190,86321931223104),(1191,1121528814205984944),(1192,1044962122311065775),(1193,559606930624056423382736355374),(1194,1121523864993988761),(1195,66497856824778177679360139),(1196,3514721),(1197,2892097),(1198,1445725855640420432),(1199,58827093696529),(1200,1292603468309823568),(1201,7600923345162892476438),(1202,23287267370),(1203,3416379),(1204,2580767),(1205,9187527987483609186358),(1206,3481903),(1207,1292563883072307222),(1208,2810143),(1209,396364600662237198),(1210,30790016974870),(1211,123616834470152191827386402),(1212,2482304),(1213,2810191),(1214,1080977169931051089),(1215,1040432131183337622),(1216,2892119),(1217,3514655),(1218,1121530462063755417),(1219,1116998272918749241),(1220,7932924192900087103622),(1221,63228831621216),(1222,14430003350),(1223,1085473625686343855),(1224,270246767659204646),(1225,3383631),(1226,2892111),(1227,3416411),(1228,1292591922296774670),(1229,7674777888649368436870),(1230,16644055153),(1231,16644571265),(1232,136351656714294),(1233,65289927187888124550340744),(1234,1035945575462789254),(1235,1040432130981970062),(1236,114363102494918),(1237,126450683011155),(1238,1035913683047817277),(1239,85769557909565),(1240,15503745190),(1241,13208413754460270542886),(1242,576487143736950822),(1243,923333041904107668),(1244,118211795427475),(1245,74962293209726508034556072),(1246,1080959577744744497),(1247,16644964481),(1248,16711983288),(1249,132505715417264),(1250,8855414550312466382990),(1251,3481969),(1252,14564319433),(1253,1040445877024596103),(1254,11806492703664302841873),(1255,3449203),(1256,3039547),(1257,7084382987553988771984),(1258,19193520145),(1259,15200693644016407478328),(1260,113812742193233),(1261,871584749912737490003192111121),(1262,576496490458316850),(1263,136905573728361),(1264,2028404384168011861222355525255174),(1265,3416435),(1266,1116998267818156087),(1267,1414193512094031919),(1268,936862532081139847),(1269,1914056233065988134),(1270,96218408665226),(1271,8590319633),(1272,1116998270905163831),(1273,576496490458251306),(1274,1116988373153439787),(1275,132506722214096),(1276,8892357580805304344770),(1277,3367548648892260790728930442054176270729756678),(1278,1639371844329545772),(1279,11806492734451232464944),(1280,1116999922856960055),(1281,111830102944390724457275474),(1282,136355885293748),(1283,103915594293390),(1284,576949579437753854169768378502),(1285,172631043571767),(1286,70374045958161),(1287,7464827993182210142120247191535660),(1288,8892272009662463967384),(1289,1085473625686335657),(1290,1121528813870399654),(1291,11806492730053185994799),(1292,13355960682153647882282),(1293,1670894292203814954),(1294,963876435814318166),(1295,132506722107441),(1296,282280555275775397087943393298),(1297,977398780709625990),(1298,11142869348493644128270),(1299,101167351906355),(1300,75264044819574826139541676),(1301,8486326530506415587462),(1302,1040449725315760270),(1303,114363102093451),(1304,1026942225639629000),(1305,8412710711340798976150),(1306,118211594494102),(1307,74962293209726508034818248),(1308,968389382498336903),(1309,100615380688935),(1310,1026942225236975816),(1311,1035933475129811008),(1312,136903694680169),(1313,75264635363109006095352008),(1314,86321931223056),(1315,1914089222441615402),(1316,1585320401054597185),(1317,136905573990569),(1318,819750799357165583),(1319,576514084523188246),(1320,19193847833),(1321,828762948898046099),(1322,436897546729029661),(1323,8590688338),(1324,123615875086320927223398406),(1325,47832782684185),(1326,13873054995715153789016),(1327,1441222253865246745),(1328,1121528813870252208),(1329,132502963167313),(1330,931027632500442595834974445593),(1331,190222693007439),(1332,571997214079711165617330774162),(1333,72846340898429289400500397),(1334,1040449725517127830),(1335,7674777888649368625296),(1336,576514084792107090),(1337,13577312604388730871887),(1338,1085494518957400233),(1339,12987084355170791448649),(1340,1035925232752582790),(1341,576509136654090262),(1342,9187577559523492823249),(1343,8590344234),(1344,121504625598552),(1345,7084234324780115484736),(1346,262473514573395310948597170186),(1347,11806492703664571342873),(1348,134703060787329),(1349,69521204589670402503540930),(1350,1585329197751697487),(1351,8486331036855090659496),(1352,1896072624640639046),(1353,950360688727310483),(1354,1121523315976634537),(1355,9187577548526832779416),(1356,1121523315976364201),(1357,70126220951341723301773506),(1358,1040455772629557383),(1359,8590426154),(1360,1121530463808970968),(1361,936862535235461255),(1362,1080992019110232231),(1363,122105197422654854925770786),(1364,74961333870937287085834423),(1365,157244660048070),(1366,500915750973232424705161973518060919259202),(1367,7302553858654636807934968194465862),(1368,819754099772031030),(1369,123623216985055448723996682),(1370,100949475365906288218857546),(1371,1040450275608510671),(1372,1121528814205984976),(1373,19193782289),(1374,1121528812259319953),(1375,11806425149669825175577),(1376,1121530462130938039),(1377,70373106712624),(1378,123616539322239865447612450),(1379,247614002861602096447494873094),(1380,1048598),(1381,810743601982406702),(1382,43985767317518),(1383,43985767317521),(1384,2343055),(1385,100615380738099),(1386,114363101437967),(1387,828762948696940713),(1388,1040449725516931207),(1389,284756435243643170799032221702),(1390,1121523315976626377),(1391,132506990280785),(1392,2941275),(1393,113256140496911),(1394,70373106745400),(1395,19260997714),(1396,69521130771167260804972683),(1397,69521130771167260872081602),(1398,63225677144086),(1399,1237120),(1400,118761685926016),(1401,132506990485703),(1402,118761685827607),(1403,12618009843415447429145),(1404,7158129430352400441490),(1405,101167351095319),(1406,1666466560019808338),(1407,355810761995763734),(1408,2028456387322359833842973107478534),(1409,2271889873848535090615370251567138),(1410,34760602292582300919717967),(1411,819750800968704143),(1412,70373106712605),(1413,28790374474),(1414,118761685434451),(1415,1121523865061171383),(1416,3039579),(1417,118211594018951),(1418,128457260727661745998151750),(1419,901329760518984575619112189995),(1420,1666395641519726647),(1421,136903694680245),(1422,58829241442321),(1423,1026942224498704541),(1424,64684320575451787437424774),(1425,132506990485680),(1426,2974031),(1427,118761684885575),(1428,122105197364106410166902818),(1429,118761685942470),(1430,1085494518957547718),(1431,114363102478351),(1432,1085495067505336465),(1433,1418704257876164637),(1434,1504253408134668358),(1435,8296332496021207130562548075782162),(1436,1002761658545695085601533558850),(1437,576522881220673615),(1438,1585329197751664719),(1439,2343063),(1440,118207567044679),(1441,108206830817305543899406434),(1442,1630361895557636173),(1443,2434149150677748454006948261855266),(1444,1026919682631098536),(1445,576514084523622429),(1446,1040450275608289415),(1447,576514084792041494),(1448,972895731106373779),(1449,63475173277808086433841299),(1450,2028456387322359833842973107478546),(1451,12618036865563303231567),(1452,14430118089),(1453,118761684885527),(1454,13761721467540317995042),(1455,136903694655641),(1456,16711983320),(1457,1666395641519685651),(1458,596757225045801650684908077250),(1459,1121502422705299632),(1460,8560329705972183711912),(1461,100616455241874),(1462,136905572950073),(1463,70375254491223),(1464,8523422700980246069390),(1465,1292596320880222230),(1466,9187505488733838868674),(1467,1085463728873414798),(1468,70126220951343373106135234),(1469,70428452361209932601024662),(1470,136904768413877),(1471,70126220951324129169359015),(1472,7674638247921580048399),(1473,576524531696156754),(1474,127008761233513),(1475,8892393620597372199057),(1476,1121523865061089449),(1477,1121523315305275561),(1478,23221330002),(1479,190223229837386),(1480,1085463729074946190),(1481,19193585689),(1482,1121530462130856089),(1483,7933036814229268979851),(1484,1044962122311327951),(1485,8486479672687237652682),(1486,13208386729564038815814),(1487,1085495067505434827),(1488,262466865186225991416331493382),(1489,157244123111626),(1490,9187564043225576104141),(1491,576527277119430704),(1492,70376462450775),(1493,316947410364156971155751976989),(1494,1121528812326559913),(1495,118761685901513),(1496,118211393167510),(1497,113812742193227),(1498,28723388481),(1499,1630361895557480459),(1500,157244123111622),(1501,1044962122311000233),(1502,14564352146),(1503,932356736584630410),(1504,14942159963120948363279),(1505,932341891634348177),(1506,1049465169229701254),(1507,1040428282691272873),(1508,1085497266528559277),(1509,136355885244596),(1510,8006855301971831169081),(1511,1896072624640639014),(1512,1634898480936575074),(1513,1396179110161997846),(1514,1117025214175502509),(1515,70373106647069),(1516,968387729405657223),(1517,873796744135131270),(1518,8486470663288824971398),(1519,11806461196059701379097),(1520,1040432681274695830),(1521,4624869764775942602002249773301894),(1522,9187577559522083479729),(1523,702631917728309295),(1524,1085482423053713424),(1525,7711671320714378879023),(1526,1040455773166624934),(1527,8486326528305781686406),(1528,2089335797133173826439968242941962),(1529,1540340481685913687),(1530,15369437304),(1531,1878064824006098994),(1532,8855256889684113629238),(1533,1396179110161997862),(1534,125908511481958),(1535,8412692696942356586638),(1536,29922832695026112912244742),(1537,9150634525731381903510),(1538,8486326528305781686415),(1539,127008760782983),(1540,1080926589241925649),(1541,9150553447189965881490),(1542,58639691477385238230941830),(1543,14832722058),(1544,1049465171377447046),(1545,1035947225669755014),(1546,1121528814205796553),(1547,113259361722383),(1548,12322888959833724805134),(1549,111225898279992691517685777),(1550,70374046162966),(1551,4169401058206027431950),(1552,1540279456911474743),(1553,927847080649941007),(1554,797233348962942992),(1555,112736502093620529255030818),(1556,8412584591307564245134),(1557,564559297937638673671957897362),(1558,8707800051580771631158),(1559,8412526042313250930856),(1560,14832787611),(1561,864790096045736000),(1562,824256600088977543),(1563,8523413693231168536710),(1564,8486466149785069477952),(1565,12416573609),(1566,7600923328665922953231),(1567,824254950485901447),(1568,1504261104783188038),(1569,1504261104783187982),(1570,58829174259759),(1571,544751652661578232786224021644),(1572,8486321992267675230262),(1573,7969961829223346929810),(1574,13466420430076284846086),(1575,9187577558973266985127),(1576,111225898316026438285582384),(1577,111225640025577860217970735),(1578,26599578134329822517215302),(1579,53332488683585),(1580,136903694917801),(1581,1121526065158389941),(1582,58830046748686),(1583,69521204589671502350762184),(1584,131957033476281),(1585,1630362445917470767),(1586,481938491744428046),(1587,13624369298),(1588,569519219118951960798557651078),(1589,9003074067446503940253),(1590,1121502422369714342),(1591,436884901674221593),(1592,1040432681274736809),(1593,136353804386393),(1594,1121528814205788361),(1595,16443400371),(1596,7896134288640320413774),(1597,1103483076057931942),(1598,6752183951195412414550),(1599,70428415467721786926940354),(1600,83570534850647),(1601,106115221545133),(1602,96768768655499),(1603,101167352152230),(1604,9003092092840800911532),(1605,128104850071694),(1606,69521130766659259036942470),(1607,1044952773643403353),(1608,136904567341208),(1609,828762947891437703),(1610,8855364996965891448886),(1611,1693423836756484184),(1612,1441205211435073592),(1613,136903627759817),(1614,131957301805227),(1615,1582191371073917348503010435743750),(1616,824254949143756935),(1617,18112759891526742782501747786997104674),(1618,13208386729564038815782),(1619,128106460790951),(1620,20106601885204116591857460577044996130),(1621,106115154485424),(1622,68915892985501815422681256),(1623,7600761199081552486428),(1624,130303940485286),(1625,15906463915),(1626,869298094457921712),(1628,13208337187767973437478),(1629,96768767614991),(1630,7121276478999942758446),(1631,8486470661086043488339),(1632,69520023853918002529812648),(1633,16175112368),(1634,132506721951920),(1635,8523413690482456576143),(1636,69521204589668203077222534),(1637,101167351849095),(1638,75264635363083714307678375),(1639,69521130766643865874161798),(1640,75264487559447543635320999),(1641,75264635363083714307678358),(1642,7158129430351393734795),(1643,936862535235526801),(1644,1121530463808970936),(1645,2089335803481178208168573667459078),(1646,927820695659610193),(1647,828762948898177171),(1648,1117019159076413545),(1650,1116991675178483832),(1651,1540348726748053526),(1652,190222692925519),(1653,1630361895557521450),(1654,1103500670391722134),(1655,9187577545228230860983),(1656,1085482423054205080),(1657,62871780364736984255660168),(1658,968375087236792473),(1659,1666395641519816791),(1660,1049439880529477801),(1661,74962256293718160435437736),(1662,564559297457987292910505246854),(1663,8412526040113757872262),(1664,1121502422705234089),(1665,108203325485551235583762502),(1666,936862533154881671),(1667,123615100178949695544115210),(1668,896317493198766215),(1669,18777373889419200718953653516160606242),(1670,8006783227888810475654),(1671,136904030462136),(1672,747804643539490373091471999016),(1673,968375087236792467),(1674,114363102224523),(1675,810742502202212376),(1676,98967590600810),(1678,927840490828922958),(1679,8486430115490425069607),(1681,74962256293718159898493070),(1683,411078048925814595148352666896638757109794),(1685,1914089222441812010),(1686,8523413693231168536719),(1687,932341341274325127),(1688,1950121864328568870),(1689,111225898279992691517825041),(1690,70375254392861),(1691,96768768688167),(1693,70375925235759),(1694,153824247165813226898073070772647151149090),(1696,1049465169229701263),(1697,190222021836829),(1698,10884029392041627942946),(1702,70376462188599),(1706,23221330012)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2386399,get4 s2386399 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2386399 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14ca65bc5510be5 0x14d21aec35d06ae 0xf542724ce38a22 0x13b43a8874f132e) (w 0x34863f8891e9a37 0x257a692c5c70bdd 0x5846064d29845e 0x303627688fe82c3)) (q (w 0x1b7269cc9f51179 0x1b7611888a510c2 0x215a31dc63b01fd 0x2e9a69fc34f06a2) (w 0x2b226a3c60b0462 0x9926a4cbc101e6 0x2b6c27142658c1e 0xb2c43e4adb89ca))) (q (q (w 0xb2c6724d4b903a 0x5437c4d4f9562 0x23ea37cc0110016 0x1bd26a8c4ad083a) (w 0x354e008800b002a 0x355e13a84550b71 0x1ada5ebc61117ad 0x2e145394d5989d6)) (q (w 0x113c3564b8586ea 0x124466d8492889f 0x1adc2a2828c99b7 0x352430f84eb0e76) (w 0x20466d80f311f2 0x18b43a084af010e 0x23e2146c7530daa 0xa36257828d09da)))) (q (q (q (w 0x27462dc89d10631 0x1ea266dc1d30631 0x15f455c4d4989de 0x35761e484e69ab7) (w 0x32926afc1f31691 0x1d344584d61830a 0x5143dc4d6390ee 0x359e0a287ba9acb)) (q (w 0x35a645c80191179 0x4f26b5c9d50ee9 0x33924b0c4ef12c2 0x22e26b6c32f0656) (w 0x5cc1314d6f83a6 0x10844b0426382de 0x35c62858c6292c3 0x2b226b9c2530695))) (q (q (w 0x293c3e04d7581da 0xd2c12e814a9aef 0x354e4538d529af3 0x35ee3c684c110f9) (w 0x35ea4b0c08d12c1 0xbac58d4d7d872e 0x7460e88c869aff 0x1eb26c0c1a90319)) (q (w 0x1b544954d8397ea 0x3b4495c7530c9e 0x361e47d84171b0b 0x24ae47d84171255) (w 0x362660b897d11e1 0x136a6c5c37b12e5 0x10b41ee874308e6 0x23e43a9853f120e))))) (q (q (q (q (w 0x25c409d44db8f92 0x307443d89718f4a 0x24aa6c6c0ed0962 0x36366c680ed0962) (w 0xaec252803717b9 0x17b4265855e9b1f 0x4da560c2f11582 0x3646196834b03f6)) (q (w 0x94405981ff0695 0x36466c8814a83ff 0xcb403483490409 0x18dc1f585a89b27) (w 0x10fc12e8d959276 0x366638184a29b2f 0x15c1968069026d 0xee425140699b26))) (q (q (w 0x13720e0c03d0382 0x108c3bc4d9386da 0x74c4da4d9b90f6 0x27e26cfc8871b3b) (w 0x2ff453784a308ea 0x26342928a6d071e 0x1eb422281fe94db 0x251426e837106da)) (q (w 0x28425284a10056 0xae413e800f0196 0x7fe0468c1e8143 0x25161c78bfd1b31) (w 0x2ff4381838d1215 0x31f2381c525071e 0x2512485cb6b033a 0x20448c49458a4a)))) (q (q (q (w 0x30146828bee94df 0xdc5f74c0596d6 0x31c260fc7ed16d6 0x10844784c7182de) (w 0x23c6444886d011a 0x34166a98b3b1a39 0x2caa6ccc2ed18e1 0x2ade1c78ab708f2)) (q (w 0x35ca6d0c38f0945 0x2c5154d73865e 0x203c3bd4da38f5a 0xd2c0a382271b4b) (w 0x81c6b68d391aee 0x13a452e86029aef 0x19143a186ed0a06 0xd2c2cf813b0c92))) (q (q (w 0x33f252ec1e10a7a 0x33f600881790016 0x29741958da7990e 0x366400c8d731aee) (w 0x23d252ec1e10a3e 0x33942bf825315be 0x18b44eb48f58032 0xafc17388f513af)) (q (w 0x14f46cc80e114ba 0x4c58f48f583c2 0x31f46bc859f0c06 0xcac13d8cb50532) (w 0xae415d87ad033a 0x7842a9851f1ae6 0x1dec21f887c8aa7 0x1bdc21e89d5072e)))))) (q (q (q (q (q (w 0x94c2d484170a0e 0x297600c8ce50afe 0x29b65f68d9714d9 0xafc17389d714b9) (w 0x78429e88f50aa6 0x167c0f045539b32 0xcac65a82990c06 0x9640dd86b491eb)) (q (w 0x23d413e80090346 0x275a35ac2b90576 0xbb40f08a5d0a7a 0x2bbc35a82bf05ce) (w 0x81c2a988f909d2 0x31122a9c1131b1a 0x29b42518d7b06ea 0x31cc253820715de))) (q (q (w 0x1ad62888019117a 0x1ce45578b27050d 0xf6432b835f0e16 0x278c3a285710ada) (w 0x142c3a887530e26 0x34e446186b511c2 0x31cc2538587040e 0x6445e88ad10d2)) (q (w 0x154c25c84bf0982 0x293c3d7435f8226 0x7fa2a9c9210842 0x360410846b58786) (w 0x18743388661042a 0x7fc28383c70dee 0x3a40e9808d0842 0x23c4443886d01c6)))) (q (q (q (w 0x7fe3ec884b1112 0x198628389170ded 0x1f023ecc97d182e 0x23c643e88c112c2) (w 0x128425283ad09b9 0x258629f89d691eb 0x1bb428185530a0d 0x36240a3813b0c8a)) (q (w 0x293e1ac89108aa7 0x118a52ec38f145a 0x2abe0658c7719de 0x2d9c4db82510295) (w 0x1eb42fd80c7017e 0x14c45be85ed04fa 0x2abc25084a516ea 0x270415d82b918e2))) (q (q (w 0xa8c0ff8b27931a 0xd7c2928d8d0226 0x2cec4364c1795de 0x11dc3014c459112) (w 0x118c0b9832b0b0a 0x32c63b827d1816 0x5cc1958c8899df 0x2840638d909913)) (q (w 0x11f4644827d0f5a 0xdc41b6847f0902 0xae463884a111ea 0x305c67782bb033a) (w 0x2bbc08982070572 0x36341af852503fe 0x318429940a18546 0x1cc48c4497892e))))) (q (q (q (q (w 0x7f43ec80b3182f 0xcbc3ecc6030406 0x11141b884770022 0x242e4858c0b08c6) (w 0x34746a986b51a31 0x160c54086028d6b 0x2634485845f06e6 0x2f2c35a832f02ea)) (q (w 0x7041738497071a 0x14441788563033a 0x11143ec449785da 0xeb4502836d08fa) (w 0x125c25084a511ea 0x6740e086b5065e 0xbc417385110ac6 0xa8c0ff80a105da))) (q (q (w 0x14941af8d8d0226 0x89c4f540a195de 0x336c5b381d30d26 0x31c45938a1d110e) (w 0xaec0bd82b904ce 0x28743c18d9e8383 0xaec0bd81c1128a 0x275a0ffc51118e2)) (q (w 0x22346cf88fb0b26 0x158c4a2817b1112 0x7fc15f82f105da 0x36340898aef0142) (w 0x31e2050c35f0a22 0x2d9c595822715fe 0x17ec070817b0a62 0x17242e381c1190e)))) (q (q (q (w 0x7062538b0f0bde 0x89c0ffc9251265 0x35b445e808d0696 0x44c63881c11af6) (w 0x26646be41c18982 0x22f42108d7b011a 0x70417888e51af6 0x1db20e0c4c10226)) (q (w 0x2d9c113825112be 0x2adc2fd88870c9a 0xeb663885ef0b92 0xeb4222c70318e5) (w 0x11121d6c4a70a22 0x2840e083ad05e2 0xd7c6c681130a22 0xae45578d8e8143))) (q (q (w 0x363a0e0c55301c2 0x2b2407082b919de 0x14fc43a41c18382 0x4f449089d7011a) (w 0x260c4be814711e2 0xbc449188fb11f2 0x70662281c1057e 0x68c547800904f9)) (q (w 0x17bc2e48c870376 0x1b2408b43ad961e 0x3074210892301c2 0x23946398d7b011a) (w 0xbc41d64117894e 0x81c0e084a7022e 0x2841af8d8d0226 0x61c2788ac6822f))))))) (q (q (q (q (q (q (w 0x51c29585290f62 0x109c631876d0b16 0x10b438987450866 0x1d4c47d88f90a16) (w 0x221444488870ea2 0x9f20c3c8811116 0x7065478ac10b92 0x313c0da85fb16cd)) (q (w 0x42c0e0816f190e 0x1efc59984c48383 0x21c32744459176 0x11a435b861f01d2) (w 0x16dc0ad83550a2a 0x248421684450b6a 0x23ec47c8a6f13c6 0x2d9c18d83310ea2))) (q (q (w 0x28e405a81a3036a 0x172463b83d304fa 0x99c6278b750b76 0x70415c82bb131a) (w 0x81c4e083ad030e 0x1cc13f41c187f2 0xf441a584110636 0x68c1b6800f036a)) (q (w 0x33bc51c88f517de 0x38415c82bb04ce 0x61c47d84171592 0x44c0e083f9040e) (w 0xa1c2258af08383 0x15c41ec86b30e76 0x142c38989e318c6 0x22b469c88bd0ea2)))) (q (q (q (w 0x31cc47088c310d2 0x12fc26083ad04ff 0x44c0e084a70972 0x33b42e741c1840e) (w 0xf445d143ad940a 0x30146d1800f0b06 0x111627486030a42 0x1f844298bab0f6d)) (q (w 0x35b46d187c5192e 0xeb42228331065e 0x1d0420b8ac901c2 0x18b447d88f91306) (w 0xfe410381871246 0x70417882ed05ce 0x12fc260827e830f 0xbc40c384a70972))) (q (q (w 0x81c05081170382 0x2861af8d8d0226 0x45e01a84991445 0x10520c3c4210f19) (w 0x40452941c1949e 0x191c311834a8203 0xdc0d1427f844e 0x111629f872a86bf)) (q (w 0x255224bccc1151d 0x1d6a262c10916f6 0x248c4c1814713aa 0x1e72278c1450142) (w 0x1e243bf87931756 0x28605084f10efa 0x2f9a2a9cbf11369 0xae41338a7f03a6))))) (q (q (q (q (w 0xbbc278813b01c2 0x28649189830142 0x1be2278c50b0f31 0x11ec09346238f6e) (w 0x1e6c25888888d6b 0x1d7421987bc8df3 0x7160e283ba8ebb 0x34ca1ddc2071191)) (q (w 0x183c48f47838c1e 0x1f663038c508f63 0x2d1a464ccc31375 0x14642bc48f18a2e) (w 0x143628c850c8af3 0x9a247accc3128d 0x5d4162426982b2 0xf860ba83e0858b))) (q (q (w 0x29da399c16d0e65 0x32c062490b8c12 0x247e3058ba6818b 0xf820a0ccc30281) (w 0x1f0c42543e184aa 0x2d22425c34f10ca 0x13bc3ae492583ee 0x16a23aec8f911f6)) (q (w 0x98c65a49458afe 0xbb467c49478656 0x26660f08c0302de 0x1acc44a857702c9) (w 0x10c416b82df0b7a 0x166c4eb85db0856 0x223c3ee884f0b2e 0x18144e387530e86)))) (q (q (q (w 0x2844f7876e85af 0x27ae52887909377 0x248c4c189bb0292 0x1de24ddc0a110fe) (w 0x237c4eb4a1d93aa 0x29443cd44b5896a 0x341251cc8891447 0x293e3218d171b0e)) (q (w 0x294e0cc89b10b01 0x29be4428a510f2d 0x29de4468a510f3d 0x1d6a218c4310d65) (w 0xba23b6c76d1b0a 0x9c56341bb8376 0x2abe48a8a818a56 0xd961ab83651551))) (q (q (w 0x125a554c37515e9 0x23fa560cc87036a 0x23fa578c5430a82 0x14aa57ac57502fe) (w 0x10ac2184b0f9a6e 0x5bc29c442b82ca 0xcb411f834a8863 0x14e60bd8562865b)) (q (w 0x2c32593c22712bd 0xc0c64b0d894e 0x56432886750cbe 0x145428c8c628007) (w 0x7ac14281a90006 0x24cc66d8317042a 0x259c389896d03a6 0x10c2001c6470c96)))))) (q (q (q (q (q (w 0x99c69d418d85da 0x2b040b78a8f112a 0x2b060d680a10692 0x4c1ac809d0829) (w 0x2bd2599c00d06ae 0x130c631852b0b7e 0x258428585dd0976 0x1e4444a81e311be)) (q (w 0x226c447884f0fba 0x190c44b88991126 0x1d143a187510e26 0xafc17782ed0ea6) (w 0x6b4050834b196a 0x237c65244bb9582 0x225c44c8893112a 0x2b060e98a9e8987))) (q (q (w 0x1d4c0bd87450985 0x28425d834503a2 0x2b5c5474345835a 0x293e527864c8977) (w 0x24bc20b876d12f9 0x1db6491895911f6 0x16f4215c5770855 0x241c3ec82df0b36)) (q (w 0x1e4425a876f11be 0x223c42787dd112a 0x1db444c88931136 0xb7e6398605138e) (w 0x23ec076892b12f9 0xb7c44488970f36 0x52c198834b044e 0x10c46398a4f0502)))) (q (q (q (w 0xd2a16fc3451906 0x293c16f832b0496 0xd14641843118e6 0x10b434584f285bf) (w 0x233c29581ab05c2 0x258447d85030b7e 0x142c64b88ed0a7e 0x354c67286810c86)) (q (w 0x256431187c51a32 0x1d4c3a287431246 0x16f40d5842a85c3 0x241c4b087d90b36) (w 0x224c30289c711be 0x1f74427888f1136 0x2254261876f112e 0xd2c113875d1132))) (q (q (w 0xa8c17082810656 0x10c43a98745066e 0x190a170c3451906 0x10ae3268ce5095e) (w 0x12d625789131109 0x13cc311c0750c3d 0x276c09e80f901e6 0x1f043bd84ad0276)) (q (w 0x22343fb8869115a 0x12bc25a888889e7 0x123429444b589e6 0x225446f850b0276) (w 0x21fc44b88991126 0xcac1a58227096a 0x5240a282e10856 0x25644c182df0226))))) (q (q (q (q (w 0x271c3a987451246 0xd1464184310c0a 0x29dc4b08a6e85bf 0x248c4c18c731472) (w 0xb7e16f82bf05de 0x230444484af112d 0x258415f8c8285c3 0x2aba215c8930c86)) (q (w 0x14fc476850b0b7a 0x12d634087c51a32 0x16f43f3885911fd 0x25842a48ce10b7e) (w 0x320c15f89d711ee 0x108421684b503c6 0x10ac47c88fb07ba 0x1d4c3a28743192e))) (q (q (w 0x51c27787c08857 0x226c47c892f0ef6 0x130a25ac92312b2 0x9456344c382f6) (w 0x142c275813b0a52 0x23f461287750a7e 0x24bc1ee8421085a 0x25644c188f911f6)) (q (w 0x1d0c64b87451246 0xb5c44c44f38ea6 0x13cc3c8876f11be 0x32ac1258227066e) (w 0x12240c684b50856 0x130a16bc2df068a 0xb5c08482bb09e6 0x10ac1738cab0496)))) (q (q (q (w 0x1d140c68489066e 0xd1416f84b50ea6 0x7542df87e885af 0x320c15f89d711ee) (w 0x38c31141d583c6 0x4ec09e86b701d2 0x10bc0a2879b09d6 0x32ac12587770eba)) (q (w 0xf744c181d51aa6 0x23e447d87411246 0x22cc45f88970c5a 0x1fbc43088a51182) (w 0x7561a2818d05ae 0x4ec28580e11685 0xb5e253879d0f32 0xd161ba817b1365))) (q (q (w 0x42417784a30576 0x1304253853f05ae 0x1d4c3a289231306 0x23f469a87b885af) (w 0xb5c4708149028a 0x2aaa16bc2df03aa 0x260c3a2852906ea 0x226428589230ea6)) (q (w 0xb5c449889511be 0xb5e16f81d5094e 0xdd42dc8a3b0a5d 0x10ae25084a30896) (w 0x260c4f18745167e 0x142c49187510ea6 0xb5c45b88c3117a 0xb5e0ea84a705be)))))))) (q (q (q (q (q (q (q (w 0xdd40bd8903117d 0x42417784a30576 0x129c45988b911ca 0x75616f81d505ae) (w 0x27b216bc17b1949 0x38421542df82f6 0x260c59f8998896b 0x6b40ea89bb1246)) (q (w 0x32ac0c68c2e8987 0x130c1268bd51986 0x14e410a41d583aa 0x21bc32c8671011a) (w 0x74c2888d990e06 0x26ec44a81ad0142 0x130e0ea81ad0142 0x130c288818d19f5))) (q (q (w 0xe5c43744c383aa 0x10f459f8a6d09e7 0x26ec05085110cb2 0x14e60ea84c3035a) (w 0xc4056840b013d 0x14ec6428223128a 0x9340cc8cab185e 0x3664288851f0a72)) (q (w 0xc60ea84c303c2 0xd920eac3751229 0x10aa1b0c36106b6 0x1940a643658a16) (w 0x323420944c38166 0x42463e4539812e 0xd9608483648c47 0x1a2e15e80cb16d5)))) (q (q (q (w 0x207a3aec4211881 0x10b46ac476d8212 0x141c281861f103f 0x328a442c4c101c6) (w 0x234416d82d50a32 0x1ec46298427119e 0x1a8439389370e8a 0x8c4316875304ca)) (q (w 0x50c3b948898a7e 0x3c5778bee91db 0x2dbc40f85069227 0x1431e80ff095e) (w 0x21c04088850c3e 0x346c3768983027a 0xa8c564862d1246 0x20ec41881ad000b))) (q (q (w 0xc43e680b50f96 0x16f4483463d9226 0x222428c84b709b6 0x1d142168c53119e) (w 0x18b43a984450e4e 0x207e0d6853f0462 0x227442c87e70009 0x244c40f86b9016a)) (q (w 0x2ab2002c1ad0c7a 0x138c27d85950aca 0x12f425b853f09ce 0x12bc25080388acb) (w 0x1db43c0463d894e 0x1b742a9481f8182 0xc5c14280b9063e 0x1fbc45c8d6f19b6))))) (q (q (q (q (w 0x196431588a510c2 0x23e4225863c8aa7 0x1b763de89211a86 0x4f404380810aa5) (w 0x248c4c188431592 0x1445981ad0062 0x154e31887da800b 0x24bc047842d09d6)) (q (w 0x1bb459d87c911f2 0x15940ea48858c5a 0x18f401c844b0946 0x346c44284a7095e) (w 0x2b2409e80e1003a 0x18b4393883b1062 0x1d1449186e71306 0x75601f883f0ea6))) (q (q (w 0x188447181f10fb1 0xb5423986b712ee 0x23444b0890705b6 0x1d14393853f119e) (w 0x18b43a08c970ea6 0x221400e8ac88acb 0x10b42b28859027a 0x1f2447c8c97084e)) (q (w 0x248c4c1862d0e82 0x2216613846e8fb3 0x22264d9817b16d5 0x2e44bb831d0629) (w 0x1adc27d8613126e 0x7468d84e30fb6 0x216444e8ac9027a 0x112c1ba88890fce)))) (q (q (q (w 0xe459f863d0946 0x129c25784b7097a 0xfc00780310fb2 0x248c37389830c5a) (w 0x1d4c3a286590c56 0x23b20eac03103aa 0x154c04748898476 0x81c0ea4553885a)) (q (w 0x10b42b241d5800a 0x15963e488f9084e 0x104c1ba82df1365 0x105c41a8767012e) (w 0x1bb43e48b3b125e 0x23b63a987450c5a 0x18f425183450d15 0x12bc01c83458216))) (q (q (w 0x1d143e688ed094e 0x188c3c048ed8ea6 0x130401c83450c47 0x23b42b284a7095e) (w 0x26b21a2c7530e8a 0x29fc18b826716a6 0x1e5c30f813d008a 0x11a435b80ed01f2)) (q (w 0x124c24780e10896 0x21d404b841306ea 0x105c213842d11fa 0x2cec4c186d90c56) (w 0x248c32c87c911f2 0x227442c87e70072 0x23da3c0c0b5107e 0x29fc07f85af05ba)))))) (q (q (q (q (q (w 0x1f6c0228a210c72 0x4275813d09ce 0x227442c87d91592 0x248c373898311f2) (w 0xef43e4842d084e 0x23f443a80970822 0x81c3e48b3b082e 0xa8c3c08489016a)) (q (w 0x1ee2000c031107e 0xafc6a183431112 0x248c68986a10dce 0x18f422580cb0c5a) (w 0x12bc47080390212 0xd1441f86b90002 0x60ea80050062 0x59c0b581130619))) (q (q (w 0x12241b0862302c2 0x130440f8c7c81ff 0x1f3435c8565095e 0x23f429c887482cf) (w 0x18f43e48b3b082e 0x40b380c90182 0xc400281d5068a 0x344c15f86ee861b)) (q (w 0x18f41a2883f061a 0x59c06380c10192 0x40ea80050062 0x210467488348003) (w 0x248c37386dc82cf 0x3544217808e83ab 0x187c30c86b70c66 0x1fa2186c01d01e6)))) (q (q (q (w 0x2f7c52f89d7063e 0xd1631686a105ba 0x10bc4718ca90685 0x28e31686a10146) (w 0x1e6c05181430eed 0x1f241a2c4eb068a 0x229443087ef11f2 0x1fa42b485288a73)) (q (w 0xc6418f831d03b2 0x139c05c83750d1e 0x112c332861f0946 0xb8431e86b30d6e) (w 0x14e425384b7097a 0x4f468d801d03aa 0x21843f782071592 0x1b9c4c1803f114a))) (q (q (w 0x1d1432c862b1246 0x2bbc01888430ea6 0xd1409e41d59166 0x229443087ef1242) (w 0x1f241ee89231306 0x11c542434591f2 0x346c273801d077e 0x112c2858ac9027a)) (q (w 0x1db445f863d0856 0x12dc25e88e505c2 0x1d141a284a7095e 0x1d4c4c186e713c6) (w 0xc442189230ea2 0x1bd405a88a50fde 0x13345d7837285c3 0xb8200bc9b9002e))))) (q (q (q (q (w 0x4459800503aa 0x150c2a08c0c8003 0x24bc2cd874f08da 0x18b439386ed0866) (w 0xb645f889fa800b 0x21c0a1879f01c6 0x21a43fb813b027a 0x230440a8231115a)) (q (w 0x211c18e831f007e 0x21a43fb80050ef6 0x19c44918983115a 0x99418e831f0cb2) (w 0x1ec41188bd70f82 0x211c460862d0d42 0x445b88150062 0x150c4fa8a0e800b))) (q (q (w 0x2fc43908165041e 0x4f468d80811782 0x2d445688690fee 0x248c4c1862d0e4e) (w 0xc7418f86590ce2 0x211c40a823104ca 0x2304002870d0062 0x342a002c001116e)) (q (w 0x1a3c21684670506 0x350c19f88f91a36 0xc842778bd71a6a 0x248c373862d0d42) (w 0x4542a182e283ab 0x1bb4219892f0b36 0x2ec27341158e4e 0x17430c83bd0507)))) (q (q (q (w 0x1dec04780650c66 0x99c53f81c9022a 0x4f4070801d0572 0xa8c1fc80990276) (w 0x260c01f8005040e 0x7543e089230dce 0xc7c3fb8869115a 0xd0c15f88e3063a)) (q (w 0x230445b862d0d42 0x4560188001108e 0x166c27684eb15e1 0x45443e8421151a) (w 0x1fdc471831f063a 0xc442388ad10d2 0x22dc31687270dda 0x339208ac0011182))) (q (q (w 0x18cc0ed86530502 0xfe404782470442 0xfc10388ad0fee 0x2ad2123c77b0122) (w 0x248c3648d511602 0x18b43768a8d09d6 0x250c1d880b285c3 0xb8401c84a30732)) (q (w 0x91c43e8b3b094e 0x4ec09e80e1003a 0x8e43bd809100ca 0x454113823b046a) (w 0x21a43fb81d50f82 0x140188847115a 0x230445b89231306 0x10cc2a940658002))))))) (q (q (q (q (q (q (w 0x75618f8620822b 0xef427384551185 0x223409e80730c2a 0x449186e71306) (w 0xefc00e8494848f 0x2ad454684a909be 0x2cec6a8837b1832 0x1fdc123887d0842)) (q (w 0x19438680b5115a 0x1b2431686ed111a 0x230445b89230db2 0x2c3427142478002) (w 0xb8649186e711f2 0x16c431085430a51 0x29fc22e831f063a 0x11436784e7153e))) (q (q (w 0x1adc3ed8ac7008e 0x248c373842d022a 0x2e8208ac7530e8a 0x112c21584e70a16) (w 0x23ec25384a11186 0x7417084eb022a 0x1b9c4f18745027a 0x1d4c5648d1b1306)) (q (w 0x21a43fb89230ea2 0x2d40188847115a 0xfe408ac10b0912 0xefa171c8c1040e) (w 0x23341ce83458112 0x2cac1ba8399080e 0x2a3422f84a708da 0x21f45ee84211676)))) (q (q (q (w 0x248c37686c905c6 0x2d4123810b0c5a 0x1fdc00280650e1a 0x446088b7115a) (w 0x2b2407082e080cb 0x10b425688fa848f 0x3cc27586ac85c3 0x346c09d8b6f01f2)) (q (w 0xfc45688690fee 0x223417089231306 0x4460824705c7 0x23ec1cf8ac68733) (w 0x5ec253852f1676 0x22f42858b6b0856 0x278c4618489115a 0x3843a987450ea2))) (q (q (w 0x248c4c1813d003a 0xb8c00788b71592 0xe6427684eb1182 0x38456942e38002) (w 0xe6656481830d1e 0x9e21cecb6f1119 0x2a7c53f8455063a 0x187c023804509ce)) (q (w 0x13ac35986b70cee 0x4ec1ce813d01f2 0x346c17089830dce 0x21a43fb888d1246) (w 0x452170c0b5115a 0x2f741fc8005040e 0x22dc46082a305c2 0x3240608031108e))))) (q (q (q (q (w 0x403282e30e1a 0x163f889cc8003 0x118c1b484751991 0x5640ad85b880cb) (w 0xde435b861f022b 0x1e943e180f901e6 0x2445bb42e188aa 0x21041b2878685c7)) (q (w 0x1a221b2c83f108a 0x240c420439d88aa 0x23d21d8c83f108a 0xec43f88343044e) (w 0x1fcc146813c88bb 0x11d61cb8874851b 0x4f42b88ad51069 0x21040e9850b072e))) (q (q (w 0x275421f87668a73 0x113229cc8450a72 0x12443f9837f073e 0x1e9445a87a50926) (w 0x1960328bdc86ff 0x1fcc226c30d0279 0x248c36c898305c2 0x13b42758753139e)) (q (w 0x81c01f849391f2 0x15043f3844c8a83 0x13b44258c9706fe 0x260c36c874309d6) (w 0x248c3a988f90f92 0xe42578207007e 0x1efc48187b8889b 0x9f414b81370f76)))) (q (q (q (w 0xd0c18d82bf0572 0xdd411383b111c6 0x10442098221009e 0x2dac04c8d1502f6) (w 0x13bc20b8aef00ca 0x3c47c87c909d2 0x150631686a1089a 0xa040af84ed0fd1)) (q (w 0x76c68a8b49082e 0xd0c11381eb0442 0x56c1aa85d90306 0x1d4c3a2852f0a5a) (w 0x26425b862d0d42 0xd5616d878e83b7 0xc743188621011e 0x743ed86b7063e))) (q (q (w 0x2b2409e8d1b0732 0x76c3f38859113a 0xfe40bd818f06e2 0x1945b5846306ea) (w 0x2cfc25084a306ca 0x129c26084b7097a 0x1d144e786a10a82 0x248c3a9862d1306)) (q (w 0x1134103803f001e 0x29fa047c9130062 0xdca0edc15702b2 0x357417043658fea) (w 0x21ea1ccc4551ac6 0x14be1cc844d872e 0x1f0c2a0c3751771 0x260c297828d082e)))))) (q (q (q (q (q (w 0x141c3a989cf0dce 0x13b42758741192e 0xe431686ed0a06 0x6b449186d91096) (w 0x154e5688614851b 0x139a146c0310519 0x1aac3098383078e 0x1f0c012839f0fb6)) (q (w 0x26ac45880b50f4a 0xa343f386b9116a 0x1b9c36c80391096 0x325c283808f1246) (w 0x140c27684eb0e82 0xa36018862d0dda 0x228c3cc89b906c9 0x14e441f456599b6))) (q (q (w 0x99c4e4856514ca 0x1fb451584a117ba 0xa341b080ff0216 0x248c4c187410d42) (w 0x1d4438986590c56 0x141c20b8001011e 0x6b4018862d0dda 0x11d62978474851b)) (q (w 0x14be01c884b0aa6 0x2cfc2518c1f0c79 0xa3425384af0072 0xa3601889231306) (w 0x1d5c3e185410fad 0x1b644c186b90dd6 0x12bc47d84171246 0xdbc1f58a368a73)))) (q (q (q (w 0xdbe4d4840d06ce 0x184a1cccc970731 0x358c1cc87e71aba 0x941cf87db06de) (w 0x11543d287c306ea 0xe6605a8c97082e 0x1cc0518b770ef1 0xe6442287f3027a)) (q (w 0x13b464b884b0a72 0x1b6437389cf09d6 0x23e447d87411306 0x77c31689230ea6) (w 0xe4257800117aa 0x28e018808f051a 0x4f4481807305bd 0xc4420836f06ea))) (q (q (w 0x2f74225816685bf 0x260c085803105be 0xf420b3c9230dce 0x27b4208873f173e) (w 0xb7e1b7813d00e6 0x300c1ccca1f0685 0x1a2c689818f057e 0x42c16f8bdd0196)) (q (w 0x20fc0b3884485bf 0x1a844c1841705be 0x3fc316892311f6 0xa3405180010062) (w 0x10dc1b24167811e 0xafc22e428d86da 0xdd4689817b0e7e 0x128c22f80cb0d16))))) (q (q (q (q (w 0x42c0b384a70c7a 0x23c01880a301fe 0xa54301408f8002 0x2a4a051c27d0532) (w 0x30e441a40cb8196 0x59e4fc840c81ff 0xb8427383c310e9 0x124a16fc4551ac6)) (q (w 0x185416f88b508ea 0xe41bf84eb1096 0x4b4028803f18ce 0x1b9c36c8983011e) (w 0xf743a989cf1246 0x1d0464b88f911f6 0x192170c0310c5a 0x144633841115de))) (q (q (w 0x23ec20b808f025a 0xccc30142e185c2 0x2f5457c80110e8e 0x15c5b58bef031e) (w 0x118c517837108f2 0x2bbc31e80651862 0x4a4257803906c2 0x404782e1025a)) (q (w 0xf4429742e18062 0x2694247836708d2 0x1b644c1803906ea 0x1d4c4e789230dce) (w 0x212c23a436187ba 0x1b644c1803909d6 0x1d4c4e789230dce 0x6b41b0836f07ba)))) (q (q (q (w 0x23e43168741192e 0x18f447d8417001e 0x23c17080c10192 0x154a1b0c0010062) (w 0xdbc4d2836707a2 0x358c6ae82de86cb 0x20c18642df88aa 0xd9416f887b027a)) (q (w 0x76c275884b1592 0x248c37386d91306 0xf7420b8753139e 0x1d0464b88f911f6) (w 0x3c1b082070c5a 0xb8406080c90c7a 0xc401c8001011e 0x1cfc1cc83b083b7))) (q (q (w 0x344c15e82bf02f6 0x23ec350841706ea 0x18f406380010c5a 0x76c06084a50062) (w 0x23e04782e10192 0x1bda00bc01702a1 0x14430a40c191d2 0x35c442240c980b2)) (q (w 0x33aa0edc841107e 0x116422742df8a16 0x34e41de8a1885c3 0x21f421f8411117a) (w 0x27541cb80730ef6 0x1d444c18713027a 0x22dc40a80011246 0x2e32186c08f1186))))))))) (q (q (q (q (q (q (q (q (w 0x22341b0c61508aa 0x12941ba890286cb 0x10ac5b58bff02f6 0x1b9c3a289cf06ca) (w 0x2b24491875301c2 0x22bc04c88bd0a16 0xdfe461870d116e 0xb8c0e482df1179)) (q (w 0x260c3898abb0ef6 0xdfc43e89230ea2 0x4186870d116e 0xd9216fc08f1186) (w 0x260c373813d00e6 0x230c0188847176a 0xa3400b42e3811e 0x1cc0ef8bb116ee))) (q (q (w 0x248c4c1813d17aa 0x42c007886b115e 0xb7c186800105c6 0x125200bc08f0062) (w 0xdec254875916aa 0x1b6422a87571aa2 0xf0c45e42e39246 0x42c5ee844b09ce)) (q (w 0x248c37382e3111a 0x1fdc461801710fa 0xb7c05a88b7115a 0x65c6974017811e) (w 0xb8e0048ca085bf 0x2f62186c5110a75 0xd6420643658012 0xd5c24e437f86ae)))) (q (q (q (w 0x14842d2435b86b6 0x7b463843998a3e 0x10440398a2483db 0x113e00383d08857) (w 0x20aa22cc18102c9 0x117640e87650f06 0x180a23ac55116f1 0x8c4313448f94fa)) (q (w 0x14be4f888168927 0x1e5229cccb10b51 0x4ea2a0c82501d6 0x2e433a455395ce) (w 0x2a1c07588d88acb 0x16be1f787e28ad3 0x2e222ecc96509c5 0x50c3c646198aba))) (q (q (w 0x18c617b8cf48c47 0x2da2319cb611485 0x18e628e81710a3e 0x210a19ec2310679) (w 0xc62344c60d0c22 0x181c45c46b992d2 0x182443e46cf917a 0x182467246dd90de)) (q (w 0x182444a470d8c86 0x1db60d681d31a72 0x98e1a5814704c5 0x1d923c0c9291085) (w 0x14ea3b9c773030a 0xc2a0cdc3950336 0x6144154395828a 0x99c4ee47839166))))) (q (q (q (q (w 0x6645f082bd057e 0x1f5e2bf894e8f1f 0x22fa3ecc02d187d 0x20b23f1c60d0032) (w 0xd5c23a47f58572 0xdc684447589c2 0x74c48d48158826 0xe6c0038c0e903f)) (q (w 0xdec340488998d2 0x236601781a4919b 0x239618082fb185d 0x23a610f8d410441) (w 0x101a476c07d027d 0x12fc35b48f59552 0xa7c18348fd8972 0x89c2c081ac920f))) (q (q (w 0xd0450b833f057e 0xbac63d85ee8b03 0x24a613d8d129227 0x536059806b0299) (w 0x226427781430f7d 0x14141f185989257 0x250e21386ed0e4e 0x101a406c10d1019)) (q (w 0x13b42824965811a 0x38c30f49698832 0x26ae0de84309333 0x26ee003800f0221) (w 0x83a4edc40f10f5 0x15fc3e249dd8356 0x27d62bf8bc893e3 0x2982507c5c71541)))) (q (q (q (w 0x1f1250ccab903fa 0x74c4634a1f84aa 0x23c60d988f0918f 0xaea510c9dd1a4d) (w 0x128c2f983af154a 0x21ea1d7c4cf05ee 0x3c66a440d881a 0xee61dc803c9457)) (q (w 0x6dc1b9847f0bd9 0x28ee2ac85350712 0x1f8e30487e31185 0x10523ecc7d90221) (w 0x2c442734a43977e 0x25ec3a64a4f8b72 0x66429d497b9832 0x29be13a891c94db))) (q (q (w 0x211253bc6d90f85 0xae440b4a85973a 0x139a543c0e101f6 0x31342bd46e18dc2) (w 0x2a9610981ac9527 0x2aa6008800b17c5 0x2aae61986110c85 0xf340b480d51345)) (q (w 0x53c0a8806f07ee 0x2aac339835b0bf2 0x257c44a40d59512 0xec06a49a38ede) (w 0x15742cf867306e6 0x17cc2f789f90ab6 0x2aaa01dc35b16c2 0x3562bf85eb1512)))))) (q (q (q (q (q (w 0x1eca557cc750ab6 0xcee308833b0642 0xcec41f8a851081 0x192432287450d42) (w 0x13dc0398375027a 0x2e5c30189ed1656 0x2aac175829b034a 0xafc113867313a6)) (q (w 0x16942f2853d174a 0x6f455783730afa 0xec1ad8b6113f2 0x257c420403b933e) (w 0xcee4d186110ece 0x89c01d8243035a 0x16a42ad84708077 0x2d844fc803b0b56))) (q (q (w 0x20e201dc35b133e 0x11c634488970c1e 0x2f406e403b8076 0x3762508487023a) (w 0x4763088beb0cfd 0x21044228731102d 0x19fe41d8831107e 0x126c60f811d823a)) (q (w 0x1a262058221035a 0x41c399811d0359 0x41e55582bf060e 0x210427781d30bb1) (w 0x2faa08ec8390f52 0x6b419d811d0c22 0x128c08382b5043e 0x374225845f0d12)))) (q (q (q (w 0x27d40fc81f50c02 0xa6c555857f18d6 0x17442c383690636 0x17bc15f8a4b06b6) (w 0x11c44cf8a0f0b8e 0x1cc441040dd8076 0x213c44988951132 0x184433f4107911e)) (q (w 0x32140d6811d820e 0x19cc175816b034a 0x15fc2cf859d1556 0x161c22f84770c06) (w 0x292c2f5835b0ba2 0x283c2e385ef057e 0x19221b4c471133e 0x180609d850b1522))) (q (q (w 0x19fe41f8841108a 0x224c44a86011131 0x3841ba867f0c22 0x3741b484a1093a) (w 0x171c50785eb0a7a 0xee01d8471133e 0x24440b380550fbd 0x224424c810d0216)) (q (w 0x118c06281d080ab 0x59c2528a310c06 0x2aaa062c9f90b4a 0x11c430189f51252) (w 0x59e1f48ba281bb 0x59c06e80a30571 0xdd42948707087a 0x132c44c850b018a))))) (q (q (q (q (w 0x14f45ba8ba51126 0x16942ae85e90bc6 0x11c402a889113f2 0x2bb444c4055898e) (w 0x1545e6882101d6 0x133c30888950f22 0x17141668b5c80ab 0x2f4c0f3828908a2)) (q (w 0x282c18c85b90b6a 0x19244b389e30c4a 0x4ec28582750c8e 0x20ec40b80eb108a) (w 0x2c4c5ed40c58f96 0x2444252893d056e 0x14a4295837502f6 0x4ec051892c81bb))) (q (q (w 0x374383843d02ce 0x90c555892908c6 0x211419d850b035a 0x15742f4853d044e) (w 0x2e9441f85a5018a 0x11c426389f90b52 0x133c3c3883d16ea 0x174401d80551082)) (q (w 0x28e4fa825e80ab 0x5dc0b881751555 0x2dd42be8054818b 0xee01d80c508e2) (w 0x15642886111065 0x17aa01dc99f0076 0x3762d189f90b8e 0x7cc0b3cd1503bd)))) (q (q (q (w 0x31402a80dc83e7 0x3764cf81f308e2 0x1ecc22a83210bb1 0x2a0a0f9c6111132) (w 0x1bb440b850105ee 0x138c4e886df04ea 0x20fc422850b08aa 0x343c0f988391082)) (q (w 0x333a12fc4e90392 0x7740ef80070132 0x105c58f825e859b 0x283c01d885d0876) (w 0x374661805513f2 0x20fa12fc99f08e2 0x180a19dc8930c22 0xb341f4c57f03ea))) (q (q (w 0x27e42e38a0f04be 0xec2388cc300aa 0xe6a12fc0dd133e 0x34542be855b07a2) (w 0x29842d485ab06fe 0xec06e825f08e2 0xbf45a440dd933e 0x1844420425f860a)) (q (w 0x29bc40b4305912a 0x29bc410449d908a 0x127624e86111132 0x74c3a28b0f0359) (w 0x142c5288a5b0c92 0x1e1a2ecc8990f22 0x176430887a911de 0x127615f849d05ee))))))) (q (q (q (q (q (q (w 0x74c0bd821f0359 0x18ac48083170a56 0x142c6a186e90dca 0x20e442287a908aa) (w 0x2aac635849c8c03 0x14f42ae85ef0536 0x217420b80dd0b4e 0x2f94507833b0076)) (q (w 0x15421b83730b8e 0xc144cf80c50876 0xdcc2e38a7d0636 0x154062843b086e) (w 0x74c0f9449d933e 0x29f430184e9163e 0x15421b83730b8e 0x7ce18280c50876))) (q (q (w 0x26409480cd02b9 0x23a401782b50566 0x140204cc21f0442 0x1e1c36f84b10dda) (w 0x211417b845509c6 0x6b40f9811d1072 0x2c7c23b84830132 0x29f42f5860309d2)) (q (w 0x2f9424e85ef057e 0x105c2c380dd0ba2 0x283c2e3803b10ba 0x31421d843706e6) (w 0x2baa04cc99f00aa 0x29842d5857d0ab6 0x2aaa066c37f0b52 0x180a06ec9f50536)))) (q (q (q (w 0x15442cf85e51112 0x4a6066837f0ab6 0x37409480d50b49 0x267c04c8bad0076) (w 0x142c308889881ab 0x74c19d856d03b6 0x167c2f9415d860a 0xb04286805e83b7)) (q (w 0x1f7444c8821058e 0x286c6ab405f8c22 0x17c42288170a16 0x6b424b811d03a6) (w 0x172455581e30486 0xc1419d85ef0b76 0x2ba41e883d310ba 0x16941cd855d077a))) (q (q (w 0x3540ed8c751572 0x161c04c837f019a 0x17e4cf85d10076 0x11c204cc6e1124d) (w 0x1844422405f80be 0x2eb406e40d59132 0x272402f40dd933e 0x274c10d8ce283b7)) (q (w 0x15f41b9847f19b2 0x3342a88ab91432 0x267c02a839b0822 0xec02f81db018a) (w 0x1544288853283e7 0x208430889528567 0xbac0d08bfb040e 0xafc29285d10b0e))))) (q (q (q (q (w 0x15fc1008602856b 0x1b6c34282b51556 0x28ec29a87c302f6 0xacc1ba851101aa) (w 0x2174253855119b2 0x11fc21b88d30076 0x17c02a80c513f2 0x180430885d88567)) (q (w 0x7e42d3853d056b 0xfa43018c6b0636 0x217402a81db0afe 0xc1402f847f0076) (w 0x942fa439b8676 0xccc16682b48907 0x168c55586030636 0x17b429e855d0b3a))) (q (q (w 0xad619d830510ba 0xa6c55581bd1989 0xbc17581a4893b 0x30ec65882211556) (w 0xbd41758aaa8a03 0xb3428081ad023a 0x17a424e86030b42 0x161c1cd82b5057e)) (q (w 0x10dc26988d30ba2 0xacc02a89f908fe 0xec02f80c503e6 0x257a0f9c471133e) (w 0x180a166c7670776 0x16942f1855d0146 0xec21b857d019a 0x274c15a40a380be)))) (q (q (q (w 0xec1e88ae909a6 0x28c4051837308fe 0x7cc1ac81db107a 0x442ae8cc500be) (w 0x13c09b8333066a 0xf44003803b0192 0x81c05183730902 0xd640ed883d1462)) (q (w 0x134c0a9805f03e6 0x28c41ac82cd0146 0x76c02f81f3107a 0x154a027c99f040e) (w 0x11543d484ef150e 0x17a406a8333052a 0x15f45448c5b0c06 0x90c12483d11556))) (q (q (w 0xec41b80cd15d2 0x76c02f81f31462 0x20f4420804f035a 0x542027c83908e2) (w 0x7cc027890f09a2 0x13e4cf883d00be 0x1f0c14380e70905 0x115436a89cf0f4a)) (q (w 0xad42f4849c8193 0x1c542b585730c06 0x3541cd850b0192 0x13441e88791007e) (w 0x243c21b846508fe 0x267c30583bd094e 0xcec01d885d08e2 0x7cc51887dd109e)))))) (q (q (q (q (q (w 0x31444a81db00be 0x582064c04f0c22 0x2644108101186a 0x2aac22a8603052a) (w 0x92406a85e30bd2 0x28c26b85a50486 0x3341e8836d07d6 0x217451880c915d2)) (q (w 0x18444cf8471018a 0x76c02f803b009e 0xee0f98359077a 0x120466c80dd188d) (w 0xdcc269805908fe 0x28c42be807107a2 0x3141598ab91432 0x76c02f899f08e2))) (q (q (w 0xee01d81f306b2 0x13e01d843f08e1 0x17bc17582bf0239 0x267c55585d11572) (w 0x6fc12a824f035a 0x17f42fc85a90b4a 0x11c42c3804f0076 0x17bc06e860280b3)) (q (w 0x16a412a8aab1512 0x13c02c899f157a 0x121a02fc4710076 0x17bc094829d06d2) (w 0x17dc55583730bd6 0x17c2bf857d0bfe 0x1644cf8abd155e 0x314027837f0076)))) (q (q (q (w 0x1c5c0ae405988e2 0x1b5c0d68b7d16d2 0x3343e1824f0b3e 0x26a45ba837510ba) (w 0x15cc2bf857d1556 0x314288804f06fe 0x2af406a8059094e 0x17e238803b133e)) (q (w 0x2dd4609844f1735 0x2442038c37f1352 0x2894294807306ea 0x1c6c38a86710e8a) (w 0xfdc05484108133 0xdb404c8571077a 0x74c14a8a8f00e2 0x2aac0d686030a16))) (q (q (w 0x14f42f185e90676 0x2ae41138255049e 0x2af402f85a90b4a 0xec4cf830501aa) (w 0x11c4062804f06fe 0x1cc0ff405f80b2 0x93c2088305035a 0x17c0a08a31044e)) (q (w 0x11c406280591392 0xee01d804f06fe 0xec41a861110dd 0x15cc58a86d6809f) (w 0x142c1bd8b050e9a 0x1abc20f876e80b3 0x139c23484fd06a6 0x6b438f824f14ce))))) (q (q (q (q (w 0x33ac0e781d30af6 0x1b2437387131882 0x161c29487050dfe 0x142c02783c308e2) (w 0x116c273405f8a32 0x73c2bd871d0c26 0x1c4c675815703ae 0xf0c38286ff0dce)) (q (w 0x116c13b8a4e8133 0x75c0e78a928147 0xc5c37e8a668153 0x1c6431586e70193) (w 0x28c0548ceb0e36 0xdf404c88d10786 0x11c42c3805f069e 0x20ea02fc50b009e))) (q (q (w 0x32204cc88f0c22 0x114427340c983ae 0x324051861f0d6e 0x14ac294802706ee) (w 0x1d1437388cf11a2 0x1c6c38a87190c56 0x14f42f1805f0ad6 0xf4c2be85a90b4a)) (q (w 0x142c02c885d16ea 0x1540628471094e 0x13c1e18099133e 0x16619d830501aa) (w 0x15f45ba851116f1 0xec02c85511572 0x1540628471133e 0x61413a81cc80b3)))) (q (q (q (w 0x30f4308876e80bf 0x266027803b00fe 0x32611389330609 0x101418283c3009d) (w 0x13c064866f0d92 0x352064c059082e 0x267c4a7833b12f6 0x37620b804f08e2)) (q (w 0x101436187130a11 0xc1420b804f0786 0x131c42e80dd0ae6 0x154064899f05ca) (w 0x16423884a7018a 0x180c2f1893e81bb 0x1014592857081cf 0xc1428583c303a6))) (q (q (w 0x3544a7833b009e 0x32406e844707e2 0x105c238899f0076 0xcea064c0590766) (w 0x31541ba837b09c2 0x105c25380d508aa 0xf0c4cf84c710ba 0x31402c830505ca)) (q (w 0x1444027847100aa 0x266064809901bb 0x64462d82431555 0x11c44cf8551129e) (w 0x92462d8aaa8193 0x11c44cf85a30486 0x1014362852a8203 0x47610f807302f6)))))))) (q (q (q (q (q (w 0x8820a0c3e9140e 0x2f44642411d823a 0x4740e481df19d6 0xc1428583c30282) (w 0x39c2d3853d0bc6 0x1444064833b0202 0x37422383f101aa 0x234c1d98099035a)) (q (w 0x1540278059082e 0xec4cf8471018a 0x14ac65d840480b3 0x1c5438c87450d92) (w 0x2661e1850b19d6 0x142c04c81c90239 0x15441ae40998786 0x7c40f483168193))) (q (q (w 0x34e069852e81bb 0x17aa080c2751321 0x1fc400411d8bee 0x54e1ad884c8283) (w 0x5765508c7f0bd5 0x171c0e6cc5f08c1 0x15ac585871883b7 0x154419d80d50a16)) (q (w 0xc141e1899f08e2 0x14a457084e683e7 0x1d843aa86c283ff 0xd7454d42b38786) (w 0x1dbc3088766856b 0x115428581fe859b 0xc141bd83c301aa 0x29842d5833b0a7a)))) (q (q (q (w 0x3520ffc99f08e2 0xcec18282b308aa 0x7fc20b82e5141e 0x1f40d682cd049e) (w 0x1640628055011a 0x3520ffc99f08e2 0xcec182853d0132 0xb942e38a0f0bd6)) (q (w 0x1540628059082e 0x266238824f133e 0x31fc2b9844b03e5 0xec53085ab0b52) (w 0x267c02a847100b2 0x6b4166824f0132 0x11c442e808d00fa 0x156c2d5403b83fe))) (q (q (w 0x2661e1830480ab 0xf82062c5111529 0x7ce2bf8c6b0b8e 0x15c45a288d10151) (w 0x1d141be80a30ad6 0x317442b850b0e26 0x35432386491a7e 0x161c18283c3027a)) (q (w 0x154419d853d0076 0x2172051c99f08e2 0xdd427384551656 0x265c02c80d510ae) (w 0x26401d813d0c8e 0x267c02c85eb0b8e 0x1cc40d6403b8146 0xee01d804e80b3))))) (q (q (q (q (w 0x199c28885c310ed 0x90c40189cd0d42 0xf844a7876b044e 0xec41a8d1d0afe) (w 0x3142a8835d141e 0x32dc15f8aa10b92 0x15f41c4812a809f 0x58c00a80110016)) (q (w 0x13c4fc8a191572 0xd7406285230b92 0x13e5508a0f0aa2 0xd0a04cc11d0b49) (w 0x1c4c295856d0412 0x1d4c3a886a10e8a 0xafc6178acb0c5a 0x171c3e285ef0a16))) (q (q (w 0x3464619868106e6 0x15cc2bf857d0b3e 0x156c29e83990076 0xd0a051c0990aba) (w 0x273c29585b5054a 0x18b43a986a10e8a 0x17bc2dd81610df6 0x142c619853d0076)) (q (w 0x5400587250f8a 0x161c1cc855d0022 0x4615f8ac28017 0xec61986810016) (w 0x16a411380990aba 0xec008400b8146 0xf342fc83f68023 0x442f785c706e6)))) (w 0x2c2d481fb044e 0xe6404c855b0146 0x8c00b02d2 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,74962256289190918019350625),(1,86744633896939687908859918),(2,576496490189807633),(5,5050916747929406046991775027331244),(8,2776770847638460760136321136947052932821467201),(11,9150620989088540393569),(12,16712081601),(17,10847144907794660253719),(21,109412682498185),(24,136352395354240),(28,14362869846),(29,1572993),(32,14362787926),(39,9187564043225643089998),(42,1121528812326690992),(44,28913143082234421342762507590416400439),(47,287236849531992806552810938410),(48,13651113095330943262770),(50,8486470661086043586694),(52,584374196584054767858239045771),(56,75264118800224598531629260),(60,576519582752784426),(71,74961887142613322904313953),(76,1121528813937426640),(80,869295341987176495),(81,5050916750045542776187933685186740),(84,2271899778879121177433771616649222),(91,874024357051469337052630499357),(96,1589867983831310392),(98,136904701575337),(100,136905372786883),(101,116010826260627),(102,9187564033879257505968),(105,1116998272919207993),(110,21073076269),(115,616566986052605272327240253616),(127,8486466157489234174016),(128,517946946254987302),(131,69519949783177542200918063),(138,203417369329699),(139,119310837670039),(145,113256879095883),(148,616566985941897781339550613689),(152,136903694753973),(153,891425031574052344718489354278),(160,24181431311148993462222865),(166,515041091276092816812334497928),(169,14497112150),(174,616567892931419408538531381442),(175,66526963794000),(176,7158165463545855164550),(177,124806650757288),(178,14905419600110310195234),(179,114363102232747),(180,873793445264703622),(181,873797843311214726),(188,107214464712872),(192,13208413748962376736809),(193,53330676514872),(195,7600743167640612773912),(196,10846928735012546469894),(197,2069053383298060412922936460328966),(198,106115154436265),(200,1121523315976298665),(205,1040455773166362759),(207,69823804979453883109982342),(208,75264524642109965081100456),(209,1035923583082487942),(210,1035927981128999046),(214,1425454),(220,109962371203209),(221,1049435481946030249),(224,8412692695292820635790),(226,128103306305670),(227,4722884455657577725994),(230,8486475167988299972808),(232,103916198355110),(234,123616354697178089397747746),(236,10994736874783114616842),(237,75264672211553459518423240),(238,11678351531),(239,11544125578),(240,16175136961),(246,127008761110697),(249,75264524502480783842451601),(256,1121528813870096557),(262,2434136767347830231678982132613144),(286,2271877479334687806636249575604240),(291,118206090715228),(303,9187505471138766872729),(305,72542670466868099532832925),(306,62126769537071),(308,247607957162471252242194317318),(313,1396146123604934675),(316,11289920813158069854226),(318,12081062034),(319,1292639208275845162),(321,190220477849619),(323,112443752355270242096283730),(325,8412683685340961161351),(326,614091105752709606192388309186),(328,126034796609696959604080660),(346,8560329705974331457736),(354,75264524556531677361733805),(359,11437526291494759424041),(363,13208620921142909927527),(367,932345739924816007),(368,19109680895795185690677187267669344262),(369,100617059221639),(370,8892357580805304238225),(372,96768768704678),(377,100616656593031),(383,117659959230487),(390,15503769766),(406,869295894897729693),(414,96718788444595699669467183),(418,247613398214211335395356065807),(426,11806492734451232350225),(429,14497276099),(430,15571148995),(431,1035937327380496551),(432,856724028316249778152612454487),(434,118211392749703),(439,9150670554527931424966),(447,13960339651),(448,12027664488512367419398),(449,846849518089030855946956030024),(450,827042477460455760500823244872),(452,1121523315976560841),(453,1085481323139809415),(454,127008090284233),(457,100067437764751),(458,74960522092585459421347997),(459,19193782319),(460,16175112400),(462,13651108587333000814642),(470,1117027412192166038),(471,75264487744112170787610774),(472,8486367035408291201062),(474,136903225057464),(476,977373488317800582),(477,1080969473349263407),(479,247613398214211335395356065798),(482,123324084731801904668377138),(485,12175328513094859710474),(487,130305953980587),(488,13691871370),(502,7626800087267668160892827654226016),(506,14351864157160289263626),(513,12323352882822146080782),(518,936859786455957582),(533,747785304637775418065544413231),(536,101167352111273),(540,8412670175645416308881),(542,3547423),(546,4722911480553876881456),(548,576519580202450991),(550,157243988131887),(556,67133275189388981916361330632406958114),(558,911196412064095052748571549750),(561,14228807826),(565,112443752355270242096021554),(567,931043344366741608341088698420),(570,75264524642109967430238414),(583,75264635367607107359219900),(585,38689795660247138023440431),(587,8486331036855224877224),(591,118761685803158),(602,7505377983709173572500941930512407),(605,8486331036855090684078),(609,515041091275998237371667669128),(610,75264155639668449299849369),(614,8412692696941886718105),(617,9187505488733100589209),(618,136354006221005),(620,136354006220952),(621,2596448045215476163395107301294146),(632,684610372191936536),(633,157243987984431),(636,26391433527310),(639,61479228978961233119319965065135325250),(644,1630362445917315119),(646,33853944681719847509622818),(647,194621209362531),(648,227),(667,1121523865060974745),(668,1085481871218172070),(672,125906296438807),(677,13282160193960348811304),(678,13282196222757367775272),(679,13282196226605859799080),(687,1080992019110232232),(688,1117020816129196200),(689,9150666051479267508390),(690,282280554095039643588122443799),(692,576496490458308633),(700,32947139713123221101887532),(701,1639371844329504812),(704,792351447766887050477721624636),(706,131957301805228),(727,132505983885488),(738,1675405039931916340),(743,136355885252788),(751,7627077366491404415415201427030088),(760,1121523865061097589),(770,3473536),(777,14351864145614343323654),(778,8486466158039661658246),(779,14499438098204019736582),(780,1121528812863414441),(781,14315123789751604543522),(782,14942159955973048975366),(783,15089733908562725388294),(784,15089887040847405711394),(785,927827844632526872),(786,3449143),(787,38689795660247138023440432),(788,26391433494542),(789,3547451),(790,3383424),(791,9924645567924050935814),(792,1121514516997619865),(793,9187577558973267247304),(794,3514641),(795,1040449725382910154),(796,127008962429102),(797,118477903405421912725274630),(798,7748497284557959864409),(800,75264672261099652355055810),(801,98967590600800),(802,3383583),(806,963869287847886934),(807,8590114830),(808,14499591230488700059682),(809,14647165183078376472610),(810,14794739135668052885538),(811,14499591248083033849922),(812,3539072),(813,3579082729848245289008),(814,3186983),(816,576514084523606030),(817,2150183021712667094620374800023562),(821,792729753228730503),(822,216198623187353614),(824,3547439),(825,972895730972352647),(826,282280554095039643588122443794),(828,3187043),(829,797233352922775664),(830,118761685573767),(832,1035926881885814886),(834,3547447),(835,2028399433919380983149711151349784),(837,116010759012502),(838,176479334268983),(839,8590426162),(843,13208332681418425950255),(847,11437499296285676986415),(849,72846488431799447537066040),(850,75264487744095128357609640),(852,3547457),(853,3187015),(854,2028448957264014187361744988487686),(855,14647165200672710262850),(856,3285353),(857,14942313105852063088706),(858,65289853522526062416937096),(859,15052993570294320398402),(860,19260653610),(862,3187019),(863,262471398731836522570574807046),(864,3023183),(867,3481935),(868,3514703),(871,136355549028458),(872,8744783628215627874498),(873,131957301878956),(874,3449175),(876,3514711),(878,136353267327054),(883,3514715),(885,80273610948722),(887,38690090848694061415014456),(889,13023977838920633810992),(890,1080944184179867760),(892,8855401009271242760281),(896,106114683740217),(897,9150666051479267893455),(902,1116991675178483841),(905,3416427),(907,3481963),(916,4169450606599229603919),(917,576522881690370096),(918,2810167),(920,19940752691209069401735408180477222959),(922,100059182391339),(927,136355079839911),(929,3449209),(930,3449191),(931,15906513073),(932,1639371844329496620),(933,70375925579855),(934,12618090917005236035663),(935,70375254491216),(936,3408000),(937,3440768),(939,4722884453457547944015),(940,8590606410),(942,12322934006826255638598),(944,12322906983028797079631),(945,9187582063123053093072),(948,8412526040113757782109),(950,136351119843371),(953,8486322008206566809616),(960,1080969474155085885),(961,8855473083357954695207),(965,83571004817500),(967,69822218379288219287560252),(977,225206372802052134),(978,1540294300385599510),(982,1026919683100868776),(984,1441214007528063023),(993,1540294300385599558),(994,98967590600818),(996,66526963761232),(998,864771402066083904),(1000,1441222253865271325),(1001,70374918840387),(1003,1121528813869990061),(1004,64684283645937042022654098),(1005,14315123807345938333762),(1007,80273610948704),(1009,106111530057825),(1010,3383607),(1012,2454431560583041301546289728946210),(1014,1035943925054292115),(1016,2629760),(1018,828760198038306870),(1020,2744334),(1023,503637843795665278203456558679590902759458),(1026,11806492703664235683857),(1028,38689795660256485415977008),(1029,7969961822627082592394),(1030,972895730905047175),(1031,26391433527313),(1032,117269494144196338226946082),(1034,7674777880953391005831),(1039,11142315362309238030383),(1061,188030850367555),(1090,4192714342002506581849561790602810795084881954),(1122,783705507583754289),(1123,13429720619804533293099),(1124,9150670557827942449320),(1125,12322934001327489499206),(1126,69519876230419213707763783),(1129,1026942225639678146),(1130,113813011112078),(1131,2629919),(1132,1035927981128999055),(1133,72543149739883262246043662),(1134,2941231),(1135,1117019159009239136),(1136,1117019161626460249),(1137,70373106745392),(1138,75264044855604722401665196),(1139,783720353071489158),(1140,8597218666330316988586),(1141,4722659247634971279374),(1142,157235464552465),(1144,297137347494716231541116469282),(1145,576509136654090295),(1146,100953275899579284265820174),(1147,576527280542253112),(1148,70375254491224),(1149,70375254458448),(1150,123314123386405014953541657),(1151,2028448957264014187371642338213922),(1152,3481959),(1153,4722884455657577693222),(1154,1035907085977903119),(1155,9039769388963176186008),(1156,157244660047955),(1157,1585333595798102089),(1158,1121528264047395029),(1161,1121515066753458342),(1162,13208413754460270772294),(1163,3547150),(1164,1048590),(1165,11142297321521979711530),(1166,47832514355250),(1167,66524816007216),(1168,1080949679992873053),(1169,3506304),(1170,1067478468093370536),(1171,19193847863),(1172,968375087236817043),(1173,84122371244125),(1175,1585329197751664657),(1176,8855198355534348337206),(1177,1360145914559586318),(1178,911162559004888571988586995760),(1179,124523824041332732282282032),(1180,11437526296992653131814),(1181,1040449725382910156),(1184,16443138194),(1185,15200693639617891115056),(1186,132505111232685),(1187,8855306450726129352848),(1188,157233853964302),(1189,2629947),(1190,86321931223104),(1191,1121528814205984944),(1192,1044962122311065775),(1194,1121523864993988761),(1195,66497856824778177679360139),(1196,3514721),(1197,2892097),(1198,1445725855640420432),(1200,4722911480553876947000),(1201,7600923345162892476438),(1202,1504246261309030447),(1203,3416379),(1204,1585337444088799309),(1205,9187527987483609186358),(1206,3481903),(1207,1292563883072307222),(1208,63227824889878),(1209,396364600662237198),(1210,30790016974870),(1211,123616834470152191827386402),(1212,2482304),(1214,1080977169931051089),(1215,1040432131183337622),(1216,2892119),(1217,3514655),(1218,1121530462063755417),(1219,1116998272918749241),(1220,7932924192900087103622),(1221,63228831621216),(1222,14430003350),(1223,1085473625686343855),(1225,3383631),(1226,2892111),(1227,3416411),(1228,123615100178949695544049670),(1229,7674777888649368436870),(1230,16644055153),(1232,136351656714294),(1233,79171280044079),(1234,1035945575462789254),(1235,1040432130981970062),(1236,114363102494918),(1237,100617193644201),(1238,1035913683047817277),(1239,85769557909565),(1240,15503745190),(1241,13208413754460270542886),(1242,576487143736950822),(1243,923333041904107668),(1244,118211795427475),(1245,117657945956491),(1246,1080959577744744497),(1247,16644964481),(1248,16711983288),(1249,132505715417264),(1250,8855414550312466382990),(1251,3481969),(1252,14564319433),(1253,1040445877024596103),(1255,3449203),(1257,7084382987553988771984),(1258,19193520145),(1259,576527279736946744),(1260,113812742193233),(1261,7674755370649083854926),(1262,11142090152090762821673),(1263,136905573728361),(1264,2028404384168011861222355525255174),(1265,3416435),(1266,1116998267818156087),(1267,1414193512094031919),(1268,936862532081139847),(1269,157240364105815),(1270,96218408665226),(1271,8590319633),(1272,1085497814405152882),(1273,576496490458251306),(1274,132505111339181),(1275,132506722214096),(1276,8892357580805304344770),(1277,3367548648892260790728930442054176270729756678),(1278,1639371844329545772),(1279,11806492734451232464944),(1280,1116999922856960055),(1281,111830102944390724457275474),(1282,136355885293748),(1284,576949579437753854169768378502),(1285,172631043571767),(1286,70374045958161),(1287,1121528813870317781),(1288,8892272009662463967384),(1289,1085473625686335657),(1290,1121528813870399654),(1291,11806492730053185994799),(1292,1121528813870252205),(1294,157239827382319),(1295,8892141388778985103474),(1296,411078048925822023393198867443441444667426),(1297,1288161445024759895),(1298,11142869348493644128270),(1299,101167351906355),(1300,75264044819574826139541676),(1301,873795096478441611),(1302,1040449725315760270),(1303,114363102093451),(1305,8412710711340798976150),(1306,118211594494102),(1307,74962293209726508034818248),(1308,1288161449185837168),(1310,1026942225236975816),(1311,1035933475129811008),(1312,136903694680169),(1313,113812742193290),(1314,86321931223056),(1315,1914089222441615402),(1316,1585320401054597185),(1317,136905573990569),(1318,819750799357165583),(1320,19193847833),(1321,1040432681274704047),(1322,436897546729029661),(1323,8590688338),(1324,123615875086320927223398406),(1326,69823878775441777262977166),(1327,1441222253865246745),(1328,1121528813870252208),(1329,132502963167313),(1330,931027632500442595834974445593),(1332,571997214079711165617330774162),(1333,72846340898429289400500397),(1334,1040455772025577647),(1335,63227757527095),(1336,576514084792107090),(1337,13577312604388730871887),(1338,1085494518957400233),(1339,1932107467966832710),(1340,1035925232752582790),(1341,576509136654090262),(1343,8590344234),(1344,487301631484064890391735115939970007236679),(1349,69521204589670402503540930),(1350,1585329197751697487),(1354,1121523315976634537),(1355,9187577548526832779416),(1356,1121523315976364201),(1357,70126220951341723301773506),(1358,1040455772629557383),(1359,8590426154),(1360,1121530463808970968),(1361,936862535235461255),(1362,1360182748199043086),(1363,122105197422654854925770786),(1364,68915929865478614002499726),(1366,500915750973232424705161973518060919259202),(1368,819754099772031030),(1369,123623216985055448723996682),(1371,1103508916796055759),(1372,1121528814205984976),(1373,19193782289),(1374,1121528812259319953),(1375,11806425149669825175577),(1376,70375925317679),(1377,70373106712624),(1378,123616539322239865447612450),(1379,247614002861602096447494873094),(1380,1048598),(1382,43985767317518),(1383,43985767317521),(1384,2343055),(1388,1040449725516931207),(1389,856689267492560260162136588294),(1390,1121523315976626377),(1391,132506990280785),(1393,113256140496911),(1394,70373106745400),(1398,63225677144086),(1399,1237120),(1401,132506990485703),(1403,12618009843415447429145),(1405,101167351095319),(1406,1666466560019808338),(1407,355810761995763734),(1409,2271889873848535090615370251567138),(1411,819750800968704143),(1412,70373106712605),(1419,901329760518984575619112189995),(1420,1666395641519726647),(1421,136903694680245),(1422,58829241442321),(1423,1026942224498704541),(1424,64684320575451787437424774),(1425,132506990485680),(1427,97313960091665),(1428,122105197364106410166902818),(1429,118761685942470),(1430,1085494518957547718),(1431,114363102478351),(1432,1085495067505336465),(1433,113812541128848),(1434,1504253408134668358),(1435,8296332496021207130562548075782162),(1436,1002761658545695085601533558850),(1437,576522881220673615),(1438,1585329197751664719),(1439,2343063),(1440,118207567044679),(1442,1630361895557636173),(1445,576514084523622429),(1446,1040450275608289415),(1447,576514084792041494),(1448,972895731106373779),(1450,2028456387322359833842973107478546),(1451,12618036865563303231567),(1452,14430118089),(1453,118761684885527),(1455,136903694655641),(1456,16711983320),(1457,1666395641519685651),(1458,596757225045801650684908077250),(1459,1121502422705299632),(1460,8560329705972183711912),(1461,100616455241874),(1462,136905572950073),(1463,70375254491223),(1464,8523422700980246069390),(1465,1292596320880222230),(1466,9187505488733838868674),(1467,1085463728873414798),(1468,70126220951343373106135234),(1470,136904768413877),(1471,70126220951324129169359015),(1472,7674638247921580048399),(1473,576524531696156754),(1474,911193692718559914615343013959),(1475,8892393620597372199057),(1476,1121523865061089449),(1477,1121523315305275561),(1479,190223229837386),(1480,1085463729074946190),(1481,19193585689),(1482,1121530462130856089),(1483,7933036814229268979851),(1484,1044962122311327951),(1488,262466865186225991416331493382),(1492,70376462450775),(1497,113812742193227),(1498,28723388481),(1499,1630361895557480459),(1501,1044962122311000233),(1502,14564352146),(1504,14942159963120948363279),(1505,932341891634348177),(1506,1049465169229701254),(1507,1040428282691272873),(1510,8006855301971831169081),(1511,1896072624640639014),(1513,1396179110161997846),(1514,1117025214175502509),(1517,873796744135131270),(1518,8486470663288824971398),(1520,1040432681274695830),(1524,1085482423053713424),(1525,7711671320714378879023),(1526,1040455773166624934),(1528,2089335797133173826439968242941962),(1529,1540340481685913687),(1530,15369437304),(1531,1878064824006098994),(1532,8855256889684113629238),(1533,1396179110161997862),(1534,125908511481958),(1535,8412692696942356586638),(1536,29922832695026112912244742),(1539,127008760782983),(1540,1080926589241925649),(1544,1049465171377447046),(1545,1035947225669755014),(1546,1121528814205796553),(1547,1171584),(1548,12322888959833724805134),(1549,111225898279992691517685777),(1551,8486452642841458229398),(1552,1540279456911474743),(1553,927847080649941007),(1554,797233348962942992),(1556,8412584591307564245134),(1557,564559297937638673671957897362),(1558,8707800051580771631158),(1559,8412526042313250930856),(1561,864790096045736000),(1563,8523413693231168536710),(1565,12416573609),(1568,1504261104783188038),(1569,1504261104783187982),(1572,8486321992267675230262),(1573,7969961829223346929810),(1575,9187577558973266985127),(1577,111225640025577860217970735),(1579,53332488683585),(1580,136903694917801),(1581,1121526065158389941),(1582,58830046748686),(1584,131957033476281),(1585,1630362445917470767),(1586,481938491744428046),(1589,9003074067446503940253),(1590,1121502422369714342),(1591,436884901674221593),(1593,136353804386393),(1595,16443400371),(1599,70428415467721786926940354),(1600,83570534850647),(1601,106115221545133),(1602,96768768655499),(1603,101167352152230),(1605,128104850071694),(1606,69521130766659259036942470),(1607,1044952773643403353),(1608,136904567341208),(1609,828762947891437703),(1610,8855364996965891448886),(1612,1441205211435073592),(1613,136903627759817),(1614,131957301805227),(1615,1582191371073917348503010435743750),(1618,13208386729564038815782),(1619,128106460790951),(1621,106115154485424),(1622,68915892985501815422681256),(1623,7600761199081552486428),(1624,130303940485286),(1625,15906463915),(1627,1121528813870317752),(1628,13208337187767973437478),(1630,7121276478999942758446),(1631,8486470661086043488339),(1633,16175112368),(1635,8523413690482456576143),(1637,101167351849095),(1638,75264635363083714307678375),(1640,75264487559447543635320999),(1641,75264635363083714307678358),(1643,936862535235526801),(1644,1121530463808970936),(1645,172630506618927),(1646,927820695659610193),(1647,828762948898177171),(1648,1117019159076413545),(1650,1116991675178483832),(1651,1540348726748053526),(1652,190222692925519),(1653,1630361895557521450),(1656,1085482423054205080),(1657,62871780364736984255660168),(1658,968375087236792473),(1659,1666395641519816791),(1660,1049439880529477801),(1661,74962256293718160435437736),(1662,1026919682631073959),(1663,8412526040113757872262),(1664,1121502422705234089),(1665,108203325485551235583762502),(1667,123615100178949695544115210),(1670,8006783227888810475654),(1672,747804643539490373091471999016),(1673,968375087236792467),(1674,114363102224523),(1675,810742502202212376),(1676,98967590600810),(1677,8590729293),(1678,927840490828922958),(1679,8486430115490425069607),(1680,576522879072927791),(1681,74962256293718159898493070),(1682,136903694917816),(1684,58828234547217),(1685,1914089222441812010),(1686,8523413693231168536719),(1688,1950121864328568870),(1690,70375254392861),(1692,136351119769643),(1693,70375925235759),(1694,153824247165813226898073070772647151149090),(1697,190222021836829),(1698,10884029392041627942946),(1699,544997681681326127),(1700,864776896872423488),(1701,9150512902143969075257),(1702,70376462188599),(1703,74960116241692341310070841),(1705,1080962878159519856),(1706,23221330012),(1707,1666395090623062071),(1709,1121528813870252237),(1710,190222692925451),(1711,1026919682966642856),(1712,108203104088588605979025455),(1714,1035934027435786268),(1715,106113140604956),(1716,106110926061674),(1717,157239827316783),(1718,1116998823144915064),(1719,131948911910955),(1720,13355960682703672369199),(1721,132504104665261),(1722,8590647321),(1727,136903694672053),(1729,6789212565475876470904),(1733,3800425643785433849870),(1737,1117012018358452376),(1738,8892371093253386789040),(1740,127006546518185),(1741,927820695726727249),(1742,576519579397120038),(1744,1040450275608486038),(1746,9150233644880198230058),(1747,8412544060560386654376)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2386399 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d1429483751335 0x20fc422850b0ea6 0x14f401d80111082 0x2c12182550132) (w 0x4a2008c0a30b52 0x29e464387ed16a2 0x28f421540158b52 0x4a430181030942)) (q (w 0x156c1cc85e5060e 0x25b42d482270aba 0x209a06ac03b0c0a 0x16cc2db850b04ea) (w 0x12842258a1d1ad6 0x16ec2098c11167e 0x1d4c4e780d50bde 0x289403989231306))) (q (q (w 0x540d6860512da 0x26412a82430022 0x16a4113800b13ea 0x20b2008c03b0146) (w 0x14b429481850a16 0xdd46b58905002b 0x25b451280730826 0x248c30287451306)) (q (w 0x14f401d81ad0ea6 0x90c12a82270132 0x356051800b0b52 0x90c4fa81290975) (w 0x35413e85a90ce6 0x28c00580110012 0x24c0a8400b8132 0x4426181508023)))) (q (q (q (w 0x334243845f02d6 0xdcc2cf829d0bfa 0x17bc1cc855b0afa 0x2c5af81c50b92) (w 0x91c41c40118132 0x89c274803b1586 0x19cc00885a90c06 0x17bc14d82bf0252)) (q (w 0x2e04c800b0b92 0x2a008c4550929 0x2aca005c37f009e 0x265c4c186b71aba) (w 0x13ac276848b095a 0x23ec3a889230c9e 0x54c20a80730e9e 0xd341ab841710be))) (q (q (w 0x214442a87cf06b2 0x34d441c40998076 0xec3f8833f0f52 0x28e18d800b082e) (w 0x30cc321895d067d 0xc6c20b80a3066a 0x18b2051c03b0016 0x27e2066c6ed0076)) (q (w 0x33428240d59a4a 0x352081c03b082e 0x28c15f81031122 0x1eca051c00b0132) (w 0x35601d88390fa2 0x17bc3f882bf0e9e 0xec0ba89f90b8e 0x190a081c099082e))))) (q (q (q (q (w 0x105c01d81030e9e 0x2c7c2e3848e8207 0x2d8408ec43b13f2 0x2c04c80a30206) (w 0x5c462c89f88147 0x28e00580990146 0x40e21f8333029d 0xbfa094c417169d)) (q (w 0x15a2095c0e11466 0x1ecc41087910642 0xbac09581291072 0x123c2f7847705fa) (w 0x17244fc8103023a 0x26401d80a302ee 0x148c32040a38016 0x41c0c18d488207))) (q (q (w 0x7e42f588e9035a 0x161c2e8876903ea 0x2b9461941078636 0xec0838335023b) (w 0xa6c15f8a4b0636 0x264081848f0bde 0xec08e410789d2 0x35419f8d48823b)) (q (w 0x47419a87f10076 0xc6c01d81070c32 0x123c2f7829b057e 0x2d8427480990206) (w 0x2e005804f0146 0xafc6358b090f5d 0x21242f585ef0ab6 0x18646bf8d1d0afe)))) (q (q (q (w 0x16d44e787528133 0x21b425a8ac88147 0x2e0c3a289cf08aa 0x21ec43b850b0ea6) (w 0x20d401d80990b76 0x266027800b10ea 0x16ec225815d10d9 0x273c2da85b91aae)) (q (w 0x21ec13a850b0ea6 0x207443a884910ee 0xec027800b0132 0x2a6c1d58532809f) (w 0x4766a58834820f 0x181456189c71269 0x4ae04689188253 0x12520aecbf70ea1))) (q (q (w 0x4e627381390802 0x18120c1c43f0b51 0x15542d541f5948e 0x5bc0b9826083f3) (w 0x17ac48385f283ff 0x88446c821e848f 0xace21985048537 0x2c0a166c4ef09c9)) (q (w 0xa9409943058362 0xc1e3648922854b 0x7d219dc3930825 0xbe44c741f58786) (w 0xd3622e881685f3 0x2074414845519d1 0x2f4c2eb8b18869f 0x1ba434280fb1842)))))) (q (q (q (q (q (w 0x115437189cf0daa 0x119c02386ac86d3 0x346c27184e50176 0x260c09e801d0dce) (w 0x23e41d28ac91246 0x245441f43938e9e 0x740e789e08737 0x2b2409e8317008a)) (q (w 0x1d444b389231306 0x12a425686b68757 0xc8401d88e287c3 0xdec53d43e9866e) (w 0x10a421787da8803 0x21e44be8b1c883f 0x1432215c7771172 0x43437a444f87b2))) (q (q (w 0xec3a8445d8216 0x11864bc821288bf 0x2322233c0470c25 0x261a238c16d0afe) (w 0x29fa241c2bf0696 0x8c4107448784ea 0x12766ce88ba892b 0x246225acb711115)) (q (w 0x134619b84bb8076 0xfd418a831d0c35 0x196431582691592 0x224134c3370076) (w 0x134418f82c70106 0x18b435083410686 0xcfa270c3370076 0x6a40d782ab061e)))) (q (q (q (w 0x2b22280c3370076 0x2f3c3a9452f81d6 0x155612187ac8aa7 0x28a2b4c9cf0b69) (w 0x6443140a38a16 0x16863ef80a10c1a 0x224c43f8d8b0f21 0x170e4c588928b67)) (q (w 0x442008c37b0021 0x248a2ebcb7509a6 0x1be444b45d98076 0x180622a85b68beb) (w 0x225a320c47908c5 0x2692333c97d19ba 0xfcc20746738932 0xd9c1e6867300ba))) (q (q (w 0xfce00980070bae 0x103e4e082f71921 0x282339c0e10c9d 0x190c6728cbd0c12) (w 0x4fa33fc2ed05ce 0x3b4327413f81da 0x22541e18acc8d13 0x1b1622488948d87)) (q (w 0x111a36bc1b5190d 0x28436244478b5e 0x182469c8da48d8b 0x268c36fc1ad0142) (w 0x32ac00c822704ba 0x6436e46e1835a 0xe001813c8dbb 0x23c2212c425080d))))) (q (q (q (q (w 0x301c4f646e3874e 0x1b960cc8c37000e 0x135a374c0c910c5 0x336465b847f1386) (w 0x48468689c488ff 0x1be624c8c128deb 0x63c14c8c831b05 0x174415d82b919a6)) (q (w 0x320a37dc03105e2 0x347237ec03105e2 0xbc40c78ccd0b92 0x157a37ec6fd0062) (w 0x17b41db86ff861a 0x30ac4898299022e 0x212417889c1048a 0x1c160188c6d0186))) (q (q (w 0x1bf438281d10695 0x1bf637d803105e2 0x1c16617818f05d1 0xd2c0e885fb1999) (w 0x1bd2383c03105e2 0x44237ac9c5006a 0x157c29d8bed006a 0x244c5be8121076e)) (q (w 0xbc46368c870186 0x30a2088c5110062 0x444666821b0b92 0x91401882f11382) (w 0x44637d86fd0e0e 0xd5e1ab83590829 0xd6620a83e70825 0x19b21f3c5fb189d)))) (q (q (q (w 0x2d9a2fdc897118a 0x16845ed40ab8156 0x30c01680930b43 0x168606185a08cdb) (w 0x157a37dc2f1190d 0xd9c1b689bb14ba 0xa642eb85ed0292 0x4c37d816f1226)) (q (w 0x30c17889c10b42 0x1e8a061cc6d0cda 0xa66050889503a6 0x16860da82511b05) (w 0x16841a5831b0d89 0xae413382bb0ba2 0x6b401882f115de 0x2d9c11382988b43))) (q (q (w 0xaec0bd85a1052a 0xbc457782b904ce 0x118214cc1ad0062 0xa643b788c500f6) (w 0x2bbc15d817b112e 0x6b4050803105e2 0x37a088c1110533 0x2c6c1508481017a)) (q (w 0x33fa05ec5c90656 0xfca06fc25704a2 0x334467f43f38126 0x2f406f834b065e) (w 0xae401981470292 0x2f617889c118da 0x104c29880c30575 0x26fc178886f1396))))))) (q (q (q (q (q (q (w 0xe3c59040c38222 0x21e44e584130a62 0x157c0d680c30c1a 0x2ac1db824b0162) (w 0x9ec5be8cab1636 0x2f40a482f1052a 0x2d9a055c111137e 0x1eb2058c32f04a2)) (q (w 0x2c417889c10156 0x2ae08889bf017a 0x313c2dd8061117d 0x38415d8b711262) (w 0x28e409e813b00e6 0x1a543488983139e 0xa8c43c83151172 0x2f40a482671382))) (q (q (w 0x2ac12b834b0636 0x18608889bf05e2 0x16ec44c85c30b69 0x38415d8b71189e) (w 0x294409d807310fe 0x1a444c189cf027a 0x21bc3c883150d2a 0xd2c18d80610c1a)) (q (w 0x99c0a480ab04ae 0x26fc17889c1017a 0xf9c1a540618222 0x321c17681b5032a) (w 0x203a055c2ed02de 0x6340d68d390466 0x13e205ec6070ef6 0x74c03d813d04fe)))) (q (q (q (w 0x1ddc0c686cf035a 0x44417680ab017a 0x26fc08840ab80c2 0x2d9c59381ac817b) (w 0x30e178832f1906 0x1bd45f682190fb1 0xedc0908cdf0abe 0x32ac58d8cd3199a)) (q (w 0xbc44a385c916fa 0x30c6a940df8a22 0x21e43bb88b901be 0x30e05e80ab00c2) (w 0xcbc5b382271345 0x321c24b819d19fe 0xbc44a381ad1382 0x183405e80ab00c2))) (q (q (w 0x1bfa061c1110186 0x334c66683b7022e 0x4462e48b7d1636 0x4861788c831a3a) (w 0xbc40cc80df190d 0x37c3528da681bf 0x1840618c830242 0x2f417889c10156)) (q (w 0x68c1af8aa280c3 0x281427a86028157 0x301c04e40bd89ba 0x30e03d8972813b) (w 0x37e3bd879f111a 0x1e443b780c310fd 0x10541ba80df0c12 0x1a463983d1013a))))) (q (q (q (q (w 0x180c2e78485156e 0x1a62888331035a 0x341ab88e70409 0x2f40348b1f026a) (w 0x11c44a28b23086e 0xc41a5867f0afe 0x640a38331028a 0x190a034c1e10a3e)) (q (w 0x1a411382530dbe 0x51c1988a130dc2 0x18243bd40698032 0x6469c409d8ede) (w 0x89c12e8da4817b 0xc43048d6d0696 0x33e40f040c38032 0x2f406180df82de))) (q (q (w 0x19fc01881ad0c12 0x37c03040bd8032 0x974407876e8187 0x30c3218cab044e) (w 0x1db40d6867f017a 0x2f603080190062 0x94c4a282ef19e1 0x18403480bd1ae6)) (q (w 0x21bc36e80a080d3 0x1a603081ad00d2 0x2865648afb0d1d 0x18436e80190061) (w 0x14446638222817b 0x30bc23889450332 0x330c17382f105da 0x320c65640c3849a)))) (q (q (q (w 0x30e12680c31986 0x30c0b7816d0e09 0x1a405e824d1986 0xca4131406180c2) (w 0x28c422406985ce 0x28e01d8841107e 0x140a05ec4af1131 0x15742d540c3895e)) (q (w 0xfe45ba800a8243 0x6562908924826b 0xea102c1930155 0x6402742638fc6) (w 0x9fe3078a16809f 0xaca14ac0131455 0xbc433f42b38c1a 0xbb61ad880a85cf))) (q (q (w 0x250a047c609011d 0x182c1aa42ef8c1a 0xd561cc8a368653 0x2de21afc35b1515) (w 0xd6c63f439986ba 0x1186306880887cf 0x2aa2083c35d020d 0x55c331417982f2)) (q (w 0xc1628b830486bb 0x111226ec60f0c4d 0x15f407344458c0e 0x1606307858081cf) (w 0x1bba170c35305c1 0x55c05445a18c22 0x175e0f488c68153 0x76a249c60f0925)))))) (q (q (q (q (q (w 0x3c1f941db8bc6 0xcdc01d834087e7 0x182e01a86f88683 0x2582047c5d1011d) (w 0xec1d8460f8c0e 0x184617586a48763 0xa32313c60d1675 0xec4b1428d86c6)) (q (w 0xebe08483ae86c7 0xbb2331c08d0359 0x301c1c7800714ba 0x1042336c19f17da) (w 0x190a33fc8d50da2 0x2b3206fcd7301be 0xd244a28417011a 0x6b437080df05ce))) (q (q (w 0x182444a8123137e 0x37e03083f90062 0x32140cd80ad013d 0x2f540cc86e50446) (w 0x9346558705128a 0x224428880df013f 0xfe401889bf0c12 0xe5a06fc89b00c2)) (q (w 0x31720cdc6cb087a 0x2341e1840509fa 0x27c0d6419b8336 0x37c3048d690336) (w 0x26fc0f085110a3e 0x1841fc8031133a 0x27e64184968063 0xc4178817302da)))) (q (q (q (w 0xbc436b40df8a4a 0xc20cdc16f0062 0x184432142e78df6 0x6b4462821289fb) (w 0x19c4173817b031e 0xfe466e8c190d96 0x149427e816f00c2 0x323a352c0310c1a)) (q (w 0x1a940a485b319f2 0xbc403084fd02de 0x1494244860d0062 0x63c0d640df81be) (w 0x63e0bd8cfd0426 0x2fd46c18cfd056d 0x16ce01882f10ba2 0x16cc3068d991125))) (q (q (w 0x135c36986028d4b 0xc41788149152e 0x1b1608b830c89af 0x135c4a38cd3199a) (w 0x2c6c19586110aae 0x1a940b785c916fa 0xc4178806107f2 0x18a206fc0df0912)) (q (w 0x6b41138c8702f6 0x5cc1978c830696 0x37e01882f101be 0x14b4295837d1801) (w 0x7941378277007e 0x63c44c81610b22 0xadc449803302f6 0x69c6cc8d130572))))) (q (q (q (q (w 0xc5418b864304ce 0x2d9c655831b065e 0xbc42e88bf500c2 0x63e30688510062) (w 0xade018819b09f9 0x2614403824b0295 0x16cc44a85c91266 0xc417882b71b32)) (q (w 0x24cc44a42b7844e 0x89c15b8c83035a 0x259c3a2896d031e 0x4f432386490c96) (w 0x183401882f110fe 0x198a06fc12f01be 0xc417880611906 0x63e0c685b2825f))) (q (q (w 0x1dbc15bc24b1956 0x184046807d100e 0x37e06f860d025e 0x320c0c681111aa5) (w 0x1841fc807f035a 0x6b2088c03105e2 0x1ddc058808d056e 0x2c601880610222)) (q (w 0xc41788c83031d 0x225c6328d688223 0x2c401885d100c2 0x8fc55240b181be) (w 0x33344a340df844e 0x4be01882f10b92 0xf6c021862f00c5 0x18d436480a5080a)))) (q (q (q (w 0x19bc021c0e901c6 0xcb406f81ad0bf6 0x89c0da85b303c6 0x33743c8834b00fa) (w 0x4bc0a283310ede 0x213c3ee87b3028e 0xbc403083f90c1a 0x18e0bd80b10062)) (q (w 0x6b4337804315fd 0x16cc0f1832d01be 0xcc41a58227036a 0x225c211807d025e) (w 0x5140a3879b0eee 0x18c3de88610fde 0xc4178806102f6 0x189c3de40438162))) (q (q (w 0x2c6c03484a70f66 0x2c4178806105ce 0x1842031c0310086 0xfe40b78b1b0d8a) (w 0xc417882bb00c2 0x10c031811100d3 0x184404f85b28087 0x18e01882f10336)) (q (w 0x320c0cc80690b65 0x10c09581ac80d3 0x186655811100c2 0x66c01882f100d1) (w 0x10c14c806100c6 0xfe40918ace8087 0x18e076879680c3 0xc601880190085)))))))) (q (q (q (q (q (q (q (w 0x224c44c85c30aa5 0x186030876e8087 0x5a2034c9e30c01 0x2f1a04fc10d0216) (w 0x1e42052cbbb037e 0x2e22058c8210a5e 0x14409640df96ea 0x21bc030889480a3)) (q (w 0x226c46f83ec80c3 0x2302085c9bf112e 0x44641588430596 0x21ba096c4ef0725) (w 0x189c460412f8d86 0x1dbc66e8ace82d3 0x22541e1886f112e 0x23443c418d90de))) (q (q (w 0x12c0288136831f 0x1463f483048097 0xd0a0cdc2490aa9 0x1adc0b2897705b2) (w 0x1c2214cc20d0d66 0x2d9215bc3830d56 0x102173c47d11a6 0x20d201cc0390062)) (q (w 0x482178c8430842 0x1d8c30141218492 0x20a44ff88bc865b 0xc8441a43319082) (w 0x1c0450543938f5e 0x1894323896717a6 0x8c42cc43db8c92 0x1cc268832687db)))) (q (q (q (w 0x6ac32982250d36 0x7240e781ad02f6 0x336c5e982b10512 0x259c31283150632) (w 0x1ed409d86470c92 0x1efc13a87bb0f42 0x11f65408528880b 0x5a643e81691135)) (q (w 0x32ba26bc321153d 0x13f647c88fb09de 0x9ca2a9c3a10d6d 0xf7c2b5427381ea) (w 0x6ac29543df87aa 0xfc453045558366 0x27e402a4591929e 0x3124414405586e6))) (q (q (w 0x17ee25788fa8b67 0x682300c03b1591 0x18a650a894f036a 0x138a317c2f71925) (w 0x290a1b4c45506d2 0x25601887cd012a 0xdc01ac03516d5 0x25601887cd012a)) (q (w 0xbdc2f785cb092d 0x12bc3c3884705e6 0x20e447d84a70962 0x20cc41e803b13f2) (w 0x6b2179c4170062 0xec33942df85be 0x172e03d8b6b0062 0x26d405582f30775))))) (q (q (q (q (w 0x172c0bd819d0326 0x1d9c01d820703a6 0x1f3416f80311082 0xc441b80950062) (w 0xb7e0408a58812b 0xbce4458a510f39 0x14544548cf71101 0x1a43a843bb8a36)) (q (w 0x172e03d877680d3 0x26c0cb800713d9 0x17bc24283728137 0x103c2698127076a) (w 0x41400680ab06b2 0x674017809b05ee 0x18bc01480370326 0x260c1188a228053))) (q (q (w 0xc401d85d91586 0x49e15f802f835a 0x1adc56482df122d 0xbbc3c9877f0f12) (w 0x12a425685f50962 0x20520c9c62d0cb2 0xc401d88fb082e 0xec19c81931996)) (q (w 0x2404a801b0062 0x26c0d68039000e 0x99451141938052 0x25401789eb0326) (w 0xa401c80070012 0x26c0d685d91306 0x2404a81270062 0x26c0148039000e)))) (q (q (q (w 0x49e2888a9c805f 0x2daa016c02d13d1 0x2409382f50156 0xaea055c02d0136) (w 0x49c01680ab040a 0xafc060402d8136 0x22444e08cc30a0e 0x20342538b75107a)) (q (w 0x105c018803b001a 0x1dba055c02d086e 0xc406640c1800a 0x12c4002875a819b) (w 0xec06080cd0a0e 0xb421f84170062 0xe40038009012a 0x2ac014809b035a))) (q (q (w 0xfe425380988183 0x16742f640cd8062 0xc6c58f81030c06 0x2fac1f488e30f66) (w 0xafc06688fb0876 0xa464881ad0182 0x105c05580950136 0x340048007005a)) (q (w 0xd92006c0310076 0x340178029821a 0x1d9c4978842801b 0x8c4230402d9072) (w 0xec3048d68805f 0x19c68a805c812b 0x1760498a2f079a 0x19e11881290f91)))))) (q (q (q (q (q (w 0x24e29a81c30ac5 0x1012055c10505c5 0x2102060c77d01d6 0x2852066c7750476) (w 0xcea093ccfd02c6 0xe3c5cc8bed0b46 0x2c1c019828a82c7 0xdca019cbed033e)) (q (w 0x2ff4336419386b2 0xe3c5fe8192833b 0x30dc00480348327 0x306a01ac511061a) (w 0x33ac3f5419f8d82 0x21ba0adc15702b6 0x882102c8950e96 0xa540258137009a))) (q (q (w 0x1bcc282404b801e 0xc360a4879c85bf 0x3ac5c982d112dd 0xcee131889885a3) (w 0xc32166c2cd0f7d 0xcec018882d0a5e 0xc344f78778861b 0x142186c33b1026)) (q (w 0x7ac23983a70832 0x23dc4eb88fb051e 0x1fcc572878b1586 0x211416e803b10ca) (w 0x60a028c79d0982 0x14ba1b2cabd13e2 0xed63ce830d0076 0x154450c8b7d0f89)))) (q (q (q (w 0x1d4c3a18a651186 0x144432c8a750d52 0xfa618688450076 0xd9655e8a1f06c9) (w 0x1bac51781dd07e5 0x5cc1758cdf0576 0x3404c81a306ca 0x1a8453288c3157a)) (q (w 0xfa43a9862d0e86 0x211401d88ab087e 0x1ada0d1c3f9061a 0x13ac276842d03aa) (w 0x23e447d82d905a6 0x68c45f8d2104ca 0x204c45488650fe6 0x68e18688450076))) (q (q (w 0x1a84177831f0531 0x3484132862d05a6 0x22a443287f30462 0xc34422803b1026) (w 0xd9626084bf0972 0x230c1b28099117d 0x68c2538c810982 0x20b4186879d07f2)) (q (w 0x129c2474099876a 0x1d3c47d85c709d2 0xc6c4a2841705ca 0xd0c64c87c5044e) (w 0x22ac15f82eb05ea 0x18b4350884510ce 0x125a0d1c30d0076 0x230c0d187c50fae))))) (q (q (q (q (w 0x21ec186858700a2 0xfa61da882d0132 0x222c2a782091971 0x15cc06f870b03ea) (w 0x22d42d680e70cae 0xb9427484eb083a 0x171c47c88fb14ea 0x17b425385111176)) (q (w 0x22a4432855d0c32 0x1d4c3a288671156 0xec491895912d2 0x8b411388c30b0e) (w 0x37e18688451026 0xa0428685091175 0x1fcc18d80df07d2 0x230c0d186050e2e))) (q (q (w 0x25644b4858700a2 0x26443d803b1246 0x8a411383b5105a 0xc344228813045a) (w 0x23ec2758b3880a3 0x2a9c31088fd11f2 0x8b4028833f05a6 0x22a443287f30452)) (q (w 0x25644b4862d0d42 0x21143ce88131246 0xc3401d809910f6 0xc3418f884480a3) (w 0x13ac20e86b681bf 0x25a447e88f911f6 0x238a073c92312b2 0x2114409822901be)))) (q (q (q (w 0xd0a06fc30d0076 0x1fcc31082d300a2 0x22a4073862d0d42 0x21ec01d80df10ca) (w 0xc34422879d0132 0x8b416c8ac280a3 0x189c64083648347 0x21ec0d18051117e)) (q (w 0x1e7401d88130132 0x29a028c30d108a 0x23ec08c88fd07ca 0x26649186350e9e) (w 0x23f435984eb11f1 0x59404c8429085e 0x1416980df0c42 0xec45488650fe6))) (q (q (w 0xc344228779045e 0x266028879d1026 0x26416c80050ef1 0x2114409879d00a2) (w 0x1644c830d0076 0x336c0d582a90ac9 0x204c45488bb093a 0xc7c186803b1592)) (q (w 0x994144875112ce 0x211401d82311a42 0x2b22028c813061a 0x26649186e70506) (w 0xef4272892b0009 0xec49186e70822 0x14445f843f061a 0xec491898315a2))))))) (q (q (q (q (q (q (w 0x248c4c1844d061a 0x16186803b1026 0xc3401d89ef1025 0x247a002c0050ef2) (w 0x1fcc29f82cb110a 0x18b43a088451152 0xce444240518076 0x1e72053c8a90fe6)) (q (w 0xb2c16e882d020a 0x186c0d8846e81bf 0x2b943a181eb063a 0x22a43f98753123e) (w 0x41639b88450076 0x180a08cc2fd0541 0x10ec4fc8b1f0b9a 0x19d405c813a8357))) (q (q (w 0x20b45be88c30652 0x462104c7791152 0x230c3ce85c901ae 0x82208cc2cb0592) (w 0x1f1408c824f0b3e 0x93442282490486 0x176a104c267000a 0x16ec2e488c3017a)) (q (w 0x35c67a82a11116 0x2c7c30140bd8a7a 0xb7446185c90ab6 0x219c45580bd0f3a) (w 0x2f608c882d057e 0x16940d58abb10f5 0x26bc5618209017a 0x21143bc87c5063e)))) (q (q (q (w 0x93412782430492 0x1443388ab044e 0x196435489231306 0x99c3a987430636) (w 0xa9c3fa40bd850a 0x4ec15f826701c2 0x466491898301af 0x22d41f387611115)) (q (w 0x40c2f181db009e 0x4642ee88c30aa2 0x105c45d86030b76 0x2c8c2d4853d163e) (w 0x1b2443388ab0b4e 0x6ae3a987431246 0x36431088fd0f39 0x1de409b8507046e))) (q (q (w 0x10fc14a804d1132 0x88420881df082e 0xf0443d8ad10cfe 0x21943f985fd03ea) (w 0x1443388ab1152 0xef445d857f0ae6 0x15bc49189591306 0x26bc0d585731176)) (q (w 0xc6c14280bd063e 0x181438b8a7f153e 0x6ac06b8ac28357 0x35e53f89231306) (w 0x19ac0d285250a1d 0x15cc2bf8cb10ada 0x22620d5c8bb000a 0x180c20b84e90e9e))))) (q (q (q (q (w 0x1cdc33c81ab0b52 0x14f42ee846f0b76 0x1c5c3a9874303c2 0x6446180310c0a) (w 0x144c78c3b057e 0xa1405e80d7108a 0x2f654f8a7f0636 0x2f206bc16d0375)) (q (w 0x46456140bd8676 0x466422803b14fe 0x15240b241bb844e 0x37462d86b31186) (w 0x166429e83a90ae6 0x18ac274846d0b36 0x23ec3a7872705de 0x98c219862d0cb2))) (q (q (w 0x22a443287f31132 0x309411380bd117e 0x8fc3e28281066e 0x6ee00281bb048a) (w 0x1efa0edcce10b35 0x21943f98145025a 0x1e72104c8991152 0xc441682090a5e)) (q (w 0x219426084da8413 0x6e40a642299152 0x3454179838703be 0x23ec3bc84170826) (w 0x18b43768899125e 0x260c56882210446 0xa620dcc0051246 0x320425c84bf1a36)))) (q (q (q (w 0x22a443287f30372 0x18b435088451132 0x22641148113117e 0xae2089c8bf116a) (w 0x14dc0d241b985ee 0x222c267828b178a 0x3840dc882d124e 0x8a656888ab0276)) (q (w 0x29c33a82db1585 0x8a44618ce100a2 0x44c3ce813b0172 0x99c4c18ad10446) (w 0x248c18f831d0e86 0x22a454f875314fe 0x2f445f88b50376 0xcec1048845000a))) (q (q (w 0x260c19d892280a3 0xc0c5c9879c8227 0x8a601d82098696 0x8260dd831b0411) (w 0x8e407b808304d1 0xc7c2708ac9027a 0x1fcc1148209108a 0x22fc0dd88a910ca)) (q (w 0xc6c028887b017a 0xec57781b88413 0x8e433a42298062 0x22a4564811901c6) (w 0x211401d80bd117e 0x8a43ce882d0062 0x20b40188845063e 0x44c13382850412)))))) (q (q (q (q (q (w 0x44c19d8a9e8227 0x44c19d8a7e8227 0x230c3038a7e8227 0x46605e88bf0226) (w 0x29c0ed84211131 0x18b414287430e4e 0x230c6708a9f0ea6 0x44c08c88bf10f6)) (q (w 0x211401d80bd00a2 0x115c0798138817b 0xc40cc80bc8227 0x249c039882d0446) (w 0x2f60dd8005027a 0x302208cc48d080d 0x144228c25049a 0x189c21081188273))) (q (q (w 0x28642a881068233 0x76e149897e8377 0x20c04480990c3d 0x181436383c31886) (w 0x18143638c410aa6 0x105402d8a428413 0x1460b82208453 0x38425a422d84c6)) (q (w 0x72403980bd00a2 0x22ac11689191592 0x21ec13189231306 0x22a443287f30412) (w 0x1d3c27688fb08da 0x23f2028c8bb04c6 0xc3c49c40bd9332 0x222c246864e8413)))) (q (q (q (w 0x5ec296837505da 0x129c13187530e8a 0xaec01b808e845b 0xafc08484a317c2) (w 0x1448f8ac3105a 0x222c0288227094e 0x23ec260879d095e 0x34d43df403784c6)) (q (w 0x1e7401b8845028a 0x98c47d88c30982 0x166c17d8a40806f 0x8fc12288bf0f8a) (w 0x18b43938005049a 0x89c13188fb094e 0x1f12117c03700a2 0x14f40df859b0cf6))) (q (q (w 0x89c0028b1b0be6 0x8bc4228ac3057e 0x129c0288227006e 0x98c316872711f6) (w 0x24bc02a88be806f 0x180c3bc8d9b0b8e 0x4dc0fd820300d6 0x9f406380bf136e)) (q (w 0x14643388ab02e6 0x180c2cf804b02c1 0x2df4308829704f6 0xae402887c50b92) (w 0x10c44338be105c6 0x18b43768aef000a 0x2b0c15f831b006e 0x238c4d788f909d2))))) (q (q (q (q (w 0x329c4f6404b84c6 0x23cc4458955172e 0x1cc43d841306ea 0x31bc3ce84d109c2) (w 0x21943f9804b105a 0xdc20b80051152 0x12e1318ac3057e 0x2ac0478aef17c1)) (q (w 0x247c16e882d0f3a 0xafc002804b1186 0x222a025c2631586 0x13ec3c584af0212) (w 0x98c5774051806e 0xffc1e889da80ab 0xdd411689b700e6 0x14b400780c7017e))) (q (q (w 0x14f43e2817b1282 0x17bc2188c870572 0x1d4c3a28d7f0be6 0x129c01b841704c6) (w 0x1ae0028be1116a 0x230c3c580ab011d 0x1402a8be100d6 0x12c27d8ac3057e)) (q (w 0x98c47189af006e 0x21ec6aa841080ab 0x20b426884e100e6 0x22a443287f300aa) (w 0x98c20b8751132e 0x12e01b804b09f6 0x294c15d8197011d 0x16841d3830480ab)))) (q (q (q (w 0x664345863d0bc2 0xcdc171808f0a4a 0x2ae2d588be80d7 0x1442f085a10a7a) (w 0xcfc0f5831d00d6 0x1d4c3a180050fe6 0x105c131862d0d42 0x1460258227006e)) (q (w 0x294c02a80df011d 0x89c0028051057e 0x29a028c8c30096 0x8240d540558b26) (w 0x16ac29c80d702f6 0x19e402a88bf0b52 0x1d0c0028105063a 0x181438b87530c4a))) (q (q (w 0xcfc1138337082e 0x18b4350882d0596 0x12c01b826300a2 0xfec20640519186) (w 0x1561de841706ea 0xe9425b828f11fd 0xcfc4eb85dd03d6 0x18b435087530e86)) (q (w 0x21ec5e1877880d7 0x14e445f84210866 0x1de2053c417000a 0x1084219887b19ae) (w 0x222a05fc417000a 0x35fc43d8b7506f6 0x15fc2be87051352 0xdd405f88bf0b52))))))))) (q (q (q (q (q (q (q (q (w 0x5ec0cc88b50a5a 0x1443388ab014e 0x105c13187530e8a 0x5ec29c40a7806e) (w 0x7242b780550a5a 0x15cc45d88b50536 0x1409085a914c2 0x181438b87530e8a)) (q (w 0x29c01b841704c6 0x15bc45d4055844e 0x88420881c9077a 0x163c43d8779012e) (w 0x15445f84210866 0x98c3028717000a 0x1561138037082e 0x15429e85930155))) (q (q (w 0x89c01b841700a2 0x51c166404b8096 0x1de404b8411077a 0x22fc210843310f6) (w 0x1d444cb80050032 0x211401b841704c6 0x13044eb40518096 0xd2c17c82bf0f3a)) (q (w 0x142bf87c50656 0x16a402888c304c6 0x211409c85ab0a7a 0x22fc01b84170096) (w 0x15601b887b0842 0x1cc0a489490f39 0x22fc2d580551916 0x1443d8d9b0842)))) (q (q (q (w 0x105c13189231306 0x2114018882d0272 0x23ca02ac0370096 0x22d41c7888b095e) (w 0x1cfc2d588bf1366 0x88c209817b06ea 0x1d4c3a28005012e 0x20b409c841704c6)) (q (w 0x230c02588450062 0x14602a803700a2 0x29e1118ca70825 0x1401885ab15a2) (w 0x1443bc8433117e 0x12c422813900aa 0x248c4c18037082e 0x29c2d5400584c6))) (q (q (w 0x12e19b8600806f 0x2b92002c0051131 0x14619b803b0baa 0x24c536840b0b51) (w 0x101a02aca530332 0x20d430286c715be 0x66401d809300aa 0x14440398a6d06ea)) (q (w 0x15601887fd14a6 0x210441a83c30811 0xc43fe8a6d06ea 0x2fb409f8836814f) (w 0x181421e86c7014e 0x15417b87870cb2 0x144403981990076 0x32c401887fd14a6))))) (q (q (q (q (w 0xc43fe81990432 0x66408b891280ab 0x129c48940a794da 0x29c5f6883714f6) (w 0x144453683750076 0x38401887fd0332 0x10445068834814f 0x158c12785a30ece)) (q (w 0x16c5b580e1014e 0x88c4f68d5f001e 0x20f401d81ed00aa 0x1ff428889510332) (w 0xec32740558062 0x29e07080730062 0x269a055c19f0849 0xc43fe8055014e))) (q (q (w 0x2fb43448836814f 0xbdc3c380ab106a 0x90442180930ece 0x25fc1498c330336) (w 0x1cc11380a717c2 0x1544d3821f014a 0x2544536853d06ea 0x66441e803b0a22)) (q (w 0x16e202ac0310ffa 0x184c357827108a6 0x15ec286871d0e3e 0x840f781b10b1a) (w 0x8544da83a3008e 0x240432c8671194a 0xf643a889e30c0a 0x3102049c50b00f2)))) (q (q (q (w 0x23d447640a5860e 0x13b43ed40a780fa 0x8c440f40ab89d6 0x1e7c00c879a817f) (w 0x2072063c6090c1a 0x208206fc76500fa 0x1e42082c82b0c1a 0x48c0a040c7818e)) (q (w 0x1dbc44b886f118a 0x4860d68667112a 0x4e63c880ef19cd 0x25644a860d0129) (w 0x1f9431f413f83a6 0x31e063803a8283 0x58648d88dd1ac1 0x1ae409e419793be))) (q (q (w 0x67e63b84a08337 0x5cc0b683951ae5 0x66a0d5c0190062 0xc44d0800504ea) (w 0x27403d803b0032 0x27601d8019027e 0x66e07583db0275 0x26840028149018e)) (q (w 0x6404e825d0062 0xcac386409d8076 0x7820f7c03b065e 0xec12c834b0386) (w 0x354c30686428387 0x1dcc119878283f7 0xec01882150422 0x172a101c09d027e)))))) (q (q (q (q (q (w 0x82603d876f0c1a 0xec128825703f5 0xafc2dd81968423 0xd442c4873100be) (w 0x145c38985710ada 0x246c28581610cd2 0x1834459405f8ba2 0x2dfc29a41619126)) (q (w 0x8663068878832f 0x31a116c3490075 0x1f0c02089851726 0x1411685ef094e) (w 0x862116c03b0062 0xcc33381211882 0x14440028b190082 0x16ec01d80310c72))) (q (q (w 0xdd411685c90422 0x273c107817b0a76 0x25b436389830db2 0xc6434986950d22) (w 0x17c0b081970ab2 0x89c09f803104ea 0x81c04e8511000a 0x66c01d40338076)) (q (w 0xc0c06380050243 0xec019834b0076 0x2740824033812a 0xcc0cdc03b0062) (w 0x218c30688508067 0x39403b8c008423 0x16d411582c3003a 0x83c5fd82b1042a)))) (q (q (q (w 0x14d42f6817b0b76 0x69c13a813f0ab2 0x113a03bc03b0602 0x15c42b6822b0586) (w 0x584285805f0e62 0x2294430877700ee 0x174404e813f0fde 0x582072c1a7012a)) (q (w 0x23143b7805f00ee 0x4fc10380e50c1a 0x80a02fc095013a 0x10203bc09d0412) (w 0x129c267853317e6 0x31c03b8a950ab2 0x1b6431289cf00be 0x1a54348896d0e2e))) (q (q (w 0x7ec13a83130d26 0x4fc01880050a22 0xcac197831b013a 0x17e0cd803b0066) (w 0x260c5c98149018d 0x1413a83130d2a 0xec019831b027e 0x2744df805f0336)) (q (w 0xc8c13783148067 0x1de17d81fa80bf 0x1da04ec25d0305 0x31a03bc03b0602) (w 0xc44d082f90242 0x26fc072c24d000a 0x4fe01d8033035a 0xeb46d084470c05))))) (q (q (q (q (w 0x524092891d0082 0x9d409f830b023e 0x2c8c0e18561000a 0xc44d085a70b52) (w 0x26fc126898f057e 0x4fe01d8033035a 0x4fc2bf80e50e19 0x26fc01981ad0076)) (q (w 0x236a072c9bf0386 0xdd40c686670c1a 0x89429d863700e6 0x1e940e4817b0082) (w 0x16141f583190562 0x259c31286d50e8e 0x2c7c32386490c06 0x31c0a580eb1726))) (q (q (w 0x5dc12582110a22 0x17b41db855f094e 0x9d409880770b92 0x6b411f8d0103f6) (w 0x6408280050066 0x4fe01d803101ca 0x52e07d8b73124d 0x129c09f84cf0082)) (q (w 0x140fd81050262 0x6b46808031047e 0xec07280190066 0x6409081048263) (w 0x31c002803b0062 0x4c4072834b0606 0xec1a380c78076 0x7bc06b81e081cb)))) (q (q (q (w 0x31c01981ad137e 0x17b2090c0e50076 0x273c2da85bb01ae 0x58428582750d22) (w 0x282c04a85110322 0xcc0d6831b000a 0x48400c81fb00ee 0xec063832b065e)) (q (w 0x64082403381ca 0xcc01d80311342 0x4aa01dc64f0067 0xcc19e40778066) (w 0x31e019872a812b 0x2da2072c39b1085 0xcc1a141058a22 0x4ae01985068243))) (q (q (w 0x1782098c0330a05 0xcc2ee413f8066 0x636019859882c3 0x165a0cdc0330b29) (w 0xcc28241a78066 0x7be019833e8387 0x23aa0fdc0330b35 0xcc47c42038066)) (q (w 0x83e0198a708413 0x18b2108c0330eb1 0xcc47b42198066 0x8b601985de8457) (w 0x1d4a117c0330cb1 0xcc3a842338066 0x8fe0198922846f 0x29fa122c0330c09))))))) (q (q (q (q (q (q (w 0xcc564424b8066 0x95e019875684a3 0x297a05bc033016d 0xcc47d42598066) (w 0x9c6019890284c7 0x1d3a13dc0331705 0xcc347427d8066 0xa2e01984488507)) (q (w 0x34d2149c03311c5 0xcc0e342958066 0xa5e01989b4838f 0x2dba14cc0330fa5) (w 0xcc68d42a18066 0xae60198a9e8553 0x35d2161c0331009 0xcc6a642cd8066))) (q (q (w 0xbbe0198b4a85db 0x2179c03313ad 0xcc00b40018066 0xbe6019878e802f) (w 0x25a2182c03314ad 0xcc5d443078066 0xc560198ac2861b 0x121a191c0330fa1)) (q (w 0xcc1d5432b8066 0xcf6019852e8677 0x1002094c0330251 0xcc48c433f8066) (w 0x1e601980788687 0x4b20fac03303e9 0xcc061412d8066 0x28601980a08187)))) (q (q (q (w 0x572021c0330085 0xcc330415d8066 0xd2601984fc868f 0x2b921b2c03309ad) (w 0xcc69d43878066 0x2c601980b0871f 0x68a198c0330661 0xcc56041a38066)) (q (w 0x8160198204872b 0xb7a1cdc0331a41 0xcc03342df8066 0x1a6019806880cf) (w 0xfb2073c03301cd 0xcc04c43ab8066 0xed601989f28133 0x17ea035c03300d5))) (q (q (w 0xcc04943db8066 0xce01980a48127 0x5942a681e91235 0xf8c1d486b30e1e) (w 0x271c4b683ab03f6 0x8c445688690fee 0xc440f28340814b 0xb04153861b063e)) (q (w 0x7a631586a9058e 0x1cc1ff81c110ed 0x84c0d380c70ace 0x25b44e38231092a) (w 0x67a109c375048a 0x26143188109099e 0x8ec18a410985ee 0xc461908386833f))))) (q (q (q (q (w 0xcaa1a0c6250465 0x13bc44d43e58392 0xd061a08bfa87cf 0x20721f4c05712ad) (w 0xfce51683ed83ea 0x88c40e8747172d 0x5bc1f981a503ea 0x69641480070ae6)) (q (w 0x10418684ef1041 0xd20d2c7a7034a 0x142c69540358332 0x21d443b83f3848a) (w 0x7242b981f487f7 0xffe2b981c907f6 0xbfa0e6c1cd06bd 0x292c12f81951afe))) (q (q (w 0x148400885f70bde 0x84217fc03903ee 0x12cc25580f316aa 0x4425382ff117a) (w 0x228401c825708aa 0x4611f86d90fd6 0x194108c0e104a1 0x77c003800f0022)) (q (w 0x15cc1fd83ff1162 0x33ea008c1f70392 0x12640ca859f1226 0x29b40f6822316d6) (w 0x3c288819912a2 0x95e0fb81dd00a6 0x95c17fc3e51051 0xd417f435f8022)))) (q (q (q (w 0x7dc0ee801106be 0x69201ac1f703be 0xafc14e83e90682 0x14c1e781c9131e) (w 0x17f42ff81f703ba 0xbfc0fa883485ff 0x15cc290817b14d2 0x3c00980350392)) (q (w 0x774103801100aa 0x167c29a42ff83ee 0x36c09b435f9962 0x20746a5834081b7) (w 0x7242b982ff03ea 0xd7c0cc817b006a 0x440fb81dd0a22 0x2a845ba810685ff))) (q (q (w 0x85c17f855114c2 0x1444290857d06be 0x7dc0ee80130022 0xd2403042ff8bee) (w 0xfa405983498cce 0x97c14e84a70772 0x1c29085ed0bd6 0x17dc2ff8053009a)) (q (w 0x442888191032a 0x17f40fb81dd042e 0xd7e17f8c9d07e2 0x20744b587291041) (w 0x1294267810e8773 0x1c1af8ca71656 0xbfc64e836d08c6 0x7740088199001e)))))) (q (q (q (q (q (w 0x3ec158410f83ee 0x1a141f6835f84ea 0x6640878039045e 0x440e4857302f6) (w 0x43e0fb81dd006a 0xf3e253826300c1 0x312a1dcc32b0771 0x95c1dc84a716be)) (q (w 0x6540878535186e 0x14440e485730322 0x77400380110a4a 0x32741b6846303ee) (w 0x2fea087c00f05fe 0x6560fa881d023a 0xd2c15f8bfb07d9 0x6561178685032a))) (q (q (w 0x348c0bd8199042e 0x7242b982ff021e 0x14c01a80110a22 0x43e2ff81f703ba) (w 0x14841a588e50329 0x17fc01a81c90ae6 0x14d410b817b12a2 0x7dc0ee80110a22)) (q (w 0xfc4261834884af 0xe640158b750afa 0x6542f5825f094e 0x7242b9829d07d2) (w 0x17dc2fe8053006a 0x29a40bd8bbb0a66 0x95c00780130a42 0x444a88535042e)))) (q (q (q (w 0x7dc0ee85ff0a22 0x65212bc10f0a7a 0x5ec10b82570bda 0x43c29e89510a6a) (w 0x15cc0ee85ff0bee 0x4428881f70392 0x460fb81df006a 0x33a201ac4a30071)) (q (w 0x44002410f8896 0xbbc05b81c28023 0x226c42387c109de 0x1f0a05bc8ad0fee) (w 0x13bc25780c31302 0x208419081008187 0x30e06184831072 0x12bc49c872d0f85))) (q (q (w 0x1e9c3d987a904ea 0x2de22a80b70186 0x1f0c0d28d310db5 0x13c66c84a7057e) (w 0x29a401c80db016e 0xfe40e48a2d0332 0x17dc2fe85ff000a 0x19fc0268057001e)) (q (w 0xdd420b80130a42 0x7846598053082a 0x1d1c642817b0b3a 0x7740ef80111a2a) (w 0xd943d9400f83ee 0x1eec13887b8816f 0x2de1d880b7052a 0x1304061c1410235))))) (q (q (q (q (w 0x20a444a8799055e 0x30c1574101917a 0x9c4413879711c2 0x128406980e10202) (w 0x33c240847b01b2 0x2dc06d81370e0a 0x5ec0078615026a 0x1d1c1ba81e1190a)) (q (w 0x105433f84170b3a 0x15c02680531a2a 0x77465980070026 0x17fc2fe857d03be) (w 0x7dc0e48521000a 0xfc40b3400f8022 0x7dc008800f193a 0x4610c8726801f))) (q (q (w 0x4e44d8d430f81 0xd2026c53f1949 0x1b8c0d3403586ea 0x6fc06b4053831a) (w 0x9644bb83c480af 0x5bc30840b78242 0x1f0c36c823e8187 0x129c288853b06ea)) (q (w 0x157a067c039000a 0x16ca02bc3b700ae 0x321c13d806904ea 0x1422a85bb0b92) (w 0x31c03989d881af 0x30842d940d9944a 0x1422a823f0db2 0x2fc206dc039094e)))) (q (q (q (w 0x318c0e385770792 0x1cd413b826f194a 0x16e4414882b104e 0x1d1422a80db1aae) (w 0x1b6442582450e2e 0x273c1dd84a7047e 0x321c00280390466 0x15c2af81ad02de)) (q (w 0x35c2f6853d076e 0x1e5a067c039019e 0x3bc5fd8527024a 0x273c31282bf1aae) (w 0x1b6424887c30466 0x129c0028455047e 0x11cc35640d78072 0x9dc2718d5d168a))) (q (q (w 0x16cc1ce837904f6 0x1b9c41487c7104e 0x91438b8233139e 0x115424887c3004a) (w 0x35c002823f0db2 0x129c11f86d91096 0xe411989cf0776 0x142c528879881af)) (q (w 0xaf413385b900c6 0x1422a849101c2 0x1b644e780d705ee 0x129c11f82331306) (w 0x33c63085350072 0x10b469e40638a22 0x96406bc4eb019f 0x1aa462b8c6f04c6)))))))) (q (q (q (q (q (q (w 0x13a410440db845e 0x1aa406a40ef8c06 0x160c6354101845e 0x6b405f88208237) (w 0x2fe44a8c3b05ea 0x18444108275016d 0x40408d80bf0c86 0x223c2e1879106e6)) (q (w 0x214444888970fba 0x273c15f85d1000a 0x8bc33886a90466 0x35c445c40b7866e) (w 0x15cc65881ad0736 0x89c18d84e90c06 0xc541c382090e2e 0x129c00280b7048a))) (q (q (w 0x179c15f84c70996 0x35a05bc063099e 0xe1c1318209063a 0x21644598893062a) (w 0x129c05b87e7113a 0x46c3d340b7857e 0x46c68b40bf9562 0xdcc05f80c101d6)) (q (w 0x9440708541131a 0x2c410484ef017f 0x35e018830105f6 0xaf408d80c31451) (w 0xdcc07087a9102e 0x20e4128812d067a 0x20c43e587871066 0x129c06b883d1076)))) (q (q (q (w 0x2dc2f384c70996 0x28a05bc063099e 0x205a06bc81704ea 0x82405841019ac2) (w 0x172413d8c8709be 0x209a09bc0050b76 0x21643cb88b301b6 0x36a0a0c7e7113a)) (q (w 0x1e843d387b50f56 0x36e27789210efa 0x13c20b3c0c3190d 0x5be13a85b5067a) (w 0x189c216858b08f9 0x16cc41581370ad6 0x5040b788291046 0x8241ee84eb01ae))) (q (q (w 0x129c2dd80b104c6 0x1d1403184cf0912 0x91438b8233139e 0x35e00280b702ce) (w 0x40641f81011081 0x22e429582130a59 0x1d140028d61030a 0x50444941378466)) (q (w 0xdd406c8d1e8283 0x5465286270462 0x4dc414882b1042 0x15c0d681010282) (w 0x19c406b85ed0a7a 0x129c119822f0e8a 0x17445fa84c7099e 0x1405b816700c6))))) (q (q (q (q (w 0x1d940a387a6802b 0x98c104843309de 0x1d6a02bc82b1042 0x1e6a06bc147067a) (w 0x30406b892f067a 0x8fc4ac820909de 0x129c02b80b10183 0x133c05b8167002a)) (q (w 0x189c40e401580c6 0x2c406080579056 0x8940ff80b2816f 0x2fc19580730392) (w 0x13bc06d806d0686 0x82420b82f112fa 0x2c402b800504c6 0x45c1b982bb016e))) (q (q (w 0x156463085e30056 0x14d429d8bed0a3e 0x133c26380151362 0x144425380630996) (w 0x15e13a838e802b 0x1e9c25384ef0411 0x2ce1b38d9280c7 0x208205bc6271055)) (q (w 0x11c5c7406380c6 0x2ac309813d017f 0x3e43e48209073e 0x1b9c4c1897101e6) (w 0x2b1418a40c1847e 0x1442ea86b7063e 0x30b2028c5bd0b7e 0x208413184170c4e)))) (q (q (q (w 0x264c05340d7894e 0x15441a640d98c8a 0x110c5c340db8a7a 0x4de16581ee822f) (w 0xedc1d989f70c05 0x28142bf8c6b066a 0x156c08b414182e6 0x15a208bc57f03e6)) (q (w 0x216c285823304ea 0x59e2c386e910be 0x19c444a881f1125 0x6b4082822f04c6) (w 0x29ac20b82270486 0xa8c25385e3065a 0x16ec0b385c702da 0x4162bf80050c06))) (q (q (w 0x1a20b3cb590399 0x59c020806984ea 0x6820b3c3f90546 0x5be0b6894f0486) (w 0x273c0e68b190081 0x5bc0b38233182a 0x1444082804f07f2 0xa8c30185bb0b8e)) (q (w 0x41619a857f000a 0x215442f805910b5 0x17bc58f8243057e 0x161c2fc8c150b52) (w 0x286414c85d102ea 0x13a4027857f000a 0x2cac0204059820a 0x224c019876106ea)))))) (q (q (q (w 0x91413e86c7112a 0x59e02784f509d2 0x105c0b385f91541 0x16608282a300b2) (w 0x4e20b3c20910a1 0x10411982090daa 0x129c0b38b7509a6 0x41427484f700b2)) (q (w 0x59a02cc1750546 0x504502860309d2 0xcd42bf8173094e 0xda40a9410580b2) (w 0x2bcc596413990d6 0x13a409c8b1e8283 0x14440a0810502ea 0x128209cc57f00b2))) (w 0x1418422 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,9150666050926625734753),(1,4206339590044623691790),(2,114),(5,9187564034978701901902),(6,136903090692231),(7,1941675),(8,369),(9,1558381820982001746),(10,136905305563302),(11,1117019163707097185),(12,16712081601),(17,10847144907794660253719),(20,118211393020039),(21,109412682498185),(22,12987588797364873920576),(23,34155991763778153507987503),(24,1581239),(25,58829241442374),(26,118757322833991),(27,72845455409661261185933454),(28,1753174),(29,180238),(32,14362787926),(33,126450817302566),(37,532502),(38,108203325485551235583762470),(39,136905372663886),(40,20106946762928426851203158758214082594),(41,61146921975065661993044060364001869858),(42,127005874454574),(43,63229099696175),(44,1121528809977520183),(46,936862535705043083),(47,172631043514397),(48,113259362123856),(49,119309226704950),(50,8486470661086043586694),(51,4464621025927287545903),(52,63779392643127),(53,1349336658593059352075972732727893606598508578),(56,75264118800224598531629260),(59,647215),(60,58830449360938),(71,1035928528602734689),(73,156548001685547136136507382776407676731426),(74,11806425149670160793647),(76,606227),(77,113811735830663),(78,1085497266461483153),(79,7932973750639742083210),(80,12349530172),(81,1035933475196633138),(82,38823902697361039916030325054208784787661100802088),(83,100955858448327420332859409),(84,277331515976455221854708318214),(85,14315123814493904764994),(88,12215058528),(89,136354006147224),(91,8855256863844986380342),(94,16617317561419301641822431885672923142),(95,1558308698827382795),(96,2454456318477612313841473954529314),(97,1121528264047124661),(98,136904701575337),(99,62129386946608),(100,136905372786883),(101,116010826260627),(102,864770300876505137),(103,18777373921608059924054163248659177506),(105,1116998272919207993),(106,1441257444344594488),(107,8707840583977417695286),(108,15237983500606471004177),(109,7464543298711831151550780046180406),(110,21073076269),(111,927841588460568591),(114,886437612163876186140134916160),(115,15052993577441347256345),(119,1099008064067739736),(127,8486466157489234174016),(128,886434588447329560670866243631),(129,9187582063121241071810),(130,1085486818819022903),(131,8560329705974331482318),(132,136903627563161),(133,931005871798895162593184219232),(135,190229672452175),(136,9150666030035837517881),(137,12766687287315572318227),(138,203417369329699),(139,9187564022881792008337),(140,100949475338879192359165966),(141,9002934455858055454877),(142,9150512907648506642489),(144,175926222979120),(145,113256879095883),(147,75264524642111064458494120),(148,4464621021529241034800),(149,193520556769360),(150,450413293480460317),(151,113256140767246),(152,193520556802136),(153,891425031574052344718489354278),(154,616566985757434843652125376704),(155,1441218405574606903),(156,72846304022934097530609719),(159,1693419987324829752),(160,14497276114),(165,63227824889911),(166,515041091276092816812334497928),(173,24294055971),(174,63779392602162),(175,66526963794000),(176,1693419988130267192),(177,72846304045475188767637681),(178,14905419600110310195234),(180,1117024662808625240),(181,873797843311214726),(183,75264524664630714949877933),(188,8412526041763293757582),(192,13208413748962376736809),(193,1085497266461343889),(195,7600743167640612773912),(196,10846928735012546469894),(197,2069053383298060412922936460328966),(199,1080977167783157775),(200,1121523315976298665),(201,571993285735001815661434486886),(203,8560329705972183736494),(205,1657386792527921232),(206,571996610391708742179544744038),(207,62126769504273),(208,75264524642109965081100456),(209,35737282355225),(211,1657386792527921200),(213,132504104575133),(214,1425454),(220,1121496924475826326),(221,75264524642109967228846253),(224,8412692695292820635790),(225,193520556802128),(226,128103306305670),(232,103916198355110),(234,123616354697178089397747746),(236,10994736874783114616842),(237,8523229028602338467990),(240,16175136961),(244,1072173343515283517150050140183),(246,127008761110697),(247,175926223011896),(249,75264524502480783842451601),(250,59380809195562),(252,1085494517749383337),(253,1657386792259289136),(256,1121528813870096557),(257,292764765326065678),(258,13825212508),(260,6510313560),(262,2434136767347830231678982132613144),(263,53332488683602),(264,151),(268,413),(276,113812742430862),(277,66528238829624),(278,931039717331005828323848421448),(279,432),(281,420),(283,416),(286,2271877479334687806636249575604240),(287,428),(290,424),(291,75264192533143952200892568),(293,409642),(296,22),(305,6510280784),(306,62126769537071),(308,2028404388097426621357220071292934),(312,517972787932479526),(313,1396163716931960851),(316,11289920813158069854226),(317,63779392733266),(318,6510313552),(319,1441214007528095791),(321,491570),(323,112443752355270242096283730),(325,58827899027503),(326,74962293182703809349656776),(328,126034796609696959604080660),(329,4362567728),(331,26391433527334),(333,8486322025807343861928),(336,6510313559),(338,59822521210098784730594229708680224808),(340,794701),(345,1585329197751697425),(346,8560329705974331457736),(347,893896075285153764909821575240),(348,491562),(353,1441187618577784849),(354,75264524556531677361733805),(358,712729),(359,11437526291494759424041),(360,66524144877593),(363,13208620921142909927527),(367,4169432588352093814832),(368,2332724718724998253256490438705158),(369,100617059221639),(370,8892357580805304238225),(371,72846340947973834647601346),(372,96768768704678),(374,7718010935),(376,8855365002463449587776),(377,66527433523256),(380,8523220017002955939900),(386,753746),(387,193520556695629),(390,7718273111),(392,4362534941),(394,4362534960),(401,175926222979101),(404,1441218405574451217),(405,7717969962),(406,75264524664624667032158396),(408,11807033205447031865392),(413,264949393987802206855070236690),(414,450585),(415,463919145969901590),(416,63225677144102),(417,14),(418,247613398214211335395356065807),(419,53332220182542),(423,12766074740593524400182),(426,9150670557827942711496),(427,13893132430),(428,113813212414094),(429,14497276099),(430,262473513392659557448776220682),(431,1396179112242372646),(432,856724028316249778152612454487),(433,927847088032055318),(439,9150670554527931424966),(447,13960339651),(448,12027664488512367419398),(449,846849518089030855946956030024),(450,827042477460455760500823244872),(451,4362567736),(452,1121523315976560841),(453,1085481323139809415),(454,127008090284233),(455,7181058095),(457,927847086824210493),(458,7181140015),(459,19193782319),(461,62126769504303),(469,13577312604387119996975),(470,1117027412192166038),(471,9187559539076192723097),(474,35738154827818),(477,24832032869),(479,247613398214211335395356065798),(485,12175328513094859710474),(487,119310837219408),(488,13691871370),(493,66526963753040),(495,1630361895557537869),(496,123314123386405015691821122),(498,11476557879),(499,136347495669789),(505,517973337956999210),(506,14351864157160289263626),(509,8486430078658799058986),(513,12323352882822146080782),(519,136904567341239),(527,117269494288329120636485649),(533,1080977169931173985),(536,101167352111273),(540,8412670175645416308881),(542,3547423),(546,544997684231667760),(556,67133275189388981916361330632406958114),(558,8855405529915917942896),(559,3408064),(563,117570803266390011985125382),(565,112443752355270242096021554),(568,1117025214175510701),(570,75264524642109967430238414),(574,59485062437019639940397353020015870024),(575,75264524642103368145567896),(585,4169432579004432842799),(586,11142342363015744405542),(591,118761685803158),(605,1572878),(610,75264155639668449299849369),(614,8412692696941886718105),(617,9187505488733100589209),(618,136354006221005),(620,136354006220952),(622,4169432579004432842800),(624,30226060373202688702545954),(633,157243987984431),(636,26391433527310),(639,61479228978961233119319965065135325250),(640,96725502843260249536028713),(646,33853944681719847509622818),(648,227),(677,13282160193960348811304),(682,1612345298024603689),(700,32947139713123221101887532),(704,96722588838731328396992572),(712,1121528813870227632),(720,4464621025927824416824),(727,132505983885488),(729,1035927977571672118),(737,126451555524704),(738,1675405039931916340),(743,136355885252788),(747,1639370192847233067),(748,3506368),(760,1121523865061097589),(773,126458401448087),(775,544997684231733304),(777,14351864145614343323654),(778,8486466158039661658246),(779,14499438098204019736582),(780,1121528812863414441),(781,14315123789751604543522),(782,14942159955973048975366),(783,15089733908562725388294),(784,15089887040847405711394),(785,927827844632526872),(786,3449143),(787,62128917250127),(788,75264524664630714949877934),(789,3547451),(793,9187577558973267247304),(795,1040449725382910154),(797,118477903405421912725274630),(798,7748497284557959864409),(800,16443400338),(801,98967590600800),(802,3383583),(806,963869287847886934),(808,14499591230488700059682),(809,14647165183078376472610),(810,14794739135668052885538),(811,14499591248083033849922),(813,3579082729848245289008),(814,3186983),(819,131955220938833),(822,571997215260460432665081200814),(824,3547439),(830,118761685573767),(832,1035926881885814886),(834,3547447),(835,2028399433919380983149711151349784),(837,116010759012502),(838,176479334268983),(843,13208332681418425950255),(847,11437499296285676986415),(849,72846488431799447537066040),(852,3547457),(853,3187015),(855,14647165200672710262850),(856,3285353),(857,14942313105852063088706),(858,65289853522526062416937096),(859,15052993570294320398402),(862,3187019),(863,262471398731836522570574807046),(867,3481935),(868,3514703),(874,3449175),(876,3514711),(883,3514715),(884,136904701403248),(897,9150666051479267893455),(905,3416427),(922,100059182391339),(929,3449209),(930,3449191),(932,1639371844329496620),(934,12618090917005236035663),(942,12322934006826255638598),(960,1080969474155085885),(961,8855473083357954695207),(984,1441214007528063023),(993,1540294300385599558),(996,66526963761232),(1005,14315123807345938333762),(1020,2744334),(1023,503637843795665278203456558679590902759458),(1032,117269494144196338226946082),(1039,11142315362309238030383),(1124,9150670557827942449320),(1125,12322934001327489499206),(1126,69519876230419213707763783),(1131,2629919),(1152,3481959),(1156,157244660047955),(1157,1585333595798102089),(1158,1121528264047395029),(1161,1121515066753458342),(1162,13208413754460270772294),(1163,3547150),(1165,11142297321521979711530),(1166,47832514355250),(1167,66524816007216),(1171,19193847863),(1172,968375087236817043),(1175,1585329197751664657),(1177,1360145914559586318),(1179,124523824041332732282282032),(1180,11437526296992653131814),(1181,1040449725382910156),(1184,16443138194),(1189,2629947),(1190,86321931223104),(1191,1121528814205984944),(1192,1044962122311065775),(1194,1121523864993988761),(1196,3514721),(1197,2892097),(1202,1504246261309030447),(1203,3416379),(1206,3481903),(1208,63227824889878),(1210,30790016974870),(1215,1040432131183337622),(1217,3514655),(1218,1121530462063755417),(1219,1116998272918749241),(1220,7932924192900087103622),(1222,14430003350),(1223,1085473625686343855),(1226,2892111),(1227,3416411),(1235,1040432130981970062),(1236,114363102494918),(1237,100617193644201),(1238,1035913683047817277),(1241,13208413754460270542886),(1244,118211795427475),(1246,1080959577744744497),(1248,16711983288),(1251,3481969),(1252,14564319433),(1255,3449203),(1257,7084382987553988771984),(1258,19193520145),(1262,11142090152090762821673),(1265,3416435),(1266,1116998267818156087),(1267,1414193512094031919),(1275,132506722214096),(1276,8892357580805304344770),(1277,3367548648892260790728930442054176270729756678),(1278,1639371844329545772),(1280,1116999922856960055),(1281,111830102944390724457275474),(1284,576949579437753854169768378502),(1285,172631043571767),(1287,1121528813870317781),(1288,8892272009662463967384),(1290,1121528813870399654),(1292,1121528813870252205),(1296,411078048925822023393198867443441444667426),(1299,101167351906355),(1306,118211594494102),(1311,1035933475129811008),(1313,113812742193290),(1314,86321931223056),(1316,1585320401054597185),(1318,819750799357165583),(1322,436897546729029661),(1328,1121528813870252208),(1329,132502963167313),(1332,571997214079711165617330774162),(1334,1040455772025577647),(1335,63227757527095),(1337,13577312604388730871887),(1339,1932107467966832710),(1340,1035925232752582790),(1350,1585329197751697487),(1356,1121523315976364201),(1360,1121530463808970968),(1363,122105197422654854925770786),(1366,500915750973232424705161973518060919259202),(1368,819754099772031030),(1372,1121528814205984976),(1373,19193782289),(1374,1121528812259319953),(1375,11806425149669825175577),(1379,247614002861602096447494873094),(1382,43985767317518),(1384,2343055),(1388,1040449725516931207),(1389,856689267492560260162136588294),(1390,1121523315976626377),(1393,113256140496911),(1398,63225677144086),(1403,12618009843415447429145),(1406,1666466560019808338),(1419,901329760518984575619112189995),(1420,1666395641519726647),(1425,132506990485680),(1428,122105197364106410166902818),(1429,118761685942470),(1431,114363102478351),(1432,1085495067505336465),(1433,113812541128848),(1434,1504253408134668358),(1435,8296332496021207130562548075782162),(1438,1585329197751664719),(1440,118207567044679),(1442,1630361895557636173),(1446,1040450275608289415),(1451,12618036865563303231567),(1453,118761684885527),(1456,16711983320),(1457,1666395641519685651),(1462,136905572950073),(1464,8523422700980246069390),(1466,9187505488733838868674),(1467,1085463728873414798),(1470,136904768413877),(1472,7674638247921580048399),(1474,911193692718559914615343013959),(1477,1121523315305275561),(1479,190223229837386),(1480,1085463729074946190),(1482,1121530462130856089),(1488,262466865186225991416331493382),(1497,113812742193227),(1498,28723388481),(1499,1630361895557480459),(1502,14564352146),(1504,14942159963120948363279),(1506,1049465169229701254),(1510,8006855301971831169081),(1513,1396179110161997846),(1514,1117025214175502509),(1518,8486470663288824971398),(1520,1040432681274695830),(1524,1085482423053713424),(1526,1040455773166624934),(1528,2089335797133173826439968242941962),(1529,1540340481685913687),(1532,8855256889684113629238),(1533,1396179110161997862),(1534,125908511481958),(1535,8412692696942356586638),(1545,1035947225669755014),(1551,8486452642841458229398),(1553,927847080649941007),(1556,8412584591307564245134),(1561,864790096045736000),(1568,1504261104783188038),(1569,1504261104783187982),(1577,111225640025577860217970735),(1581,1121526065158389941),(1585,1630362445917470767),(1589,9003074067446503940253),(1603,101167352152230),(1605,128104850071694),(1606,69521130766659259036942470),(1610,8855364996965891448886),(1613,136903627759817),(1615,1582191371073917348503010435743750),(1618,13208386729564038815782),(1624,130303940485286),(1627,1121528813870317752),(1631,8486470661086043488339),(1633,16175112368),(1644,1121530463808970936),(1645,172630506618927),(1647,828762948898177171),(1652,190222692925519),(1653,1630361895557521450),(1657,62871780364736984255660168),(1661,74962256293718160435437736),(1662,1026919682631073959),(1665,108203325485551235583762502),(1667,123615100178949695544115210),(1672,747804643539490373091471999016),(1676,98967590600810),(1678,927840490828922958),(1684,58828234547217),(1686,8523413693231168536719),(1697,190222021836829),(1698,10884029392041627942946),(1699,544997681681326127),(1700,864776896872423488),(1703,74960116241692341310070841),(1709,1121528813870252237),(1710,190222692925451),(1711,1026919682966642856),(1714,1035934027435786268),(1715,106113140604956),(1717,157239827316783),(1719,131948911910955),(1721,132504104665261),(1727,136903694672053),(1738,8892371093253386789040),(1744,1040450275608486038)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2386399 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4e430185bb00d1 0x102034c57f066a 0x41415180690282 0x1640b985cf08f2) (w 0x15fc19a81390c06 0x41640f88b680d3 0x41448f881f107d 0x8bc35486710662)) (q (w 0x2f5423881ad044e 0x16415181ab00d2 0x16bc3014059800a 0x5d40b985cf06e6) (w 0x102034c57f1646 0x1a2082c2a314de 0x127c250860308ee 0x49408f8105075a))) (q (q (w 0x146b982bf0616 0xa8c00c832f04a6 0x1a62bf816d02e6 0x12082c6b50941) (w 0x1334082411f95da 0x47c070898d05ca 0x9542d480af0882 0x1642bf8175029e)) (q (w 0xa8c0b9830900d2 0x1f02057c06902da 0x352420b83230d46 0x8bc354820904c6) (w 0x12bc2458012820b 0x265c06a8bd3020a 0x8bc11b86a90d0a 0x1642bf82a30082)))) (q (q (q (w 0x4e057800500d2 0x88a057c0fb04a1 0x26e40d68b7714d2 0x47405682e500ee) (w 0x9540c184710b52 0x15fc0ba8173029e 0x4c1518a0100b2 0xf9c3e040ad80d2)) (q (w 0x16a420b827d07b6 0x10402b81ad0486 0x4c4c389e5015a 0x1a402c857f0546) (w 0xc443d74013800a 0x15c0d640ad906a 0xca082c24301ab 0x2fec0bd853b06ea))) (q (q (w 0x1a1415180d30a22 0x2b208fc417045e 0x11c42d4811f1422 0x1402c857f020a) (w 0x1a4151801301a6 0xc8c190868c815b 0x34c05687bb1082 0x1a402c82a30026)) (q (w 0xc841764013800a 0x1a402c87bb1082 0xf9414d4059800a 0x1444009816f02da) (w 0x3542bf82a3000a 0x140828059000a 0xa94235401380b2 0x195431087390e22))))) (q (q (q (q (w 0xaaa02cc2c1058e 0x16a2011c2ad0046 0x98a034c57d086e 0x2b641084a7082e) (w 0x209a06ac315102d 0x20ac28884750e9a 0x208425383f90842 0x209440d8b750082)) (q (w 0x2b45f989a8820b 0x206c4128b750082 0x8cc36a8105103a 0x416253882104c6) (w 0x10408fc4550705 0x496292881d1276 0x6c40d98b3101a9 0x108c415854b0eca))) (q (q (w 0x14f420b85250842 0x25c2d48bf881ab 0x64c1f5866d0436 0x47c020863717da) (w 0x1494412881b103a 0x4e61b68367082e 0xbcc16d87351a21 0x93c41788170ff6)) (q (w 0x16a455c822704ba 0x35441587650afa 0x1c3c09c84210846 0x2ac35986ab0cba) (w 0x144440c882309d6 0x105c11986d50a4a 0x2084104826307ba 0x3561178671094e)))) (q (q (q (w 0x11cc23482b70459 0x1f6c35581248273 0xf7449d80410272 0x98c05687430daa) (w 0x149425382090466 0x207441088191046 0x1362092c82f0b0e 0x98c21987650286)) (q (w 0x129c410882b00c6 0x4e428887028273 0x10209cc81d020a 0x4941cf893b0f86) (w 0x2b408281390daa 0x129c40e823304c6 0xe9c02841259042 0x622028c2f30456))) (q (q (w 0x151c13889d5003e 0xdbc23e83750686 0x197441385b31052 0x107c415881d024a) (w 0xb342198423085e 0x5140a387850eca 0x98c03188191046 0x82427684eb015a)) (q (w 0x8fc4c182330e8a 0x129c4108105105e 0x49606087c2815b 0x10426680d300a1) (w 0x20bc0568817024a 0x98c08284ed0daa 0x208c25382090466 0x209440d88190f8e)))))) (q (q (q (q (q (w 0xa3c2e240519042 0x2b613b85b70506 0x2b430980810279 0xe7c35987db0e76) (w 0x11543e184eb004a 0x1b54131820912e2 0x8fc4c18233139e 0x129c02084d50ba2)) (q (w 0x208440c87c71046 0x2b602887fb07a6 0x144059814300c5 0x207406a828c8167) (w 0x10cc211842f1056 0x129c13180b30eca 0x1441b38821104a 0x273c26f84fe81a7))) (q (q (w 0x8cc03c842f09d6 0x208c2d982630412 0x100a082c8291032 0x108c03f812b132a) (w 0x414292819d103a 0xdb43fd85110e6a 0x35a03fc5d107a6 0xcb41998ab104b6)) (q (w 0x108441581f30afa 0x13dc1b388211036 0x35e20b805100c6 0xcb455e83331561) (w 0xd9c40d81f30afa 0x16cc03c410589ee 0xef4414873501aa 0xfca06ac7fb00a2)))) (q (q (q (w 0x209c2b988290e6a 0x10b406a863707ee 0x35c40e81051056 0x1fc3b2806d082e) (w 0x13dc05680d3094e 0x208402887fb00c6 0x18e41084a704c6 0x3cc3ed8467171d)) (q (w 0xd0c275839f004a 0x1b544cb87c312e2 0x824119823704c6 0x1f1c41184a70082) (w 0x1441e988211032 0x16c403c8828804b 0x114023831909ce 0xd0c11b899712ce))) (q (q (w 0x39c20f8c9e80a3 0x38c028861f0c26 0xd0c12884eb01d2 0x1f1c411820904c6) (w 0x81c41084a71032 0x94267878500c6 0x2cc20880de804b 0xd0c0398263082e)) (q (w 0x18e25380251042 0xef420f80990c25 0x7405980630eca 0xd0c128805109d6) (w 0x129c012820904c6 0x208440c87c71046 0xdac28f82b4804b 0x207405b882080a3))))) (q (q (q (q (w 0x1fe58c882080c7 0x49a028c51d00a1 0x90c65b8aa1053e 0x5143ca40ad8492) (w 0x233401940b38f6e 0x34e322813a816f 0x30ca06ac95b0241 0x5d40bb81710526)) (q (w 0x416661822701af 0x13a44fb841704f9 0x148c082831b0c06 0x41644885210a3e) (w 0x4086c10d05c5 0x224428f851d12a2 0x33c13e4125820a 0x22bc1ba8d02819f))) (q (q (w 0x21cc5b08b2b17fa 0xdc41048a8d094e 0x229c11987451122 0xc34326412b820a) (w 0x86437684e90256 0x4ae0ba817702e2 0x2544207809b0001 0x414448851f0a3a)) (q (w 0x4e449388248273 0x4e6244822f087a 0x21cc0288421016d 0x5c40bb84890272) (w 0x414453889102ea 0x4946a740519146 0x220c0f782bf1382 0x4ac301831b00a2)))) (q (q (q (w 0x148429182190d42 0x5d40bb81711866 0xc12028c8a3000a 0x186c1e4861308b6) (w 0x1a04285817f00f2 0x24cc29a84e9003e 0xc7c338817b0c06 0x8bc14b831b063a)) (q (w 0x6b411881d301ae 0x147400288a300a2 0x148428f85130a46 0x5c461988530fc2) (w 0x414453817502ee 0x2de17b895480a3 0x265c57b8d430165 0x8cc11b84550daa))) (q (q (w 0x5d4412864d000a 0x5c40bb80510062 0x21cc1ba875c8167 0x147444f8bfd0a66) (w 0x245445740d78a3e 0xdc45958b6106ea 0x148429180ee820b 0x35c2858105094e)) (q (w 0x1d1445182450d8e 0x147c0f088a70466 0x2ce02880b3000a 0x14059831b05d9) (w 0x22440288031104a 0x2ce0f68cfa80a3 0x70206bc2290449 0x3be02884990992))))))) (q (q (q (q (q (q (w 0x1332082c05106e5 0x1445ba412580a2 0x4e602884d28257 0x2ffa0a0c05116e1) (w 0x1444fc414f80a2 0x59e0288c2882a7 0xb920b6c0510519 0x1440bc417180a2)) (q (w 0x1c6028807082e7 0x10e20bac0511abd 0x14467e417780a2 0x4d6028813482f3) (w 0x49a0bfc05105cd 0x144056412780a2 0x2084057804080a3 0x116423540ad8062))) (q (q (w 0x17c17685c3064a 0x224c44787dd04ea 0xfd430e8737000a 0x4f403980750282) (w 0x25340a487b30ede 0x3dc07880eb0f22 0x273c315825101c2 0x8cc11789830e8a)) (q (w 0xcdc42787dd047e 0x2b605680311042 0x1e440a48abb0edd 0x8fc128898301d6) (w 0x2b443780311042 0x60e1088da0815b 0x6361a9835109cd 0x6320cac9010489)))) (q (q (q (w 0xe1a0c6c23f0dce 0x20c09e419d863e 0x6340718d06834b 0x39c0d2813b0357) (w 0x20e43e5883b0f0e 0x6ce0c6822f087a 0x25d44b885bb16d9 0x28fc03c41bf82ba)) (q (w 0x71e19e87908383 0x73609e88d70241 0x33a06ac0d50565 0x4441c340cf831a) (w 0x77610c86a104fe 0x77e43c811d0735 0x209c22284211041 0x2920f0c231105e))) (q (q (w 0x5a42108a8d08da 0x7846a382c7130e 0x2564122839b0512 0xcdc0ef81dd047e) (w 0x22c0428612814b 0xc3c10a4085831a 0x2e41428811010a 0x44415782ab123e)) (q (w 0x1fbc41587831182 0x18940ef80a5114a 0x774122896d0466 0x3840a04085866e) (w 0x12ac1df84e68117 0x2aa052c4550966 0x260c20e81a507ea 0x63411f82630412))))) (q (q (q (q (w 0x7761d0803282d3 0x77e0c684fb0156 0x1c0a0f0ccdf190d 0x17620f6c183099e) (w 0x22e20f7c9650d92 0x6e400041f38a16 0x310c45c41b992fe 0x2c5c67541f790f2)) (q (w 0x1d421a41ff8786 0x1abc1fa86cd034a 0x8460c684eb0156 0x187a109c18d0c39) (w 0x6345564215831a 0x86e0c686b2842f 0x1ada114c18d0fb5 0x63432b422b831a))) (q (q (w 0x9260c68612845b 0x2cda129c18d0c2d 0x6345f84255831a 0x9660c689fa84af) (w 0xfd212ec18d1781 0x6342bc425f831a 0x2a60c680a884cf 0x9a2146c18d0675)) (q (w 0x6342704269831a 0x8360c6820c852b 0x4b214cc18d07c1 0x63464f412d831a) (w 0x39e0c680e68537 0x24a035c18d00d5 0x6340554093831a 0x2f60c680bc8157)))) (q (q (q (w 0x4d2060c18d0181 0xc431e40198032 0x63617181ac826b 0x1dd214ec2ed102d) (w 0x4f44ea8a4d00ae 0xa7e0d6823f1306 0x17cc0f0853d05ad 0xa96124822883c3)) (q (w 0xabe3078b411365 0xa620cac1951949 0x3d42468255166a 0xace1e38bb681eb) (w 0x1704068826d0521 0x8b4328831d05aa 0x3460c4865f04a6 0x8b614182a704a1))) (q (q (w 0xc7c48089cf00b1 0x91411983150a16 0x229445c891f0526 0x3ac576426d8fde) (w 0x140413442918592 0xcac350868503ae 0x9b4149c219045e 0x22e43f788a51166)) (q (w 0x21e41498294854f 0x1fbc45282a703da 0x1e6c0ce85111172 0xe457680f70522) (w 0x21020cec275123a 0x76c5f0429183a6 0xa4e022829a83b7 0xafc4d380730399)))))) (q (q (q (q (q (w 0x26ac1138c8702ea 0x9d416842b58332 0x282c4a58136856f 0xaf612f80aa8577) (w 0x11c22884bd0549 0x350c09881c307aa 0x1b9c4ac813d09ca 0xaaa0e1c4ef1306)) (q (w 0xd2c10f82bf02f6 0x282c18c831b0392 0x87e13a86830d2a 0x21e2152c1450f5d) (w 0xaae113823114c2 0x208c07381ab04a1 0x8fc4c181a50f8e 0x7e612d81f8859b))) (q (q (w 0x96e09e808915b5 0x96a168c0e30425 0x846128813d0422 0x18ea12dc2490155) (w 0x4ec04482d784a6 0x8a2172c1a5027a 0x69412f8169096e 0x842173c23f1306)) (q (w 0x260c20c841d0842 0x8f2108c23f0dce 0x24e418e831f0352 0x6b2177c137123e) (w 0x3bc0c142fb80ee 0x6f40ba40ef8282 0x6b20bac223044a 0xbdc2624097812e)))) (q (q (q (w 0x4be571812e837b 0x53e251814f0949 0x260c13a890902b9 0x26142dd8005047e) (w 0xc441484cf0606 0x199416781d8844b 0xc9412f82130c36 0xcac176805f008a)) (q (w 0x4ec09e80f701e2 0x22843f58d6704ea 0x1a1421e80311052 0x89445e822f0c56) (w 0xc1c173405f800a 0x89610c86ed04a2 0x20a402f80af110d 0x298c179405f8062))) (q (q (w 0xcf43cc40af84c6 0x17e018882900be 0x13b45fd821b1651 0x1a1445087eb0b7e) (w 0xb3e25b84bd045e 0xbce0b284ed0435 0x9ac1568b5b0b6d 0xb3c0b081b105e6)) (q (w 0x8643a088a10fd6 0x8bc342823713c6 0x221c25b84bd094e 0x22e2135c1eb095e) (w 0x58429e85930b56 0x22c20b0c417044e 0x8f443b81850306 0x6a403584290832))))) (q (q (q (q (w 0x174c2df80cf0682 0x7ac135827d02c2 0x21041988887070e 0x1fac02f84af096e) (w 0x1d0435082a31142 0x1ae25385d10432 0x7e00f802104e1 0x952010c1af13b9)) (q (w 0x6b2067c0f3091a 0xc7c51041618486 0x7ae11382e8835f 0x3065da80c114ed) (w 0xe7c08f86ab0155 0x82413186d90f86 0x2e440d6411f847e 0x9566ae8248847b))) (q (q (w 0x10745ab81a505c1 0x10f436a86c7166a 0x914104826301f2 0xdec19f822f0466) (w 0x2e3c5d0813c84d7 0x8fc37389830552 0x2f4c19c8a0a859f 0x21bc41080fb052a)) (q (w 0x259c41c87dd111e 0xb861178685046e 0xa6407980f90429 0xba608f82510552) (w 0x8fc17486e71ab9 0x21d431388b285ff 0x3cc07c82548603 0x1fdc22a82a10156)))) (q (q (q (w 0x12b4257813b117a 0x1fbc06042558072 0x2fc1a143039086 0x8fc373882105d2) (w 0x115411b89e3022a 0x260c4f183bb124e 0x2fe020823f046e 0x34a182c927069d)) (q (w 0x160417c86a101c2 0x34e3d988970642 0x8a17cc17517c1 0x76c17c40239a8a) (w 0x4b43d341db8332 0x139217cc8230f8e 0x2082184c27d07fa 0x1cc0ed42f985f2))) (q (q (w 0x260c128813d01c2 0x97c0ef41db847e 0x22b441788bd02d2 0xc2e11f8983034a) (w 0x94414810f0941 0x14540ff88a0821f 0x7fe12f82e70e3a 0xc24185890b021e)) (q (w 0x4f40d28959060e 0x944070823f1306 0x9d4177431182b6 0x223c41c889b1042) (w 0xc140ad80390622 0x265c1fc85871576 0x8fc4c1845f0e26 0x81c11786850d52)))))))) (q (q (q (q (q (q (q (w 0x129c053431183b6 0xc4618882fa814f 0x8a41e180990491 0x260c0d288231052) (w 0x13ac48581ff047e 0x256418383090616 0x22412881a502b6 0x7fe11f8983027a)) (q (w 0x22a185c3110009 0x45435f408b80e6 0x115418680f3171e 0x20404381410072) (w 0x1b9c4f180e100e6 0x8fc22f82510686 0x2a9c16d83148623 0x9bc18f825d02ca))) (q (q (w 0x18ac66d839504ee 0x76c1178343035a 0x21c43ea887d10ee 0x1042192c30b106a) (w 0x4541de82e917d2 0xe41dd8455171e 0x1cc040807b0282 0xd0c4cb89e301c2)) (q (w 0xc2c292845f04a2 0x1ee19281db035a 0xc7c0d481d704d1 0x247c1958bfb01ee) (w 0x207408e82510576 0x21c43ea887d10ee 0xc961178685106a 0x98c4288125038d)))) (q (q (q (w 0x946ca8417086e 0x2fc0c18163094e 0x1ec19285110a4a 0x22c1a1407b8616) (w 0x19da092c2510117 0x2cca0b1c27904ba 0x1213cc37f087e 0x76c17d407b80f6)) (q (w 0xbec28880b28617 0x74c1e580988167 0x186c51082d70d7a 0xb6c18f867105d2) (w 0x20404382dd05aa 0x994128822f0552 0x6b411883430736 0x21c43ea887d03b6))) (q (q (w 0xa8c29280b310f2 0x2cc185886e8167 0x97c30d40b380f6 0xc74022823905f7) (w 0xa541a18251063e 0x230413a82830496 0xcb645687f7105e 0x89611284bd02d1)) (q (w 0x1fbc452811115da 0xcbe03d832d1056 0x145c2e98b63077d 0x232c08a826714e6) (w 0x12841ba844b0066 0x38401c82350946 0x1b2439389e30112 0x129c25e84b70252))))) (q (q (q (q (w 0xd0c128827d07b6 0x189c11f821908be 0x1ec196832f0842 0x35403a82bc84cf) (w 0x50c3b5823b039a 0x25d43c68393097a 0x9d415b82bb0b42 0x1f5443e881d023a)) (q (w 0x2cc133887910e2 0x8e413440d580f6 0x3dc1a1891f0106 0x9d415d8975063e) (w 0x1f74447889b112e 0x3544378821130e 0x24da059c0b300f6 0xe206ac23b0866))) (q (q (w 0x1cc040814105d2 0x9440ed81ad01c2 0x4761fc85250686 0x50e45687f71136) (w 0x1fbc133c8a50239 0x56451042bb912e 0xc7c1dd838f03a6 0x504118831105aa)) (q (w 0x3840d687b104fe 0x1aa433889e300e6 0x117c1a1825103b6 0xa8c1fc8525045e) (w 0x2cc03d81430576 0x506039834280f7 0xfe42928125017d 0x1ee03d80b3024b)))) (q (q (q (w 0xc2c40b82251071 0x20ec3e5883504a2 0xd0c03980ee8167 0x1e1c1fc8525017e) (w 0x20e408e8817056e 0x211c059883b0f96 0x13ac10d407b80f6 0x1ec00240b382ca)) (q (w 0x145c28c81a680f7 0x50e0e98a2081df 0x3cc11581d50519 0x94415484eb085a) (w 0x1f1c41482a107b6 0x261c16a82db1046 0x84c33241598596 0x1b2405341d583b2))) (q (q (w 0x8bc11f8263087a 0x2ec2de8b62814f 0x1884124822b04a2 0x20418f89e30c36) (w 0xb6c213842d010e 0xd0c132845f05aa 0x9a2033c39b00ce 0x8d411c80830112)) (q (w 0x1a2a0edc2950076 0x108c05342258936 0x1f540338878814f 0x2b8c1a1406790e2) (w 0xf8c5c28b34856f 0x145c28c8a728577 0xb560e78312857b 0x1a84190822d0645)))))) (q (q (q (q (q (w 0x12543f7422d8432 0x3c410a42db82aa 0x21f2174c25101ee 0x48c5c7431180ee) (w 0x1fac09687ba8627 0x3840c64323912a 0x22f4128808f072e 0x8fc4c1889510ee)) (q (w 0xcc6086808e865f 0x128400b82e3183d 0x33a443743338946 0x1b9c250844b0666) (w 0x7d41fd4333847e 0x28d40e983550ae6 0x241718bbd035a 0x129c1318417002e))) (q (q (w 0x15ac04480a88013 0x2d141a18ceb0132 0x170c091886f040a 0x4ec07083330012) (w 0x8fc4c18587065e 0xe7c08a825a8013 0xd0c3e184550102 0x8cc4e7823f0db2)) (q (w 0x6b40fac2630412 0x260c12a801705c6 0x273c1dd823f0dce 0x3cc07c80e10466) (w 0xc4c03d803904a2 0x1ec11f86e7065e 0x117c38980090072 0x7fc40e400980f6)))) (q (q (q (w 0x1b9c38980091042 0x262c3823f08be 0xa8c11f86e703fd 0xe5c55d82ee802f) (w 0x5c3ee888f1136 0x1a841518275064a 0x189411f89830432 0x5e22f87130466)) (q (w 0x2a2004c5870012 0x7403c856b0132 0x8320ffc2510686 0x95405e83a90912) (w 0xdd413184650a52 0x104420a841702a6 0x1c4c0ff83bd0792 0x744c186e70e8a))) (q (q (w 0x8cc22f82a900e6 0xd0c128823f0a16 0x1fdc43588b7117a 0x8362c3807b115a) (w 0x105c1c883db0071 0x5b41e88411082a 0x260c56880070716 0x1ec106808f0bb2)) (q (w 0xf8c0ff40078012 0x8a20b6c56b09ca 0xca42a281890cba 0x119413885291a52) (w 0x10fc0a983750ede 0xef41e08411082a 0x743a2871302da 0x117c37386a900e6))))) (q (q (q (q (w 0x8bc1a182510466 0x223c44d8893047e 0x161c2e1889510a2 0x14a426f8a028313) (w 0x105c1ba815f0f92 0x7fc1de8411082a 0xaa43a289cf0e26 0xd0c039823308be)) (q (w 0x1c41388290b66 0x161c03d8189041a 0x72410e40078012 0xcac03981ad02bf) (w 0x18ac13a834319b6 0x2bc0bd806b045e 0x247c31282271272 0x83416582750466))) (q (q (w 0xa6a057c0070012 0x75c35082690652 0x86400f80f1039e 0xd0c128832b00ae) (w 0x1f74447889b1126 0x1ec00380af112a 0xb5a003c00907f2 0xb8c000400984ee)) (q (w 0x4ec41781ad01c2 0x2be11f89830622 0x302033c07700cd 0x12bc18186270faa) (w 0x8cc4e780390776 0x12dc21082168183 0x18c4158a8d1216 0xcc4413881d1046)))) (q (q (q (w 0x2bc03381ad0182 0x86439386ed000e 0xcb443e406380f6 0xcac039815e8313) (w 0x24e4113817b027a 0x2140d68189123e 0x1c03182a304ea 0x8cc312823f1306)) (q (w 0xafc157406380f6 0x19434580cb02f6 0x2d5a065c10d17ba 0x2960798455014a) (w 0x16fc0f2850106b9 0x2084085832b123e 0x38405280390196 0x9440d281ad0112))) (q (q (w 0x21bc1cb88970686 0x1f74447889b1126 0x1d04350800700c6 0x1b9c36c89830432) (w 0x8cc3a28625047e 0xf5c5d0406380f6 0x741868b8f01e6 0x3dc18e818a814b)) (q (w 0x4dc49c82350472 0x209c13a891f03b6 0x1a8443a889d0fce 0x32e11986250432) (w 0x30419880670359 0x1c03d82a3015e 0x1c00b882a80cf 0x34412f8250802f))))))) (q (q (q (q (q (q (w 0x14a45a2837d0452 0x55411a82390566 0x4a425b853f0a16 0x189c54680cb009a) (w 0x18c00b82bd0842 0x21419281891216 0x86439386ed00ce 0x117c38982330e8a)) (q (w 0x7d200bc07b000e 0xeec12a897101e6 0x26c01481ad0072 0x1b9c4c180010036) (w 0x1c11989cf047e 0x9a2000c01700f6 0x73c0eb829b0586 0x3dc07880570656))) (q (q (w 0x22f409d882f0686 0x86435088ad0fee 0x20aa00dc23f1306 0xa6a014c111033a) (w 0x105401f83bd0132 0x1cc1fc82071486 0x56416e8008807f 0x6b41cd8cdb0102)) (q (w 0x245400f8375007e 0x1f1c2d9834304a2 0x8cc3a28829104e 0xa406a822f0c56) (w 0x5c1fc80010036 0x26003807b0432 0xcac09e81d70535 0x55407b80f100d6)))) (q (q (q (w 0x351c49c82ad0b42 0x35400482750596 0xfe4000801b0052 0x8fc4c18219002e) (w 0x600382330c4a 0x26412484510451 0xacc6748377168a 0x1b9c43782050246)) (q (w 0x223c3ee8895047e 0xc7413b82568013 0x99466d80810aee 0x35c0d6401798a6) (w 0x5ec00480170037 0x1341ba802700e6 0x224c44b89150686 0x170c44a888f1136))) (q (q (w 0x1d1410c87270002 0x1c4c117862b0466 0x603d800708be 0x22c444e87e70285) (w 0x15b43a48078800f 0x1c8c39e846b061e 0x273c18e831f0c42 0x9bc14640098466)) (q (w 0x6c40d48194802f 0x142c1c383150012 0x7402382128053 0xc3c128813d00f2) (w 0x59439e846b04ee 0x260c18e831f0c42 0xfe11989cf047e 0x1361ef85750335))))) (q (q (q (q (w 0x79c12882fb0d0d 0x15542b583f30092 0x18e14482330e8a 0x9440b280e905a1) (w 0xfcc031804903ce 0x8cc3a285550ad6 0xf6427240638512 0x18c0f8850d07c6)) (q (w 0x1b9c41d87cb0512 0x155422f8713047e 0x5a031c2330e8a 0x5e12882830172) (w 0x28fc420855500c6 0x161c41f883b0f96 0x1ec00082330e8a 0x205c09a813e80c7))) (q (q (w 0x84c0b281810a8e 0x742df844b0176 0x4f405185b901c2 0x1240f3830f04a2) (w 0x20ec3e5856b07e6 0x260c10c8741107e 0x8cc4e78745047e 0x210451f845f0e26)) (q (w 0x12dc10d87208093 0x8241ef83a513fa 0x137c0b6406784fa 0x13a430185bb04f6) (w 0x1242b981f100ce 0x1b9c2c3883b0636 0x28fc22f8713047e 0x38417140499082)))) (q (q (q (w 0x6b414e8251011e 0x28fc22f871318c6 0x9dc054406b9082 0xae4141813d003a) (w 0x3740338b4504a2 0x211c41d804900d6 0x18ac11f89830b0e 0x18c22f8713045e)) (q (w 0x4420807b147e 0x205a024c0011072 0x242c17381ad0662 0x1f2c41a8c2301fe) (w 0x18e10c86ed1076 0x2ac14d84bd125d 0x13940e981d70492 0x20ec3e581c10132))) (q (q (w 0x8fc37382190dda 0x13403183f91766 0x1c9c22f87131082 0x14ac01383750432) (w 0x1d1441f853f147e 0x210c07280730466 0x4f412882330e8a 0x20e411f8983147e)) (q (w 0x1ec00088470092 0x13bc1844001800a 0x1372013c23f0dce 0x9a2024c4330476) (w 0xa540418239046a 0x1d412f81e8809b 0x18e128822f033e 0x6b2033c2bf0141)))))) (q (q (q (q (q (w 0x19c1c3406b8136 0x4ac507810480cf 0x2dc0a840858192 0x6d462d817902de) (w 0x16446ad857d07de 0x28542a88add010a 0x1444e940858002 0x6ec23a8a61196e)) (q (w 0x14440428551020e 0x2df40d040858002 0x29840fc8127049e 0x283a047c5511432) (w 0x23c0b88107098e 0x214047c0c90aa2 0x412042c0010a22 0x36439340998b8e))) (q (q (w 0x26e06d8765103a 0x8ec06680330ed5 0xce10c872703f6 0x28629e8b2b06ea) (w 0x98c019848d04a1 0x17bc2e380a08067 0x6640ba40a18002 0x9a404d40a39afe)) (q (w 0x1cc04180890146 0x1dc43af83c3159a 0x8e411a80cd0ed6 0xafc26e8049137a) (w 0x14f401980390142 0x1daa024c42b0002 0x67c36480cd1882 0x2cac1ba823f062a)))) (q (q (q (w 0x33c115409b857e 0x1dac3af83070276 0x260c36484a9095a 0x98c0cf85170dda) (w 0xe40198219047e 0x17ac15f85c70136 0x18421580490be6 0xce00080850cce)) (q (w 0x1260128263038d 0x21433383cf0065 0x18628889508067 0x117404f84211a39) (w 0x28c11280910942 0x6642888c8714da 0x84204dc35b1afe 0x28643c87ef114a))) (q (q (w 0x8b419e86230f5d 0x2be05084210153 0x321a05bc30b10f1 0x171c2f28b2b0a62) (w 0xe4c0a681fd18d6 0x74c27c83b500e6 0x10841188d1d10ee 0x7140d68557082e)) (q (w 0x6f42ac809b169a 0xcc0578c951afe 0x2dc000835b010a 0xcc04280af192a) (w 0x32c42f28c6a8177 0x66406982b5190e 0x3062ac86430aae 0x326329871f0bad))))) (q (q (q (q (w 0x1cbc16c82d3034e 0x8c427c8917039a 0x78c06081ad15c6 0x35fc0de86430f22) (w 0x1f741ad85590a7a 0x132060c897111e 0x20840ed8343003a 0x225c20d80c10197)) (q (w 0x2ec3ee888f10de 0x321a05dc0850002 0x6642888d2d02ea 0xe5c27d811e8183) (w 0x33611f89830542 0x282060cd7f0181 0x30405f8c950842 0xeec29280cd035a))) (q (q (w 0x33601c8233139e 0x334437830b05c1 0x21400080bb0072 0x33e0cc80148177) (w 0x74c0e28b8109f1 0x24a45de887715b2 0x46c03682611a3a 0xaac0958a550f5e)) (q (w 0x155c20b830b1092 0x17a42f184a70ab2 0x406781ad099e 0xb4c064805280db) (w 0x7344e381cb05b2 0x106c118864b09f2 0x21bc44b8791027a 0x14e57187dd111e)))) (q (q (q (w 0x174406781ad00da 0x133c01980850a4a 0x61a036c0bb0002 0x940e380a1067a) (w 0x4267806d0143 0xada036c0bb010a 0x945f081ad03ea 0x3ec07c80f30776)) (q (w 0x8cc4b889cf01c2 0x129c2f4806d0072 0x4c2036c0010176 0x38c05e82490156) (w 0x21c32289590276 0x73435086a70102 0x1ec443887d50f1a 0x2ae210842d0462))) (q (q (w 0x6f404d81ad016e 0x73204dc0011716 0x1840d68ae30462 0xcc042809b112e) (w 0x4141e985f3057e 0x17ac2e3838d06b6 0x325204dc00100da 0x32c44b40af815e)) (q (w 0x2ee3ee888f10de 0xcc042809b015e 0x196c0e580b28137 0x13ac10740af876a) (w 0xc7c310822b08a2 0x2ac16c82d3015e 0x8c443887d50f1a 0x2dc2108427085a))))))))) (q (q (q (q (q (q (q (q (w 0x33c0d68053094e 0x133c04285250ba2 0x133c05080010136 0x14e04280010136) (w 0x17cc06682f70f21 0x8fc4c1813b01da 0x7d4279409b8072 0x3e4079809b094e)) (q (w 0x260c03081ad0276 0x8cc4e783bb047e 0x16ec03f409b8072 0x8cc4e785eb019a) (w 0x9203fc09b0072 0x26c03f84a70296 0x403680530072 0x7ac1014053810a))) (q (q (w 0x24425080e1013e 0x14ec11282bf00e6 0x6642888c8702ea 0x124c0fb406d86b6) (w 0x2cac2e385ef057e 0x192c363840706ea 0xb7a03fc08d072e 0x12e416c82d305e6)) (q (w 0x124c11881e3097e 0x1f543c68d1d005e 0x2e2c03f887110f2 0x259203fc1bd1afe) (w 0x2922048c08d0ff2 0x19144ac813b017a 0x1a843538081010e 0x1e3411887b1039a)))) (q (q (q (w 0xf4c04888790faa 0x171c595810506ea 0x14f42f985eb057e 0xd6c1c6807f0a2e) (w 0x1b40d6812f037a 0x63c1a3406d9afe 0x288439185d680ff 0x2043ea878d0356)) (q (w 0xa240f88917011a 0x1ec413f83ab0a2e 0xf4c03f8231005e 0x4ec070898d0256) (w 0x1aa4338843d138e 0x129c52486f70de2 0x33c0d6812f099e 0xbe151852500da))) (q (q (w 0x259408a82ff059d 0x1b24131848d0916 0x3e411989cf0776 0x8fc4c1813b01e6) (w 0x302036c2b70072 0xbc03681ad019e 0xce40ce402f8a4a 0x229441582ed052a)) (q (w 0x88a036c8790fde 0x38411384a30a62 0xd0c12880c700e6 0x4415e407f8a7a) (w 0x128405a86408023 0x2f424480e105ae 0x2242258115009a 0x38409e84a10106))))) (q (q (q (q (w 0x98c1288983139e 0xf4c008823f0466 0x1fc2f585c7020a 0xbc036835b071a) (w 0x214000803300a6 0x1fc054881c80ff 0x2140198053005e 0x32c437407f8002)) (q (w 0x21da044c7dd111e 0x6b403b881d00ae 0xbc036808900fe 0x4042803300a6) (w 0x129c267804880db 0xcc029802f00da 0xd0a024c001010a 0x1f1c0898b8f068a))) (q (q (w 0x8fc37386d91306 0x12a411f8983124e 0x2fc05d8263095a 0xe411989cf0776) (w 0x4029802f0092 0xbe01980850a4a 0xce16382390241 0xe2024c02f0009)) (q (w 0x139c029c2e3197e 0x3841fe81ad171e 0x9441a180770dce 0x2400b406d847e) (w 0x1d1438980290aaa 0x21dc119845f0a16 0x174443a88710faa 0x289c12540098002)))) (q (q (q (w 0x180c2d381c90bca 0xc6c121857f1722 0x35fc30c806702e6 0x1cc0d684a709d2) (w 0x1dc131827d01c2 0x2403682510686 0x24a200bc0010b0e 0x5c002406d85d6)) (q (w 0x228407340178092 0x112c172821519d2 0x56c0328bdd016a 0x1c4c070801d0106) (w 0x9441a189830dce 0xa8c244823f08be 0x8e42aa831480cb 0x19c2858745007e))) (q (q (w 0x21e43ea88770466 0x434032887510e2 0xfa032c0010ba2 0x68c132807f8a16) (w 0x21c443c87d510ee 0xebc03b878d10ea 0x1242e88065035a 0x1f0a032c0170002)) (q (w 0x8ac14c830106f2 0x11c00e80f3042a 0x9441a182a909d6 0xeec08a82a1171e) (w 0x8cc36c86e7139e 0x19401c8455047e 0x5e00280170092 0x6b4189805319d1)))))) (q (q (q (q (q (w 0x94403b86e701c2 0x1444a886f047e 0x5a200bc049002e 0x11ac0ec851503be) (w 0xc7418f873d0cca 0x3c4174825f0426 0xc2413a832b1416 0x43c1cb81a502b6)) (q (w 0x38400e80390012 0x17441288343060a 0x273c11f86e71306 0x1c4c117862b0466) (w 0x262c3800108be 0xc7c15380110099 0x1b9c087815b1416 0x384117862b047e))) (q (q (w 0x461a18251003a 0x21dc019807f1415 0x21c443c87d5103a 0xc1401c801110ea) (w 0x260c10c86a10ba2 0x8bc315823f0dce 0x422f87130012 0x2600280170092)) (q (w 0x8b403e8a450f65 0x21bc41080b10686 0x10c2004c0170012 0x46401d401185ea) (w 0xfa00bc23f0d92 0x23a01dc5290a86 0x15fc55840478a22 0x14412382fd129e)))) (q (q (q (w 0x154401280c5196e 0x18cc2258afc8093 0x1e140a480de809b 0x208440e82cd0686) (w 0x59c140832680a3 0x97c11080270d32 0x55c0e481e7015a 0xcac1768073035a)) (q (w 0xcdc1a181a5072e 0xa92013c23f1306 0x21bc3ea878d025a 0x944075802710e2) (w 0xc40284027800a 0x22c01c4027804e 0x146128802701f6 0x14940c184c70325))) (q (q (w 0xc405f405386ae 0x940c183f90a4a 0x140288031004e 0x146109869c804f) (w 0x1d405e81450f09 0x740a38765125e 0xd0c12882a90dda 0x208c056821905f2)) (q (w 0x196018882b0f8e 0x1f9c3cb812d1ac9 0x70c1934075913a 0xa3c34c873708d6) (w 0x75c2da825f0a36 0xcac28581e702ae 0x8cc4e782ed04ea 0x94407b80f1047e))))) (q (q (q (q (w 0x3ac03a800500fb 0x9c19b806504a2 0x752032c0ad00be 0x3c40ab804503ce) (w 0x11600e82ed0656 0x1cc11081c90495 0x9d410f8983027a 0x2b1a03ac065049a)) (q (w 0x11941ec83a3091a 0x1e41388ca504c6 0x5ec20b815307e6 0x88411180370392) (w 0x2aec039801d01be 0x260c3a28251027a 0x16cc3b2823f0466 0x1d4413881b1046))) (q (q (w 0x93402f80270062 0x232201bc00500ca 0x322c4c7867d0bd2 0xae42d3831b178a) (w 0x88411181c9001e 0x3ec09e803900e6 0xc411f82511306 0xbe2007c027049a)) (q (w 0xdc00781470062 0x15c002400f80ca 0x27440e4037835a 0xfcc2b98077053e) (w 0xdc41381ad03a6 0x4f2013c031004e 0x260c05c828502c6 0x8fc1c7839504a2)))) (q (q (q (w 0xdc3e3802700eb 0xc402f800f035a 0x11409e400f80ca 0x3e00780ac804f) (w 0xc62018c0930d2d 0xde117862b04de 0x6b2018c03118c5 0x9040d640458332)) (q (w 0x19667981ac80bf 0x68203bca090359 0x81c1b1407f840e 0x2161038a788107) (w 0x6b2044c1910359 0x81c314408b82e6 0x23e1038196811b 0x6b2048c1b90359))) (q (q (w 0x81c13c406180c2 0x4600881ac8127 0x6b204dc0a30359 0x11540df40498092) (w 0x155c04c85ee813b 0x27e00780008133 0x9cc0ab80fd04b1 0x2860c2891b0562)) (q (w 0x326c095890d0209 0x2843f387fe8147 0xe6c1448275063e 0x1a8411882650066) (w 0x8bc34286710432 0x16d2050c233139e 0x1ffa054c51b0a2a 0xc7c5fd831d02fa))))))) (q (q (q (q (q (q (w 0x25434f87e704ea 0x57429e85f0812b 0x12841ba844b0a5a 0x1a1415880e10946) (w 0x2ae1198745045e 0x8bc21e80270095 0x10426780aa804f 0x6a40aa80228097)) (q (w 0xc545fd831f063a 0x2a41178685070e 0x8e13a8233139e 0x26609c80990be5) (w 0x20fc41c807d1081 0x3dc149407d801e 0x4f4195806301e2 0x2a4117843d0276))) (q (q (w 0x18e11989cf04ea 0x18e03181570655 0x9b4014833905d9 0x1c4c3f788b31172) (w 0x273c13a80a9046e 0xfe403140ab8466 0x18e2e8807d0156 0x27a055c9270081)) (q (w 0x2403e406380c6 0x22ca031c063001e 0x163463140ad83e6 0x210451f8101103e) (w 0x2be151883f1086 0x2840c282bf0095 0x22e445880950f32 0x1a1410c86a10546)))) (q (q (q (w 0x2bc4e782750152 0x1d1411b871300c6 0x3c11786710466 0x351c55f88bd0ba2) (w 0x2bc10c86a11172 0x1d1411b871300c6 0x3c11786710466 0x207c19c8bfa812b)) (q (w 0x28613a828b030a 0x18e03180570129 0xb204ac00f00f6 0x60c02984a7012e) (w 0x1bb415183890156 0xb6117843d0432 0x2be29283c30709 0x1aac05780f50139))) (q (q (w 0x11b415d81dd0452 0x20d41788b3d151a 0x20ec3e58839005a 0x86439386ed04ea) (w 0x254421823f0d92 0x3c42080630a22 0x1ee007807a805b 0x1e6c04b892f0eb5)) (q (w 0x7b402984a7179a 0xba029cadd0306 0x1bb41518053001e 0x149401182c90432) (w 0x18c016807b0a22 0x8bc21e82a30156 0x3c4f38840805b 0xbe016822f0c56))))) (q (q (q (q (w 0xb6a029ccdb1171 0x15c3ff409582ae 0x1ec413282c1063e 0x174410c86a10066) (w 0x8cc4e782750152 0x18ac292827500a6 0xbc04a806300f6 0x14016822f0ce2)) (q (w 0x264095847e805b 0x23c2be80c5036e 0x154429a808d00fe 0x5540148026805f) (w 0x8bc3428bfb0046 0x9d405482370e26 0x162011c233139e 0x18ac285803f05aa))) (q (q (w 0x9d40548745045e 0xce1638233139e 0x2426783f90015 0x3c3cb89270082) (w 0xb24117843d0546 0x161c04f85d10046 0x4ca029c07d005a 0x11ac0aa87390d62)) (q (w 0x9c029850b0066 0x161c01182c1058e 0x8cc4e787450ba2 0x1f413a809f005a) (w 0xafc66c4023800a 0x49c0bd85c917f6 0x4c28880890a6a 0x1a1401180050aa2)))) (q (q (q (w 0x4e04f802d045e 0x28fc0e981850061 0x1d143e58841107e 0x9d405482370e26) (w 0x4f2011c233139e 0x10f45fd83150416 0x4c011822f0d0a 0x12c3cc4027801e)) (q (w 0xa8c0c280a106be 0x9d411786850ce2 0xc41c788b08063 0x9c15f82c904ea) (w 0x4c04f800f0046 0x14440174023800a 0xa8c00980230dd2 0x4e04f802d0b0e))) (q (q (w 0x1cf2011c1610589 0x13ac6ae8287042a 0x273c150845501e6 0x1282013c2510466) (w 0x9c0208c9b009a 0xd0c00f825101c2 0x9441087c70ba2 0x8fc37385b31052)) (q (w 0x27c11989cf104e 0x17c032401f8026 0xac016c15102ee 0x53c084836d00de) (w 0x1ea401380390146 0x4b4070801d00e6 0x28fc61982510686 0x20ec41988411072)))))) (q (q (q (q (q (w 0x442e8800f0f96 0x8fc373801f0186 0x1bc0164027813e 0x1e8401d402b86da) (w 0x26b428587810f6a 0xf41ba802b0f76 0x326c0518109029e 0x1d1400685d1001e)) (q (w 0xd5c12880e10466 0x30c1a180730116 0x7c03383210022 0xe2013c027013e) (w 0xd0c039802706c2 0x8fc373801f001a 0x49400fc005013e 0x321c0a0809a804f))) (q (q (w 0x11404f80151afe 0x56002801f004e 0x13a00fcc8d1485 0x3c0008013004a) (w 0x54012c3f9000a 0x1dc5be8178804f 0x304c02d801b047a 0x540358615003e)) (q (w 0xf3403689888037 0x8c208860b0116 0x64263843706b2 0x50403580150036) (w 0xfe400a800f0016 0x46013809f0022 0x46008814106ad 0x5404f85111429)))) (q (q (q (w 0x460138011008a 0x6ba00ac00f0521 0x9941cd8671063a 0x74c00cc231045e) (w 0x1f7444a8839112e 0x6e009800f111e 0xe6c01f86710041 0x1f1c2d9822f04ca)) (q (w 0x174400288291046 0x20ac0078817013e 0x7e00980110e6a 0x1cd400f85250031) (w 0x3c41187c7102e 0x9400880131056 0x20ec08e88388033 0x7e00c800f0f96))) (q (q (w 0x9dc193808700a1 0x4b41a183c90aee 0xfcc1ca838f006e 0x5441c8a3f00f2) (w 0x20ec421883f1082 0x8e008800f0f96 0x31c167839f0701 0x150c0e980430a5a)) (q (w 0x1d1412b8165052e 0x97412986bb0466 0x1c9c0778081010e 0xebc3cc40258432) (w 0x94407980e30072 0x4404f8277071e 0xc7c0128006804f 0x9941cd84bb0512))))) (q (q (q (q (w 0xfe4009800f0462 0x1e11786710022 0xa4010803f062d 0x22cc6b788b9015a) (w 0x2540138007114a 0x8bc4b387130ce2 0x27c2e8800f08be 0x1e01180110032)) (q (w 0x3c3e580751081 0x12011c0110026 0x8c00f8007800e 0x8c4077811c803f) (w 0x99c10c87270022 0x19c404a85250036 0x7c0028011045e 0xfa003c019000e))) (q (q (w 0x19c40e9850b0042 0x105c597401b845e 0x70413183bd027a 0x3c42080151072) (w 0x56008823f1306 0x174175892902d5 0x2940388d190072 0xd0c21f8abd022e)) (q (w 0x1fac6b5832304a2 0x24c00c800d1142 0x265c00383f90016 0x8fc4c1800f08be) (w 0x180a00fc011013e 0x16942f485e303a2 0x1c4034857d010a 0x82413184e9082e)))) (q (q (q (w 0x129c0088019001a 0x27c003800f0016 0x6c1ca400d87f2 0x223c3ee88930052) (w 0x1c4c00a801f001a 0x442c385d108be 0x1c007800b094e 0x180a006c3f9013e)) (q (w 0x15fc50c82010206 0x144450a8a9902f2 0x2c5be89c902fe 0x3c006855107f2) (w 0x440498019013e 0x205a003c005000e 0x1c009800f0012 0x38425380348017))) (q (q (w 0x20c31381ef002e 0x1c0078c23106a 0x2440f08940801b 0x2f43c382f7172a) (w 0x4f4070801d031a 0x441d87cb04a2 0x20fc1198745094e 0x2d140d2800f00aa)) (q (w 0x117c13e89830e26 0x15451f823f04c6 0x1c1788841106a 0x20e4178800d001e) (w 0x1c005800f1086 0x14003800f0012 0x308c00188408003 0xe0038013001e)))))))) (q (q (q (w 0x14b40bd8913190d 0x9ac25385f30a7a 0x3fc00282451202 0x20fc17b81090072) (w 0x20ec41a88171072 0x1c009800f0f96 0x1c0078008800b 0x1604f80050013)) (q (w 0x1c00281b31069 0x205a002c009001e 0x2e009800f00aa 0x4c00780610091) (w 0xe2006c0010aa2 0x29c13181ef091a 0x1c41a84230106 0x40238767001e))) (q (w 0x3400780071072 0x6004809f000a 0xa003c0090015 0x400380090a4a) (w 0xa 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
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
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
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
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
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
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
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
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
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
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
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
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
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
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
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
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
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
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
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
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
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
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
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
  intro h15 h29 h31 h45 h55 h59 h79 h80 h112 h125 h126
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u93 := (R u29 Z1447 29)
  have u34 := Z1712
  have u98 := Z1713
  have u109 := (R u45 Z2276 45)
  have u61 := (R u125 Z3124 125)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u125 Z3248 125) 127)
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u95 := (R u127 (R u125 Z3256 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u45 (R u15 Z2398 15) 45) 63)
  have u121 := (R u127 (R u126 (R u125 Z3151 125) 126) 127)
  have u117 := (R u127 (R u126 (R u125 Z3152 125) 126) 127)
  have good : Claims4 f s2386399 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4021,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u82 Z1120 82),Z1971,(R u126 (R u125 Z3213 125) 126)⟩,⟨⟨(R u15 Z314 15),Z4116,(R u15 Z314 15),(R u15 Z314 15)⟩,Z1288,(R u98 Z2158 98),Z3577⟩,⟨Z541,Z1438,(R (R Z2457 u16 16) u47 47),Z3787⟩,⟨Z926,Z1768,Z2795,Z3921⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4041 u112 112),(R u1 Z101 1),(R u1 Z101 1)⟩,(R (R Z1179 u95 95) u119 119),Z2019,Z3328⟩,⟨⟨(R Z352 u79 79),(R Z4143 u117 117),(R Z352 u79 79),(R Z352 u79 79)⟩,Z1337,(R (R Z2219 u111 111) u123 123),Z3614⟩,⟨(R u80 Z598 80),(R u29 Z1503 29),(R u98 (R u82 Z2586 82) 98),Z3816⟩,⟨Z965,(R u34 Z1801 34),Z2901,Z3941⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4074 u117 117),(R u1 Z195 1),(R u1 Z195 1)⟩,Z1211,Z2053,Z3456⟩,⟨⟨(R u65 Z443 65),Z4163,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1395,Z2242,Z3680⟩,⟨(R (R (R u15 (R Z750 u13 13) 15) u31 31) u47 47),(R (R Z1630 u16 16) u31 31),Z2653,Z3858⟩,⟨(R u82 Z1010 82),(R u45 Z1860 45),Z2981,Z3959⟩⟩,⟨⟨⟨Z261,Z4095,Z261,Z261⟩,Z1230,(R (R Z2111 u109 109) u121 121),Z3505⟩,⟨Z512,Z1415,(R (R (R u45 Z2297 45) u47 47) u61 61),Z3735⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1730 98),Z2697,Z3899⟩,⟨(R (R Z1075 u93 93) u117 117),(R u34 Z1918 34),(R Z3096 u59 59),Z4002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4026,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1130,(R (R Z1984 u47 47) u55 55),(R u63 Z3270 63)⟩,⟨⟨(R u15 Z318 15),Z4120,(R u15 Z318 15),(R u15 Z318 15)⟩,(R u18 Z1299 18),Z2170,Z3585⟩,⟨Z548,Z1442,Z2488,Z3793⟩,⟨Z938,Z1778,Z2870,Z3926⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4045 u117 117),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1184,Z2026,Z3337⟩,⟨⟨Z382,(R Z4147 u121 121),Z382,Z382⟩,Z1349,Z2224,Z3619⟩,⟨(R (R (R Z667 u79 79) u93 93) u109 109),Z1538,(R (R Z2615 u55 55) u59 59),Z3829⟩,⟨(R u18 Z971 18),(R u34 Z1813 34),(R (R Z2909 u119 119) u128 128),Z3946⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4080,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1215,(R Z2063 u112 112),Z3463⟩,⟨(R u65 Z450 65),Z1400,Z2253,Z3686⟩,⟨(R u80 Z820 80),(R u80 Z1649 80),Z2665,Z3868⟩,⟨Z1023,(R u45 Z1872 45),(R u126 Z3004 126),Z3984⟩⟩,⟨⟨⟨Z281,Z4099,Z281,Z281⟩,(R u29 Z1236 29),(R u34 Z2122 34),Z3538⟩,⟨(R u15 Z517 15),Z1423,Z2329,Z3741⟩,⟨(R u82 Z902 82),(R u98 Z1736 98),Z2719,Z3905⟩,⟨(R u18 Z1083 18),(R u98 Z1936 98),Z3117,Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4030,(R u65 Z29 65),(R u65 Z29 65)⟩,(R (R Z1153 u31 31) u55 55),(R (R Z2008 u111 111) u119 119),(R u63 Z3274 63)⟩,⟨⟨Z329,(R Z4134 u112 112),Z329,Z329⟩,Z1311,(R (R Z2193 u47 47) u59 59),Z3593⟩,⟨(R Z560 u79 79),(R (R u29 (R Z1468 u13 13) 29) u31 31),(R (R Z2539 u117 117) u121 121),Z3800⟩,⟨Z950,Z1790,Z2877,(R Z3931 u112 112)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4065,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1191,Z2030,Z3382⟩,⟨⟨(R u80 Z399 80),(R Z4153 u117 117),(R u80 Z399 80),(R u80 Z399 80)⟩,(R (R Z1367 u31 31) u59 59),Z2230,Z3635⟩,⟨(R (R Z694 u13 13) u16 16),(R u126 Z1542 126),Z2630,Z3835⟩,⟨(R u18 Z983 18),(R u98 Z1829 98),Z2932,Z3950⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4086 u112 112),(R u65 Z231 65),(R u65 Z231 65)⟩,Z1222,(R u45 Z2070 45),Z3488⟩,⟨Z469,Z1404,Z2265,Z3716⟩,⟨(R (R u80 (R Z828 u79 79) 80) u112 112),(R u34 (R u1 Z1666 1) 34),Z2678,Z3882⟩,⟨(R u29 Z1037 29),(R (R Z1903 u109 109) u117 117),Z3071,Z3991⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4106,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1245,(R u34 Z2132 34),Z3543⟩,⟨(R u15 Z524 15),Z1427,Z2342,Z3761⟩,⟨(R u82 Z909 82),(R u98 Z1742 98),(R (R Z2726 u55 55) u61 61),Z3910⟩,⟨(R u18 Z1094 18),(R u98 Z1943 98),(R Z3121 u123 123),Z4010⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4036,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1158,Z2013,Z3321⟩,⟨⟨Z342,(R (R Z4138 u112 112) u121 121),Z342,Z342⟩,(R u82 Z1323 82),Z2205,Z3598⟩,⟨Z585,(R (R (R u29 (R Z1473 u13 13) 29) u31 31) u61 61),(R u34 (R u18 Z2560 18) 34),Z3808⟩,⟨Z961,Z1795,(R Z2883 u55 55),(R Z3935 u117 117)⟩⟩,⟨⟨⟨Z173,(R Z4070 u112 112),Z173,Z173⟩,Z1200,Z2041,Z3422⟩,⟨⟨(R u1 Z420 1),(R Z4158 u117 117),(R u1 Z420 1),(R u1 Z420 1)⟩,(R (R Z1390 u95 95) u123 123),Z2236,Z3642⟩,⟨(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47),Z1617,(R (R Z2645 u119 119) u123 123),Z3847⟩,⟨(R u82 Z999 82),(R u98 Z1840 98),(R (R Z2938 u59 59) u61 61),Z3955⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4091,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1226,Z2080,Z3495⟩,⟨Z498,Z1411,(R Z2272 u112 112),Z3722⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 (R u65 Z1692 65) 98),Z2682,Z3886⟩,⟨Z1046,(R u34 Z1911 34),Z3091,Z3995⟩⟩,⟨⟨⟨(R u15 Z305 15),Z4110,(R u15 Z305 15),(R u15 Z305 15)⟩,Z1259,(R u98 Z2151 98),Z3564⟩,⟨(R u15 Z530 15),Z1432,(R (R Z2377 u109 109) u112 112),Z3765⟩,⟨(R u82 (R Z916 u66 66) 82),Z1754,(R Z2778 u62 62),(R Z3915 u121 121)⟩,⟨(R u82 Z1113 82),Z1958,(R u126 (R u125 Z3209 125) 126),Z4014⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4022,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u82 Z1121 82),(R (R Z1979 u47 47) u55 55),(R (R u126 Z3229 126) u128 128)⟩,⟨⟨(R u15 Z315 15),Z4117,(R u15 Z315 15),(R u15 Z315 15)⟩,(R u18 Z1290 18),(R u98 Z2161 98),Z3578⟩,⟨Z542,Z1439,(R (R Z2458 u16 16) u47 47),Z3789⟩,⟨Z934,Z1769,(R u126 Z2799 126),Z3922⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4042,(R u1 Z102 1),(R u1 Z102 1)⟩,(R (R Z1180 u95 95) u119 119),Z2020,Z3331⟩,⟨⟨Z363,(R Z4144 u117 117),Z363,Z363⟩,Z1341,(R (R Z2221 u111 111) u123 123),Z3616⟩,⟨(R u80 Z604 80),(R u29 Z1506 29),(R u98 (R u82 Z2587 82) 98),Z3817⟩,⟨Z966,(R u34 Z1802 34),Z2904,Z3942⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4075,(R u1 Z201 1),(R u1 Z201 1)⟩,Z1212,Z2056,Z3458⟩,⟨⟨(R u65 Z446 65),(R Z4165 u121 121),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1397,Z2243,Z3682⟩,⟨(R u80 Z814 80),(R (R Z1631 u16 16) u31 31),Z2654,Z3860⟩,⟨(R u82 Z1011 82),(R u45 Z1866 45),(R Z2990 u62 62),Z3981⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4096,(R Z272 u2 2),(R Z272 u2 2)⟩,Z1231,(R (R Z2115 u109 109) u121 121),Z3521⟩,⟨(R u15 Z513 15),Z1418,(R (R (R u45 (R Z2299 u13 13) 45) u47 47) u61 61),Z3737⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1731 98),Z2699,Z3900⟩,⟨Z1076,(R u34 Z1922 34),Z3111,Z4003⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4027,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1135,Z1991,(R u63 Z3271 63)⟩,⟨⟨Z319,(R Z4121 u121 121),Z319,Z319⟩,(R u18 Z1302 18),Z2174,Z3587⟩,⟨Z554,Z1444,Z2499,Z3794⟩,⟨Z940,Z1779,Z2871,Z3927⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4046,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1185,Z2027,Z3339⟩,⟨⟨(R u80 Z387 80),(R Z4148 u121 121),(R u80 Z387 80),(R u80 Z387 80)⟩,(R (R Z1363 u31 31) u59 59),Z2226,Z3620⟩,⟨(R (R (R Z668 u79 79) u93 93) u109 109),(R u126 Z1539 126),(R (R Z2616 u55 55) u59 59),Z3830⟩,⟨(R u18 Z972 18),(R u98 Z1826 98),(R (R Z2910 u119 119) u128 128),Z3947⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4081,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1216,Z2064,Z3464⟩,⟨(R u65 Z452 65),Z1401,Z2257,Z3688⟩,⟨(R (R u80 (R Z825 u79 79) 80) u112 112),(R (R Z1654 u95 95) u128 128),Z2670,Z3875⟩,⟨(R u29 Z1025 29),Z1875,Z3007,Z3987⟩⟩,⟨⟨⟨Z287,Z4100,Z287,Z287⟩,Z1239,(R u34 Z2125 34),Z3539⟩,⟨(R u15 Z518 15),Z1424,(R u45 Z2330 45),Z3756⟩,⟨(R u82 Z903 82),(R u98 Z1737 98),(R (R Z2721 u55 55) u61 61),Z3906⟩,⟨(R u18 Z1087 18),(R u98 Z1937 98),(R (R Z3118 u123 123) u128 128),(R Z4007 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4031 u121 121),(R u65 Z30 65),(R u65 Z30 65)⟩,(R (R Z1154 u31 31) u55 55),(R (R Z2009 u111 111) u119 119),Z3317⟩,⟨⟨Z330,(R Z4135 u112 112),Z330,Z330⟩,(R u82 Z1316 82),(R (R Z2195 u47 47) u59 59),Z3594⟩,⟨Z565,(R (R (R u29 Z1469 29) u31 31) u61 61),Z2541,Z3803⟩,⟨Z951,Z1791,Z2878,Z3932⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4066,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1192,Z2031,Z3385⟩,⟨⟨Z402,Z4154,Z402,Z402⟩,Z1369,Z2231,Z3637⟩,⟨(R (R Z695 u13 13) u16 16),(R u126 Z1545 126),(R (R Z2641 u119 119) u123 123),Z3837⟩,⟨(R u18 Z985 18),(R u98 Z1836 98),(R (R Z2933 u59 59) u61 61),(R Z3952 u112 112)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4088,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1223,Z2074,Z3489⟩,⟨(R Z483 u2 2),Z1406,Z2269,Z3718⟩,⟨(R (R u80 Z829 80) u112 112),(R u34 (R u1 Z1668 1) 34),Z2679,Z3883⟩,⟨(R u29 Z1038 29),Z1905,Z3085,Z3992⟩⟩,⟨⟨⟨Z300,Z4107,Z300,Z300⟩,(R u29 Z1247 29),(R u34 Z2134 34),Z3546⟩,⟨(R u15 Z525 15),Z1428,Z2344,Z3762⟩,⟨(R u82 Z910 82),(R u98 (R Z1745 u66 66) 98),Z2753,Z3912⟩,⟨(R u82 Z1103 82),(R u98 Z1944 98),(R (R Z3122 u123 123) u128 128),(R Z4011 u121 121)⟩⟩⟩,⟨⟨⟨⟨Z88,Z4037,Z88,Z88⟩,Z1161,Z2014,Z3323⟩,⟨⟨Z345,(R Z4139 u112 112),Z345,Z345⟩,(R u82 Z1325 82),Z2211,Z3601⟩,⟨(R Z588 u16 16),Z1500,(R u34 (R u18 Z2561 18) 34),Z3809⟩,⟨Z962,Z1796,(R Z2884 u55 55),Z3936⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4071,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1202,Z2043,Z3424⟩,⟨⟨(R u1 Z421 1),(R (R Z4159 u117 117) u121 121),(R u1 Z421 1),(R u1 Z421 1)⟩,(R (R Z1392 u95 95) u123 123),Z2239,Z3644⟩,⟨(R (R (R (R u15 (R Z747 u13 13) 15) u16 16) u31 31) u47 47),(R (R Z1627 u16 16) u31 31),(R (R Z2646 u119 119) u123 123),Z3848⟩,⟨(R u82 Z1000 82),(R u98 Z1841 98),Z2965,(R Z3956 u117 117)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4092,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1227,(R u45 Z2083 45),Z3496⟩,⟨Z504,Z1412,(R Z2274 u112 112),Z3724⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 (R u65 Z1694 65) 98),Z2690,Z3895⟩,⟨Z1052,(R u34 Z1912 34),(R Z3092 u59 59),Z3996⟩⟩,⟨⟨⟨(R u15 Z308 15),(R Z4111 u121 121),(R u15 Z308 15),(R u15 Z308 15)⟩,Z1264,(R u98 Z2152 98),Z3572⟩,⟨(R u15 Z531 15),Z1433,Z2446,Z3773⟩,⟨Z917,Z1763,(R Z2779 u62 62),Z3916⟩,⟨(R u82 Z1114 82),Z1959,(R u126 (R u125 Z3210 125) 126),Z4017⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4023,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1126,(R (R Z1982 u47 47) u55 55),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63)⟩,⟨⟨Z316,Z4118,Z316,Z316⟩,(R u18 Z1293 18),(R u98 Z2163 98),Z3579⟩,⟨Z546,Z1440,(R (R Z2459 u16 16) u47 47),Z3791⟩,⟨Z935,Z1770,(R Z2802 u117 117),Z3923⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4043,(R u1 Z103 1),(R u1 Z103 1)⟩,(R (R Z1181 u95 95) u119 119),Z2021,Z3333⟩,⟨⟨(R Z377 u16 16),Z4145,(R Z377 u16 16),(R Z377 u16 16)⟩,Z1343,(R (R Z2222 u111 111) u123 123),Z3617⟩,⟨(R u80 Z610 80),(R u29 Z1508 29),Z2594,Z3823⟩,⟨Z967,(R u34 Z1810 34),(R (R Z2906 u119 119) u128 128),Z3943⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4076 u121 121),(R u1 Z206 1),(R u1 Z206 1)⟩,Z1213,(R Z2058 u112 112),Z3460⟩,⟨(R u65 Z447 65),Z1398,Z2247,Z3683⟩,⟨(R u80 Z815 80),(R u80 Z1644 80),Z2655,Z3861⟩,⟨(R u82 Z1012 82),(R u45 Z1867 45),(R Z2991 u62 62),Z3982⟩⟩,⟨⟨⟨Z275,(R Z4097 u121 121),Z275,Z275⟩,Z1234,Z2117,Z3524⟩,⟨Z515,Z1420,(R (R (R u45 (R Z2300 u13 13) 45) u47 47) u61 61),Z3738⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1732 98),Z2706,Z3901⟩,⟨(R u18 Z1077 18),(R u34 Z1923 34),Z3112,Z4004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4028,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1141,(R (R Z2005 u111 111) u119 119),(R u63 Z3272 63)⟩,⟨⟨(R u15 Z320 15),Z4122,(R u15 Z320 15),(R u15 Z320 15)⟩,(R u18 Z1303 18),Z2179,Z3589⟩,⟨Z558,Z1446,Z2511,Z3797⟩,⟨Z941,Z1780,Z2872,Z3928⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4047 u121 121),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1187,Z2028,Z3341⟩,⟨⟨(R u80 Z388 80),Z4149,(R u80 Z388 80),(R u80 Z388 80)⟩,(R (R Z1364 u31 31) u59 59),Z2228,Z3632⟩,⟨(R (R (R Z670 u79 79) u93 93) u109 109),Z1540,(R (R Z2619 u55 55) u59 59),Z3831⟩,⟨(R u18 Z974 18),(R u98 Z1827 98),(R Z2911 u128 128),Z3948⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4082,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1217,(R u45 Z2065 45),Z3465⟩,⟨Z455,Z1402,Z2258,Z3691⟩,⟨(R (R u80 (R Z826 u79 79) 80) u112 112),Z1659,Z2671,Z3880⟩,⟨Z1027,Z1882,(R u126 Z3010 126),Z3988⟩⟩,⟨⟨⟨Z288,Z4103,Z288,Z288⟩,(R u29 Z1241 29),(R u34 Z2128 34),Z3540⟩,⟨(R u15 Z519 15),Z1425,(R u45 Z2331 45),Z3758⟩,⟨(R u82 Z906 82),(R u98 Z1739 98),(R (R Z2722 u55 55) u61 61),Z3907⟩,⟨(R u18 Z1088 18),(R u98 Z1938 98),(R (R Z3119 u123 123) u128 128),(R Z4008 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4032,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z1155 u31 31) u55 55),(R (R Z2010 u111 111) u119 119),Z3318⟩,⟨⟨Z333,(R (R Z4136 u112 112) u117 117),Z333,Z333⟩,(R u82 Z1319 82),(R (R Z2196 u47 47) u59 59),Z3595⟩,⟨Z575,(R (R (R u29 (R Z1470 u13 13) 29) u31 31) u61 61),(R u34 (R u18 Z2551 18) 34),Z3805⟩,⟨Z952,Z1792,(R Z2880 u55 55),Z3933⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4067,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1197,Z2034,Z3397⟩,⟨⟨Z406,(R Z4155 u121 121),Z406,Z406⟩,Z1375,Z2233,Z3639⟩,⟨(R u80 Z712 80),(R u126 Z1546 126),(R (R Z2642 u119 119) u123 123),Z3840⟩,⟨(R u82 Z997 82),(R u98 Z1837 98),(R (R Z2934 u59 59) u61 61),Z3953⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4089,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1224,(R u45 Z2076 45),Z3491⟩,⟨Z486,Z1407,(R Z2270 u112 112),Z3719⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 (R u1 Z1669 1) 34),Z2680,Z3884⟩,⟨Z1039,(R u34 Z1906 34),Z3086,Z3993⟩⟩,⟨⟨⟨(R u15 Z302 15),Z4108,(R u15 Z302 15),(R u15 Z302 15)⟩,(R u29 Z1248 29),(R u98 Z2145 98),Z3553⟩,⟨Z528,Z1429,(R u126 Z2374 126),Z3763⟩,⟨(R u82 Z912 82),Z1746,Z2756,(R Z3913 u117 117)⟩,⟨(R u82 Z1107 82),(R u98 Z1948 98),(R Z3123 u128 128),(R Z4012 u121 121)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4038,(R u1 Z99 1),(R u1 Z99 1)⟩,(R Z1176 u95 95),Z2016,Z3325⟩,⟨⟨(R Z347 u79 79),Z4141,(R Z347 u79 79),(R Z347 u79 79)⟩,(R u82 Z1328 82),(R (R Z2217 u111 111) u123 123),Z3603⟩,⟨Z594,(R u29 Z1501 29),(R u98 (R u82 Z2577 82) 98),Z3810⟩,⟨Z963,Z1799,Z2897,(R Z3937 u121 121)⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4072,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1205,Z2044,Z3427⟩,⟨⟨(R u65 Z434 65),(R Z4160 u117 117),(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R Z1393 u95 95) u123 123),Z2240,Z3661⟩,⟨(R (R (R (R u15 (R Z748 u13 13) 15) u16 16) u31 31) u47 47),(R Z1628 u31 31),Z2647,Z3849⟩,⟨(R u82 Z1007 82),Z1852,Z2968,Z3957⟩⟩,⟨⟨⟨Z244,(R Z4093 u117 117),Z244,Z244⟩,Z1228,Z2088,Z3498⟩,⟨(R Z506 u66 66),Z1413,(R Z2275 u112 112),Z3726⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 (R u65 Z1695 65) 98),Z2691,Z3896⟩,⟨(R (R Z1071 u93 93) u117 117),(R u34 Z1916 34),(R Z3093 u59 59),(R Z3999 u112 112)⟩⟩,⟨⟨⟨(R u15 Z309 15),Z4112,(R u15 Z309 15),(R u15 Z309 15)⟩,(R (R Z1286 u93 93) u121 121),(R u98 Z2154 98),Z3574⟩,⟨Z532,Z1436,Z2449,Z3774⟩,⟨Z922,Z1765,(R u126 Z2793 126),Z3918⟩,⟨(R u82 Z1115 82),Z1962,(R u126 (R u125 Z3211 125) 126),Z4019⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4025 u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1129,(R (R Z1983 u47 47) u55 55),(R u63 Z3269 63)⟩,⟨⟨(R u15 Z317 15),(R Z4119 u117 117),(R u15 Z317 15),(R u15 Z317 15)⟩,(R u18 Z1297 18),Z2166,Z3582⟩,⟨Z547,Z1441,(R (R Z2460 u16 16) u47 47),Z3792⟩,⟨Z936,Z1777,Z2859,Z3925⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4044,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1182,Z2025,Z3335⟩,⟨⟨(R Z379 u16 16),Z4146,(R Z379 u16 16),(R Z379 u16 16)⟩,Z1344,Z2223,Z3618⟩,⟨Z615,(R Z1526 u62 62),Z2610,Z3826⟩,⟨Z970,(R u34 Z1811 34),(R (R Z2907 u119 119) u128 128),Z3944⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4077,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1214,(R Z2059 u112 112),Z3462⟩,⟨(R u65 Z449 65),Z1399,Z2252,Z3684⟩,⟨(R u80 Z817 80),(R u80 Z1646 80),Z2656,Z3866⟩,⟨Z1021,Z1868,(R u126 Z3003 126),Z3983⟩⟩,⟨⟨⟨Z277,(R Z4098 u121 121),Z277,Z277⟩,Z1235,(R u34 Z2119 34),Z3536⟩,⟨Z516,Z1421,(R (R (R u45 (R Z2302 u13 13) 45) u47 47) u61 61),Z3739⟩,⟨(R u82 Z901 82),(R u98 Z1735 98),Z2707,Z3903⟩,⟨(R u18 Z1081 18),(R u98 Z1932 98),Z3113,Z4005⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4029 u117 117),(R u65 Z28 65),(R u65 Z28 65)⟩,(R (R Z1151 u31 31) u55 55),(R Z2006 u111 111),(R u63 Z3273 63)⟩,⟨⟨Z323,(R Z4133 u112 112),Z323,Z323⟩,(R u18 Z1306 18),(R (R Z2191 u47 47) u59 59),Z3591⟩,⟨(R Z559 u79 79),(R u29 Z1452 29),Z2512,Z3799⟩,⟨Z948,Z1789,Z2875,Z3929⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4048,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1190,Z2029,Z3375⟩,⟨⟨(R u80 Z397 80),Z4150,(R u80 Z397 80),(R u80 Z397 80)⟩,(R (R Z1366 u31 31) u59 59),Z2229,Z3633⟩,⟨Z671,(R u126 Z1541 126),(R (R Z2620 u55 55) u59 59),Z3832⟩,⟨(R u18 Z981 18),(R u98 Z1828 98),Z2922,Z3949⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4085 u112 112),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1218,Z2067,Z3467⟩,⟨Z459,Z1403,Z2259,Z3697⟩,⟨(R (R u80 (R Z827 u79 79) 80) u112 112),(R u34 (R u1 Z1663 1) 34),Z2673,Z3881⟩,⟨(R u29 Z1032 29),(R Z1901 u117 117),(R Z3015 u121 121),Z3990⟩⟩,⟨⟨⟨Z293,(R Z4105 u112 112),Z293,Z293⟩,(R u29 Z1242 29),(R u34 Z2131 34),Z3542⟩,⟨Z522,Z1426,(R u45 Z2333 45),Z3760⟩,⟨(R u82 Z907 82),(R u98 Z1740 98),(R (R Z2724 u55 55) u61 61),(R Z3909 u112 112)⟩,⟨(R u18 Z1089 18),(R u98 Z1942 98),(R (R Z3120 u123 123) u128 128),Z4009⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4035,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1156,Z2011,Z3319⟩,⟨⟨Z336,(R Z4137 u112 112),Z336,Z336⟩,(R u82 Z1322 82),Z2198,Z3596⟩,⟨Z581,(R (R (R u29 (R Z1471 u13 13) 29) u31 31) u61 61),(R u34 (R u18 Z2557 18) 34),Z3806⟩,⟨Z960,Z1794,(R Z2881 u55 55),Z3934⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4068,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1199,Z2040,Z3417⟩,⟨⟨(R u1 Z415 1),Z4156,(R u1 Z415 1),(R u1 Z415 1)⟩,(R (R Z1389 u95 95) u123 123),Z2235,Z3641⟩,⟨Z722,Z1606,(R Z2644 u123 123),Z3842⟩,⟨(R u82 Z998 82),(R u98 Z1839 98),(R (R Z2935 u59 59) u61 61),Z3954⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4090,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1225,(R u45 Z2077 45),Z3493⟩,⟨Z497,Z1410,(R Z2271 u112 112),Z3721⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 (R u65 Z1689 65) 98),Z2681,Z3885⟩,⟨(R u29 Z1043 29),(R u34 Z1910 34),Z3087,Z3994⟩⟩,⟨⟨⟨Z303,(R Z4109 u117 117),Z303,Z303⟩,(R u29 Z1254 29),(R u98 Z2148 98),Z3560⟩,⟨(R u15 Z529 15),Z1430,(R u126 Z2375 126),Z3764⟩,⟨(R u82 Z914 82),Z1752,Z2757,Z3914⟩,⟨(R u82 Z1109 82),Z1955,(R u126 (R u125 Z3208 125) 126),Z4013⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4039,(R u1 Z100 1),(R u1 Z100 1)⟩,(R (R Z1177 u95 95) u119 119),Z2018,Z3327⟩,⟨⟨(R Z348 u79 79),Z4142,(R Z348 u79 79),(R Z348 u79 79)⟩,(R u82 Z1329 82),(R Z2218 u111 111),Z3613⟩,⟨(R u80 Z597 80),(R u29 Z1502 29),(R u98 (R u82 Z2583 82) 98),Z3813⟩,⟨Z964,(R u34 Z1800 34),Z2898,Z3938⟩⟩,⟨⟨⟨Z194,Z4073,Z194,Z194⟩,Z1210,Z2047,Z3432⟩,⟨⟨(R u65 Z440 65),(R Z4162 u121 121),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1394,Z2241,Z3670⟩,⟨(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47),(R (R Z1629 u16 16) u31 31),Z2652,Z3854⟩,⟨(R u82 Z1009 82),(R u45 Z1854 45),Z2969,(R Z3958 u121 121)⟩⟩,⟨⟨⟨Z249,(R Z4094 u117 117),Z249,Z249⟩,Z1229,Z2094,Z3500⟩,⟨(R Z507 u66 66),Z1414,(R u45 Z2281 45),Z3733⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 (R Z1729 u2 2) 34),Z2696,Z3898⟩,⟨(R (R Z1074 u93 93) u117 117),(R u34 Z1917 34),(R Z3094 u59 59),(R Z4000 u112 112)⟩⟩,⟨⟨⟨Z310,(R Z4115 u112 112),Z310,Z310⟩,(R (R Z1287 u93 93) u121 121),(R u98 Z2157 98),Z3575⟩,⟨Z536,Z1437,(R Z2456 u47 47),Z3786⟩,⟨Z924,Z1766,(R u126 Z2794 126),Z3920⟩,⟨(R u82 Z1119 82),Z1965,(R u126 (R u125 Z3212 125) 126),Z4020⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
