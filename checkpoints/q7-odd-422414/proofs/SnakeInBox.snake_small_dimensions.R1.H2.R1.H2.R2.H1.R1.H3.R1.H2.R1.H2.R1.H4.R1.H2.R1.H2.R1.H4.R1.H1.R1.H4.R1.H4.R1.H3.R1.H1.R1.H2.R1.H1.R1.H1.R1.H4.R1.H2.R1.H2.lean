import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s2253289 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 12684992669) (lf 139104664330421) (lf 9518817198302440800262)) (node (lf 7674638247921714299016) (lf 5436465229) (lf 3227973) (lf 7674638247921714299016)) (node (lf 8117414157133615939732) (lf 977398781112287384) (lf 1335354) (lf 8117414157133615939732)) (node (lf 61026049810471) (lf 1080992019110232232) (lf 61026049810471) (lf 61026049810471))) (node (node (lf 13356032135) (lf 1745097) (lf 4722911483303528562776) (lf 13356032135)) (node (lf 117108257235091) (lf 133605092925651) (lf 9664053264) (lf 117108257235091)) (node (lf 10805813401) (lf 16980353229) (lf 16107044910) (lf 10805813401)) (node (lf 132503030800529) (lf 15906480301) (lf 132503030800529) (lf 132503030800529))) (node (node (lf 11476885643) (lf 13490512009) (lf 4722929499901061333084) (lf 11476885643)) (node (lf 101715094462613) (lf 14564368533) (lf 10201186328) (lf 101715094462613)) (node (lf 1368103) (lf 576512435524599840) (lf 15435874362) (lf 1368103)) (node (lf 12685058197) (lf 4722875450107657584688) (lf 12685058197) (lf 12685058197))) (node (node (lf 43432789811215) (lf 14832738507) (lf 576527830432464990) (lf 43432789811215)) (node (lf 32437673615379) (lf 118761685827734) (lf 136349911810076) (lf 32437673615379)) (node (lf 15637749897) (lf 127558852821158) (lf 136353804124246) (lf 15637749897)) (node (lf 12416524441) (lf 134156727894226) (lf 12416524441) (lf 12416524441)))) (node (node (node (lf 1204363) (lf 139100905906333) (lf 1135041812513849524) (lf 1204363)) (node (lf 1204243) (lf 62127843434513) (lf 3318163) (lf 1204243)) (node (lf 423355959239458830) (lf 14161633435) (lf 15436374118) (lf 423355959239458830)) (node (lf 495422350444249102) (lf 15906463915) (lf 495422350444249102) (lf 495422350444249102))) (node (node (lf 92919001391241) (lf 47834058006599) (lf 136905641238713) (lf 92919001391241)) (node (lf 954862087519248530) (lf 14430134419) (lf 117657408552976) (lf 954862087519248530)) (node (lf 1368227) (lf 139103053652125) (lf 475190) (lf 1368227)) (node (lf 32439284441139) (lf 139104127393965) (lf 32439284441139) (lf 32439284441139))) (node (node (lf 86321394720907) (lf 15638143177) (lf 139104664395965) (lf 86321394720907)) (node (lf 101715094446217) (lf 1761367) (lf 133051108442136) (lf 101715094446217)) (node (lf 127004935774343) (lf 16309346531) (lf 16912449594) (lf 127004935774343)) (node (lf 65424633258023) (lf 132506990739632) (lf 65424633258023) (lf 65424633258023))) (node (node (lf 43433863667727) (lf 15906513101) (lf 8658034801) (lf 43433863667727)) (node (lf 85772310036618) (lf 5973401625) (lf 442398) (lf 85772310036618)) (node (lf 11611234443) (lf 66528037642343) (lf 136354877866086) (lf 11611234443)) (node (lf 67623924949035) (lf 2007157) (lf 67623924949035) (lf 67623924949035)))) (node (node (node (lf 1543626759) (lf 1515697) (lf 8121147479) (lf 1543626759)) (node (lf 10403111059) (lf 131955422757064) (lf 3244397) (lf 10403111059)) (node (lf 18144022470681) (lf 120960373571738) (lf 16912769148) (lf 18144022470681)) (node (lf 62125695688749) (lf 15168258218) (lf 62125695688749) (lf 62125695688749))) (node (node (lf 5033287691) (lf 127007083520135) (lf 136905573990584) (lf 5033287691)) (node (lf 47832447000599) (lf 1744981) (lf 136349106503696) (lf 47832447000599)) (node (lf 10773348927599370633250) (lf 778271) (lf 827446) (lf 10773348927599370633250)) (node (lf 133052920774802) (lf 7584210991) (lf 133052920774802) (lf 133052920774802))) (node (node (lf 95118293082253) (lf 1663051) (lf 139104597278908) (lf 95118293082253)) (node (lf 6789122479188201341064) (lf 4353854988144777773078) (lf 10940022812) (lf 6789122479188201341064)) (node (lf 7046897705) (lf 893029) (lf 16107044942) (lf 7046897705)) (node (lf 531454995955236886) (lf 1990771) (lf 531454995955236886) (lf 531454995955236886))) (node (node (lf 79724190736521) (lf 15906480269) (lf 3187075) (lf 79724190736521)) (node (lf 103914386186381) (lf 136903762043093) (lf 15435874334) (lf 103914386186381)) (node (lf 12684992683) (lf 132506789404841) (lf 138554572243056) (lf 12684992683)) (node (lf 549472143847800858) (lf 136905641320661) (lf 549472143847800858) (lf 549472143847800858)))) (node (node (node (lf 11208351879) (lf 680003) (lf 7986896951) (lf 11208351879)) (node (lf 14161240211) (lf 1728595) (lf 83572547584016) (lf 14161240211)) (node (lf 2214830105) (lf 8389369933) (lf 639022) (lf 2214830105)) (node (lf 16174686381) (lf 16175177933) (lf 16174686381) (lf 16174686381))) (node (node (lf 13624254603) (lf 1646665) (lf 8389615675) (lf 13624254603)) (node (lf 118207768879239) (lf 16443416787) (lf 10939990040) (lf 118207768879239)) (node (lf 1417385) (lf 6241853473) (lf 16643981366) (lf 1417385)) (node (lf 16443154611) (lf 1974385) (lf 16443154611) (lf 16443154611))) (node (node (lf 918828891648401546) (lf 1679437) (lf 1056879) (lf 918828891648401546)) (node (lf 7969822190145161576584) (lf 118211661586583) (lf 10469621788) (lf 7969822190145161576584)) (node (lf 15637749927) (lf 4353927054535982366758) (lf 14362124374) (lf 15637749927)) (node (lf 66524279136281) (lf 134706483716307) (lf 66524279136281) (lf 66524279136281))) (node (node (lf 114910844559501) (lf 4058707078566841499662) (lf 3326245) (lf 114910844559501)) (node (lf 121508719730837) (lf 136903762043033) (lf 16912449566) (lf 121508719730837)) (node (lf 15906250925) (lf 136905372803241) (lf 15906250925) (lf 15906250925)) (node (lf 68723570860077) (lf 134706483601589) (lf 68723570860077) (lf 68723570860077))))) (node (node (node (node (lf 1138823) (lf 16980091053) (lf 1135043461982863572) (lf 1138823)) (node (lf 7674638256168252850316) (lf 5436465225) (lf 3342667) (lf 7674638256168252850316)) (node (lf 8117414157133615939724) (lf 1117012018828214424) (lf 1335374) (lf 8117414157133615939724)) (node (lf 61026049777679) (lf 1117020816129196200) (lf 61026049777679) (lf 61026049777679))) (node (node (lf 84122371432583) (lf 1745101) (lf 4722911483303528431672) (lf 84122371432583)) (node (lf 99516339658901) (lf 16309199059) (lf 9664118800) (lf 99516339658901)) (node (lf 10805813393) (lf 14832738461) (lf 16241279022) (lf 10805813393)) (node (lf 16174686353) (lf 139104396091597) (lf 16174686353) (lf 16174686353))) (node (node (lf 13624369291) (lf 14564335817) (lf 4722929499901061201980) (lf 13624369291)) (node (lf 119307280507029) (lf 16443482325) (lf 117657945423896) (lf 119307280507029)) (node (lf 30239724216359) (lf 576512435256164384) (lf 16107044922) (lf 30239724216359)) (node (lf 16443220149) (lf 132507057856721) (lf 16443220149) (lf 16443220149))) (node (node (lf 43433863553039) (lf 15906480331) (lf 8658067577) (lf 43433863553039)) (node (lf 32437673615371) (lf 118211594469526) (lf 138548935098396) (lf 32437673615371)) (node (lf 8560118009301034123400) (lf 127558852591782) (lf 138552827412566) (lf 8560118009301034123400)) (node (lf 16711622825) (lf 134156727894194) (lf 16711622825) (lf 16711622825)))) (node (node (node (lf 1335435) (lf 1135011022027194524) (lf 1135043461982617780) (lf 1335435)) (node (lf 5570224147) (lf 7583965201) (lf 3309923) (lf 5570224147)) (node (lf 423355959239426062) (lf 14765670602) (lf 16107462768) (lf 423355959239426062)) (node (lf 495421800352890894) (lf 15839543498) (lf 495421800352890894) (lf 495421800352890894))) (node (node (lf 110511187435657) (lf 56630687948871) (lf 136905641107641) (lf 110511187435657)) (node (lf 1237015) (lf 133605092909203) (lf 126453501706256) (lf 1237015)) (node (lf 1400995) (lf 1135028616360984732) (lf 548918) (lf 1400995)) (node (lf 32439284424723) (lf 1135039063399170220) (lf 32439284424723) (lf 32439284424723))) (node (node (lf 95117487743115) (lf 14564270217) (lf 139104127525053) (lf 95117487743115)) (node (lf 119307280490633) (lf 48934106488855) (lf 136349643374616) (lf 119307280490633)) (node (lf 92370185240710) (lf 133056343859362) (lf 14362001475) (lf 92370185240710)) (node (lf 531455546046693414) (lf 1085497268139327664) (lf 531455546046693414) (lf 531455546046693414))) (node (node (lf 9664848010) (lf 14027432077) (lf 1056889) (lf 9664848010)) (node (lf 3394471143134332141588) (lf 8120901717) (lf 475166) (lf 3394471143134332141588)) (node (lf 94569476931722) (lf 108807456308923179341512744) (lf 138553901154406) (lf 94569476931722)) (node (lf 67623924949019) (lf 68727597867123) (lf 67623924949019) (lf 67623924949019)))) (node (node (node (lf 10134560903) (lf 1450145) (lf 8121147447) (lf 10134560903)) (node (lf 12013723795) (lf 114912656949392) (lf 3252619) (lf 12013723795)) (node (lf 2214846493) (lf 14094516378) (lf 442414) (lf 2214846493)) (node (lf 62125695688745) (lf 1941613) (lf 62125695688745) (lf 62125695688745))) (node (node (lf 9597722763) (lf 127008023044231) (lf 136904768684216) (lf 9597722763)) (node (lf 47830836371475) (lf 5973385299) (lf 138548129792016) (lf 47830836371475)) (node (lf 1384611) (lf 6376054863) (lf 15435874358) (lf 1384611)) (node (lf 12416622771) (lf 7449927759) (lf 12416622771) (lf 12416622771))) (node (node (lf 112710479126669) (lf 1486229663507824650) (lf 139104060407996) (lf 112710479126669)) (node (lf 7969714099905612644488) (lf 4353854988144777674774) (lf 10469359644) (lf 7969714099905612644488)) (node (lf 11879653543) (lf 1892455) (lf 16241279054) (lf 11879653543)) (node (lf 1515577) (lf 4501537042520553046098) (lf 1515577) (lf 1515577))) (node (node (lf 97316511015053) (lf 61028331806791) (lf 3326211) (lf 97316511015053)) (node (lf 121506572230797) (lf 119311441764505) (lf 16107044894) (lf 121506572230797)) (node (lf 11611234445) (lf 136904835915977) (lf 136355683172466) (lf 11611234445)) (node (lf 549471593488007194) (lf 136905641320629) (lf 549471593488007194) (lf 549471593488007194)))) (node (node (node (lf 13355835527) (lf 811075) (lf 7986798679) (lf 13355835527)) (node (lf 14161436819) (lf 63227757764691) (lf 85771570872336) (lf 14161436819)) (node (lf 2214830097) (lf 8389369885) (lf 14362001454) (lf 2214830097)) (node (lf 132503030833297) (lf 16175177901) (lf 132503030833297) (lf 132503030833297))) (node (node (lf 10403045515) (lf 14027399367) (lf 8255332411) (lf 10403045515)) (node (lf 83573018345606) (lf 14295916693) (lf 10200924184) (lf 83573018345606)) (node (lf 1482921) (lf 576512435524665424) (lf 16912449590) (lf 1482921)) (node (lf 12685090997) (lf 4722875450107926216784) (lf 12685090997) (lf 12685090997))) (node (node (lf 918828892453707914) (lf 6241755211) (lf 1007735) (lf 918828892453707914)) (node (lf 7969822190145161560200) (lf 118761685926086) (lf 126454307012636) (lf 7969822190145161560200)) (node (lf 12416589993) (lf 4353927053985891008550) (lf 126458199326806) (lf 12416589993)) (node (lf 12416622745) (lf 134706483716275) (lf 12416622745) (lf 12416622745))) (node (node (lf 114910844690577) (lf 4058707078566841466894) (lf 3350935) (lf 114910844690577)) (node (lf 121508719730829) (lf 136903762026649) (lf 1335342) (lf 121508719730829)) (node (lf 15906349229) (lf 132506789159081) (lf 15906349229) (lf 15906349229)) (node (lf 68723570860061) (lf 139104933028053) (lf 68723570860061) (lf 68723570860061))))) (node (node (node (node (lf 1204359) (lf 16980091037) (lf 1135043461982863540) (lf 1204359)) (node (lf 7674638256168252850312) (lf 7583965263) (lf 3162451) (lf 7674638256168252850312)) (node (lf 8117414157133615890572) (lf 14832787659) (lf 14362001443) (lf 8117414157133615890572)) (node (lf 495422350444281894) (lf 1117024664621220008) (lf 495422350444281894) (lf 495422350444281894))) (node (node (lf 92919001325703) (lf 14228750536) (lf 4722911483302723125304) (lf 92919001325703)) (node (lf 117108525703317) (lf 14295916691) (lf 9664151568) (lf 117108525703317)) (node (lf 10805780625) (lf 16980353181) (lf 16643981358) (lf 10805780625)) (node (lf 1080961228892078224) (lf 139104396091565) (lf 1080961228892078224) (lf 1080961228892078224))) (node (node (lf 13624500363) (lf 15638077641) (lf 139104664527069) (lf 13624500363)) (node (lf 101715094462601) (lf 14832803989) (lf 126454038577176) (lf 101715094462601)) (node (lf 30239724199943) (lf 1859683) (lf 16241279034) (lf 30239724199943)) (node (lf 16443154581) (lf 132507057856689) (lf 16443154581) (lf 16443154581))) (node (node (lf 25840603750411) (lf 13758980237) (lf 8658067569) (lf 25840603750411)) (node (lf 10537361555) (lf 1777753) (lf 1335326) (lf 10537361555)) (node (lf 1400875) (lf 127008761233574) (lf 131956831289446) (lf 1400875)) (node (lf 16711622809) (lf 134156727763122) (lf 16711622809) (lf 16711622809)))) (node (node (node (lf 1335443) (lf 1548473) (lf 8121147507) (lf 1335443)) (node (lf 10134659219) (lf 132505178579089) (lf 3342691) (lf 10134659219)) (node (lf 423355409148067854) (lf 14765670554) (lf 16241680498) (lf 423355409148067854)) (node (lf 1450033) (lf 15839543466) (lf 1450033) (lf 1450033))) (node (node (lf 110512261243017) (lf 127008023060679) (lf 136905574121688) (lf 110512261243017)) (node (lf 30238650343447) (lf 16309182611) (lf 131951059927056) (lf 30238650343447)) (node (lf 1466531) (lf 778327) (lf 639030) (lf 1466531)) (node (lf 63225878470707) (lf 7584211047) (lf 63225878470707) (lf 63225878470707))) (node (node (lf 95118293049483) (lf 15638012041) (lf 139104597410012) (lf 95118293049483)) (node (lf 119309428007061) (lf 65426780905495) (lf 138548666662936) (lf 119309428007061)) (node (lf 126455045701766) (lf 827491) (lf 14362001486) (lf 126455045701766)) (node (lf 531455546046693398) (lf 132506990543024) (lf 531455546046693398) (lf 531455546046693398))) (node (node (lf 9664848006) (lf 15906611405) (lf 1056881) (lf 9664848006)) (node (lf 86322065875085) (lf 8120901705) (lf 639006) (lf 86322065875085)) (node (lf 7315365933) (lf 136905372803303) (lf 133057014022256) (lf 7315365933)) (node (lf 549472143847866410) (lf 68727597867093) (lf 549472143847866410) (lf 549472143847866410)))) (node (node (node (lf 13355786375) (lf 103366442483872) (lf 7986896999) (lf 13355786375)) (node (lf 14161207443) (lf 131955422757008) (lf 3187075) (lf 14161207443)) (node (lf 2214846489) (lf 1810525) (lf 475182) (lf 2214846489)) (node (lf 62125695688721) (lf 13429734148748914294828) (lf 62125695688721) (lf 62125695688721))) (node (node (lf 10403029131) (lf 117661167575174) (lf 1121530463204868280) (lf 10403029131)) (node (lf 47832447049751) (lf 14564368595) (lf 85772107743256) (lf 47832447049751)) (node (lf 1417379) (lf 6376054815) (lf 16107044918) (lf 1417379)) (node (lf 12685058227) (lf 7449927727) (lf 12685058227) (lf 12685058227))) (node (node (lf 112711552868493) (lf 1679563) (lf 1056891) (lf 112711552868493)) (node (lf 7969822190145161576596) (lf 4353854987594686316566) (lf 10469425180) (lf 7969822190145161576596)) (node (lf 12416524455) (lf 4353927054535982596166) (lf 16643981390) (lf 12416524455)) (node (lf 66524279136309) (lf 4501537042520553046066) (lf 66524279136309) (lf 66524279136309))) (node (node (lf 114910844559503) (lf 61028331806735) (lf 3350935) (lf 114910844559503)) (node (lf 103914386137229) (lf 136903762043081) (lf 16241279006) (lf 103914386137229)) (node (lf 15906218155) (lf 136904835915945) (lf 138554706460786) (lf 15906218155)) (node (lf 1548349) (lf 139104664576213) (lf 1548349) (lf 1548349)))) (node (node (node (lf 11208417415) (lf 11953940565911115726914) (lf 7986798647) (lf 11208417415)) (node (lf 1220629) (lf 12470512450370236071954) (lf 9663922192) (lf 1220629)) (node (lf 2214797329) (lf 16980353237) (lf 827438) (lf 2214797329)) (node (lf 11879653521) (lf 16980484301) (lf 11879653521) (lf 11879653521))) (node (node (lf 11476787339) (lf 14564270279) (lf 2072701) (lf 11476787339)) (node (lf 117657878806662) (lf 14832836821) (lf 10200989720) (lf 117657878806662)) (node (lf 1482925) (lf 423388948413939744) (lf 639034) (lf 1482925)) (node (lf 12416622741) (lf 4722875450107926216752) (lf 12416622741) (lf 12416622741))) (node (node (lf 1171471) (lf 6241787981) (lf 1007727) (lf 1171471)) (node (lf 1269787) (lf 972895731106496662) (lf 131951865233436) (lf 1269787)) (node (lf 15637815465) (lf 128108608643271) (lf 131955757547606) (lf 15637815465)) (node (lf 16711622837) (lf 134706483585203) (lf 16711622837) (lf 16711622837))) (node (node (lf 6493974569610265067656) (lf 4058707078016750108686) (lf 3178821) (lf 6493974569610265067656)) (node (lf 6936696433977169445004) (lf 136903761928345) (lf 442403) (lf 6936696433977169445004)) (node (lf 15906218125) (lf 136904835670185) (lf 15906218125) (lf 15906218125)) (node (lf 12685058205) (lf 139104933028021) (lf 12685058205) (lf 12685058205))))) (node (node (node (node (lf 1335431) (lf 139100905971869) (lf 1117027414004367540) (lf 1335431)) (node (lf 7674638256168252833928) (lf 5436465169) (lf 3293523) (lf 7674638256168252833928)) (node (lf 423355959239458838) (lf 14832787611) (lf 14362632278) (lf 423355959239458838)) (node (lf 495422350444281870) (lf 15906660555) (lf 495422350444281870) (lf 495422350444281870))) (node (node (lf 110511187370119) (lf 1630279) (lf 136905641238745) (lf 110511187370119)) (node (lf 117110136348821) (lf 16309215443) (lf 9664315408) (lf 117110136348821)) (node (lf 811043) (lf 139103053717661) (lf 16912449582) (lf 811043)) (node (lf 1466419) (lf 132507057627309) (lf 1466419) (lf 1466419))) (node (node (lf 7453250302387237781643) (lf 14027399305) (lf 139104664527037) (lf 7453250302387237781643)) (node (lf 119309428007063) (lf 9003002018649834406036) (lf 131951596797976) (lf 119309428007063)) (node (lf 56628540203047) (lf 13060808269526108487714) (lf 16643981370) (lf 56628540203047)) (node (lf 9002857885867424759956) (lf 132506990739664) (lf 9002857885867424759956) (lf 9002857885867424759956))) (node (node (lf 25840603750407) (lf 14832771277) (lf 1056893) (lf 25840603750407)) (node (lf 10537361547) (lf 8120901719) (lf 376862) (lf 10537361547)) (node (lf 32438747504683) (lf 1908841) (lf 133056342933606) (lf 32438747504683)) (node (lf 136901614182553) (lf 133605831098546) (lf 136901614182553) (lf 136901614182553)))) (node (node (node (lf 89070240874630) (lf 1548465) (lf 8121147495) (lf 89070240874630)) (node (lf 14161191059) (lf 132505178546321) (lf 3211625) (lf 14161191059)) (node (lf 1318945) (lf 14765605018) (lf 16644333688) (lf 1318945)) (node (lf 26941189365777) (lf 15839346858) (lf 26941189365777) (lf 26941189365777))) (node (node (lf 900812294115631238) (lf 118210990497927) (lf 136905574121656) (lf 900812294115631238)) (node (lf 47830836387863) (lf 1089988771796639890) (lf 133050571571216) (lf 47830836387863)) (node (lf 1859747) (lf 778319) (lf 14362001462) (lf 1859747)) (node (lf 98968060313746) (lf 7584211023) (lf 98968060313746) (lf 98968060313746))) (node (node (lf 112710479093899) (lf 8560262142083443769480) (lf 139104597409980) (lf 112710479093899)) (node (lf 119309428007049) (lf 4353854988144777773126) (lf 10469228572) (lf 119309428007049)) (node (lf 1384489) (lf 860261) (lf 15435874382) (lf 1384489)) (node (lf 531455546046595094) (lf 132506722107568) (lf 531455546046595094) (lf 531455546046595094))) (node (node (lf 9597698182) (lf 14832738445) (lf 3162371) (lf 9597698182)) (node (lf 103914386186389) (lf 8120901657) (lf 14362001438) (lf 103914386186389)) (node (lf 11879686315) (lf 132506789404873) (lf 136355548954736) (lf 11879686315)) (node (lf 549472143847866394) (lf 139104933028083) (lf 549472143847866394) (lf 549472143847866394)))) (node (node (node (lf 10134610055) (lf 614467) (lf 7986896983) (lf 10134610055)) (node (lf 12013756563) (lf 131955422724240) (lf 3219847) (lf 12013756563)) (node (lf 2214846481) (lf 8389369941) (lf 548910) (lf 2214846481)) (node (lf 11879686289) (lf 16980517101) (lf 11879686289) (lf 11879686289))) (node (node (lf 11476770955) (lf 126457260597382) (lf 8389615731) (lf 11476770955)) (node (lf 118207768879251) (lf 14832804051) (lf 10200793112) (lf 118207768879251)) (node (lf 1482915) (lf 6375989279) (lf 16241279030) (lf 1482915)) (node (lf 12148170901) (lf 7449731119) (lf 12148170901) (lf 12148170901))) (node (node (lf 112711552966797) (lf 1663115) (lf 1056887) (lf 112711552966797)) (node (lf 7969822186296669536392) (lf 119311441748167) (lf 10469457948) (lf 7969822186296669536392)) (node (lf 11342766217) (lf 4353927054535982596134) (lf 16912449614) (lf 11342766217)) (node (lf 66524279136297) (lf 4501537042520552914994) (lf 66524279136297) (lf 66524279136297))) (node (node (lf 97316510998665) (lf 4058707078566841499718) (lf 3178789) (lf 97316510998665)) (node (lf 121506572181645) (lf 119311441666201) (lf 16643981342) (lf 121506572181645)) (node (lf 12685025453) (lf 136905372803273) (lf 138555109113976) (lf 12685025453)) (node (lf 68723570860085) (lf 139104664576181) (lf 68723570860085) (lf 68723570860085)))) (node (node (node (lf 13355901063) (lf 1679561) (lf 7986667575) (lf 13355901063)) (node (lf 86321931657363) (lf 14430150867) (lf 10939924496) (lf 86321931657363)) (node (lf 88521223381137) (lf 14832803997) (lf 15435874350) (lf 88521223381137)) (node (lf 16174686377) (lf 16980484269) (lf 16174686377) (lf 16174686377))) (node (node (lf 13624270987) (lf 15638012103) (lf 68727732019293) (lf 13624270987)) (node (lf 84122774184073) (lf 16443449557) (lf 10201022488) (lf 84122774184073)) (node (lf 98967590600866) (lf 576512435524665376) (lf 14362001466) (lf 98967590600866)) (node (lf 16443187381) (lf 4722875450107926020144) (lf 16443187381) (lf 16443187381))) (node (node (lf 25840603766799) (lf 14027432139) (lf 974959) (lf 25840603766799)) (node (lf 32437673631771) (lf 118761685926038) (lf 133051376877596) (lf 32437673631771)) (node (lf 15637881001) (lf 127558852821190) (lf 133055269191766) (lf 15637881001)) (node (lf 136901614280857) (lf 133605898215603) (lf 136901614280857) (lf 136901614280857))) (node (node (lf 7674566190327676371080) (lf 1712209) (lf 3195205) (lf 7674566190327676371080)) (node (lf 8117288054694580748428) (lf 1117012018962530504) (lf 1335350) (lf 8117288054694580748428)) (node (lf 8707709976289488486540) (lf 1117024664621465800) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 16980091061) (lf 136905641074869) (lf 16980091061) (lf 16980091061))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9da2bcc2a705b5 0xa141d7857b865e 0x15fe12182248afb 0x16062b283b10a3d) (w 0x16041d683b50a41 0x160e02f81868b03 0xd7a1adc14706b5 0xbdc11245858692)) (q (w 0x13cc145849c8b0f 0x162e1d684608b13 0x15fa2c6c1590709 0x51c0c2458f84be) (w 0x164e13f83428b23 0xb822cac3670841 0x10442ad45978172 0x106c2b04599881e))) (q (q (w 0x146a2ccc5990ad2 0x14e22cdc5250822 0x14ba2cec411083e 0x167e2ce85610826) (w 0x168620784130a65 0x168429c841d0ad1 0x8ec12182e08b43 0x16961b483588b47)) (q (w 0xf1a2d3c1b3035d 0x81408145a9872e 0x16b615a858e8b57 0xf922d7c2f90865) (w 0x8142a445b187de 0x16d61bb842c8b67 0x16de07280e7001d 0x144400745b98a02)))) (q (q (q (w 0x1406280800e8b77 0x15322c3c2f30b0d 0x13ba2dec4ed066a 0x16f62de83370666) (w 0x16fe2aa84130a59 0x89227fc4ff001d 0xb9c29c45c18642 0xbe421845c38a5e)) (q (w 0x171e21b84428b8b 0x872283c507027d 0x144409f45c988fa 0x172e20984f68a23) (w 0xebc27645cd89d2 0x11d423c45cf89e6 0x25418644758262 0x17461f7843088f3))) (q (q (w 0xf8a2e9c097001d 0xd241c645d587de 0x17661f7842c8baf 0xf322edc46b09ed) (w 0x11ac29c45dd8746 0x147c1b685208bbf 0xb1407c80a88bc3 0xcdc27345e38382)) (q (w 0xecc27645e58a32 0x13ec00745e789e2 0x140e281800e8bd3 0x15a22f5c32301fd) (w 0x5641e7456988d6 0x9141c145ed82a6 0x136a2f7c3cd0792 0x17c62a084f101be))))) (q (q (q (q (w 0x15be236846b0add 0x17ce1218249079d 0x17d628d82e70a49 0x17de0b8817b071d) (w 0x7ba2fcc2690755 0xf403e45fb835a 0xa7c16e45fd806e 0x180617784228bff)) (q (w 0x742301c1ad07a9 0x12542374605835a 0x181e098800108ee 0x171a125c24b005d) (w 0x11bc000460983f6 0x764300446f88e2 0xf5e1f583d688e3 0xe421a5c12f0695))) (q (q (w 0xa4a300c0410086 0x182e1e483cd048a 0x183601e803f0721 0xe32307c1950781) (w 0xfa41ea4611872e 0xcbc19884ec8c27 0x185e0d681ca8c2b 0x170230cc3970899)) (q (w 0x186e18585c1863a 0x18762c380b705b9 0x187e22981c30899 0x114a310c19d00f9) (w 0x125424246238586 0xc4a23ec47d090b 0x841714495854e 0xaf41124625803a)))) (q (q (q (w 0x18a611e82de8c4f 0x5741c1462b846e 0x892316c3c7079a 0xc2416f462f857e) (w 0x89415e830c8c63 0x18d611e82248c67 0x102231bc2610619 0x18e62168433037e)) (q (w 0xf0231dc3690779 0x12e4007463d831a 0x6a40d586068973 0x13410080fc8353) (w 0x4ce099800e8357 0x146a303c2bf0899 0x74231fc5190666 0x8f411a4641828e))) (q (q (w 0x191614583428c87 0xc3a323c2a705bd 0x165a324c32104aa 0xb0c1f0464b8b0e) (w 0x193e151830d0c9b 0x1946216815f0861 0x128a314c62905c5 0xc4a329c51300be)) (q (w 0x104c23846378c6e 0x1956233846088e3 0xf2232bc34907c1 0xa1413c4659833e) (w 0xdb41e7465b875e 0x197e03081088cbb 0xe12330c39d0715 0xfe41f8813f0736)))))) (q (q (q (q (q (w 0x199614283ba8cc7 0x9da333c0b105a5 0x184085466984fe 0x19ae1b8836080c3) (w 0xcfa336c2830685 0x45425d466f862a 0x19ce18d833e8ce3 0x147c33ac3b308c1)) (q (w 0x19e621c84608cef 0x19aa33dc02301a1 0x19ae09f83ab0292 0x198c1af802106c1) (w 0xfe41fa866b0272 0x198e111834907c2 0x7ba33ec34506a9 0x69c28a843903f6))) (q (q (w 0x13ec2db84d301ba 0xc74161852707ca 0xb6a2dbc3130616 0x174c186467f846e) (w 0xf841f382c304ae 0x16de2db838709f6 0xb7a340c41d0a25 0xcea341c2db003e)) (q (w 0x19e428a468584fe 0xcb420d85270d0f 0x1a241d985188d13 0xaf4341851b0a3e) (w 0x1a262db830b063a 0x1664293863f0d0d 0xfc41fa83b30d06 0xe1c1f08519057e)))) (q (q (q (w 0x16662db851f0d12 0x193c18580430ba5 0x198c1f083e70586 0x166627d85990692) (w 0x149a2dbc46d0a41 0x16642db839708ce 0x16de341867e8b33 0x1604290846508c1)) (q (w 0x174e28f8513083a 0xefa331c41d08c1 0xb9419d467f850a 0x1a2e020816a8d13) (w 0x1a3613682630615 0x19922ccc599044a 0x8ac167466588da 0x1a4619682ce8d1f))) (q (q (w 0xe74293832d0ba5 0x146c15182250732 0xd022e9c599054e 0x10e428a46938226) (w 0xe7429385d30d2b 0x174e2cc82a3044a 0xcea1ddc2890775 0x5542194697850a)) (q (w 0xc3a34cc37506c2 0x9b41d083910d16 0xd24151822504c6 0xe8627d85990ba6) (w 0x8d2240c4810439 0x16661af83610042 0x16361af858d06c9 0x16da2e9c36d0859))))) (q (q (q (q (w 0x1132345c2850d12 0x19c4273469b87de 0x13ec00780b70ce3 0x14642f2868a8d3b) (w 0x89412a830b062a 0xc54344468b8a42 0x160419686868d3f 0x1a2c28f851b0836)) (q (w 0x1a6a345c52108da 0x1a2c29386a18b82 0x11a419d468b8742 0x95418546a3850a) (w 0xb9435183150d4b 0x89428c85e50b6e 0x1a9e34585250a42 0xf841f381b90815))) (q (q (w 0x18fc2fa86a28d53 0x95418583150a32 0x149429082250d4e 0x95430d468b8d16) (w 0xb7c05b84ba8c37 0xf32351c2e505de 0x104133816b02de 0xe3c27d86370616)) (q (w 0x11f410e46a784aa 0x894353868a88fb 0x68c250468b8742 0x16da355c1170d4f) (w 0x106c34346ad85e2 0x1ac618e869a8d5f 0xecc31f84670d5d 0x147c356851b0a32)))) (q (q (q (w 0x1ab6115857c8c7f 0xe84358863f0a4d 0x19a4316463f8d16 0x146c115857d0a42) (w 0x94428c85b70766 0x147c31f83a10616 0x179434582c3057e 0x103c1d986868c5b)) (q (w 0x1132334c51f0a4a 0x19a42938687863a 0x18fc34583a10a32 0x144a2f2c5e50c5a) (w 0x1a4c269462d816a 0x149423585e48cd3 0x44c08345e58c7e 0x16642fa85948c7f))) (q (q (w 0x3c34185250b36 0xfa427d864f012e 0xf841f882bf07ce 0xd241c585d7008a) (w 0x89227dc5e50742 0xe2c27d859584aa 0x13ee1d085e50692 0x149a345c36d078d)) (q (w 0x11ac233852507de 0x17941a483e109f6 0x52e094814a89f7 0x5aa0a6c1290299) (w 0x4b40d8416b8256 0x6be09681ae8363 0xdaa2d3c12d0b4d 0x85c129434f869e))))))) (q (q (q (q (q (q (w 0x94e1a88394842f 0xd1a10cc2190539 0x11ac2384127824e 0xd1e2368644853b) (w 0xd0a1a8c32d05a5 0xcdc32f436b865e 0x41e1988106872b 0x1182238c2e90ccd)) (q (w 0x1c33545e5883e 0x623980008c8b 0x872098c4770261 0x120210ec49708fe) (w 0x122424344738926 0x623d800088ef 0x3a094c129001d 0x4bc0074137826e))) (q (q (w 0x4ae095800e825f 0x3a096c12d001d 0x13940074135826a 0x11fe284800e88f7) (w 0x3a240c50d001d 0x134400744878a16 0x124e287800e8913 0x4fa007c49f001d)) (q (w 0x2c09f4007800e 0x36006813e8017 0x49e1a6821b024d 0xe5209fc32f0cb5) (w 0x107c238421b822e 0xe560cc816a869b 0x11c600580070259 0xb4224bc26d0799)))) (q (q (q (w 0xadc326449f816a 0xf8c15c83e689a3 0x1426209851289cb 0x17a2285c3f10ba5) (w 0x1436005800d000e 0x139a287c0b50215 0xebc230462d8c5a 0xf4e1a283d28c9b)) (q (w 0x196e0ee81e30a19 0xeaa304c6090a29 0x1a3c28f465f82ea 0x19ae05885128ccf) (w 0x17a2347c299059d 0x1a4e16f86830122 0x1abe185830d0086 0x10ec23046b1853e))) (q (q (w 0x187405c85e88d67 0x1ad632685208c3b 0x11441cf81bb0a19 0x1ae6057810a8d6f) (w 0x113235dc41508c1 0x70c20346bd87f6 0x1b0600d82e28d7f 0x1afe22686bf08a5)) (q (w 0x8920a8c151069d 0x114c193c3270652 0xca608984d3040a 0x181a1a7c16101b1) (w 0x66c2864607857a 0x1afa362c1a10d87 0x5b412946c78c0e 0xd7a0b6c4410b8e))))) (q (q (q (q (w 0xf52129c22d06de 0x12440b64441868a 0x8b41af416d88e6 0x124611682e088e7) (w 0xf1a364c34904a5 0xf22365c23f0476 0x165a366c3cd048a 0x68c1e745978466)) (q (w 0x1b461a486a88d9f 0xa4a369c3490715 0x88c1e383c90d8a 0x10841b386bf0442) (w 0x114c22683e90386 0x4400046c58a4a 0x613d82770062 0x86213bc59b0ce9))) (q (q (w 0x22e16782d30116 0x1b561d0836f0b09 0x8941b886cb0b09 0x70c1fa82550a1a) (w 0x11342eb86d302e2 0x1aa236bc39708a6 0x1b5411082270d1e 0x17d42cd851b0742)) (q (w 0x22a36cc6d70692 0x11f6139828308fa 0x1b6e11282a309f5 0x161415682310bd1) (w 0x1b6c110836f0d52 0x175c369804504aa 0xc541a486d70db2 0x149c1cb86c48db3)))) (q (q (q (w 0x17d42cd83150d8b 0x10840a884228dbb 0x14740a8c21d091e 0xfac18c83b90a2e) (w 0xb4c316851a843b 0x8a42fa859b0a36 0x17d42cd851b043a 0x1b6436e85250a46)) (q (w 0x1afa10ec2770a3e 0xc5c29383970dae 0x9dc28f821d0562 0x8762cd86b5062a) (w 0x13ea114c3eb02a1 0x1a4a13bc2a70d92 0xc3412b82550b0e 0x9541c5448f8616))) (q (q (w 0xd8a349c3990c5b 0x3942f482330c4a 0x1896185830d04ae 0x5bc250828d0795) (w 0x374273816b0436 0x9541c7830f0082 0x189414f82250732 0x8a411c842106ce)) (q (w 0xc6c18c83eb09a6 0x148c18a85170a3a 0x147c1d7852104ee 0xafc35842398766) (w 0xc661cb86190d7e 0xc6429383170471 0xebc28f852104ee 0x87418a85250766)))))) (q (q (q (q (q (w 0xaa407385e88473 0x2a1e5c30b061e 0x99403f462583fa 0x1a7405c86708db3) (w 0x142411c84608ce3 0x8b432542398a4a 0x95412b82250bd2 0x1a742cb83ca8d3b)) (q (w 0x147c24786b10552 0xc6c26984610766 0xbbc25d82e5062a 0xebc18c85208797) (w 0xf2c2938461091f 0x8e410e831507a2 0xa9c35743cb8a4a 0x148c20683ca8b2f))) (q (q (w 0x87411c82e50b2e 0xb3a10ec525062a 0xa0c14082290536 0x8a619d83b304e6) (w 0x149428b851d0d8a 0x85211cc3d10a42 0x8e4230429b8346 0x8742cd864d0a36)) (q (w 0xdbc34285a88473 0x8a428f85270b82 0x149428b851d0766 0x166c32685210a36) (w 0x166c2308239043a 0xa0c1d981508453 0x1a3c36841518502 0x54613981510562)))) (q (q (q (w 0xa040a883ed08f9 0x146c29285170a3a 0x193429086d70a4e 0x147c11485230b36) (w 0x95436d41518766 0x1b541b786d30473 0x54419d42818b0a 0x89c3474151843a)) (q (w 0x13ec1cb86ca8507 0x54426882830da2 0xecc28f83490502 0x166c32685210a36) (w 0x166c23082290a46 0x10841b386ce82a3 0x148413f82870942 0x9dc291833b07d6))) (q (q (w 0x8a629083b30a3e 0x54c2d1801d0295 0x8b41b783630b52 0x123c1cb85c10d9a) (w 0x147c13b82290a4e 0x8a629085250766 0x9de24a80e70655 0x874326822908c1)) (q (w 0x88427d415182a2 0x92416d42298da2 0xf2e27d822d0b0a 0x546292850902a1) (w 0xc4c073860909a5 0x1a8c34185e904ae 0x94a1f6c3eb05ca 0x5b412c822507a6))))) (q (q (q (q (w 0x14741f68299053e 0xee417582ed0a2e 0x5b633b852307d6 0x95c10f822104ed) (w 0x1a0c2f482a709f6 0x5b415385970d46 0x17d4172821d087a 0x52a0b6c52502a2)) (q (w 0x1b34325836302a6 0x1704190822d06de 0x5aa10ec3970632 0x9de229825982e2) (w 0x1704365861d05b9 0xc1435f427784ee 0x95412b8277053e 0x8741a5838b071a))) (q (q (w 0x12ec2fa82e5072e 0x149c292815105de 0x8b433b421d82da 0xa9c2cb82db0b82) (w 0xb940b68527043a 0x12520a8c1510bea 0x54435a416d81ce 0x14520a8c5250a12)) (q (w 0x544291821d8876 0xb7634a852684ef 0xe840ba821f0755 0xbae1a486d30722) (w 0x25c18cc1b9035d 0xd241f3830d07c2 0x144c24f84e68773 0x54422d83b90532)))) (q (q (q (w 0xee613b85f50a36 0xa0c36986d505d5 0x17d428d8229060a 0xd9411f83608453) (w 0x1409c814a87a7 0x175c12b81af02d6 0xf840dc84450da6 0xd242e083d307ce)) (q (w 0xd9c332852087db 0x1b4c2c282810726 0x8a41f683050506 0x54422d845d0772) (w 0x8a613b85f50a36 0x1482140c2850685 0x83c36642838afa 0x13ec141839708a6))) (q (q (w 0x10e4293830b04a2 0x8a428f822b0a2a 0xa0e0a8851b04ee 0x113a182c2dd02a1) (w 0x67c28683f703fe 0xee61cb86cd0332 0x1a5c29083050b82 0x17d413b8283062a)) (q (w 0x8a428f822b0d1e 0x17d428d815108b6 0x19c408384e68453 0x13ec11e82e30156) (w 0xc34185804301ba 0x8a413b82a70b2e 0xa0e36582da84ef 0x148c21c83b90a4d)))))))) (q (q (q (q (q (q (q (w 0x37c31f43058876 0xb7c05584e70773 0x1484142833b05ca 0x170419284d3060a) (w 0x10e42918527054e 0x16a2182c3150876 0xa0c1f6c2430492 0xc1428a4283872e)) (q (w 0x546114815104ee 0x8a61878099055d 0xd2a13bc3a30d7d 0xdbc2d4430586de) (w 0x36c04680a88843 0xc7c112408d81b2 0xdcc31c447d8646 0x123e269831f08fa))) (q (q (w 0xe2c1c8826d0cbd 0x134617a8224893f 0x19d2269c2850681 0x1932284c51f082a) (w 0x16a228ac51f082a 0x9fc142852106ee 0x147620c85128a2f 0xd841af80210295)) (q (w 0x17d618783870b37 0x17d4304c0dd0211 0xf3c25086ab0342 0x9fc13a8287078e) (w 0x5441d7852106da 0x18e213ac3b30a3e 0x17a415482a50c86 0x17a61af83610042)))) (q (q (q (w 0xdb42e982b90c71 0xe1c1e385ad0beb 0xc3418782570bd2 0x1a642cd45ad86da) (w 0xbc42ca830a8bd3 0x17a4321823d05ae 0x861af83610042 0xf1c0ad86c30525)) (q (w 0xffc18583870792 0x10cc2fa82210446 0xdb401085d30c72 0xe6414683c68beb) (w 0xf2435583428c3b 0xaba31fc2e5070e 0xc2c04c82b509a2 0x86c250861d0c7e))) (q (q (w 0x16b406e80210bea 0x147c290836d04ea 0x860a883b3075e 0x89213ac3770449) (w 0x1182250c2f505e2 0x148c28e84e70042 0x11ce1b984728043 0x13461af823d0b31)) (q (w 0x16b617e82fb0449 0x9fc14386a7079d 0x18e22fac15106da 0x18761b685d30586) (w 0x15fe15e82670afd 0xc542fa86890c39 0xddc31c45f582a2 0x17d433b463f8442))))) (q (q (q (q (w 0x15fc1cc83c68beb 0x147c1b6861d0942 0x17d420b84150a36 0x123a2fac52302a2) (w 0xa1418a83410226 0x1a240a885f50a42 0x17d42908285062a 0x148c2fa85210a2a)) (q (w 0x1432010c4e70042 0xff4219817702b6 0x18641b684530792 0x8a41854177872e) (w 0x5440bb86b48453 0x8920bbc5230a3a 0xca42c9448f873a 0xe5c1b683ed078e))) (q (q (w 0x1474326432985ca 0x148c0bb83290a42 0x794219417782a2 0x148c0bb85088653) (w 0x19a20bbc02109ce 0xc542e083250a2e 0x139c0a8802102ee 0x5de072830c8043)) (q (w 0x1982284c20508a5 0x2bc1a8451584aa 0x148c10e80208a2f 0x88412286388043) (w 0x14760e18408843b 0x164e1cf820908a5 0x17822fac3fd0a19 0x147a2f0c3b3075e)))) (q (q (q (w 0x1b4c28f46398d02 0xa9c12a851b0836 0x13ec1d082b5044a 0xb5c27d46438492) (w 0x16141a4823d09a2 0x8432186390cbf 0x198611f82da8c87 0xd242f4466989f6)) (q (w 0x19a233ac51f0ce3 0x8e41754669854e 0x106c28f836d06e6 0x18e211cc6690a36) (w 0xf9a175c2a70796 0x106c33a43cb855a 0x190c11c82eb0a36 0x1a8211cc02102a2))) (q (q (w 0x106c28f42eb8742 0xbd42c286398a36 0x18e2321c23d0492 0x190c216866906e6) (w 0x8411c83ef05d6 0x80c286423982a2 0x99c11242eb8376 0xa9c33085c08c73)) (q (w 0xbd427d45978b2e 0x190e0108151054e 0xa6412a86d30ccd 0x92427d83a10db6) (w 0x146c01082e50472 0x19ac25d43a18c86 0xb4c14c84fb05fa 0x147c11582e5059e)))))) (q (q (q (q (q (w 0x8411c81510cbe 0xb3e1d086430a36 0x19d211cc23908c1 0xb3c11c83b30bc2) (w 0x1f211cc1510042 0xb7411c42d380a2 0xba40f284ba8473 0xa142cb851b0676)) (q (w 0xb3c1f7842d0862 0xb760a882390042 0xbac1d0c3a5089d 0x194416e85210cb6) (w 0xb3c11c83ef0862 0x1a6a16ec1510042 0x10c416e83150d6e 0xb3c11c83ef0ca2))) (q (q (w 0x11ca010c1510042 0xe6411241518692 0xb3e0ba816a8473 0x89216ec3ff0861) (w 0xe7c22742eb87f6 0x170435e822488e7 0x147e23e830e89f7 0x165e112839d0d7d)) (q (w 0xe5c1f6860705fd 0x8601085188bc3 0x143228cc3eb0b8d 0x11442e3c20303fe) (w 0x197e13086268c87 0xf82330c0970619 0xdb4338466787e2 0x19ae15183e08cd3)))) (q (q (q (w 0xe5c1f686070449 0x19c612482fe8c0f 0x196233ac1b5035d 0xe5c366467786e2) (w 0x5de15681768d03 0x16361af82490b19 0x10ca13bc22304ed 0x3f2342c37503ce)) (q (w 0xf4431f468983fa 0x1a3e18a833c8c7f 0x190a34ac3fd0861 0x1142321c379084e) (w 0x67c28685c707fa 0x190c1e383cf074a 0x171c136844e8c87 0x9241bc8427044a))) (q (q (w 0x196c2174697857a 0x1a5c1e38445074a 0x148423585250c86 0x190e233852708da) (w 0x114c22883a305d5 0xbae1bb83790b8e 0x196c28683fd0869 0xf1c1e783a5033e)) (q (w 0x113c0cc85f4886b 0x10c22fac5c7079a 0x17d422283a50cb6 0x190c21a837905d6) (w 0x11b4290846b0a4a 0x171a21ac4670a4e 0x10ba2fac4530cb2 0xe94112865b057e))))) (q (q (q (q (w 0x15fc17585f50746 0x148423585250486 0x10d4233852708da 0x113c16182248beb) (w 0xde417585c704ce 0x113a175c2450786 0x171c28683c387fa 0x171e1e486590332)) (q (w 0x171c1d2865b0865 0x149421a85f505d6 0x149c236852108d6 0x109c22642eb88ce) (w 0x14861fb8450886b 0x82292c3f7089d 0x9b41e3402185d6 0x10d41e342eb844a))) (q (q (w 0x78c21944358746 0x171e15f84088a4f 0x5741c245f5885e 0x99402c46438492) (w 0x7404a81288cb7 0x19be337830e8d2f 0xe421a3c3470a69 0x10e4294469d8692)) (q (w 0x14b403481088d47 0x177614685dc8d4f 0x13fa355c4150d65 0x1abe003800d0016) (w 0x1ac615f82b507c1 0x26418546b58692 0x81c22846b7861e 0x14b41db85128d7b)))) (q (q (q (w 0x8040fe86ae8d7f 0x1b1612482248d87 0x1b2e1a486b509a2 0x1b460ed81e10d5d) (w 0xb8208dc11b099d 0xa4a36ac2db0d2e 0x24c09646d784be 0xc3c15b86388db7)) (q (w 0xc641f042b78626 0x18ac171463987ce 0x1b7615383e68c57 0xa9c1f081b907cd) (w 0x1b7c0d783e68dbf 0x18dc31946df854e 0xd940ac814a8c67 0xa9411246e186be))) (q (q (w 0xb7c3148632854b 0xe44167838a8dc7 0x1b9e11682248dcb 0x1292374c1950309) (w 0x51c1ac46eb832a 0x92411f82e08ddb 0x6400d83648ddf 0xb7c11686328de3)) (q (w 0xdb41b0463385c6 0x8e62f982388de7 0x10c237ac377078d 0x1b1421746f78b4e) (w 0x26c37b86c58b4e 0x1be61f783e307c2 0x1bee1ce8675089d 0x1bec37b86b10df1))))))) (q (q (q (q (q (q (w 0xfbc1f183e10136 0xf8404d86c48df3 0xe42362c6b107c6 0x19e237dc38d04c6) (w 0xb5c11a46fd88ca 0xe040b580030dc2 0x4f409d821f0732 0x18b404d86fb035e)) (q (w 0x26c36285a7085e 0x1272316c3e307c2 0x129a362c06300d2 0x1bfe36284ed00be) (w 0xa02380c0690215 0x107c168428188da 0x37c26c42d1816a 0x1992381c53d09da))) (q (q (w 0xe6c1c64665875e 0x26c31686f68e0b 0xc3a316c3e307c2 0x1c240449f893e) (w 0x1c28046f78016 0x11ea280c00d0016 0x1c1e00680070016 0x8d2384c2870681)) (q (w 0x188c203470b87a6 0x1c3601380d28c47 0x1012387c39f0719 0xa2c2a844058c46) (w 0x1540434623850e 0x1c461cb83c880ab 0x16a389c3ef089d 0x1c5603e808504d6)))) (q (q (q (w 0x2ea38bc0b106a1 0x1c1a38cc2df0d06 0x39c187471b82ea 0xec41e0471d84ae) (w 0xa5410f82968e3f 0xd7c11d85ec852b 0x34a14bc37b06c2 0x8522f6c1250056)) (q (w 0x114a390c15502a6 0xdb41e447238b82 0xe940cc86cc8e4b 0x1ca602180e88e4f) (w 0xe9439382030e45 0x1cae20c84e88e4f 0x892396c397089d 0xd24316472f851e))) (q (q (w 0x92411e85848e63 0x6bc00486e48e67 0xf841f383f30e6b 0x1a6438347378692) (w 0x1cee1d884608e73 0x8d239ac3490e69 0x1140b546338c66 0x166c11f86328e7b)) (q (w 0x25c049873d0272 0x1cfe1a480050136 0xa8c1f083f9035d 0x11ec1188255044a) (w 0x1cfe02283490e7e 0x1d0611982ab08f5 0x165411882ad08f5 0x11439f83e709ca))))) (q (q (q (q (w 0x95c23d473f8692 0x1b1413e4743855a 0x94430680390102 0x1d14330847a8e8b) (w 0x173c383815309ce 0x6e41cb839f088a 0x1d0c1f083e70d52 0x8c412083d30b7a)) (q (w 0x89c110823b045a 0xd2439f838d09da 0x25c04986328373 0x1c141c245bd800a) (w 0x8cc32285990272 0xfe41fa85bd08f6 0xe3412b82a307c2 0x1bec0dc822509ca))) (q (q (w 0x1cd20dcc3490e7e 0x139415083e107f2 0x123c35445bd8692 0x1b4c1a487410b7a) (w 0xfd4322448f8372 0x88c15183e107f2 0x2041dd849c8b7b 0x173c1c2846902ba)) (q (w 0x1a4c138826909e6 0x1bc400a85bd044a 0x13b42cc823506ce 0x1b4c0ba839309ee) (w 0x8d61a481b90722 0x8d424a8041091d 0x8d61a481b90722 0x61437f818d0101)))) (q (q (q (w 0xf3c27943bb8316 0x1274362827b0512 0xeea247c3b70102 0x183401b84e7076e) (w 0x6e41c8816509da 0xf4c0a082410476 0xc421ddc349046a 0xf9c3548097088a)) (q (w 0xeec23d82ad07c2 0x1b4c11a82210462 0x1ce20dcc3490372 0x1d0c369839102ea) (w 0xfcc1a4823d0462 0xdd438d42318372 0x16542cc86fb0da6 0xd243a08231044a))) (q (q (w 0x8c60dc83f307e2 0x15f211ac7370371 0x1a2c27984ed044e 0x8d4128825f04c6) (w 0x8d60dc83f1044a 0x1ce41a481390b35 0x8c411a823d06e6 0x8c60dc834907e6)) (q (w 0x18b204dc09b035d 0x8c60dc83490462 0x6ba11ac3490df1 0x6e4118800907e6) (w 0x98e0dc83490c5a 0x139c0a98157091d 0x5d401b87070bf2 0x1d0c1c8403789da)))))) (q (q (q (q (q (w 0x98c1f382310006 0x185401b41578692 0x114369860d044e 0x5a4383837506c2) (w 0xfcc11a823102ae 0xd240dc826307c6 0x8942f98698806f 0xd840a980370732)) (q (w 0x5a4369870706ea 0x13941f98157008a 0x6e4118826307c6 0xdbc11240378692) (w 0xc37041578732 0xb3c0dcc0370692 0x6e409e816a8463 0xab600286e084c7))) (q (q (w 0x139420583730b29 0x8c4369809b07c6 0x16141a48263087a 0xab40d7409b806e) (w 0xd2413183cb035f 0x1ba424e4231806e 0x93423d86f10102 0xe1411883b1048a)) (q (w 0x13e41f7872709e6 0x6bc1f183e70136 0x1c1c0b7817309ce 0x5040b281b904c6) (w 0x16141a4836502b2 0x7640e5409b806e 0x1b8400e80d7096e 0x173427483650282)))) (q (q (q (w 0xf8c0d381b3036e 0x1634383824d07ee 0xe5c1cf84f7070a 0x16141b28159046a) (w 0xd2404d838d006e 0x12740ca83bc835f 0xec437086f10102 0xe14122824d09ce)) (q (w 0x16141b2815906ce 0x13cc2328393006e 0xeac0be817909f2 0x26c1c681af0df6) (w 0xfc431641af8692 0xdc2c28373044a 0x6bc1a4809b0df6 0x1c1c1fc866a835f))) (q (q (w 0x5640d7870502ae 0xe3401b858506ca 0x89201bc3490136 0x10e427c409b86e6) (w 0x11ac2bb415989d6 0x9141c241af88ce 0x1304174854c8373 0xb6c11f85b68463)) (q (w 0xd4138805884c7 0x9c6080810508a6 0xb3e0cf81990e0d 0xb7c1f080930631) (w 0xc4627286b10542 0x13c418cc03709e9 0x10bc15f82388723 0x8fc21942398866))))) (q (q (q (q (w 0x10fc23043bb85b6 0xcbc23683bf0676 0x161c06d43bd850a 0xef21e5c05300ee) (w 0xfdc35e43bd8762 0x118421d8537064a 0x14b41d883bd0a76 0x167430a85df0a52)) (q (w 0x36c29782e50b5a 0xf2c29a85130d5e 0x6340d1819d00ee 0x4121dec05300a2) (w 0x14c35780a308fa 0x83c1098197033a 0x1a3c30481008797 0xa1c29643f9822e))) (q (q (w 0xfe630a82e507f2 0x102e0cf81990d5d 0x45c1fc80a3068e 0x84c1e586530946) (w 0xbf417284e9041e 0x14b21a3c6150b5a 0xfe628983cb80d2 0x42221fc39d08a5)) (q (w 0x13541e5811301be 0x13a42898615068e 0xfe427443478a52 0x37c088810888cb) (w 0x119425e852909d2 0xa142964111868e 0x994081448f8a6a 0x11f408480dd061e)))) (q (q (q (w 0x119408884d5022a 0x13a41078213043e 0x14ba088c347097a 0x44408a84a10d72) (w 0xf2c2748347097a 0x44630a84e90a26 0xd1e251828b0e3d 0x6341ff86af032e)) (q (w 0xd1a1e5c46d0a26 0x14d42368513031a 0xfcc355853689cb 0x144c1d885290d5e) (w 0x1636299853508da 0x1634272c19709c9 0x14d41e5822506e6 0x10cc0ae83670862))) (q (q (w 0xf2e08886150422 0x102c1bb83ff0449 0x44421984310796 0x10e435d43cb8422) (w 0x14ec29b83b508ce 0xdb41fe83f30a66 0x4021ffc5130816 0x37406f84d508fa)) (q (w 0x87c10784650212 0x84c30a81c50796 0x14a410881110862 0x1a4086446589d2) (w 0x3f4055852d01ba 0x135425e805301aa 0x6942328113022a 0xf2c107813d038a))))))))) (q (q (q (q (q (q (q (q (w 0x84c30a83ff02ba 0x84408884310866 0xf2e28984e90a52 0xf2c232c4e50d5d) (w 0xd9c0ae861507fe 0x84408884310866 0x102c23241118a52 0xf2c0ce83468797)) (q (w 0x144c2058535031a 0x14dc20686b2868f 0xefc0b283930bae 0x194c251828b030e) (w 0xa2e23485130762 0xf2e0cb819d0d5d 0xd1c14583690a65 0x102c29a8469031a))) (q (q (w 0x44429c85290796 0x9a41c7428b89d2 0x167c230434784be 0x4c01743ff8872) (w 0x7ec06f81ee8817 0x28c06d44658872 0x163619284d489cb 0x14d42cac1a30945)) (q (w 0xd061a084d3050e 0x71a2cec6a70a25 0x110c04e81a707d2 0x10e40fd80eb03de) (w 0x18541a0852c813b 0x3ae08885df062a 0x4320f7c2850d3d 0x3740f780d50156)))) (q (q (q (w 0xef429680fd00d2 0x13540d180a30a6a 0x45408984a3097a 0x8442ef80eb022e) (w 0xa2c0888513041e 0x3ae10984e90c2a 0x41406a83bd0815 0x7be09d80a309ca)) (q (w 0x13a4251821b0a59 0x4542ce434181ba 0x185425e80dd0817 0x185414581ef09d2) (w 0x84c0758211041e 0x894132830e83df 0x7bc0808103014e 0x3ac30a828b041e))) (q (q (w 0x28c18140a78426 0x1ad42d041ef8582 0x25c21c81b10e76 0xafc22881c70a76) (w 0xef40d183030a6a 0x7bc08081050682 0x144c1078211014e 0x177c30a828b0a52)) (q (w 0x29e088821301d6 0x14ec04ec31b0139 0x83c10881c508a2 0x4442ef86150516) (w 0x13a4089852901be 0x37c04e41ef81d6 0x10042cb409d8226 0x27429d845107ee))))) (q (q (q (q (w 0x83c10880a709aa 0x13a430a828b0a52 0x27608880eb0bbe 0x185408980df0b39) (w 0x1a9a053c52909d2 0x1641de84bd022a 0x40408280dd006a 0x83c10880a709aa)) (q (w 0x1854145813d0a26 0x87c10980eb09d2 0x102c25e40a7813a 0xa2c0f784d50146) (w 0x99627480a70c2a 0x68c29a82810a59 0x40c187803900b2 0xbbc08a826501ba))) (q (q (w 0x7bc26a80a3097a 0x83c04e821f014e 0xa2c09e81110a72 0x3ac10984e90c2a) (w 0x29e2008224813b 0x18ba075c11709d1 0x15fc391845104d2 0x77c27241118486)) (q (w 0x93406d41ef8b5a 0xc02132c3830492 0x196a145c21f0446 0xfd434340398072) (w 0xc0e00684708583 0xb421a0c4630a31 0x185401042d1866a 0xcd619a850e8043)))) (q (q (q (w 0xeea1c1c46d09a5 0xcb41a643bb85ea 0xd361748516865b 0xd0a1dec46d0c99) (w 0xc036440188d6 0xcbc1c1406b80d6 0xa06197828080db 0x138a1c1c32f0779)) (q (w 0x5c36043bd8226 0xc00280e88817 0x3a60fd8340800b 0x15aa0fdc36706ad) (w 0xe12221c5570456 0xe2a1c2c36107a6 0x5aa231c38d0e7a 0x175c369804502de))) (q (q (w 0x134e0e1842e88e3 0xeae1c686fb0755 0x143e2b383690ae5 0x1c005800d0925) (w 0xd9638583648a2f 0xe8228cc57f0619 0x1bda1d2c3a5080a 0x3424985bb07d6)) (q (w 0x4ba1f5c0070016 0x1016003800b001a 0x1022094c00d0251 0xa242a944098572) (w 0xa9c1f04289895e 0x167615386828b2f 0x11ea2ddc31b00d9 0xaf421845bd8076)))))) (q (q (q (q (q (w 0x5c2de45cd87f6 0x6560ca849c8b7b 0x10ca2e7c34109ed 0x78c1ba842f0b8e) (w 0x10402284948b8f 0xc3c06e81f2808b 0x34003812a8bf3 0x183600385028c13)) (q (w 0x14b2317c00d0016 0xf22319c54f028e 0xf3a322c42f088e 0xde4326c4330222) (w 0xe8c3914653833e 0x89232dc3fb044a 0x113c22883a30b9a 0xe8e32683770cb6))) (q (q (w 0xe8c22783c5085d 0x17361b6859a878b 0x2c003812b0c21 0xff4326c405001a) (w 0xe8c0cc8653078a 0x7fc101864c8747 0xfbc21743c58746 0x17ee21d85fa8c9b)) (q (w 0x1912329c28d0449 0xe8c1e2819f06f2 0xf16214844e8747 0x185a322c2110791) (w 0x1bdc280841d028e 0x74c096847f0baa 0x7740f184050d5e 0x78c0ee80070746)))) (q (q (q (w 0x7740f1800b0746 0x78c0ee800d0746 0x78c20285cd0746 0x77428683a303ba) (w 0xe82096c3a303c6 0x6641d183c90852 0x4b61cb812d0406 0x130a1d0c41d0acd)) (q (w 0xd621d1c0b5015a 0x7321acc147083a 0x11820e6c1ad0832 0xd402c442988d6) (w 0x14ba01ac1050202 0x1661d184bd015e 0x11fa057c00b001d 0xe8e005800d000e))) (q (q (w 0x1182261c00d0ded 0xa9c371450d8c2a 0x8fc12485788b9b 0x8ec1218578847f) (w 0x123409383568c2f 0x2dc05c812a86af 0x196e1ba8526891b 0x157a330c32508a1)) (q (w 0x9ea343c419083e 0x19b2347c22b0766 0x75423a42ed85da 0xd242ad41d583ae) (w 0xd9223ac41d0d0e 0x54c2cd466d8de2 0x38e071846e82a7 0x1432237c36d085d))))) (q (q (q (q (w 0x9541c746998872 0x774218469f8732 0xac23e46a787e6 0x1ace21f82248d57) (w 0xcfa35cc68708c1 0x1aee172833f8c2a 0x157a35ec3ef08a1 0x80c28346c18876)) (q (w 0x157c1cf87128d8b 0x7240f646e18876 0x146c1db854c83db 0x17cc13682248dc7) (w 0x119c1ff45f3879a 0x1b8c29f86150ac6 0x119c33c853e87ff 0x7b40c546e98ac6))) (q (q (w 0x15320f6c5630872 0x146c0f686f180d2 0x7b629786e90a7e 0x4c40f980e101c5) (w 0x62c0a281c90286 0x146c28285590a96 0x7dc0fc852f0872 0x146c37481ed0de2)) (q (w 0x19e2070c53f0ac6 0x14fc30a856308ce 0xdcc39985e881c7 0x18b41f886fb044a) (w 0x38c20e84750ab6 0x185429780e102ca 0x119c37183ff0d72 0x158c21c852f0c2a)))) (q (q (q (w 0x1182070c4ef0a7e 0x19aa071c6150dc6 0x5041e9822507ea 0x50e0ff86c48263) (w 0x1584235859f01c5 0x1b34160865281c7 0x15742548397079a 0x5160c68191031e)) (q (w 0x17ba032c06509dd 0x53c0c9855d072e 0x6340a280650352 0x152c0c581850022) (w 0x51c1a985050ab2 0x15740cf87108023 0x14920a7c36706d2 0x15740a18507072e))) (q (q (w 0x1c420a7c369029e 0xda40a7855d0332 0x440e7414f86ce 0x13ba008c55f028e) (w 0x1940a281a900ce 0x15642a5818b030a 0x51c2b081d70a0a 0x10ec2af81e90022)) (q (w 0x146c070859f08ba 0x72a008c52f0a7e 0x146c29781470b3e 0xd5a008c0e30022) (w 0x6140a2806583aa 0x51c2af85050ab2 0x19c0b3806480cf 0x15640a3814f0022))))))) (q (q (q (q (q (q (w 0x38428d852f0a0a 0x157c22e859f0ac2 0x4629f80e30876 0x1532032c6f10a35) (w 0x1844128855d027e 0x11740c581650d3a 0x146c21d855f0692 0x156c277806501c2)) (q (w 0x4c4071853f0022 0x442ad83490a2a 0x14fc071843b0abe 0x198c297401181c2) (w 0x4b42ae846d0762 0x19411a855a80cb 0x4428d80e10c2a 0xec430a852f0d72))) (q (q (w 0x4b42ae846d0a36 0x141a032c0e10022 0x7740f181430dc2 0x19c0fd864c80cf) (w 0x8d41a2855b028e 0x116c21d855f0df2 0x4b42ae83b100ca 0x146c297853f0022)) (q (w 0x9242e0401181c2 0x19e1cb83cc80cb 0x17ca070c05909dd 0xd1430940e3857a) (w 0x5bc0bc838e8263 0xf3c1d382748287 0xa343974145879a 0x113a0a2c145029f)))) (q (q (q (w 0x13ea0b3c1bf0376 0xa3c1e741858d26 0x8e41e4418b86de 0x64614c82d0831f) (w 0x179a0c9c22b06b5 0xf7c3164037806e 0x93401741a987ba 0x129c14284ac8393)) (q (w 0xed42a741cb8c46 0x106c29941d5876e 0x92418041d7883e 0x7a6218842f057a) (w 0x14d20d0c1a1079d 0x2c425b41ed8502 0x18220f9c2c900b2 0xec42a841f78016))) (q (q (w 0x8ac37641f9876e 0x135420984e08473 0xa361b6843284eb 0x1f2168c0510205) (w 0x3405743538052 0x10e42a140af800e 0x10ec2a943578ae2 0x82610482d086b7)) (q (w 0xb4618f80a501fd 0x81e05182070201 0xe421d3c02901a1 0x10c21c8c41d0832) (w 0x34a0efc1df07e6 0x64a1eec2bd058a 0x10742974193883e 0x12221efc1d70ab6))))) (q (q (q (q (w 0xffe0058007001a 0x2c003800d090d 0x11d61f9842e88c3 0x7da254c3450c05) (w 0x106424044ef82de 0x1abc003800b001a 0x141e39584f48a0b 0x105620c84150a65)) (q (w 0xe8620a83a10a6d 0xe9228dc11309ad 0x44c26c452f8406 0x8ac17383508a97) (w 0x80c0ff84048a9b 0x1b4420985168aa3 0x126a2acc1db03c2 0x13ca24dc113022e))) (q (q (w 0x119c2b84195832a 0xef427c455b88da 0x126c08d849c877b 0x14f403484ea8237) (w 0x157637585428937 0x13a22b0c43b09e9 0x10e428843918722 0x10e42ba45718a02)) (q (w 0x10dc2a245e98876 0x4ca2f7c5e90a92 0x107426245f384ae 0x44c25a4603897a) (w 0x46426744b5822a 0x19da25ac4b5096e 0xbbc2a34609872e 0x1a740ba86d285df)))) (q (q (q (w 0xbbe17784be82eb 0x184e0cb81a308c1 0x47608b811d096d 0x47424e81150931) (w 0x48c0cb8214823b 0x12760fe84c28933 0xc02181c3030ba9 0x19342e886b106fa)) (q (w 0x14be09e852e8603 0x41a2eac39708c5 0x80424c462381ba 0x189610086248933) (w 0x4a22c1c5830961 0x11ca094c00b000e 0x48c08044738406 0x48431282148247))) (q (q (w 0x198e360853e8ca7 0x184a2acc1e50ab1 0xccc3474613833a 0xcc619883b88667) (w 0x171a1dcc12d0a5d 0xcbc176452f8276 0xcbe234863a85db 0xe920c9c3b30325)) (q (w 0xecc11c43a5827a 0x108e23584228473 0x1c020c3c3b7030d 0x103c2124337866e) (w 0x171e21d85f8884b 0xbb22dec0910b79 0xeb419742ed88d6 0x876121821c865f)))))) (q (q (q (q (q (w 0x51211cc41b0471 0x9dc05341458336 0x14f2053c5c108a2 0x12920cdc5410456) (w 0x12fa2fcc4af0876 0x62231dc4c90876 0x7f410a466b8762 0x1a3e1af85408cf3)) (q (w 0x158a29fc2e70a7d 0xa9c185456385ce 0x15862b084ea8d63 0x1ae6280843b0985) (w 0x1b162b3843b0a81 0x1b4e2b6843b0a85 0x1b862b9843b0a8d 0x1b8417386c10a7d))) (q (q (w 0x14fe29f85468d83 0xeaa371c19d0429 0xeb423f43ab8256 0xd6c29e46e9890e) (w 0x27c08f80d086b7 0x1bb6014800a8dd7 0x3f2378c2a107c9 0x10ec29e46f7823e)) (q (w 0x35412580d08df3 0x18440b883a481ab 0x5c42ea424b8baa 0x10e40cd43a58c22) (w 0x2641f3419b8886 0x10e42ab4099812e 0x56424d80690887 0xfd61fa86f08e03)))) (q (q (q (w 0xc2a16cc2d90625 0x7cc07046f184ae 0x7ce0cc81f681c3 0xeae09781350755) (w 0x34c06c81bd0151 0x6c00b82e08153 0x1bf630a86fc8e17 0x174a384c6150e11)) (q (w 0x99c24b45d387e6 0x1c461308143092f 0x169a32ac6150ca9 0xd741f0471b8126) (w 0x45403643e1885a 0x159420e85348e3f 0x8be117864a8e57 0xf9a325c267078d))) (q (q (w 0x1cbe16f86390126 0x1cd6276828509e5 0x145a39bc46b0aa9 0x67c0cc873988d6) (w 0x162e30a858a8e77 0x12ae25581470945 0x12ca084c6150211 0x155a39ec5570e12)) (q (w 0x5940c3473f88ce 0x1d0606e8108830f 0x4223a1c0c101f9 0x1854030474580d2) (w 0x10a630a842880c3 0x1c8a0f9c19f03e5 0x10141814747872e 0x104c20c85728607))))) (q (q (q (q (w 0x14dc20685388e93 0x1854085474b8e92 0xd0e30a83428217 0xcf2086c6150219) (w 0x185419d433d8c2a 0xb5630a82d48677 0x9ea13cc61504f1 0x185413e427b8c2a)) (q (w 0x179630a85e484fb 0x22a000c6150001 0x1854200408b8c2a 0x19ce30a86728803) (w 0x15d230ac6150cdd 0x11b4233856d025a 0x1d361bc85268cdf 0x42216ec1dd05b9))) (q (q (w 0x17d43a6474f81be 0x4b409d837903c6 0x16407084e88beb 0x38614c869080b3) (w 0x9e23a8c2510af5 0x8ac1a8475384a2 0xa24307475588ae 0xa2622f8457095e)) (q (w 0xf0622f84570781 0x80c26f85bb0ae9 0x8540e185050932 0x49414283c1031a) (w 0x10c432d85530512 0xa342b6832906ce 0xe8434382f903ca 0x115c31e42898e92)))) (q (q (q (w 0x44c26f43c188be 0x8540e185050932 0xca41b384310782 0x141c144810f050a) (w 0x794146856d0cb6 0x154c3a482f90742 0x45c25743a18d0e 0x8428382890742)) (q (w 0xe8603480208513 0xe841e0c1150215 0xa2426480ad0aa6 0x95425042898a0e) (w 0x1416034827a8743 0x412283c25f0521 0x1bbc1c04327864e 0x1a2c0bc865c8b77))) (q (q (w 0x18f614485368c1f 0x1432343c27f0675 0xb4415747498762 0x1432168c325061a) (w 0x18842614757876e 0x188610081fd01e2 0x1f424c819d0985 0x1d6605f80c10146)) (q (w 0x36c3adc1db0985 0x4142bf8197033a 0x1fe3ac807f00fa 0x159a1c1c3830aa5) (w 0x1b1c1c98363065e 0x6c40e382bf0806 0x7bc06d85730c86 0x6742b684c303b6)))))))) (q (q (q (q (q (q (q (w 0x144310818d0346 0x137c07680f300a6 0x190e0f0875a81e7 0x1fc02880f3042a) (w 0x74009801f0c42 0x2440738481002e 0x1fe26f84af0992 0x90c17f82b50619)) (q (w 0x2e404280db0b5a 0x11e424040f38026 0x3d407d80f305ff 0x190c0298049042a) (w 0x24c0d840f380a2 0xaf41928403038e 0x7f40f784e50246 0x67403b84c30146))) (q (q (w 0x144029864301e6 0x6741a940f389be 0x3f410081fd0986 0x3ce26f80f30eb2) (w 0x7be07f857f01b5 0x15b429181f90df9 0x21c0f780a5029e 0xbfa1a9c5750c7a)) (q (w 0xa41a9803301f6 0x15140fe82050986 0xbfe3218017042a 0x67426180a30d11) (w 0x126217fc2ff00e6 0xbfc02882010e86 0x12bc26f807f01e6 0x45408b81130992)))) (q (q (q (w 0x17ba03fc10f09ea 0x154c1d7842905a2 0x53c112856d0b46 0x27c2b9808704ce) (w 0x3f40f282c50192 0x14410084990206 0x15b2079c63d032e 0x8140a785ef0706)) (q (w 0x6740148215010e 0x18f405280a30986 0x1272133c0f30c86 0x99c06880fd0052) (w 0x130a133c0f30c86 0x190c05180f50dc6 0x1dc33c84c285a3 0x99c16880d10052))) (q (q (w 0x12bc26f80f30c86 0x43c27a81170226 0x1dc06840f380fe 0x99e07880ed042a) (w 0xb9c2b3850f0849 0x6c00c855f06c6 0xec0dc84810e16 0x27c066807d010e)) (q (w 0x15cc2b681d30192 0x34c2bf80868037 0x20c02e810c8373 0x2d4173868701ba) (w 0x6e406782df0abe 0x11ac0828315060e 0x6c0a780868107 0x11ac04180c9014a))))) (q (q (q (q (w 0x80424c81e50ae6 0x14dc09c819700a2 0x3bc1d384c28037 0x412041c64303fa) (w 0x130c05180d10d56 0x99c0418215033a 0x12bc26f801b0c86 0x1fc08781170226)) (q (w 0x13d200dc4f501e6 0x6e00d84c9022a 0x43203fc0790209 0x2d4086408381ba) (w 0x3fc065808681e7 0xb460fc850c8197 0xc5400d806d0aa5 0x11ac337857285ff))) (q (q (w 0xd4e13f857a860f 0x11421c1c7510615 0xe5c0c243a78b82 0x10ec28641858696) (w 0x166411d835e884b 0x3b400b80d288f3 0x12060118087010a 0x11d224ec1bb09a5)) (q (w 0x16419b447583ba 0x12be00c814c80b3 0x108a269c4370a19 0xed42c841d983b2) (w 0x14ec233867289bf 0xac03b832689eb 0x7c60fa81f0864f 0x143e18587290619)))) (q (q (q (w 0x8622afc4190a19 0x8661a882d50566 0xcfa159c63d0ead 0x1a042e0456785ce) (w 0x17541d2816f08a6 0x6122bac3970c22 0x61634083970e4a 0x154c01083070565)) (q (w 0x130c18280a68567 0x4b41dc820f0496 0x17bc03385a902ba 0x36c26440a78566) (w 0x91c1f481c5053a 0x113c2ea8573080a 0x4b40cf87230222 0x17a405383970772))) (q (q (w 0x84c29b82b30a8a 0x154a053c211041e 0x114c1c983bf050a 0x15b4107818d05fe) (w 0x17a422e8455014e 0x16a053c2b30a8a 0x6c3a240338066 0x1a422e82788037)) (q (w 0xa1415985230ac2 0x37400d42118ada 0x15841088251061e 0xacc291856d05fe) (w 0x19dc2a8401b8aa6 0x1a0412587230696 0x29c00d8185072e 0x6e15985450bd2)))))) (q (q (q (q (q (w 0xe0a053c25f0db1 0x5742d441858456 0x19fc29e421180ce 0xe4c0c6845d08aa) (w 0x6c21d83970a86 0x1aca109c32508a6 0xc942294247864a 0x454240863a84f3)) (q (w 0x86c2fc8281021e 0x16e434185610d82 0xc3429e829101ba 0xc9415c83fb057e) (w 0x11441cb85430446 0xc94123821304f2 0x10f42d9801b0876 0x16ca109c01b0876))) (q (q (w 0x86e00d843b087a 0xabc04a808f01ad 0xb42d681e70b5e 0x23e1be8221043e) (w 0x35e192821b08a5 0xcbc12483630a81 0x99c272801f003a 0x4140c683270b72)) (q (w 0x48410a810104e2 0x150c1c983250b26 0x111c00d843b072e 0x7140df86e101ae) (w 0x761098221080e 0x116c17781d90a51 0x1b841f4801b0876 0x149a00ec01d0c76)))) (q (q (q (w 0x164c1fe86b906fa 0x7e109801d064a 0xd341c3822b0d1d 0xbd411e86630452) (w 0x1ae41be845b003e 0xc94110859307fa 0x10ec10980d7003a 0x10ec29e863b0036)) (q (w 0x198a00fc5610036 0x1a141dd8541030a 0x7c04785ad03ce 0xff435c853d050a) (w 0x164c10f845d003a 0xe5c2a183250426 0x198400d843b01ae 0x7e10f822e803b))) (q (q (w 0x10ec21e85b30039 0x1a043a3401d8036 0x35e1b48358811f 0x10ca03dc07b00fd) (w 0x1fe21783fb0c6a 0x38a0c2c125010d 0x11b427940e38afe 0x13c408a84c4838b)) (q (w 0x143420b863c83b3 0x84e0b0808c83cf 0x13e210dc2450a0d 0x8be2a484e30e9e) (w 0x15aa123c40f0b15 0x1cfa133c5410872 0x13e213cc737025a 0xba438b429188ce))))) (q (q (q (q (w 0x4ae04b812a853b 0xabe11083fb074d 0xace0ce81e10429 0xaca144c4190511) (w 0xc8413b42b3824a 0xae61db850484ef 0xf5a174c3ad0b49 0x104421442ef881a)) (q (w 0xc1620e864085ff 0xba2183c6e90a19 0x10dc17742e9881e 0x91e234824685df) (w 0xc9e0f081db000d 0x1482197c2850801 0x66c286434d83fe 0xf821acc41b06aa))) (q (q (w 0x22431c438387e2 0xe9e05683048113 0xee6294841d0a81 0xf5e35e817b0d35) (w 0x1ae21f0c0b70dd5 0x14da203c1bb03c6 0x1582206c5290876 0x742f74411866e)) (q (w 0xe3c1ce84a0803b 0xc3c15a80410452 0xe3a20dc2570616 0x9541ce845304b2) (w 0x2c408c841084b3 0x12842d686630c76 0x7426b8021081a 0x962058c01b0876)))) (q (q (q (w 0x2c4208c3210836 0x962058c35b0bde 0xe3c19086490082 0x96612a85ef073a) (w 0xe4c1ad86650da5 0x6ec0b383670e5a 0xff40588695085a 0x101c21843218bde)) (q (w 0x13ec1fd82af073e 0x96405885ef044a 0x17bc38786b8855f 0x1c7c2b044078696) (w 0x16ec246841b8c76 0x5a60b4835b0da6 0x17403180810bf1 0xc540b486630666))) (q (q (w 0x13bc0b8817308a6 0xe7c1428021080e 0xdf436286b906b6 0xabc1b98245049a) (w 0x20636983210bde 0x7942b084b500b1 0x20400e80b10866 0x5a622d829c80b3)) (q (w 0x1b4c05883290835 0x114c1ad83150102 0xc8435c839f02e2 0x8b402c41738bde) (w 0xe7c1ad825909f6 0x9162f783210d72 0x9141b186d500b1 0x95c04080b10042))))))) (q (q (q (q (q (q (w 0xe7c0b9838f06b6 0x1662f783210d72 0x1640b9834b0719 0x17bc19086b9073e) (w 0x2c4040843303c6 0x176202cc5ef025a 0xddc10f80590c0e 0x2c6351853a8103)) (q (w 0x1cf2031c0630041 0x6842b8417388aa 0xddc1108145051e 0x1294384853c828b) (w 0x5ce22a81730872 0x5ca0d0c5ad0651 0xc540a281a1023a 0x5ce0408377043e))) (q (q (w 0xf94070c19b01c1 0xb9417a81b30022 0xfcc216842f0e62 0x116c1bb808102e6) (w 0x197c0a1408180b2 0xaf42bf82ea82e7 0xcac136864a8343 0x684216847d07e2)) (q (w 0x1c442b841b380b2 0x1641f883f3044a 0x42122c1b306f2 0x5ac022824d86b2) (w 0x1c44349869f068a 0x99c1b3845d08aa 0x20402c81b306da 0x1c6c16f824c851f)))) (q (q (q (w 0xa8c33383e5068a 0x1154218828f044a 0xdb4133836708ba 0x20402c82450366) (w 0x9360cd8690848b 0x18dc14c801108b6 0x1a7c0b580450082 0x38c32f82250286)) (q (w 0xdb412282e5057a 0x170404080590366 0x8d41c040818102 0xc0a0a1c13b093a) (w 0x1641f786510d4e 0x91623a80588367 0x914147c1e30605 0xbf417a824903d2))) (q (q (w 0x1641f7839f0366 0x6ce02c87130b82 0x112c0b3828f00b1 0x17420b3c1b30406) (w 0x59c32681b38492 0x12fa0b3c0590b82 0x2220f4c4cd0872 0x116c16a82190532)) (q (w 0x11dc33e805907a2 0xd52044c45b08ba 0x1174044848b024e 0x66c133805907a2) (w 0x4422d80b1016a 0xd9c1b9823f02b2 0x99a044c16700b2 0x11741a2834906aa))))) (q (q (q (q (w 0xbd42bc412788b6 0x89c2c2819b0022 0x95c0b6421980b2 0x8fe221853c82db) (w 0x10ca122c32d03d1 0x5a4008428f8112 0xa3c17e82f503d2 0x2c40b380890432)) (q (w 0xef4117408982ce 0x11f401084390e02 0xd5a0b4c1670112 0x562117c23f00da) (w 0x135c117828f8226 0x20418a816908fa 0x7a20b4c08902ce 0x1b408c822f83ca))) (q (q (w 0x11f42718169047e 0x10e40408357062a 0x4540ac429d82ce 0xd5c03681e503d2) (w 0xa740448081062a 0x42044c167047e 0xa76113819b0af2 0x14f2117c115045d)) (q (w 0x5a40ac822f00da 0x2240408357062a 0xfcc216408182ce 0x22602c8377028a) (w 0x38622d80e10615 0xbe400882e50102 0x16b412a805902ea 0x20412a80e0828b)))) (q (q (q (w 0x59e34e824c81c3 0x4422d800302d6 0x1040b3416984aa 0x16422d81690266) (w 0xa6418786b70022 0x15c404082550616 0x16b417c82e5028a 0x49e1b381268083)) (q (w 0x3841a481a907c5 0x104185805907e6 0x95417282f90022 0xa2a020c0810b5a) (w 0x912070c0410592 0x10416486cb0336 0x106058805901c2 0x12ca070c28506ad))) (q (q (w 0x1ac20a2c4a50872 0x16402080110742 0x4bc1f340418102 0xb7c18686db0122) (w 0x1ac4153868304ae 0x59c356801082cf 0x99c040823f04a2 0x1641a4804100b2)) (q (w 0xd5c1a986f482d3 0xf941f8822502d2 0x8fc12a825108ba 0x1041a4829d070e) (w 0x104216416980b2 0xa740b483db024e 0x49e02080590692 0x18c0a2808901c1)))))) (q (q (q (q (w 0x10422e857b04fa 0x862031c23f04a2 0x59c008819b06e6 0x18c02c80810082) (w 0x49c3338063844a 0x18a044c25500b2 0x95402c80890546 0x135c21c84e280c7)) (q (w 0x3861f882248113 0x840ac870101e5 0x1040b380110162 0x20418780dd00b2) (w 0xad4185404180c6 0xe1c3268249044a 0x16b425081e30602 0xfbc34d839d0ca2))) (q (q (w 0x18e020808100b2 0x6ec24e81b30285 0x1af41cb80630606 0x20402083d70d36) (w 0x8c169404180b2 0xdb40d0861c80b3 0x3640de80d280c7 0x3ce0ad800c8103)) (q (w 0x1942019c0330109 0x9a432e412787de 0x17c3a741438e4a 0x5a61a4809882b7) (w 0x7220bac2a70815 0x1ccc112419b82c2 0xb9c20041a98d6a 0x12b402f84f28367)))) (q (q (q (w 0x5fc136810280bf 0xa2428641bb80ae 0xd840af8384837b 0x7260a8822482bf) (w 0x8660a184a10a16 0x8be09484050de5 0x91620c83490c79 0xdb4122815306c1)) (q (w 0x4420c863d0432 0x68c2c14153883e 0x1bec18882248433 0x117c10c825302ca) (w 0x106431e841f0022 0x634209815309ee 0xc3210cc021048a 0x4415386df0132))) (q (q (w 0x91420c863d083e 0x91410c80e2848b 0x11f419882748433 0x191c2bc80ab045a) (w 0x54c12284f70432 0x18f420f80110826 0x44c27841538832 0x5e40794219883a)) (w 0x5b437a83cf08fe 0xbd421681bf0b3a 0xa9c23e83770776 0x1e7))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,8295777898883607280199393268129810),(2,10470252679),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(8,1753174),(13,1982578),(14,16241631355),(15,118210990121095),(16,46),(25,4219246330294658346999938901188744),(26,544755279439118145865691332752),(27,16308363294),(28,111611974123661),(32,2039931),(34,133605092581515),(42,62871706577759590912499848),(44,435807185773817442327222927495),(47,1080943082922696719),(48,355801964828868625),(49,76171514204273961841959112),(50,139103859089625),(51,139104395854000),(53,1179791),(54,62128581632032),(61,66498631664601462463430801),(63,9335174025161289031864),(64,7969808679346279465096),(65,85214231707662),(68,138548935090204),(69,102158585702496302587871302),(70,534854176828936409132123234440),(71,139104395690160),(76,133605830647955),(77,1121524415823773900),(78,1450038),(83,7564079388915934544008),(84,534854175943384603354314457224),(87,810742502202146832),(88,16912441398),(101,36558171682005433899783182154179158156),(106,455612715245090992391564951686),(107,36574175502955779451183151),(112,1121531013698781384),(113,132505983983792),(116,4612231017210392829981),(117,3624149009),(121,5050921703014625759845509823176806),(131,17594266632214),(132,17594266632206),(133,17594266599438),(134,17044175241230),(136,139102785249468),(141,10470162465),(142,10201727009),(145,8117414155484147122321),(147,1139547611231617193),(148,98967590600871),(149,806238351946498182),(150,16980582641),(151,124804368777350),(152,9039926980311222476850),(153,92918531571846),(154,95117554827398),(155,99515601338502),(159,62127709175822),(161,1121528813870227632),(162,138548129783824),(165,11275657350),(166,15436406918),(167,132505379938449),(168,1121529913381937353),(169,1085494511775735863),(171,1085497817962438868),(172,16912441374),(173,2176927487474480160785),(175,9150666051479267647654),(179,133605428494551),(180,133606166192275),(181,11544125578),(182,133605092466827),(185,995414828083716269),(186,133605092352135),(187,133605428011155),(194,7674638252319962136712),(195,770158970211262478),(197,1085494517279621265),(199,1121528813937164464),(200,950307905725718559),(201,3800470679781707800623),(202,1080943078694838302),(205,128102769434758),(208,1085495068377948360),(212,133606166700236),(213,6383294111765882896523),(215,16913465473),(216,16241811602),(217,66526292607008),(220,4482848325663525781442146834940040),(221,507612242114560930430376452250),(222,1089941486756020279),(226,16107184158),(228,9187573050424830886092),(229,16107307089),(230,517946396499173398),(234,15435948079),(235,15436013655),(236,126454038577185),(239,1121529912375025817),(243,1089941486756020311),(244,138548666654744),(246,1080912294382583840),(247,4239479217460481894408915371786376),(248,851247403742085146),(249,132503232192683),(251,98967590625448),(252,16107036719),(253,8596714223584733315110),(259,76472675473257231524511897),(260,76472675437228434505547921),(264,139104395853993),(265,4726336291827668145193789743661209),(267,181424519471114),(268,1035893338928324637),(269,131957033410763),(270,1135044011537080521),(276,1089992070465749194),(279,9187564043223227007144),(280,117657945448526),(282,139104933011687),(284,3837386685927263756335),(287,16912441422),(291,67078330392679),(293,1139547061408899298),(300,16242024571),(305,1049465171511795922),(306,614088687900872197106937569428),(307,138553901146214),(312,626464157735231702525732356240),(314,136349911801884),(315,1139547061408899277),(316,16174293070),(317,495439944778039310),(320,62128313196576),(321,1139543211306008777),(324,16241319991),(326,1121528813870317752),(327,138546719760413),(328,16912490526),(330,16107839632),(331,1085494518957547689),(333,1085470876638642321),(338,116012168577171),(342,127008761233555),(345,103365435662481),(347,114912522731674),(348,360331405596942367),(352,139104530301141),(359,132503232192542),(360,1080934287501344815),(361,53199119357155448965939336),(364,968384983914987671),(366,136903694917813),(372,544997684231585830),(374,66525755678752),(375,563016481592983602),(383,67078330368087),(386,463901001544753174),(387,594280737478681213076761428086),(392,133605831139541),(396,15503081502),(403,101716369547399),(404,136904768684185),(407,544997683225026592),(409,463918595744325646),(410,391843406298734606),(411,355810211233259542),(413,70374918914128),(414,50583441113120),(415,70374918914080),(416,563016481593065532),(417,70374650413088),(419,14027432106),(421,16242229475),(422,139104530170037),(423,70427898814747242860322966),(424,531473140380385302),(434,1040455773099180166),(437,576509136184401952),(449,75264598429080764441837767),(450,9150666051479267508390),(456,974878),(458,132503030816906),(465,1035926881885814886),(466,139104396001469),(467,3800277004654618075161),(469,1135039057291722886),(476,15436013626),(478,138548935098401),(480,17044108132366),(481,1139547610761625781),(482,9335174027362258354361),(485,98967925956662),(489,127008761258150),(494,8154420235271450837128),(495,15436791927),(496,64986551913254707258335368),(501,76171477310752275358351477),(502,139104395927753),(506,1139544310817661106),(508,3624132623),(511,810742502202245148),(514,124806650757288),(516,1135041812513841332),(518,16241352758),(520,1139547611164516557),(522,15436013683),(528,1139543212379734217),(529,545000433883217976),(530,576525631207882811),(538,76473745654662473696542925),(543,139102986543292),(544,8375371313497647243314),(560,1080962878159519856),(561,15839543468),(562,562982392370028573),(567,1121530463808970936),(568,133606502359217),(569,16980541613),(572,1044962122311319761),(573,80273610948638),(574,14832697501),(575,1035908187906162790),(578,3187027),(579,1080944184179867760),(580,702641815480746012),(583,16106790966),(584,1040450275608436886),(585,1116972981198831736),(586,133605092835482),(587,132505983885488),(588,101166680875153),(589,3892699151),(590,136904768463029),(591,1135039062660956314),(592,136903762043084),(596,68611041800172726217302071),(597,1035907082286850064),(599,15436406927),(602,10470228001),(604,684627416971264024),(616,1044962122311344342),(617,576529479699947630),(623,463901001410535466),(626,65288783476248604570755208),(631,98967926169768),(634,1134955488233127965),(639,80273610948662),(640,98967590600762),(641,80273610948686),(644,139104060407965),(646,70376932425838),(647,120960373194898),(648,1135006073687965820),(650,16980394189),(651,1116991675178483832),(652,119311106187418),(653,85765799551007),(654,1135041812513849533),(655,111064097464474),(658,1139544312226742453),(663,1135044011537260713),(671,136353803870266),(677,85767141728287),(678,4464643547224429158422),(680,139103456174248),(684,101716369547383),(685,16913399937),(686,1080943079298834479),(687,576527830231138359),(688,16241352734),(689,1135024762164027481),(691,576527278931632160),(692,136354877939814),(695,16644964481),(698,16980517090),(700,133605160050886),(702,62127709175878),(703,14832836817),(704,16108011631),(706,133606233923782),(707,119311441690777),(708,131951059673118),(710,139103052415004),(711,119311240405195),(713,139102986281117),(714,132503029858320),(715,134156727894231),(717,127558852821160),(718,133605160050823),(719,16644751479),(720,16644882551),(721,118211527385238),(723,12416606354),(725,9335043381186522202252),(726,136903761952921),(727,1121523864993988761),(728,1139547611231568050),(730,1121530463808848073),(731,1035946675981140168),(734,85222285762590),(735,16643973198),(736,16980353224),(737,136353803870262),(738,1121530462063755417),(739,8117477182782809980970),(740,14315123807345938333762),(741,136347428249630),(742,133605092442262),(743,9150148073741452017694),(744,1139547611231617208),(745,9187573055923462799541),(746,139104396001452),(747,133606502359210),(748,1139547611231748312),(749,16644055070),(750,1139543210634641553),(751,16644055094),(752,1139547061341593814),(753,121508719665298),(754,576527829895405623),(755,15435948062),(757,7563885732483294199948),(758,7969898747490334834833),(759,16913416315),(760,126454307012635),(761,111611772813446),(762,136905439977641),(763,13557538989),(765,517946946456313882),(766,6494024117452704669832),(767,972895731307823254),(768,15167873163),(769,126454038716440),(770,4353949547791886106646),(771,139104395927756),(772,139104396042409),(773,1085497266260017296),(774,6641602578040122064974),(775,1121528813870252205),(776,139104396001450),(777,98967925956720),(778,909811795714834464),(779,133605092892873),(780,139104597450972),(781,139102315454664),(782,76171514204273961841959128),(783,139104060407989),(785,85214298890262),(786,103915124400267),(787,121510599164104),(788,118211594494102),(789,1035946125889290374),(790,136905574211810),(791,98967590600782),(792,972895730636382358),(793,126449072070695),(795,14094540954),(796,133605831098514),(797,133051108515864),(798,16241320050),(799,9298280541962477576307),(800,4353895502396998934550),(802,132506990739641),(803,133605160050838),(806,1139547611231748280),(807,133605831123098),(808,136905573990569),(809,6789194545029046280331),(810,68727664984174),(811,134156727935186),(812,132506990739625),(813,136904701575337),(820,1121529914053157080),(821,508933149326360590),(822,1040455773099180175),(824,1117020815256895700),(826,12685041810),(829,55616491349509745386070151),(832,139104395796656),(833,118761685926023),(837,1121528814205984976),(838,15906521293),(841,16175087821),(842,1139547609419415733),(843,116009685147786),(844,576529479699906619),(847,16174915754),(848,1139547611231781064),(850,14765670605),(851,136905506881717),(852,9298276039463033012434),(855,98967590600758),(856,133605428486346),(861,119305602301984),(863,909366),(865,103915124400182),(868,1094507216106086601),(869,1094501717608415436),(870,132506990485680),(871,132506722107537),(872,101716369547318),(875,114912589840528),(878,133605831139506),(879,133605831139474),(882,15168258186),(883,1040449725651321031),(886,6641602569793717756041),(887,128107534688406),(888,14765670539),(889,1121528813870399654),(891,56825306493165181198278796),(892,8255332430),(893,15168282794),(894,563014832191553595),(895,9664061455),(896,138546719875087),(897,10469621787),(898,132506319167658),(899,98967590600734),(901,118761685377159),(902,65289410570967669760229511),(904,132505983885485),(906,435806883542358030672054009992),(908,972895731106119826),(909,12416606359),(910,14765236363),(912,103365435777184),(914,1121528814205984944),(915,16980517037),(917,131956831346800),(918,139104597450940),(919,1094498968762245330),(922,16106790942),(924,1116991675178483841),(925,1117025210820075649),(927,16912490574),(928,85214298890254),(932,576527830432489519),(933,16644980855),(934,136905372663977),(935,265729972281516046),(937,914291202865094670),(938,4759723890163034218518),(939,576527830432210991)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2253289,get4 s2253289 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2253289 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x87c11082830655 0x1aec07982a70b6e 0x115c07984db0432 0xc540a985a1083a) (w 0x106431e841f0022 0x15fc30b85b681e7 0x107c00882a701e6 0x3ce0a984190c7a)) (q (w 0x107c00886a50941 0x59c0a985a101e6 0x18f420f8011054e 0x16da079c0f30832) (w 0x54e11082f10542 0x95435883150675 0xa1422b82e50942 0x3cc395841d0a9e))) (q (q (w 0x4420c863d0b42 0x7640364179883e 0xcac0b6847f016e 0x98c18a821f0bb2) (w 0x191c2ce81670b6e 0x3cc395854f02f2 0x107c00882a70b42 0x54c20e84190c7a)) (q (w 0x18f420f80110b42 0x109c31641538832 0x5b631c82d706be 0x195c09c84270b35) (w 0x2415586fb02d6 0x320b5c16d0942 0xb6a006c1fd0402 0x5b625082250706)))) (q (q (q (w 0xc4a065c11f0195 0x11e208fc7410ea6 0x14320bcc60f06da 0x6f425e41bf83d2) (w 0xd2434986ca837b 0x9161db84c08433 0x16aa126c3df0a19 0x1b3c1684253864a)) (q (w 0x1c7423e85a30dde 0xa2412984cd08ce 0x39c05d85cd0c76 0x12f400180090092) (w 0x7a40de42538976 0x6fa0dec4cd08ce 0x1cba0dfc4cd08ce 0x104c1a484cb02d6))) (q (q (w 0x6f415381bf0c06 0x5ae25d8245097a 0x6f6191831f0391 0x12841718013014d) (w 0x12e438c81750466 0xa9c0de830b02ee 0x12f420984cb0512 0x14240b540138c06)) (q (w 0x29e0bb86df070e 0x29c0bac32502d5 0x131c034813e814f 0x114c1c486110982) (w 0xd2c0b58325040a 0x12ec25b8251014e 0x1ac41a586e4814f 0x6f636e801a827f))))) (q (q (q (q (w 0x94c0538175027d 0x132c09684c6814f 0x59a09fc46b08da 0x1d2425d41758352) (w 0xe5c26381750c76 0x814229813f087e 0x4c053816b064a 0x43c25a811d04a6)) (q (w 0x119c09f84cc8027 0x4fe2368534814f 0x5ae27b81170961 0x15aa0dfc4670a21) (w 0x119c25941c988ce 0x916233853a83d3 0x1522128c46b0a8d 0x119c271425388ce))) (q (q (w 0x9a60c684de84c7 0x1ce213ec3e70035 0x176a141c20303fe 0x11b42a1428980d2) (w 0xa7623684dc8517 0x17a155c46d08c1 0x11b42b2405f88da 0xa7402f874e855f)) (q (w 0xa7622b864080bf 0xd2a0c3c1870719 0xe3c1c682610136 0x112410a815d09de) (w 0x156c1fe85d1088a 0xd2a04dc4310586 0x1c441c581bf0d4e 0xddc112839904c2)))) (q (q (q (w 0x26c096874d051a 0x118a04dc4310586 0x98609e86a70696 0x1c1412f80e10695) (w 0xf3410a81710bee 0x10c413081bf0332 0x386146874d025a 0xe640df82dd0449)) (q (w 0x1d341bb80e10736 0x57410a40e1825a 0x156c1cf84470556 0x81410982aa84c3) (w 0xfec13084530406 0x26c070855b07fa 0x26e0f283290862 0x6140e5811b0679))) (q (q (w 0x81418a857f04de 0x5740b0844f089a 0x16b41ce82e5084e 0x193420840e18ab6) (w 0x16b40f282ab01c2 0x5cc10a40e18ab6 0xf0a0b9c20308a6 0xe740b980e103fe)) (q (w 0xbf40f2855b0b5a 0x11c411440e18136 0xdb424e8399042a 0x5cc0f9834682e7) (w 0x1a2c0d0858f0e4a 0x1cfc3aa81c906da 0x9142d680b50732 0x44070812d0522)))))) (q (q (q (q (q (w 0xb9417e82f905f6 0x71204dc1e50136 0x494087828b00be 0x98a02fc09b0242) (w 0xa4412981e902b6 0x494090805f025a 0x9e202fc09b021e 0x2b41e0809b80d2)) (q (w 0x29c09682450522 0x4c42cd40e180be 0x196c22b8455085a 0x56e10683c48263) (w 0xaac10185c1087d 0x87c1ce815b0d2a 0xa2c0d681310cb6 0x4fc2ad82350036))) (q (q (w 0x11cc155415b81c2 0xdcc11283fb05ba 0x6c0d6813102b6 0xa2c2ad82350cb6) (w 0xaaa098c0e1027e 0x11cc218865103ba 0x181400d415b8ab6 0xabc0a3815b07de)) (q (w 0xa2c0e280ad0262 0x115c070813f0ab6 0x712070c05f014e 0x4c6053813f074e) (w 0x4c415784410b35 0x109c1f7801b035a 0x1154155847307d2 0xa2c2ad80e108ae)))) (q (q (q (w 0x189a098c05f027e 0x113c2288249073a 0x7740ff83fd085e 0x196032842e82b7) (w 0x111400d84a908c5 0x115403283e907de 0x4e409f828b08ae 0x156c0ad813103c6)) (q (w 0x1104231406581c2 0xa2c0d6845708aa 0xe1c1144173827e 0xd7c32082ae8397) (w 0xe74250807f0396 0xfbc00d81ad02e6 0x115c1f482bf084e 0x4fc0e280ad0516))) (q (q (w 0x78c09c805f014e 0x3842ad815b0262 0x16c400d407f80ca 0xad40e881a7035a) (w 0xe741578225028e 0x10bc226824906ea 0x4c40f1806500fe 0xa2c0e280ad02b6)) (q (w 0x29c22b813f0ab6 0x722032c0e100be 0x6fc0ee846f0c82 0x115c00d85f5035a) (w 0x91414880ad04a6 0xe6c02f80a7025a 0x1d5439f407f80ca 0x4403f81a90392))))) (q (q (q (q (w 0x38417283990942 0x4b41228291015a 0x1fe02f80a700ca 0x476087829b0239) (w 0xd1422c845703f5 0x18b41a481c9028e 0x4c6032812d048a 0xa7209cc645085d)) (q (w 0x4c40e4801b035a 0x94c03f813906da 0x4b41228291015a 0x1fe02f80a700ca) (w 0x83c04d811d0215 0x91414880ad0792 0xd8c0e4409b814e 0x1bfc0c48141028e))) (q (q (w 0x8940c681a3047a 0x109c04d8399031e 0x91403f842b057e 0x17c0708065025a) (w 0x6b4128405f88b2 0x177c22b845507aa 0x149400d872d07d2 0xa0c04781990e72)) (q (w 0x15bc0d783970c12 0xd140c3406580be 0x63413c828900ca 0xe5c3048283011e) (w 0x19602f856f035e 0x15a42ef8269011d 0x15bc308816500ca 0x15bc1d2805f035e)))) (q (q (q (w 0x196203fc05f035e 0x116422b855103f6 0x51c2b781af072e 0xd1402f85df0ad2) (w 0x1cea04dc06500fe 0xd2c04d808f0a4a 0x6bc1cb806500fe 0x17e010805f0ade)) (q (w 0x17c34c40658a1a 0x23e02f875680ff 0x179204dc05f0499 0x17c2af40a780be) (w 0x4762eb801a81c3 0x134a098c05f0849 0xa9c00d413980be 0x56e1f9801a827f))) (q (q (w 0x6a0b9c3f70035 0xd2400d418787ca 0x6361e884028313 0xd0a0c7c3d90035) (w 0x17c19f41af80be 0x7161f7801a837f 0x6a0e4c2a10035 0x17c1df41cb8546)) (q (w 0x6c61e881b083bb 0xd2a0f1c4950035 0x193c00d41e987a2 0x7ee354801a83e7) (w 0x6a109c05f06d5 0x161400d42458d92 0x936160801a8493 0x6a128c3d10c39))))))) (q (q (q (q (q (q (w 0x19a400d415182a2 0x9862bc801a84a7 0x872114c3d10451 0x5dc00d421d87a2) (w 0x98e36f801a82ef 0x6a134c3d10a39 0x167400d426f8d96 0xa0e2cb801a84f3)) (q (w 0x6a144c3d107d5 0xf44297428b8622 0xa6e31c801a8523 0x6a022c0450035) (w 0x173400d429d8d42 0x8d611a801a8543 0xc1a01bc0370035 0xf442f742a380be))) (q (q (w 0xaae1fa801a854f 0x1852125c3d10495 0xf4413b42af80be 0xb061e8856084ef) (w 0x1d2a04cc0990035 0x1ac400d42c987a2 0xb562e9801a85a3 0x102216bc3d10be9)) (q (w 0x17c2b342dd87a2 0xf4402f81e685cf 0x79e1e8825880bf 0x6a0b3c1670035) (w 0xf442064259869a 0x49e093801a85d7 0x104200ec3d10039 0xf4403142f187a2)))) (q (q (q (w 0x5a60b4801a80c7 0x6a0d4c1a90035 0x191c00d416d82da 0x86610c801a85f7) (w 0x6a0bac1750035 0x77c00d43018a4a 0x77e20a80648037 0x192181c2c900c9)) (q (w 0xc540df40f381e6 0xc46140852c860f 0xc1a189c6bf00c9 0xbac181431f85ca) (w 0xcae35f83028643 0xbc4250432d85d6 0xb9408c84f5065a 0xc6c074411989aa))) (q (q (w 0xbe4164813081d3 0x1afc2948119097a 0x181a178c5e10233 0x9fc29a82f1086a) (w 0xc4418a82e5035e 0xccc29942f185ca 0xcce08984e88663 0x6fa178c4d505e2)) (q (w 0xbc426a82e50666 0xbc608384e8837f 0x105c0df81390a75 0x46635f81190022) (w 0x46209cc09d0429 0xcae19581bf803a 0x45425e81e50271 0xf2c01481848677))))) (q (q (q (q (w 0x128c07d81fd0d86 0x45408b833b097a 0x15fc2748119063e 0x4660df86bf0606) (w 0x6fe00882910661 0x10bc268818f0615 0x6fc03281d706ea 0x15fc12f83f90a5a)) (q (w 0x14c008818504fe 0x13a435f85ad05f2 0x1b0c01482050082 0x147a0dfc1e5042a) (w 0x2940c2822504be 0x36c1be80ef01ea 0x1b0c01481bf0866 0x854274811309aa))) (q (q (w 0x13a20dfc10f03ca 0x16320ebc4bd022a 0x164c36842918666 0xa4408782050272) (w 0xa4619984d48273 0x128a09cc1d70272 0x28c1e540eb81d6 0x43c04e80848607)) (q (w 0x43c07a8214813b 0x3c428c431f8522 0x90c11282b5042a 0x9ac087831f01b6) (w 0xf2a03cc0790522 0x15fc03d80f183fa 0xc0c148810f01b6 0x43c04e807900fa)))) (q (q (q (w 0xcac168407b8522 0x58c06c821b0ce2 0xa443618019002e 0xc3a00cc10f042a) (w 0x3bc00c84ff007e 0x53c10a81bf01f2 0x1ec03a80a5013e 0x13fa00cc10f0522)) (q (w 0x1d601d8091002e 0x1e400c81ef01a2 0x6603d8291021e 0x43c04380f10ded) (w 0x3ec18640798522 0x24403c8073042a 0x6414884ff012a 0x1ec08780d1002e))) (q (q (w 0x3fc08c81e280e7 0x12401f803b017a 0x34400b80730012 0x1ec148810f01b6) (w 0x43c18f8086807f 0xa4200cc03f0032 0x6601f80190606 0xf2c36181b90209)) (q (w 0xa4408781db03c2 0x19201fc0cd018e 0x14401f40738162 0xfe00c82910da2) (w 0x6414880510da1 0x1f403a80fc80f3 0x76c0f083cb0d86 0x640608291021e)))))) (q (q (q (q (q (w 0x2c417f407580f2 0x1c2c00883af0272 0x1f400c81e50a72 0x21c296814f0a6a) (w 0x29403c80810796 0xfc087807501a6 0xbfc008407b8522 0x6ec05882250b46)) (q (w 0x1ec27f803d0076 0x53c2968535075e 0x14e4361808700fa 0x7940f086d10796) (w 0x34c04080a5013e 0x6401f807900ea 0x661488139021e 0x6401486c30521))) (q (q (w 0xac23e82908077 0xf2c10a403d8032 0xa4408780a30192 0x1dc3688214807f) (w 0xfc01e810500a2 0xa4408780190076 0x1ca00cc1d701d6 0x104032403b875e)) (q (w 0xfe06e85fa807b 0x53c112802b0309 0x16c18e80758346 0x68c2ee40778012) (w 0x1e403b84b480f3 0x1de19287270236 0x1ee193802301b5 0x1f60ed81e10015)))) (q (q (q (w 0x85406d81ff0dd9 0xb1403d847b00fa 0xac0194081857a 0x2040a7822500ea) (w 0x1e40d18077096a 0xce393810f0236 0xf24005816101b5 0x112c2f181ff01c6)) (q (w 0x1222040c07d042a 0x5c38a40958226 0x254011807507ba 0xcc25a808100b6) (w 0x46c0d180790e4e 0x3a019c077021e 0xc94019400f822e 0x16e390814a8067))) (q (q (w 0x1d621d83b101c1 0x44c26b84dd0042 0x6418340778272 0x26404982a080f3) (w 0x1e2040c263037a 0x181c039407985ca 0x84c2d082850a6a 0x8cc29682550942)) (q (w 0xb4409f801905c6 0x24e13c86bf05ca 0x6404980ab05e1 0x24e09f830d01ba) (w 0x8dc1ae83c703d9 0x163c112868d0a5a 0x61c11e82e5057e 0x24404b82e305f6))))) (q (q (q (q (w 0xc34021809309fe 0x20409f801905a2 0xcdc289404380f2 0x13a429680ab0032) (w 0x1b2021c04305f6 0xc4241821704b6 0x13f42be827b0002 0xa141d780190a56)) (q (w 0xa340aa86ae8003 0xc616a86f302f2 0x1e62e484850115 0xc5c11284210a75) (w 0x97413f80790562 0x14c417382ed035e 0x10c00880190a56 0x167c2e181890d26))) (q (q (w 0x62410c80310a72 0xf7c03940318086 0x14d401885330766 0x10c00880b30002) (w 0x7141f685b48063 0x19a039c397053a 0x6bc13f82870b2a 0x14d401880730b86)) (q (w 0x4405980190002 0xcbc29c40018086 0x6429a803b046a 0x8ac29982cb059a) (w 0xc600080430022 0x8940e582ad0535 0x924018869306de 0x89c11585330312)))) (q (q (q (w 0x602180110002 0x42018c27f035d 0x19420b82c90942 0x181c0f6403b8d7e) (w 0xec21b853b0a5a 0xc4a01dc01905ca 0xc4345407385d6 0x6417285350732)) (q (w 0x1cc20a832d0076 0xc600c82e50622 0x16f2012c02501a1 0xee02e80ab0106) (w 0x77202ec5630aed 0x48407f40738726 0x20e007847a80f3 0x22e2758115097d))) (q (q (w 0x151a048c1530771 0x4842f5409385d2 0x39c2c38095809e 0xc05d80bd0186) (w 0xa7c23e86f0812f 0x2f404a802d044a 0x71a04ac0030176 0x9840d88325031a)) (q (w 0x13402481a48133 0x254329862501fa 0xc05d8121018a 0x36c0d5807c812b) (w 0xc05d8121012a 0x95c0234095812e 0x1340b7849900d6 0x17ca023c121042a)))))))) (q (q (q (q (q (q (q (w 0x3dc187406b8006 0xa5416c824e813b 0x1ac04e810308fa 0x2c0ae82b3017e) (w 0x48406082150146 0x30404b80bd008e 0x11e00180bb012a 0x1c72035c09100c9)) (q (w 0x11c04a809781f2 0x2560fc8020808f 0x16ba023c0e7008d 0xa4149409d86f2) (w 0x25c06d40b3805a 0xf3c1cc85870166 0x7840cf82150cb2 0xaec06d40978242))) (q (q (w 0x2ce2c382250b6e 0x58405984970e39 0x67c04b837106f6 0x3f204bc12103c2) (w 0x161c02780b381ce 0x28c001819b09ca 0x6840278104817f 0xc01784e50b0e)) (q (w 0x90404c402f8146 0x88417b803501b6 0x2fc2d7802f043e 0x68c0cc800b0146) (w 0xbe31281210ca6 0x30403e804d0165 0x11c04b8625005e 0xc05e80bb0242)))) (q (q (q (w 0x2bc0078060805f 0xd600e8064801f 0xedc09785a7037a 0x124c20985030042) (w 0xbc05c84ff03ca 0x15c0be860a808f 0x125c1cd860a809b 0x804169804d020a)) (q (w 0x11c05e8017064e 0x5e06280c10242 0xb3c003800f0c5d 0x2ac00b81a30332) (w 0x4d2007c1db005e 0x95411440178172 0x39408040478446 0xb0c0ba404d88fa))) (q (q (w 0x9143498283044a 0x1a4c112404f8312 0x1f610c825280c3 0x42204bc14f0799) (w 0x126c01040998936 0x6a424840bb8876 0x4fc17140bd844a 0x72416f40bf8466)) (q (w 0x6f205ec1a9017a 0x1bec02282a10256 0x1160c480bf017a 0x88414f82bf0b6d) (w 0x44c27940bd84d2 0xbe417d40bf89ba 0xc3402382a48187 0x9cc1a840c788fa))))) (q (q (q (q (w 0xba071c0b5035e 0x103c2a640098012 0x35e1d680d6805f 0x181202fc05f0021) (w 0xc9408d40eb816a 0x51408b815881e3 0x3e609f830c81ef 0x19407dc3b70041)) (q (w 0x841db84ec81ff 0x13ca08cc1150213 0x129a090c4ad022e 0x841db8109022e) (w 0x4be0c4829a8257 0x13aa08fc285023d 0x46403241398a36 0x2020a2c4b5003a))) (q (q (w 0xc9422982d1070e 0x4542e58145096a 0x56403241458032 0x172c08c81450297) (w 0x52a0a2c019022a 0x46425a8145040a 0x51600c81150b96 0x4640a9c39100c9)) (q (w 0x51608a81450082 0x620aac4190261 0x514009416180ea 0x5162e580648027) (w 0x4ca0b7c1890b35 0xada099c0b90012 0x32c17b858704be 0x3bc06c85e301ea)))) (q (q (q (w 0x7841f0813301a2 0x4c0ce82b30052 0x80428840cb821e 0x33438540ef83fa) (w 0x3d60288135020a 0x21c0a7815f0545 0x57e08280a50192 0x3b42c3803b01a5)) (q (w 0x740af805300e2 0xc9c2ac81290102 0x76c0f280f5080a 0xee07380e5042a) (w 0x1a7c37285870c61 0x840b08487001e 0xc9c28081f70102 0x39400981db080a))) (q (q (w 0x16409a400f81ce 0x394073803b001e 0x43c10a83150196 0x1bc042400f8026) (w 0xc9c11282e10476 0x29406680c90182 0x48c02980510092 0x4c10a800f0206)) (q (w 0x108a007c315021e 0x74c0f285170512 0x6b417785168077 0x14e14c82dd0b8a) (w 0xec029803f0619 0x140404083390832 0x7f410080ef080a 0xc5400781f5040a)))))) (q (q (q (q (q (w 0x3e06580130032 0x17141d5822f0179 0x145a01dc00703ca 0x1014040803b0682) (w 0x804312800d01de 0x4c0fa820503fa 0x18ba006c00f0196 0x20400e8021011e)) (q (w 0x76c06584050ab2 0x4c087800d042a 0xb4c23e80f4801f 0x7e09a8023003e) (w 0x11f406485a3010d 0x24073810301fa 0x4c0078051003e 0x3e087800d042a))) (q (q (w 0x27c02682f70bd9 0x4c006800f016e 0x2e433d400d821e 0xf84015804c801f) (w 0x124059401f8146 0x28c007801f026e 0x1d4040400f83b6 0x184c20285010032)) (q (w 0x43c009800f003f 0x3401081970196 0x3c0fe801e801f 0x32c00681970042) (w 0xffc0898706801b 0x33c0888054801f 0xea4112401f8b0e 0x17f4043817f0476)))) (q (q (q (w 0xb6c09a80c50096 0x1fa01dc68305be 0x65c10a81e504ea 0xacc007810f09ae) (w 0xfe089800d0026 0x2dc38d82ab0075 0x7c03b813f05be 0x85401f84e30e4e)) (q (w 0xacc007810f032e 0xee089800d0026 0x8401d83b709b1 0x91a01dc00d0226) (w 0xa9c32a403f8872 0xc6401f84f08093 0x143a01fc43d0092 0xbec11680b70b82))) (q (q (w 0x13c2024c13f04c2 0x984024822701ae 0xfc1de801f0262 0x79427b80190b96) (w 0x840cb8109042a 0xacc007810f0272 0x7e01d800d0026 0x7c27987270295)) (q (w 0x79401d85cb0212 0xacc0078197042a 0x340098019021e 0xb6a01dc20d003f) (w 0xca42e2835d05ba 0xe340f485cf05f2 0xfc01b8152807f 0x5ec1de81590636))))) (q (q (q (q (w 0x7d4009820302e2 0xec00684cf003e 0x12617c8126807f 0x36c15580a10ce9) (w 0x4fc30d404b811a 0xa402582f70b0e 0x3408787070416 0x4c01d803f003e)) (q (w 0x13cc1d881308077 0x106400684e70272 0x7a2026c0190076 0x134028c5d50c12) (w 0xfc383820b0076 0x82a01dc01f001a 0x3400f803b00ee 0xfc028820a807f))) (q (q (w 0xfe00f800d001e 0xec08980ff09b1 0xa9c00680190832 0xfe00f803f0406) (w 0x12bc0a680030e29 0x118a001c37f02c6 0x161c001839d0312 0xe025804905ee)) (q (w 0x47404885810df9 0xef408984dd0032 0x4e4101817102f6 0xa40f080028093) (w 0x124007820b033a 0x7c0068013021e 0x16da001c03f0076 0x72414582db06ba)))) (q (q (q (w 0x1b341e6814f05e6 0xfc00f817b0792 0xee00980030346 0x7842ee85870095) (w 0xec007820b0052 0x7c01f80030346 0xe0068013021e 0x99200fc13f030d)) (q (w 0x53c1e683cf02ae 0x4ec0e181c10b8a 0x4c0ed81a3042a 0xb1a014c003021e) (w 0x138201dc315053e 0xec1a084f70226 0x171400f802905e6 0x70c0e081b5077a))) (q (q (w 0x68c10a81f503fe 0xc0ed800d021e 0x9d4032401f8026 0x2fc1d885c50053) (w 0x76c0898021003e 0xee00680130006 0x44c05f83b10051 0xa40b0815a8053)) (q (w 0x8400f80bf0076 0xa6001800d0272 0x6a01dc3b10289 0x6401d82f902aa) (w 0xa427583b10026 0x7c05f80030042 0xa3c044401b801a 0x61c0db80da8053))))))) (q (q (q (q (q (q (w 0x5cc2e0813f0056 0xc0413685870077 0x7fc00f807704b2 0xa4009800303b6) (w 0x7e087800d0036 0x9642e082f70075 0x6c014801f0582 0xc0ed800d021e)) (q (w 0x3cc25240038026 0x3cc275400d822e 0x9c2006c019001a 0x4ac00680f70066) (w 0x28c09e813b034a 0xc08d81fd042a 0x36087801303b6 0x2e41938025000d))) (q (q (w 0x2dc00480828037 0x7e001811b0026 0x46c07380e50105 0x1e401c851e804b) (w 0x354068802d004a 0x80400d801f041a 0xc08d8013021e 0x17fc1124029801a)) (q (w 0x161c0698027002a 0x9405c801b00ae 0x43c0148101020a 0x34001811b0026) (w 0xbdc05c870c8037 0x34c12082e0804b 0x11f417b8025003e 0xc08d8013021e)))) (q (q (q (w 0x45c057401b8036 0x960cf8199059e 0x2e003800b0105 0x64209812b00c9) (w 0x10f407b8003004f 0x78400540298006 0x43c1028727042a 0x13e2016c0250236)) (q (w 0x2a01cc4b3022e 0x79404e82150402 0xb401c802902d6 0x27c006810f004a) (w 0xc08d80130036 0x794099834e8053 0x66a016c2f90652 0x5606c82e1002a))) (q (q (w 0x2c00a8009002d 0xbe40f28329005a 0x6c04f800d021e 0x26001811b0026) (w 0x2e00980b9003d 0x5ac21e80f7004d 0xbea004c0030012 0x114a006c43f0b0e)) (q (w 0xc942c4819500e6 0x8401481210256 0x2401c811b040a 0x2c00640158006) (w 0xa409084a500ea 0x8400c8015022e 0x2401c811b040a 0xe407880130006))))) (q (q (q (q (w 0x42001c0030012 0x42964009814e 0xaba005c0b50003 0x5a4097400d8c46) (w 0x4e0c481f30396 0xe9200ac2a10021 0xe5c30c8453031e 0x2ac05a8014802f)) (q (w 0x6e04c8020802b 0x170436b80170615 0x9343408067012e 0x2c0084017872e) (w 0xb9418a8166803f 0x82013c28100da 0x9c008402983aa 0x9340a740278366))) (q (q (w 0x942016c3970422 0x18fa01cc06305ea 0x10c04d403b85ea 0x12619b8020807f) (w 0xa1c1b686cf0945 0x12e296827f091e 0xb7c170829f0dcd 0x3840f3804d8b0e)) (q (w 0x2b40088155097e 0x14e02480ab016a 0x14c20c86f900c9 0x2d4008804500a7) (w 0x15602480458156 0x96428181490251 0xc942c981770e3a 0x15c381810680af)))) (q (q (q (w 0x4c28a822507a6 0x16fc032823f0312 0x116029804500aa 0x2b400880c30981) (w 0x18da02cc0ab016a 0x4fc0a8816d0c46 0x14c02a80590012 0xc84022c0450082)) (q (w 0x89c15c802080a7 0x17c025852d05c2 0x14c01882eb0156 0x1242964031808a) (w 0x1140008031008a 0x6022852d0092 0xcd4018c18303a1 0xedc29680b5035a))) (q (q (w 0x44000802108be 0x14a429f80e2808b 0x422f80450a7a 0xa5c0b740458022) (w 0x4c349822506de 0x14e04a804b8312 0x171a02ac0950001 0xc8c34f825502ca)) (q (w 0x9dc2ab80e909b2 0x2ac05684c1009a 0x13629681ad0aaa 0x6b422f80310215) (w 0x11402a804d0a5a 0x14f4000802100a6 0x11a018c00101f6 0xca42d682fd0342)))))) (q (q (q (q (q (w 0x8740d186d6808b 0x4b41c3868b0e4a 0x2d4118800d009b 0x166c00880450a5a) (w 0xc402a82d706da 0x360008021076e 0x8940a183950d3d 0xc2c26c829f0e3a)) (q (w 0x6b42ab804d08ca 0xec01c853d0a5a 0x166c1db800d025a 0xb5c1b680010042) (w 0x1f2000c03100aa 0xc40008055009e 0x6400180088003 0x4c2006c0010013))) (q (q (w 0xc0088019083e 0x21201cc0010063 0x147c011815d0436 0xd943368361070a) (w 0x7e401c402387a6 0xd601a81388073 0x6420f81f90072 0x8400080030022)) (q (w 0xad4100807a8073 0x31c18681010a06 0x29438e8003021e 0x6040f882148077) (w 0x3740e680eb03a6 0x11f402382250076 0x44c0d184d90316 0x43c08c84c10256)))) (q (q (q (w 0xc00880b5083e 0x841db80190876 0xc600080390062 0xc008841f006a) (w 0x14f201ac0010032 0xc40108035076e 0x9f434b80d88063 0x7440e781a703a6)) (q (w 0x8941e9802b0282 0x62412b825504de 0x1740c881fa806b 0x400180110032) (w 0xe621c80410062 0x2d420f81eb03a1 0x152a01dc0030022 0xec086806900ae))) (q (q (w 0x145411283d30282 0x2d400980090072 0x400180110032 0x25401881890042) (w 0x62400980608013 0x24018804a8073 0x107c01a849e8013 0x16a01ac189016a)) (q (w 0x9642c982b3000e 0x8c01a8325040a 0xc2409740078312 0x1c30081690dca) (w 0x43c009800d0082 0x129400c80030022 0x409c808b022e 0x150c1d880310312))))) (q (q (q (q (w 0xe2003c0210012 0xc400381a30316 0x240008117094a 0x1e19285088003) (w 0x742004c4150261 0x1604035400d8c66 0x160400440138002 0x401f40098002)) (q (w 0x4c00085810012 0x4e06e80148013 0x1a4380832509b1 0x32011c0f90216) (w 0x8c008833500d2 0x7ac06f80dd08b6 0x1332006c43b0026 0x1a941c38587000e))) (q (q (w 0x4e09f847d05a2 0x18a400980050c55 0x20409f82fb000b 0x2ac0568001002a) (w 0x10e421d80b50022 0x8400681070012 0xcda006c0090002 0x10c008852d0016)) (q (w 0x84004843b001a 0x3615983a28017 0xc941028209040e 0x12ac0ec85f104ce) (w 0x45c010803b060a 0x4405a810f0002 0x2c06e80190006 0x432009c00903d6)))) (q (q (q (w 0xc00880b50dfe 0x2c01080130032 0x9642c9800c802b 0x99c26d8325040a) (w 0x1832006c00103b2 0x1c7412c85930566 0x1364192820502ee 0x43403487010982)) (q (w 0x2d40898115002a 0x4c00c80030022 0x2c004843b0042 0x24401480648013) (w 0xed40ef400b8002 0x2c02180210a66 0x14cc1da809b0002 0x2e00080210016))) (q (q (w 0x7c009c0dd0541 0x1c13340158156 0x78c18283870be2 0x8400080430102) (w 0xc14058402381ba 0x64c381402984ce 0x1c1a285f109aa 0x4401483970aea)) (q (w 0x5401080010046 0x5621d80df03d6 0x20409f80ad0009 0x415082fb0086) (w 0x7c21d84390156 0x1c0408640058876 0x540028106803f 0x12aa002c0090016))))))))) (q (q (q (q (w 0x7ac01d8305001a 0x45c005843b0002 0xc00880b50226 0x3601080050032) (w 0x5c30f81a30049 0x10ec00f83970066 0x640018011016a 0x240058021000a)) (q (w 0xbe40494005801a 0x2617182df044e 0x894092802b0151 0x161c154829f0aba) (w 0x14f40f3811f0cd6 0x150c22e801d0176 0x150401081470016 0x2d400880ab0002))) (q (q (w 0x1429480ad097e 0x150c09f8008801b 0x42a08021028e 0x12fc05a80110156) (w 0x140068529015a 0x2419b853c8013 0x14f2004c0050042 0x42a0800d805e)) (q (w 0x4405a80410a8e 0x1400485290006 0x92c15340098016 0x6a00ac04103d2) (w 0x2d400880150026 0x2c29480010156 0x14f402480050012 0x2d40064009800a)))) (q (q (q (w 0x150400480030022 0x1042a385290002 0x139a000c0050016 0xb0420c84ed011e) (w 0x13b2004c001000b 0x439a84f3004e 0x2c01e84f68017 0x2e0008391006e)) (q (w 0x5c167820f0601 0xdc0a58001072e 0x2400580010722 0x42004c00109d2) (w 0x8e401040038006 0x13cc1b4800309da 0x2400084f109ee 0x3620f814a8017))) (q (q (w 0x46c00780510059 0xe5c01980070c3e 0x2c00680090e4e 0x179c00480030002) (w 0x179c03240078002 0xc20f80070082 0xc62001c0010012 0x60008003000a)) (w 0x80190011 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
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
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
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
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h48 h91 h95 h96 h97 h103 h109 h112 h114 h117 h136
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u53 := (R u117 Z2700 117)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u206 := (R u136 Z3392 136)
  have u208 := (R u136 Z3393 136)
  have u211 := (R u136 Z3395 136)
  have u213 := (R u136 Z3397 136)
  have u215 := (R u136 Z3399 136)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u212 := (R u211 Z3830 211)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u93 := (R u127 (R u96 (R u95 Z1583 95) 96) 127)
  have u87 := (R u127 (R u96 (R u95 Z1588 95) 96) 127)
  have u79 := (R u127 (R u96 (R u95 Z1589 95) 96) 127)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have good : Claims4 f s2253289 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u96 Z1540 96),Z3010,(R (R u1 Z18 1) u2 2)⟩,⟨Z402,(R u48 Z2013 48),Z3635,Z402⟩,⟨Z720,(R Z2271 u112 112),(R Z3986 u93 93),Z720⟩,⟨Z1142,(R Z2696 u114 114),Z1142,Z1142⟩⟩,⟨⟨(R u65 Z130 65),(R u98 Z1736 98),(R Z3092 u188 188),(R u65 Z130 65)⟩,⟨Z489,Z2093,(R Z3900 u87 87),Z489⟩,⟨(R u96 Z815 96),(R u109 Z2363 109),(R Z4030 u87 87),(R u96 Z815 96)⟩,⟨Z1227,(R u117 Z2789 117),Z1227,Z1227⟩⟩,⟨⟨(R u65 Z237 65),(R u98 Z1829 98),(R Z3198 u190 190),(R u65 Z237 65)⟩,⟨Z594,(R u98 Z2158 98),(R Z3928 u103 103),Z594⟩,⟨Z917,(R (R u48 Z2459 48) u176 176),(R Z4059 u93 93),Z917⟩,⟨(R u82 Z1331 82),(R Z2884 u184 184),(R u82 Z1331 82),(R u82 Z1331 82)⟩⟩,⟨⟨Z309,(R u98 Z1936 98),(R (R u63 (R Z3247 u31 31) 63) u191 191),Z309⟩,⟨Z630,(R (R Z2221 u111 111) u123 123),Z3959,Z630⟩,⟨(R u82 Z1012 82),(R (R Z2642 u119 119) u123 123),Z4122,(R u82 Z1012 82)⟩,⟨(R u96 Z1437 96),(R (R Z2959 u123 123) u125 125),(R u96 Z1437 96),(R u96 Z1437 96)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1546,(R Z3016 u114 114),(R u65 Z28 65)⟩,⟨Z406,Z2021,Z3756,Z406⟩,⟨(R (R Z748 u31 31) u143 143),(R u109 Z2320 109),Z4006,(R (R Z748 u31 31) u143 143)⟩,⟨(R (R Z1154 u31 31) u151 151),(R u117 Z2736 117),(R (R Z1154 u31 31) u151 151),(R (R Z1154 u31 31) u151 151)⟩⟩,⟨⟨Z184,Z1751,Z3112,Z184⟩,⟨(R Z510 u66 66),(R u109 Z2103 109),Z3907,(R Z510 u66 66)⟩,⟨(R u82 (R u65 Z859 65) 82),Z2375,(R (R Z4034 u91 91) u93 93),(R u82 (R u65 Z859 65) 82)⟩,⟨Z1236,Z2799,Z1236,Z1236⟩⟩,⟨⟨Z275,(R u98 Z1839 98),Z3222,Z275⟩,⟨Z605,Z2170,Z3937,Z605⟩,⟨Z953,(R u117 Z2525 117),(R Z4064 u93 93),Z953⟩,⟨Z1356,(R (R Z2907 u119 119) u128 128),Z1356,Z1356⟩⟩,⟨⟨Z320,(R u98 Z1943 98),(R u63 Z3269 63),Z320⟩,⟨(R (R Z665 u79 79) u93 93),(R u48 Z2230 48),(R (R Z3964 u79 79) u91 91),(R (R Z665 u79 79) u93 93)⟩,⟨(R u117 Z1059 117),Z2652,Z4156,(R u117 Z1059 117)⟩,⟨Z1465,Z2965,Z1465,Z1465⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u96 (R u95 Z1637 95) 96),(R u63 Z3024 63),(R u1 Z99 1)⟩,⟨(R u65 Z443 65),(R (R Z2058 u103 103) u112 112),Z3813,(R u65 Z443 65)⟩,⟨Z778,(R (R u109 Z2327 109) u125 125),Z4016,Z778⟩,⟨Z1186,(R (R (R u117 Z2752 117) u119 119) u125 125),Z1186,Z1186⟩⟩,⟨⟨(R u1 Z207 1),Z1782,(R (R Z3120 u123 123) u128 128),(R u1 Z207 1)⟩,⟨Z522,Z2117,Z3916,Z522⟩,⟨(R u18 (R Z900 u2 2) 18),(R u63 (R u48 Z2392 48) 63),(R Z4042 u91 91),(R u18 (R Z900 u2 2) 18)⟩,⟨(R (R Z1287 u91 91) u93 93),(R u63 Z2815 63),(R (R Z1287 u91 91) u93 93),(R (R Z1287 u91 91) u93 93)⟩⟩,⟨⟨Z287,Z1852,(R (R Z3226 u125 125) u128 128),Z287⟩,⟨Z612,(R Z2193 u171 171),Z3942,Z612⟩,⟨(R u18 Z985 18),(R u34 (R u18 Z2560 18) 34),(R Z4110 u103 103),(R u18 Z985 18)⟩,⟨(R (R Z1367 u31 31) u155 155),Z2912,(R (R Z1367 u31 31) u155 155),(R (R Z1367 u31 31) u155 155)⟩⟩,⟨⟨Z380,(R u98 Z1950 98),Z3318,Z380⟩,⟨Z705,Z2252,(R Z3975 u79 79),Z705⟩,⟨(R u82 Z1107 82),Z2680,Z4164,(R u82 Z1107 82)⟩,⟨(R (R Z1471 u31 31) u157 157),Z2994,(R (R Z1471 u31 31) u157 157),(R (R Z1471 u31 31) u157 157)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u34 (R u1 Z1668 1) 34),(R u63 Z3031 63),(R u65 Z126 65)⟩,⟨(R u65 Z450 65),Z2064,Z3895,(R u65 Z450 65)⟩,⟨(R u48 Z790 48),(R u48 Z2343 48),(R (R Z4022 u87 87) u103 103),(R u48 Z790 48)⟩,⟨(R u96 Z1223 96),(R u117 Z2782 117),(R u96 Z1223 96),(R u96 Z1223 96)⟩⟩,⟨⟨(R u65 Z227 65),Z1799,(R u63 Z3128 63),(R u65 Z227 65)⟩,⟨Z547,(R u98 Z2151 98),Z3921,Z547⟩,⟨(R u82 Z906 82),(R u48 Z2448 48),(R Z4048 u91 91),(R u82 Z906 82)⟩,⟨(R u82 Z1323 82),Z2859,(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩,⟨⟨(R Z296 u66 66),Z1905,(R u63 Z3234 63),(R Z296 u66 66)⟩,⟨Z616,Z2211,(R Z3949 u103 103),Z616⟩,⟨(R u82 Z1000 82),(R Z2619 u179 179),Z4116,(R u82 Z1000 82)⟩,⟨Z1404,Z2946,Z1404,Z1404⟩⟩,⟨⟨Z395,(R Z1982 u167 167),Z3496,Z395⟩,⟨Z716,Z2259,(R Z3980 u79 79),Z716⟩,⟨(R u82 Z1115 82),Z2691,(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨Z1509,Z3001,Z1509,Z1509⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u96 Z1541 96),(R Z3012 u114 114),(R u65 Z24 65)⟩,⟨Z403,(R u48 Z2016 48),Z3670,Z403⟩,⟨Z721,(R Z2275 u112 112),(R Z3994 u103 103),Z721⟩,⟨Z1148,(R Z2697 u114 114),Z1148,Z1148⟩⟩,⟨⟨Z172,(R u98 Z1739 98),(R Z3094 u188 188),Z172⟩,⟨Z497,(R u109 Z2096 109),(R Z3901 u91 91),Z497⟩,⟨(R u96 Z817 96),(R u109 Z2364 109),(R Z4031 u87 87),(R u96 Z817 96)⟩,⟨(R u96 Z1228 96),Z2793,(R u96 Z1228 96),(R u96 Z1228 96)⟩⟩,⟨⟨(R u65 Z238 65),(R u98 Z1836 98),(R Z3200 u190 190),(R u65 Z238 65)⟩,⟨Z595,(R u98 Z2160 98),Z3929,Z595⟩,⟨Z922,(R (R u48 Z2460 48) u176 176),(R Z4061 u93 93),Z922⟩,⟨(R u82 Z1332 82),Z2897,(R u82 Z1332 82),(R u82 Z1332 82)⟩⟩,⟨⟨Z310,(R u98 Z1937 98),(R u63 Z3265 63),Z310⟩,⟨Z632,(R (R Z2222 u111 111) u123 123),Z3960,Z632⟩,⟨Z1021,(R (R Z2645 u119 119) u123 123),Z4123,Z1021⟩,⟨(R u96 Z1438 96),(R (R Z2960 u123 123) u125 125),(R u96 Z1438 96),(R u96 Z1438 96)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z1551 u93 93),(R Z3017 u114 114),(R u65 Z29 65)⟩,⟨(R u1 Z421 1),(R u48 Z2031 48),Z3773,(R u1 Z421 1)⟩,⟨(R (R Z749 u31 31) u143 143),(R (R (R u109 Z2323 109) u111 111) u125 125),Z4010,(R (R Z749 u31 31) u143 143)⟩,⟨(R (R Z1155 u31 31) u151 151),(R (R (R u117 Z2747 117) u119 119) u125 125),(R (R Z1155 u31 31) u151 151),(R (R Z1155 u31 31) u151 151)⟩⟩,⟨⟨Z185,Z1763,Z3113,Z185⟩,⟨Z512,Z2106,Z3912,Z512⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z2381 u112 112),(R Z4036 u91 91),(R u82 (R u65 Z862 65) 82)⟩,⟨Z1247,(R Z2805 u114 114),Z1247,Z1247⟩⟩,⟨⟨Z276,(R u98 Z1840 98),Z3223,Z276⟩,⟨Z606,Z2179,Z3938,Z606⟩,⟨(R (R Z964 u87 87) u91 91),(R (R Z2538 u97 97) u114 114),Z4081,(R (R Z964 u87 87) u91 91)⟩,⟨(R (R Z1363 u31 31) u155 155),(R Z2908 u119 119),(R (R Z1363 u31 31) u155 155),(R (R Z1363 u31 31) u155 155)⟩⟩,⟨⟨(R (R (R Z350 u79 79) u87 87) u103 103),(R u98 Z1944 98),(R u63 (R u48 Z3270 48) 63),(R (R (R Z350 u79 79) u87 87) u103 103)⟩,⟨(R Z694 u142 142),(R u48 Z2235 48),(R (R Z3965 u79 79) u93 93),(R Z694 u142 142)⟩,⟨(R (R Z1070 u87 87) u93 93),Z2670,Z4157,(R (R Z1070 u87 87) u93 93)⟩,⟨Z1466,Z2966,Z1466,Z1466⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u96 (R u95 Z1640 95) 96),(R u63 Z3025 63),(R u65 Z116 65)⟩,⟨(R u65 Z446 65),(R (R Z2059 u103 103) u112 112),Z3854,(R u65 Z446 65)⟩,⟨(R u48 Z781 48),(R (R (R u109 Z2328 109) u111 111) u125 125),(R (R Z4017 u87 87) u91 91),(R u48 Z781 48)⟩,⟨Z1189,Z2753,Z1189,Z1189⟩⟩,⟨⟨(R u65 Z221 65),Z1792,(R (R Z3122 u123 123) u128 128),(R u65 Z221 65)⟩,⟨Z525,(R u34 Z2119 34),Z3917,Z525⟩,⟨(R u82 Z901 82),(R u63 Z2399 63),(R Z4044 u91 91),(R u82 Z901 82)⟩,⟨(R u82 Z1316 82),(R u63 Z2823 63),(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩,⟨⟨Z288,(R (R Z1877 u45 45) u53 53),(R (R Z3227 u125 125) u128 128),Z288⟩,⟨Z613,(R Z2195 u171 171),(R Z3943 u87 87),Z613⟩,⟨(R u82 Z997 82),Z2594,(R Z4111 u103 103),(R u82 Z997 82)⟩,⟨Z1394,(R Z2933 u185 185),Z1394,Z1394⟩⟩,⟨⟨Z382,Z1964,Z3327,Z382⟩,⟨Z706,Z2253,(R Z3977 u79 79),Z706⟩,⟨(R u82 Z1108 82),Z2681,Z4165,(R u82 Z1108 82)⟩,⟨(R (R Z1473 u31 31) u157 157),Z2995,(R (R Z1473 u31 31) u157 157),(R (R Z1473 u31 31) u157 157)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u34 (R u1 Z1669 1) 34),(R u63 Z3035 63),(R u65 Z127 65)⟩,⟨(R u65 Z452 65),Z2067,Z3896,(R u65 Z452 65)⟩,⟨(R u48 Z792 48),(R u48 Z2345 48),(R Z4023 u87 87),(R u48 Z792 48)⟩,⟨Z1224,(R u117 Z2783 117),Z1224,Z1224⟩⟩,⟨⟨(R u65 Z231 65),(R u98 Z1826 98),(R u63 Z3137 63),(R u65 Z231 65)⟩,⟨(R (R Z559 u79 79) u91 91),(R u98 Z2152 98),(R Z3922 u87 87),(R (R Z559 u79 79) u91 91)⟩,⟨(R u82 Z907 82),(R (R u48 Z2456 48) u176 176),(R Z4049 u91 91),(R u82 Z907 82)⟩,⟨(R u82 Z1325 82),(R Z2880 u184 184),(R u82 Z1325 82),(R u82 Z1325 82)⟩⟩,⟨⟨(R Z298 u66 66),(R u34 Z1910 34),(R u63 Z3237 63),(R Z298 u66 66)⟩,⟨Z617,(R (R Z2217 u111 111) u123 123),Z3955,Z617⟩,⟨(R u82 Z1007 82),(R Z2620 u179 179),Z4118,(R u82 Z1007 82)⟩,⟨(R u96 Z1432 96),Z2947,(R u96 Z1432 96),(R u96 Z1432 96)⟩⟩,⟨⟨Z399,(R Z1983 u167 167),Z3613,Z399⟩,⟨Z717,Z2265,(R Z3982 u87 87),Z717⟩,⟨(R u82 Z1120 82),Z2692,(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨Z1510,Z3003,Z1510,Z1510⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u96 Z1542 96),(R Z3013 u114 114),(R u65 Z25 65)⟩,⟨Z404,(R u48 Z2019 48),Z3697,Z404⟩,⟨Z723,(R u109 Z2307 109),Z3995,Z723⟩,⟨(R (R Z1151 u31 31) u151 151),(R Z2699 u114 114),(R (R Z1151 u31 31) u151 151),(R (R Z1151 u31 31) u151 151)⟩⟩,⟨⟨Z175,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z3096 u188 188),Z175⟩,⟨Z498,(R u109 Z2097 109),(R Z3902 u93 93),Z498⟩,⟨(R u96 Z820 96),(R u109 Z2365 109),(R Z4032 u87 87),(R u96 Z820 96)⟩,⟨(R Z1231 u87 87),Z2794,(R Z1231 u87 87),(R Z1231 u87 87)⟩⟩,⟨⟨(R u65 Z239 65),(R u98 Z1837 98),Z3220,(R u65 Z239 65)⟩,⟨Z599,(R u98 Z2161 98),Z3934,Z599⟩,⟨Z934,Z2488,(R Z4062 u93 93),Z934⟩,⟨(R u82 Z1334 82),Z2898,(R u82 Z1334 82),(R u82 Z1334 82)⟩⟩,⟨⟨Z314,(R u98 Z1938 98),(R u63 Z3266 63),Z314⟩,⟨(R u109 Z651 109),Z2223,(R Z3962 u79 79),(R u109 Z651 109)⟩,⟨Z1023,(R (R Z2646 u119 119) u123 123),Z4154,Z1023⟩,⟨(R u96 Z1439 96),(R (R Z2961 u123 123) u125 125),(R u96 Z1439 96),(R u96 Z1439 96)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u96 (R u95 Z1633 95) 96),(R u63 Z3019 63),(R u65 Z31 65)⟩,⟨(R u65 Z434 65),Z2053,Z3774,(R u65 Z434 65)⟩,⟨(R (R Z750 u31 31) u143 143),(R (R (R u109 Z2325 109) u111 111) u125 125),Z4012,(R (R Z750 u31 31) u143 143)⟩,⟨Z1182,(R (R (R u117 Z2748 117) u119 119) u125 125),Z1182,Z1182⟩⟩,⟨⟨Z187,Z1780,(R (R Z3118 u123 123) u128 128),Z187⟩,⟨Z518,(R u109 Z2109 109),Z3914,Z518⟩,⟨(R u82 (R u65 Z864 65) 82),(R u63 (R u48 Z2388 48) 63),(R (R Z4038 u91 91) u103 103),(R u82 (R u65 Z864 65) 82)⟩,⟨Z1248,(R u63 Z2811 63),Z1248,Z1248⟩⟩,⟨⟨Z281,(R u98 Z1841 98),(R (R Z3224 u125 125) u128 128),Z281⟩,⟨Z607,Z2190,Z3939,Z607⟩,⟨(R (R Z969 u87 87) u91 91),(R u34 (R u18 Z2551 18) 34),(R Z4103 u103 103),(R (R Z969 u87 87) u91 91)⟩,⟨(R (R Z1364 u31 31) u155 155),(R (R Z2909 u119 119) u128 128),(R (R Z1364 u31 31) u155 155),(R (R Z1364 u31 31) u155 155)⟩⟩,⟨⟨(R (R (R Z351 u79 79) u87 87) u103 103),(R u98 Z1948 98),(R u63 (R u48 Z3272 48) 63),(R (R (R Z351 u79 79) u87 87) u103 103)⟩,⟨Z702,(R u48 Z2240 48),(R (R Z3969 u79 79) u103 103),Z702⟩,⟨(R u18 Z1094 18),Z2678,Z4162,(R u18 Z1094 18)⟩,⟨(R (R Z1469 u31 31) u157 157),Z2977,(R (R Z1469 u31 31) u157 157),(R (R Z1469 u31 31) u157 157)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R u96 Z1658 96) u128 128),(R u63 Z3029 63),(R u65 Z118 65)⟩,⟨(R u65 Z447 65),(R (R Z2061 u103 103) u112 112),Z3866,(R u65 Z447 65)⟩,⟨(R u48 Z784 48),Z2329,(R (R Z4018 u87 87) u93 93),(R u48 Z784 48)⟩,⟨Z1192,(R Z2776 u53 53),Z1192,Z1192⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z1794 u97 97) u103 103),(R Z3123 u128 128),(R u65 Z225 65)⟩,⟨Z531,(R u98 Z2145 98),Z3918,Z531⟩,⟨(R u82 Z902 82),(R u63 Z2401 63),(R Z4046 u91 91),(R u82 Z902 82)⟩,⟨(R u82 Z1319 82),(R u63 Z2824 63),(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩,⟨⟨Z289,(R u117 (R u109 Z1886 109) 117),(R u63 Z3232 63),Z289⟩,⟨Z614,(R Z2196 u171 171),(R Z3944 u91 91),Z614⟩,⟨(R u82 Z998 82),(R Z2615 u179 179),(R Z4112 u103 103),(R u82 Z998 82)⟩,⟨Z1398,(R Z2934 u185 185),Z1398,Z1398⟩⟩,⟨⟨Z389,Z1968,Z3328,Z389⟩,⟨Z714,Z2257,(R Z3978 u79 79),Z714⟩,⟨(R u82 Z1109 82),Z2682,Z4166,(R u82 Z1109 82)⟩,⟨Z1500,Z2997,Z1500,Z1500⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u34 (R Z1729 u2 2) 34),(R u63 Z3036 63),(R u65 Z128 65)⟩,⟨Z459,(R Z2089 u45 45),(R Z3897 u79 79),Z459⟩,⟨(R u48 Z795 48),(R u109 Z2361 109),(R Z4026 u87 87),(R u48 Z795 48)⟩,⟨(R u96 Z1225 96),(R u117 Z2787 117),(R u96 Z1225 96),(R u96 Z1225 96)⟩⟩,⟨⟨(R u65 Z232 65),(R u98 Z1827 98),Z3177,(R u65 Z232 65)⟩,⟨(R (R Z564 u79 79) u91 91),(R u98 Z2154 98),(R Z3923 u91 91),(R (R Z564 u79 79) u91 91)⟩,⟨(R u82 Z910 82),(R (R u48 Z2457 48) u176 176),(R (R Z4053 u93 93) u103 103),(R u82 Z910 82)⟩,⟨(R u82 Z1328 82),(R Z2881 u184 184),(R u82 Z1328 82),(R u82 Z1328 82)⟩⟩,⟨⟨Z300,(R u34 Z1916 34),(R u63 Z3238 63),Z300⟩,⟨Z618,(R Z2218 u111 111),Z3957,Z618⟩,⟨(R u82 Z1009 82),Z2623,Z4120,(R u82 Z1009 82)⟩,⟨(R u96 Z1433 96),Z2948,(R u96 Z1433 96),(R u96 Z1433 96)⟩⟩,⟨⟨Z400,(R Z1984 u167 167),Z3632,Z400⟩,⟨Z718,Z2269,(R Z3983 u91 91),Z718⟩,⟨(R u82 Z1121 82),Z2693,(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨(R u96 Z1538 96),Z3004,(R u96 Z1538 96),(R u96 Z1538 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1545,(R Z3015 u114 114),(R u65 Z26 65)⟩,⟨Z405,(R u48 Z2020 48),Z3704,Z405⟩,⟨(R (R Z747 u31 31) u143 143),(R u109 Z2309 109),Z3996,(R (R Z747 u31 31) u143 143)⟩,⟨(R (R Z1153 u31 31) u151 151),(R u117 Z2732 117),(R (R Z1153 u31 31) u151 151),(R (R Z1153 u31 31) u151 151)⟩⟩,⟨⟨Z176,Z1746,Z3111,Z176⟩,⟨Z504,(R u109 Z2102 109),(R Z3906 u103 103),Z504⟩,⟨(R u18 (R u1 Z840 1) 18),Z2374,(R Z4033 u87 87),(R u18 (R u1 Z840 1) 18)⟩,⟨Z1235,Z2795,Z1235,Z1235⟩⟩,⟨⟨Z244,(R u98 Z1838 98),Z3221,Z244⟩,⟨Z601,Z2166,Z3936,Z601⟩,⟨Z935,(R Z2513 u53 53),(R Z4063 u93 93),Z935⟩,⟨Z1337,(R (R Z2906 u119 119) u128 128),Z1337,Z1337⟩⟩,⟨⟨Z317,(R u98 Z1942 98),(R u63 (R u48 Z3267 48) 63),Z317⟩,⟨(R u109 Z653 109),(R u48 Z2229 48),(R (R Z3963 u79 79) u87 87),(R u109 Z653 109)⟩,⟨Z1025,Z2647,Z4155,Z1025⟩,⟨Z1440,(R (R Z2964 u123 123) u125 125),Z1440,Z1440⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u96 (R u95 Z1634 95) 96),(R u63 Z3023 63),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨(R u65 Z441 65),Z2056,Z3794,(R u65 Z441 65)⟩,⟨Z777,(R (R (R u109 Z2326 109) u111 111) u125 125),Z4014,Z777⟩,⟨Z1185,(R (R (R u117 Z2750 117) u119 119) u125 125),Z1185,Z1185⟩⟩,⟨⟨(R Z190 u66 66),Z1781,(R (R Z3119 u123 123) u128 128),(R Z190 u66 66)⟩,⟨Z519,(R Z2114 u97 97),Z3915,Z519⟩,⟨(R u82 (R u65 Z866 65) 82),(R u63 (R u48 Z2390 48) 63),(R Z4039 u91 91),(R u82 (R u65 Z866 65) 82)⟩,⟨(R (R Z1282 u91 91) u93 93),(R u63 Z2814 63),(R (R Z1282 u91 91) u93 93),(R (R Z1282 u91 91) u93 93)⟩⟩,⟨⟨Z282,Z1850,(R (R Z3225 u125 125) u128 128),Z282⟩,⟨Z611,(R Z2191 u171 171),(R Z3940 u79 79),Z611⟩,⟨Z970,(R u34 (R u18 Z2557 18) 34),(R Z4108 u103 103),Z970⟩,⟨(R (R Z1366 u31 31) u155 155),(R (R Z2910 u119 119) u128 128),(R (R Z1366 u31 31) u155 155),(R (R Z1366 u31 31) u155 155)⟩⟩,⟨⟨(R (R (R Z352 u79 79) u87 87) u103 103),(R u98 Z1949 98),Z3317,(R (R (R Z352 u79 79) u87 87) u103 103)⟩,⟨Z703,(R u48 Z2242 48),(R Z3970 u79 79),Z703⟩,⟨(R u82 Z1103 82),Z2679,Z4163,(R u82 Z1103 82)⟩,⟨(R (R Z1470 u31 31) u157 157),Z2992,(R (R Z1470 u31 31) u157 157),(R (R Z1470 u31 31) u157 157)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u34 (R u1 Z1666 1) 34),(R u63 Z3030 63),(R u65 Z125 65)⟩,⟨(R u65 Z449 65),(R (R Z2062 u103 103) u112 112),Z3868,(R u65 Z449 65)⟩,⟨(R u48 Z786 48),(R u48 Z2341 48),(R Z4020 u87 87),(R u48 Z786 48)⟩,⟨(R u96 Z1222 96),(R u117 Z2781 117),(R u96 Z1222 96),(R u96 Z1222 96)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z1795 u97 97) u103 103),(R u63 Z3125 63),(R u65 Z226 65)⟩,⟨Z542,(R u98 Z2148 98),(R Z3919 u79 79),Z542⟩,⟨(R u82 Z903 82),(R u63 Z2402 63),(R Z4047 u91 91),(R u82 Z903 82)⟩,⟨(R u82 Z1322 82),(R u63 Z2826 63),(R u82 Z1322 82),(R u82 Z1322 82)⟩⟩,⟨⟨Z293,(R u117 (R u109 Z1898 109) 117),(R u63 Z3233 63),Z293⟩,⟨Z615,Z2198,(R Z3945 u93 93),Z615⟩,⟨(R u82 Z999 82),(R Z2616 u179 179),(R Z4113 u103 103),(R u82 Z999 82)⟩,⟨Z1403,(R Z2935 u185 185),Z1403,Z1403⟩⟩,⟨⟨Z391,(R Z1979 u167 167),Z3488,Z391⟩,⟨Z715,Z2258,(R Z3979 u79 79),Z715⟩,⟨(R u82 Z1113 82),Z2690,Z4167,(R u82 Z1113 82)⟩,⟨Z1507,Z2998,Z1507,Z1507⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u98 Z1735 98),(R u63 Z3037 63),(R u65 Z129 65)⟩,⟨Z486,(R u109 Z2091 109),Z3899,Z486⟩,⟨Z814,(R u109 Z2362 109),(R Z4028 u87 87),Z814⟩,⟨(R u96 Z1226 96),(R u117 Z2788 117),(R u96 Z1226 96),(R u96 Z1226 96)⟩⟩,⟨⟨(R u65 Z233 65),(R u98 Z1828 98),Z3185,(R u65 Z233 65)⟩,⟨Z593,(R u98 Z2157 98),(R Z3924 u93 93),Z593⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R (R u48 Z2458 48) u176 176),(R Z4054 u93 93),(R (R u82 (R Z916 u66 66) 82) u114 114)⟩,⟨(R u82 Z1329 82),(R Z2883 u184 184),(R u82 Z1329 82),(R u82 Z1329 82)⟩⟩,⟨⟨Z308,(R u98 Z1932 98),(R u63 Z3241 63),Z308⟩,⟨Z621,(R (R Z2219 u111 111) u123 123),Z3958,Z621⟩,⟨(R u82 Z1011 82),(R (R Z2641 u119 119) u123 123),Z4121,(R u82 Z1011 82)⟩,⟨Z1436,Z2958,Z1436,Z1436⟩⟩,⟨⟨Z401,Z2011,Z3633,Z401⟩,⟨Z719,(R Z2270 u112 112),(R Z3984 u91 91),Z719⟩,⟨Z1126,(R Z2694 u114 114),Z1126,Z1126⟩,⟨(R u96 Z1539 96),Z3007,(R u96 Z1539 96),(R u96 Z1539 96)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
