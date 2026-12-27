import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s2088310 : Store4 := (node (node (node (node (node (lf 155655) (lf 3288670247) (lf 66526426882121) (lf 3178845)) (node (lf 9731956871) (lf 101717107859607) (lf 1843297) (lf 10201096216)) (node (lf 711652314142883974) (lf 12953551008) (lf 134156727894194) (lf 138550679928886)) (node (lf 1288047087694594062) (lf 663623) (lf 3522845) (lf 1917158))) (node (node (lf 2617434119) (lf 4094042157) (lf 1117015867454554264) (lf 3482023)) (node (lf 1543675923) (lf 12416639129) (lf 128658297348290) (lf 13087506460)) (node (lf 7969822190145161560200) (lf 1745097) (lf 16712114389) (lf 119859653066816)) (node (lf 18144022437905) (lf 14027432081) (lf 3244331) (lf 18144022437905))) (node (node (lf 109961364447366) (lf 63225610002451) (lf 53332555817045) (lf 3219847)) (node (lf 7748434236364146507923) (lf 103366643826858) (lf 15638257865) (lf 10603905054)) (node (lf 102815008792731) (lf 15638012103) (lf 1711436585663037532) (lf 1917123)) (node (lf 88521357631641) (lf 120410819158163) (lf 3326265) (lf 88521357631641))) (node (node (lf 13624369291) (lf 1466517) (lf 139103053766861) (lf 13087408144)) (node (lf 47830836387863) (lf 12685107357) (lf 139104127639757) (lf 1884195)) (node (lf 1286173) (lf 5436448843) (lf 3350935) (lf 15436824666)) (node (lf 123708011454617) (lf 16443449557) (lf 3342661) (lf 123708011454617)))) (node (node (node (lf 1597575) (lf 7046832169) (lf 66526963769417) (lf 3440993)) (node (lf 711647915559436422) (lf 100617260679318) (lf 1585320401054597152) (lf 123155503644696)) (node (lf 31338296188951) (lf 614467) (lf 68727597867123) (lf 12482953274)) (node (lf 10805829783) (lf 614415) (lf 3473695) (lf 16242262130))) (node (node (lf 11208302727) (lf 7315234829) (lf 1558296054712647754) (lf 3506547)) (node (lf 5570224147) (lf 136901614297241) (lf 860261) (lf 10469810204)) (node (lf 32437673631771) (lf 5839069255) (lf 66528305946681) (lf 133053792796736)) (node (lf 53328528793617) (lf 15101206673) (lf 3162419) (lf 53328528793617))) (node (node (lf 2885804043) (lf 12282388627) (lf 68725718605909) (lf 3441021)) (node (lf 1243039678521843730) (lf 1548349) (lf 130307900334251) (lf 15436333086)) (node (lf 120407060603019) (lf 14027399305) (lf 139104664527069) (lf 16912449603)) (node (lf 106113677910169) (lf 981901281160872082) (lf 3506491) (lf 106113677910169))) (node (node (lf 42333143965709) (lf 2007225) (lf 123709890928797) (lf 9664503824)) (node (lf 47832446984211) (lf 16980123837) (lf 15839592656) (lf 102266795671606)) (node (lf 85837127663781805736280076) (lf 7315628109) (lf 3383707) (lf 138553095848026)) (node (lf 352291) (lf 9003002018649834406036) (lf 3342675) (lf 352291)))) (node (node (node (lf 106662426919046) (lf 12550758539) (lf 123709622493337) (lf 3162467)) (node (lf 114909770817679) (lf 66524816023607) (lf 15101304993) (lf 136349643374616)) (node (lf 101715094462601) (lf 1663171) (lf 139104933028083) (lf 15436562490)) (node (lf 10671579279) (lf 6510223437) (lf 3195173) (lf 138554706460786))) (node (node (lf 13355835527) (lf 1360014) (lf 14832853203) (lf 3252619)) (node (lf 10403094675) (lf 136902151184537) (lf 128108608413863) (lf 136349911810076)) (node (lf 32437673615379) (lf 1646665) (lf 1693419987324829752) (lf 1597526)) (node (lf 53328528777241) (lf 63228026200147) (lf 3408183) (lf 53328528777241))) (node (node (lf 9597722763) (lf 16308920467) (lf 53332555767837) (lf 83572547584016)) (node (lf 14295408787) (lf 33539064438813) (lf 129758144512170) (lf 138549069316126)) (node (lf 120409073901723) (lf 1663051) (lf 139104597278908) (lf 827478)) (node (lf 88521223381137) (lf 6241820755) (lf 3408193) (lf 88521223381137))) (node (node (lf 112159850864778) (lf 1098981675520901268) (lf 139103053717661) (lf 136349106503696)) (node (lf 47832446984199) (lf 35738222010417) (lf 1990771) (lf 12214517814)) (node (lf 6936696433977169445004) (lf 15906480331) (lf 3277077) (lf 133055940280416)) (node (lf 1315106069726691362) (lf 1540279456911376406) (lf 3490135) (lf 1315106069726691362)))) (node (node (node (lf 4764803079) (lf 128655344099466) (lf 136904298930329) (lf 3244397)) (node (lf 936836693155233932) (lf 66524816023593) (lf 1013430876934635680) (lf 100066027552796)) (node (lf 7969714099905612644488) (lf 11953940565911115726914) (lf 16980549875) (lf 138550948364346)) (node (lf 18144022470681) (lf 6510223377) (lf 3326245) (lf 18144022470681))) (node (node (lf 9740205152083120300038) (lf 1369121227708629008) (lf 14698569883) (lf 3449251)) (node (lf 14161207443) (lf 1414163272303001626) (lf 127008761233574) (lf 102265185058846)) (node (lf 50031738707987) (lf 5436416009) (lf 136905574121656) (lf 15033983072)) (node (lf 35736342700049) (lf 102157552558725185994768402) (lf 3178809) (lf 35736342700049))) (node (node (lf 10403045515) (lf 133603213598867) (lf 105181121531399715324264476) (lf 100065222246416)) (node (lf 14295474325) (lf 68723839311901) (lf 68726792233005) (lf 1597475)) (node (lf 8043618172539944263826) (lf 129207314768011) (lf 3195139) (lf 16643981398)) (node (lf 123705863938193) (lf 14564368595) (lf 3547567) (lf 123705863938193))) (node (node (lf 2080514063) (lf 1396146674501828630) (lf 1843419) (lf 10200834072)) (node (lf 100615985504407) (lf 1441187618644951072) (lf 1666395641519685682) (lf 15436529718)) (node (lf 8117414157133615890572) (lf 14027432077) (lf 3522841) (lf 1917029)) (node (lf 15503646887) (lf 66526426882133) (lf 3391835) (lf 15503646887))))) (node (node (node (node (lf 9518817198302440800262) (lf 3825541159) (lf 66526426882073) (lf 3318163)) (node (lf 10671497359) (lf 101167352135846) (lf 1585320401323098192) (lf 13087473688)) (node (lf 819738705199775878) (lf 12953518240) (lf 134156727763122) (lf 105565599039546)) (node (lf 1288047087694561294) (lf 5436399631) (lf 3359007) (lf 16242229362))) (node (node (lf 4765048839) (lf 3288702989) (lf 1117015867454455960) (lf 3359091)) (node (lf 1812111379) (lf 16711622839) (lf 133056343859394) (lf 10469687324)) (node (lf 1269787) (lf 1745101) (lf 16980549845) (lf 123158187999296)) (node (lf 35736342749209) (lf 15101206729) (lf 3309867) (lf 35736342749209))) (node (node (lf 1006739467) (lf 11289920813158002606098) (lf 53332555817037) (lf 3375485)) (node (lf 1220629) (lf 103366643826842) (lf 16712016073) (lf 119857371365406)) (node (lf 102814874558611) (lf 13490512009) (lf 1711436585663037500) (lf 16241942642)) (node (lf 88521357631633) (lf 133604958691475) (lf 3359035) (lf 88521357631633))) (node (node (lf 13624500363) (lf 2007219) (lf 121510733389981) (lf 9664380944)) (node (lf 47832447000599) (lf 16980091067) (lf 16980484301) (lf 1916963)) (node (lf 85835946946058649289785356) (lf 6241787981) (lf 3449251) (lf 15705260122)) (node (lf 123708011454609) (lf 14564368533) (lf 3359055) (lf 123708011454609)))) (node (node (node (lf 1204363) (lf 7046766601) (lf 66526963769369) (lf 3490145)) (node (lf 1187857) (lf 1515577) (lf 12986944727638820388896) (lf 15436283928)) (node (lf 48932092846103) (lf 680003) (lf 68727329415253) (lf 119859250413626)) (node (lf 10805829775) (lf 581647) (lf 3490079) (lf 16644915320))) (node (node (lf 13355786375) (lf 11476983951) (lf 1558296054712647706) (lf 3539315)) (node (lf 3422773267) (lf 12953526425) (lf 893029) (lf 15436316700)) (node (lf 50029859676187) (lf 5839052807) (lf 1693419988130267224) (lf 136352327729216)) (node (lf 53330676293663) (lf 1008921229187940496) (lf 3277107) (lf 53330676293663))) (node (node (lf 5033287691) (lf 16308953267) (lf 68725718605901) (lf 3506557)) (node (lf 86321931657363) (lf 35738222026797) (lf 130307900137643) (lf 15704768542)) (node (lf 120409073885339) (lf 15638143177) (lf 139104127525053) (lf 16913031292)) (node (lf 123705863954585) (lf 1089990970752647314) (lf 3522875) (lf 123705863954585))) (node (node (lf 9887797121270329483274) (lf 1548437) (lf 139103322218701) (lf 15436218384)) (node (lf 30238650327047) (lf 139101174472861) (lf 1933544) (lf 105565330604086)) (node (lf 85837127663781805736230924) (lf 7315496973) (lf 3260681) (lf 15033213024)) (node (lf 417827) (lf 47834326425623) (lf 3359063) (lf 417827)))) (node (node (node (lf 1105927) (lf 15772115115) (lf 136903762026649) (lf 3309923)) (node (lf 114909770817673) (lf 66524279136297) (lf 15101272273) (lf 138548666662936)) (node (lf 119307280490633) (lf 1728707) (lf 136905641320661) (lf 15704997946)) (node (lf 10671546511) (lf 5436448785) (lf 3227941) (lf 138555109113976))) (node (node (lf 11208417415) (lf 11409866894) (lf 14832853147) (lf 3375481)) (node (lf 14161191059) (lf 1531963) (lf 127558852821190) (lf 138548935098396)) (node (lf 32437673615371) (lf 5436416071) (lf 136905641238745) (lf 14630469699)) (node (lf 35736342732817) (lf 63228026216531) (lf 3424567) (lf 35736342732817))) (node (node (lf 10403029131) (lf 102816619585683) (lf 68725987057741) (lf 85771570872336)) (node (lf 10537345173) (lf 68723570860077) (lf 129758144315562) (lf 12214255651)) (node (lf 120409073868947) (lf 6107537483) (lf 139104060407996) (lf 1884246)) (node (lf 106113677893785) (lf 7852433491) (lf 3440961) (lf 106113677893785))) (node (node (lf 112160656171146) (lf 1499191) (lf 139103053652125) (lf 138548129792016)) (node (lf 87421443301523) (lf 1441187618913452080) (lf 64329148424243) (lf 119858981978166)) (node (lf 8117288054694580748428) (lf 13758980237) (lf 3326229) (lf 136354475212896)) (node (lf 1368103) (lf 1540278906820018198) (lf 3539287) (lf 1368103)))) (node (node (node (lf 1543626759) (lf 3288703019) (lf 136903761928345) (lf 3309933)) (node (lf 936836693155233928) (lf 66524816023577) (lf 1859683) (lf 102265050841116)) (node (lf 7969822190145161576596) (lf 1646787) (lf 16443662549) (lf 12885450816)) (node (lf 18144022470673) (lf 53331750395921) (lf 3162407) (lf 18144022470673))) (node (node (lf 84122371432583) (lf 1466419) (lf 14698504347) (lf 3506553)) (node (lf 12013756563) (lf 1414163272302936090) (lf 1908841) (lf 105563719991326)) (node (lf 50031738707979) (lf 7047159881) (lf 136905573990584) (lf 1884227)) (node (lf 53328528744465) (lf 102158438002440724053245970) (lf 3211577) (lf 53328528744465))) (node (node (lf 11476787339) (lf 1089973376620322962) (lf 139103322218715) (lf 102264245534736)) (node (lf 1237015) (lf 12953559227) (lf 1639370194458083372) (lf 704547)) (node (lf 8043618172539944263818) (lf 981896882577490058) (lf 3285391) (lf 16912449622)) (node (lf 123708011454621) (lf 14832804051) (lf 3178821) (lf 123708011454621))) (node (node (lf 2080497675) (lf 1396146674501730326) (lf 1843359) (lf 100065759117336)) (node (lf 100615582834823) (lf 106115557171361) (lf 1666395090623021106) (lf 15704965174)) (node (lf 1302559) (lf 15906611405) (lf 3375389) (lf 16241279077)) (node (lf 15503515783) (lf 53332287348809) (lf 3440987) (lf 15503515783))))) (node (node (node (node (lf 1138823) (lf 3825606697) (lf 66526963769429) (lf 3375457)) (node (lf 10671480971) (lf 101167352135830) (lf 1585320401323098144) (lf 10201251864)) (node (lf 819742003734659206) (lf 1597507) (lf 133605831098546) (lf 12482797626)) (node (lf 1288046537603203086) (lf 663567) (lf 3408159) (lf 16644882552))) (node (node (lf 9597689991) (lf 7315267629) (lf 1794139) (lf 3391859)) (node (lf 5570207763) (lf 106115288719513) (lf 133056612294850) (lf 119857237147676)) (node (lf 17044376608787) (lf 116561924391106) (lf 1135043461982863572) (lf 15436611648)) (node (lf 53328528793625) (lf 123709085524113) (lf 3326251) (lf 53328528793625))) (node (node (lf 2885787659) (lf 11289920815357025861650) (lf 68725987057755) (lf 3391869)) (node (lf 46731190542357) (lf 103366643761306) (lf 136355080093896) (lf 123155906297886)) (node (lf 120407060603027) (lf 14564335817) (lf 1711436585662906428) (lf 16643981379)) (node (lf 106113677910173) (lf 133605361344659) (lf 3391803) (lf 106113677910173))) (node (node (lf 7453250302387237781643) (lf 1548473) (lf 139103053766813) (lf 119856431841296)) (node (lf 30238650327059) (lf 139100906021021) (lf 138554371817676) (lf 16241279011)) (node (lf 85837127537679366701088780) (lf 7315529805) (lf 3514795) (lf 133055537627226)) (node (lf 8264866511433774596240) (lf 16443482325) (lf 3457359) (lf 8264866511433774596240)))) (node (node (node (lf 1597579) (lf 1400875) (lf 103972048106303450790821912) (lf 3514795)) (node (lf 44533509398541) (lf 35737953558569) (lf 15101305049) (lf 15704719384)) (node (lf 84628054252200188107210772) (lf 811075) (lf 13724918087124272316500) (lf 123157785346106)) (node (lf 87421577519247) (lf 1504246260973486094) (lf 3522847) (lf 16913350780))) (node (node (lf 10134610055) (lf 1392806) (lf 1558296054712582170) (lf 3309941)) (node (lf 5570256915) (lf 16711688377) (lf 958565) (lf 15704752156)) (node (lf 50029725442059) (lf 127007083520135) (lf 1693419988130267192) (lf 138551351017536)) (node (lf 18143888220177) (lf 1728595) (lf 3326259) (lf 18143888220177))) (node (node (lf 2885902347) (lf 12550824083) (lf 68725718605853) (lf 3539325)) (node (lf 10268876947) (lf 35738222026781) (lf 129207851638955) (lf 133051511095326)) (node (lf 102815008776339) (lf 14564270217) (lf 139104597410012) (lf 14630469718)) (node (lf 106113677910161) (lf 1744981) (lf 3350935) (lf 106113677910161))) (node (node (lf 86321394720907) (lf 2007229) (lf 123709890863261) (lf 15704653840)) (node (lf 47830836371463) (lf 16980091037) (lf 1933520) (lf 12214362166)) (node (lf 121506840682651) (lf 14027432139) (lf 3326221) (lf 15436873824)) (node (lf 811043) (lf 1540279456911474758) (lf 3408215) (lf 811043)))) (node (node (node (lf 1006706695) (lf 15771984011) (lf 136904298930377) (lf 3342691)) (node (lf 720655664502898824) (lf 66524279136281) (lf 15101272225) (lf 86871887822876)) (node (lf 119309428007049) (lf 1859779) (lf 16712114419) (lf 133053390143546)) (node (lf 720663361889681550) (lf 6510223433) (lf 3260709) (lf 720663361889681550))) (node (node (lf 13355901063) (lf 35737416605713) (lf 121510733439131) (lf 3408249)) (node (lf 10403111059) (lf 33539064487963) (lf 127558852821158) (lf 10603487262)) (node (lf 50029859659787) (lf 5973352521) (lf 136905641107641) (lf 14631329882)) (node (lf 53328528777233) (lf 50033618214931) (lf 3506487) (lf 53328528777233))) (node (node (lf 11476770955) (lf 133603213631667) (lf 53332555702301) (lf 86871082516496)) (node (lf 117108525703317) (lf 68723570860061) (lf 129207784521898) (lf 12482723875)) (node (lf 120409073868939) (lf 6107521035) (lf 3162371) (lf 1917014)) (node (lf 123705863938201) (lf 6241853525) (lf 3506497) (lf 123705863938201))) (node (node (lf 1171471) (lf 11437233557518980268054) (lf 9298167940976811344076) (lf 85772107743256)) (node (lf 100615582834835) (lf 1441187618913452064) (lf 1666395641519816786) (lf 123157516910646)) (node (lf 8117414157133615939732) (lf 14832771277) (lf 3375385) (lf 138553498501216)) (node (lf 1324080283297005574) (lf 1777753) (lf 3293529) (lf 1324080283297005574)))) (node (node (node (lf 2617368583) (lf 3020251149) (lf 1117015867454554312) (lf 3342701)) (node (lf 936836693155217544) (lf 11511308769138242289688) (lf 1594329250314862626) (lf 105563585773596)) (node (lf 7969822186296669536392) (lf 1745091) (lf 139104933028053) (lf 13087801408)) (node (lf 35736342749213) (lf 15101206733) (lf 3211559) (lf 35736342749213))) (node (node (lf 110511187435657) (lf 32439284424723) (lf 990912328639266970) (lf 3539321)) (node (lf 14161240211) (lf 1414162721943142426) (lf 1621353596925313064) (lf 10603749406)) (node (lf 87421711769747) (lf 14027399367) (lf 136904768684216) (lf 1884355)) (node (lf 53330676293657) (lf 102158438020455122562727954) (lf 3277113) (lf 53330676293657))) (node (node (lf 13624270987) (lf 1515699) (lf 139103053766869) (lf 105562780467216)) (node (lf 17044108140563) (lf 106115557187741) (lf 16980484331) (lf 14630469667)) (node (lf 8043618171440365453450) (lf 1053954476615417994) (lf 3293443) (lf 123159932829786)) (node (lf 106113677861009) (lf 16443416787) (lf 3260741) (lf 106113677861009))) (node (node (lf 9731956875) (lf 1396146124410372118) (lf 1794207) (lf 102264782405656)) (node (lf 100615985488019) (lf 12953551032) (lf 134706483585203) (lf 133053121708086)) (node (lf 17044242358287) (lf 15906480269) (lf 3391773) (lf 16643981413)) (node (lf 127005875298439) (lf 66526963769431) (lf 3490139) (lf 127005875298439))))) (node (node (node (node (lf 1204359) (lf 3288670217) (lf 53332287332377) (lf 3408225)) (node (lf 10671480967) (lf 101167352037526) (lf 1585320401323032608) (lf 119856968712216)) (node (lf 1253401) (lf 581699) (lf 2007157) (lf 13087752250)) (node (lf 10805829787) (lf 614471) (lf 3440927) (lf 16913318012))) (node (node (lf 10134560903) (lf 7315365933) (lf 51133398278171) (lf 3424627)) (node (lf 1812127763) (lf 136902151184567) (lf 827491) (lf 123155772080156)) (node (lf 17044376608779) (lf 1630279) (lf 2039929) (lf 15705047104)) (node (lf 35736342749201) (lf 14027399313) (lf 3211569) (lf 35736342749201))) (node (node (lf 1812062219) (lf 12550856883) (lf 53332555816989) (lf 3416479)) (node (lf 1243039678253408274) (lf 102816283967642) (lf 130307900334283) (lf 10604027934)) (node (lf 102814874558603) (lf 15638077641) (lf 1711436585126035516) (lf 16644595832)) (node (lf 88521357598865) (lf 1089990970819895490) (lf 3440955) (lf 88521357598865))) (node (node (lf 15944059559947) (lf 1515669) (lf 139103322218709) (lf 123154966773776)) (node (lf 47830836371475) (lf 12953559197) (lf 15906709713) (lf 16643981347)) (node (lf 85837127663781805736280084) (lf 5436448781) (lf 3547567) (lf 136354072559706)) (node (lf 319523) (lf 14832803989) (lf 3162451) (lf 319523)))) (node (node (node (lf 1597587) (lf 1342096881098178570) (lf 136904298930389) (lf 3539297)) (node (lf 44533509398537) (lf 35737953558553) (lf 15101305041) (lf 133051108442136)) (node (lf 84628054252200188107210760) (lf 1630403) (lf 13724936101522781798484) (lf 12483076154)) (node (lf 10671579287) (lf 1712209) (lf 3178789) (lf 136355683172466))) (node (node (lf 11208351879) (lf 1392782) (lf 1558295504352788506) (lf 3342709)) (node (lf 5570453523) (lf 16711622809) (lf 128108608643239) (lf 133051376877596)) (node (lf 50031738724379) (lf 109964519030918) (lf 1693419988130136120) (lf 704579)) (node (lf 35736342732825) (lf 63227757764691) (lf 3359031) (lf 35736342732825))) (node (node (lf 5033517067) (lf 16308986035) (lf 68725987057749) (lf 3383707)) (node (lf 117108257235091) (lf 68723839311931) (lf 129758144512202) (lf 136350046027806)) (node (lf 102815008776331) (lf 15638012041) (lf 139104597409980) (lf 15033172054)) (node (lf 123708011454623) (lf 5973385299) (lf 3375425) (lf 123708011454623))) (node (node (lf 112710479126669) (lf 2007189) (lf 139103322218653) (lf 133050571571216)) (node (lf 47832447049751) (lf 1581121) (lf 1900752) (lf 13087719478)) (node (lf 121506572230797) (lf 14832738507) (lf 3178773) (lf 15705309280)) (node (lf 368681) (lf 1540279456911474710) (lf 3424599) (lf 368681)))) (node (node (node (lf 2617319431) (lf 129205167022219) (lf 123709622395033) (lf 3211625)) (node (lf 7674566190327676371080) (lf 35737953443865) (lf 15101206689) (lf 10469269532)) (node (lf 6789122479188201341064) (lf 630857) (lf 139104664576213) (lf 136351925076026)) (node (lf 1318945) (lf 5436416017) (lf 3309861) (lf 1318945))) (node (node (lf 13356032135) (lf 35737416572945) (lf 14698569931) (lf 3424633)) (node (lf 12013723795) (lf 1414163272303001642) (lf 127558852591782) (lf 100066161770526)) (node (lf 50031738740763) (lf 7047094345) (lf 136905574121688) (lf 15033172035)) (node (lf 53330676293661) (lf 63227757748243) (lf 3522871) (lf 53330676293661))) (node (node (lf 13624254603) (lf 133602945163411) (lf 68725987057693) (lf 9663963152)) (node (lf 14295441557) (lf 68723839311917) (lf 1941613) (lf 12885426211)) (node (lf 8043492070650799079562) (lf 129207314784459) (lf 3187075) (lf 16241279062)) (node (lf 106113677893777) (lf 7852433429) (lf 3522881) (lf 106113677893777))) (node (node (lf 17043571204103) (lf 1396146674501828646) (lf 8265136760400524181660) (lf 86871619387416)) (node (lf 87421443301511) (lf 1441187618913386528) (lf 1666395641519816754) (lf 12214640694)) (node (lf 8117414155484147122316) (lf 15906513101) (lf 3490073) (lf 1884261)) (node (lf 12282290311) (lf 53332287348821) (lf 3359067) (lf 12282290311)))) (node (node (node (lf 4764852231) (lf 7315234859) (lf 1008925627771322520) (lf 3285391)) (node (lf 1204243) (lf 12953526455) (lf 133606435250403) (lf 10469531676)) (node (lf 7969822190145161576584) (lf 1679561) (lf 16980582645) (lf 12885606464)) (node (lf 53328528793629) (lf 123709085556881) (lf 3309863) (lf 53328528793629))) (node (node (lf 109960827576454) (lf 63225878470707) (lf 1810525) (lf 3187075)) (node (lf 14161436819) (lf 103916399583387) (lf 16712016103) (lf 13087522846)) (node (lf 87421711769739) (lf 14564270279) (lf 2072701) (lf 1916995)) (node (lf 53330676293649) (lf 133605361361107) (lf 3309881) (lf 53330676293649))) (node (node (lf 11476885643) (lf 1548467) (lf 121510733455517) (lf 9664225296)) (node (lf 30238650343447) (lf 139101174472891) (lf 15906726093) (lf 15033172003)) (node (lf 8043618172539877081226) (lf 1679437) (lf 3326211) (lf 14630559834)) (node (lf 123705863905425) (lf 14832836821) (lf 3293509) (lf 123705863905425))) (node (node (lf 87420906365063) (lf 101717107957911) (lf 15034171550) (lf 105563317338136)) (node (lf 100615985488007) (lf 106115490054304) (lf 134156727894226) (lf 136351656640566)) (node (lf 1288047087694594070) (lf 663627) (lf 3490077) (lf 16912449637)) (node (lf 126456052375686) (lf 53332287348761) (lf 3539291) (lf 126456052375686))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x160a3cac3450649 0x1e5e2e785838c9e 0x4dc0bf479982fe 0x1b3c38b81ab0f37) (w 0x159c2eb479d8ece 0xbe42b285d48baf 0x48c161479f8b16 0x1e8e31c86368f43)) (q (w 0x127c25947a58ba6 0x1ea631c86088f4f 0x14bc24487ab8c6e 0x1ebe0d584888f5b) (w 0x60c3d8c5830c09 0x1ed632786328f67 0x170a3dbc64f0c09 0x1ed42d745c38c9e))) (q (q (w 0x1ee614582848f6b 0x16323ddc5650c75 0x84c119458d8ace 0x3ec0fb82868f7b) (w 0xbd416686a48f7f 0x1f0e10986b88f83 0x1f161888315099d 0x199a3e3c1370301)) (q (w 0x1a8a3e4c1ab034e 0x1d3434284470382 0x122424383fd0816 0x96400847cb832e) (w 0x163c31f85a88f9b 0x9da2d4c1f10486 0x12c426247cf8522 0xb3c17947d18682)))) (q (q (q (w 0x1f4e014804085e7 0x1f56117805d09a5 0x60a3d0c2c90f41 0x173a3ebc1a501be) (w 0xbd415b87d98b86 0x13a23edc1ab059e 0x7e425a47dd89ba 0x1f8628885028fbf)) (q (w 0x17723f1c4dd099d 0x181a3f2c5710c3e 0xb0a3f3c6450c8e 0x75436247e985ca) (w 0x1fb639880108fd7 0x190a3f7c28b0241 0x183430545698ad2 0x121c3f8c5d50c17))) (q (q (w 0x179631085e48fe7 0x121a2d9c5630b65 0x191c2e846218f62 0x193c2fb47f58c8a) (w 0x17223fbc6050bef 0x191c2e247f98aca 0x17f23fdc5850b8b 0x1cd400847f98ff2)) (q (w 0x1ffe2fb86428ffb 0x423f9c7f305ed 0x1c7400848018e96 0x201639c80109007) (w 0x31a403c7070021 0x17823f2c3190fca 0x20262cc83190ac2 0x202e23584670649))))) (q (q (q (q (w 0x562406c1f90459 0x16ba0acc15b0016 0x1ed413d415b8c9e 0x1eee3dd852e901f) (w 0x173a3d2c7a50a5d 0x204e13d881182b6 0x9ec40ac5650b69 0x18e42f748178b16)) (q (w 0xfc440dc5871033 0x17ae32785ea903b 0x16cc2c3481f8c66 0x162c40a827c9043) (w 0x1bbc0084823847e 0x1eee3dd85f0904b 0x1c7c37882910eb1 0x20a60fc8288904f))) (q (q (w 0x1bfa415c4610649 0x20b637a86f107fa 0x1912417c5eb0c09 0x15942c546458c8e) (w 0x1c8c14887728acb 0x19042c8458b8dea 0x16aa2ddc1f10b76 0x9162ca82450ab6)) (q (w 0x16622adc5db0631 0x14ea2b0c1f10ac2 0x145429d45958a22 0xb0c02f82c08b33) (w 0x20c63f882f68b57 0x1ff2419c2111009 0x5460a8814f029a 0x134a41ac2130459)))) (q (q (q (w 0x17142d848378426 0x20ee28885009073 0x178a41ec49f09a1 0x191c2fc45e38c9e) (w 0x1412420c5ed107f 0x12fc3c34843893e 0x211e1d9842a908b 0x1622424c5110a6d)) (q (w 0x12fc3a945898bca 0x212e40e81828bcb 0x8ca426c1f9096d 0xb34359484f83f2) (w 0xb3438a4851859e 0xb643c648538d5e 0xc5425c48558d5a 0x1e7c0c14857861e))) (q (q (w 0x216625f86c88f3f 0x216e353812b0eb9 0x131242ec211045d 0x217e27684eb068e) (w 0x1c4436481290d55 0xd141a584ee90c3 0x1dd4226875c90c7 0x18e431348658d4e)) (q (w 0x25231cc5c70c4f 0x188a433c05500b6 0x1fd417a464f8c9e 0x15a62b486228feb) (w 0x1eac24546238a8a 0x15142b186488917 0x99416145638c6e 0x191431a463784ba)))))) (q (q (q (q (q (w 0x19262e782f48c6b 0xbd4434c7d90571 0x21b631f855490d7 0x21be0f880030b1e) (w 0x14ba438c4bb0a59 0x142436748738816 0x1896323862490eb 0x1c9a43bc34d007d)) (q (w 0x1b4243cc78b0522 0x1554001487590ea 0x142427c45558aae 0xadc41c827c8aaf) (w 0x21ee3da85309073 0xa44348487d84f6 0x159c2e5487f851e 0x172e14a88728acf))) (q (q (w 0x190a245c40b0916 0x18426a48738b86 0xd1c1d5488180be 0x1352441c4eb09da) (w 0x14c2442c05b00ba 0x137426848878f56 0x222e01b82309113 0x1542446c213045d)) (q (w 0x1532447c5070592 0xa4435d489189ba 0x1c7414887469127 0x20ae22e882a912b) (w 0x153244bc81104f1 0xae244cc55304da 0x1304274489b847e 0x227e26b84e8913b)))) (q (q (q (w 0x176c2f3c63f0bcd 0x228e14a872a9143 0x14b2452c2d50d39 0xf7c192480f901e) (w 0x105620a8324914f 0x22a629b82690a79 0xb1a455c4030a5d 0x188c27c48ad8476)) (q (w 0x22be10a82328c47 0x22c618182650601 0xc64001886d0bb5 0x21b61d183248bb7) (w 0x7c2459c255058d 0xb242a948099012 0x22de1f0854c916b 0x1a8a45cc5670571))) (q (q (w 0xcba45dc74d025e 0x20c424248bd867e 0x22fe12a82889063 0x7c2460c3e509fd) (w 0x8a44044245848a 0x151c14c83d706d6 0xbd40b381690a8a 0x8a62e7857b0c86)) (q (w 0x5fa461c7b10909 0x95428248c581c2 0x23261248284918f 0x176a465c6470b09) (w 0x8a2466c35306aa 0x8a60ce82d90256 0x233e1a3833d096d 0x2314468c7fb0575))))) (q (q (q (q (w 0x20840c148d38252 0xb6417a48d584f2 0x1e963d282f491af 0x1bc246cc37b09c9) (w 0x236e23e86f30766 0x122246ec4bf09dd 0x17e246fc3f1105e 0x10b43cd85f99196)) (q (w 0x104419248cb826e 0x12ec2774411882e 0x238e14d853111c3 0x21b220ac40f0829) (w 0x9b4160486d873a 0x1ec424448e584c6 0xe64474c18111cf 0x4a40bf48eb80f2))) (q (q (w 0x3841ff881c91db 0x111421648ef918a 0x10ac3fb848491e3 0x23d619e84ee91e7) (w 0x17c247bc1c70329 0x208413c4815902a 0x121247cc17f1043 0x60a2f7c5ef0f52)) (q (w 0x5fa3d4c3ef1036 0x20740bf48e791ce 0x22ca47dc0ef103b 0xe5424448fd842e) (w 0x17862f0831891ff 0x16ba480c0370969 0x1f9c2a045af8f6e 0x18342f847b78906)))) (q (q (q (w 0x183c2eb88d68be3 0x16de2ec85b69207 0xae2482c2a90a75 0x1cc04c490785aa) (w 0x242e0f082fe9213 0x602486c5b704f9 0xc92487c4870f62 0x3bc0bf491189be)) (q (w 0x177c301862c9227 0xfba287c3190a1e 0x2e4142462d9032 0x245e1a884d4922b) (w 0xd625c80350511 0x12cc25a8037065d 0x246625f8536806f 0x246e28a824b0a05))) (q (q (w 0xc6248ec1370859 0x98c28245df8bbe 0x1eac295491f89fe 0x248e1d084ec9243) (w 0x17f2450c8a10631 0x3bc13c45fd8c1a 0x240e4818484924b 0x1344267806306b5)) (q (w 0x145c233854c924f 0x24a616482fc8a2f 0xda495c4bb09d5 0x12ec295492d897e) (w 0x24c625f84e8925f 0xa0a499c0790301 0x128a49ac2850066 0xc4c1e444a3862a))))))) (q (q (q (q (q (q (w 0xcbe187832e8793 0xf1a1adc31106b5 0xc4c1e543c78626 0xd76188835c8797) (w 0x83a45ec30f1179 0x12a425e420f83d2 0x1436256850c897b 0x136a121c1eb0485)) (q (w 0xc2c1de44db8956 0xee618583b8877b 0x7d21ddc30b0775 0x7b424e41f583ce) (w 0x22be04288ae893b 0x23322d4c1eb0b51 0x157400148cd8612 0x157e2af80028abb))) (q (q (w 0x7c2001c5590005 0x16440f845598b1e 0x16462c981f08b1f 0xc620f8c59703e1) (w 0x191c2be43198bba 0x15de30685768afb 0x15e22bfc60d0afd 0x17642c045798bb2)) (q (w 0x164e31f86108b03 0xa2cbc63f0b35 0x19042c740038c82 0x164631885908b1f) (w 0xc622b5c61f0ad5 0x180c2fa43198c3e 0x1576301855c8b37 0x15b22ecc6030bbd)))) (q (q (q (w 0x17342b9456d8b9a 0x16962e685a48ae7 0x17022d6c5cd0b59 0x17342af45c18b9a) (w 0x129c186849c8abf 0x128618a84a0893b 0x422e6c3150021 0xc1400845dd8db2)) (q (w 0x17d635f80108bbf 0x42301c73d0021 0x1a84008460d8e86 0x187e3a380108c23) (w 0x42318c7410021 0x664469463f8cc2 0x191e0d488ea8c83 0x176236cc1a511dd))) (q (q (w 0xf221fcc40107f2 0x171415c4401817e 0x23ae097890691a7 0x13b2477c2cd05e9) (w 0x17e40c0490786f6 0x14bc40f83ee926f 0x24ee03c81829273 0x14c2469c8d30b09)) (q (w 0x244a49ec5870f46 0xf6c460493f8256 0x14041ee85049183 0x250e0a082c29283) (w 0x157a4a2c05502e5 0x251e0c180ed01ce 0x10b216bc2d70ac1 0x113409785470ffe))))) (q (q (q (q (w 0x144c48c494985aa 0xcac19485da9297 0x3fc07e85cc8657 0xb3c14d82f4929b) (w 0x254605c83c8929f 0x140a4a9c55f0c29 0x255e11d8955875a 0x5724acc1f3096d)) (q (w 0x4ac462495b800e 0x1ee611d87b892bb 0x18b62c384030c59 0x252a4afc28b1251) (w 0x135c2a0494b881e 0x258e3ff842a92c3 0x384215884107dd 0x24e24b2c3b30806))) (q (q (w 0x17e4215493981c6 0x258e4b1854492cf 0x15424b4c2d5025e 0x384316496b85ca) (w 0x25b607183ee8c5b 0x24e24b7c02f0021 0x158c2974939852a 0x3840d087a88ac7)) (q (w 0x189427a49718806 0x10bc1c383ec92e7 0x25de07083ee92eb 0x18cc17a888f0a5d) (w 0x25e62f985eb0bae 0x186e26d85d90c35 0x12f62c786170979 0x238a30bc9530939)))) (q (q (q (w 0x25a24a9c5870f46 0xb3c3d24969889a 0x25f628e854c92f7 0x25fe14585070a75) (w 0x2606095844d0855 0x17ea4c1c26d0aa5 0x12ec27449858c4e 0x261e2fd87a30a56)) (q (w 0x10a430984490bb1 0x13d41c38329093a 0x18cc2f5864f07da 0x261c27484bb0a56) (w 0xecc284835f09be 0xeee45083ba930f 0x120a4c4c36d09d9 0x181c1f6898b8702))) (q (q (w 0x26362fd883f1032 0xe1c241882f07d9 0x26364c6842906fe 0x26324c7c38f09d9) (w 0x11cc19249918766 0x264e2a9847388e2 0x22da4cac98f090d 0xdd427648b787be)) (q (w 0x26660de82f4932f 0x227a30cc61909b5 0x227e29585410976 0x10b24cdc2630585) (w 0x13aa4cec12b126e 0xbac180499f89ba 0x13b41a384ea9343 0x268e24f891e868f)))))) (q (q (q (q (q (w 0x14024d2c49f099d 0x2a41de49a78a32 0xd72054c3ed07e2 0x75c180435d86e2) (w 0x13d405783b8877b 0xd5c26749a989ee 0x1f9c24249ab89be 0x1fc424249ad8a8a)) (q (w 0x22844d449af85ea 0x26a626484b29143 0x26c625c83410969 0x127c4d2836f124d) (w 0xb1c12f82c486df 0x26d6310817e9367 0xd161a2834b0fb9 0x13ba4dbc1470589))) (q (q (w 0x2c1e449b98982 0x113411449bb86b6 0x19143d1889e8453 0x161441f8980913f) (w 0x26fe2718898937b 0x1f7449384c10945 0x95414149c189ba 0x271626087dc9387)) (q (w 0x118e231845f0649 0x151414585070a71 0x181c2eb864505ea 0x23741c784870c1e) (w 0x16442d0820e938f 0x271e25f89c68b43 0x151a4e4c2a705f9 0x115c16a84870fce)))) (q (q (q (w 0x272e271854c8fcf 0x2736144825d050d 0xda4e7c3f50a75 0xc924e8c4b3067e) (w 0x23724e9c41b0826 0xac418149d5871e 0x276625f88a893af 0x1e561ef83750f29)) (q (w 0x13a24edc4c31151 0x12fc27549dd89be 0xbd24f0c4dd13bf 0xb3c17b49e3859e) (w 0x279e171855093cb 0x14ea4f4c4bb0965 0x91c16149eb8546 0x13aa4f7c2e113db))) (q (q (w 0x21b44ee49f189be 0x27ae28a89ea93bb 0x14123fac7f50a89 0xb3c4e349f3878a) (w 0x27de06f817e93eb 0x140a4fcc2550585 0x14024fdc515049e 0x274a200c4ff0802)) (q (w 0x80440449fd89c6 0x8e42c785a693ff 0xf761ee83248473 0xc922c7c3ff12d9) (w 0xb0a2d3c82b12fa 0x227c304496d816e 0x151244fc4850c0e 0x1eac242497d8a12))))) (q (q (q (q (w 0x280619084768f57 0x60a501c4f304f1 0x55447e4a0581de 0xd1445b832491fb) (w 0x3bc3cd48b789ba 0x2826014803e940f 0xc02505c34b0839 0x9641634a0d838a)) (q (w 0x10b42fc8184941f 0xff42444a11826e 0x248649084889427 0xfba50ac5f10c51) (w 0xecc1f64a178766 0x286e28487a49433 0x1ea250ec7cd0585 0xfca50fc0e10766))) (q (q (w 0xaea510c4291082 0x147c29d4a238ff2 0x289e28f8550944b 0x1532514c51f0a71) (w 0x37c46a4a2b89c2 0x28be28c8550945b 0x13a2518c5190a9d 0x13a2519c32506f6)) (q (w 0x13a6271854d0a66 0x14ce29d826d05fd 0x28d622b81b51359 0x4251bc12f0855) (w 0x209251cc0330172 0x115c4814a3b827a 0x28f614d86fe9207 0x4251fc213058d)))) (q (q (q (w 0x127c26a4a418066 0x291616a85469487 0x121a523c20d045d 0x4fc51d4a498732) (w 0x85e10b82c69477 0x26be205829b135d 0x292e09881330abd 0x293623684690649)) (q (w 0x1eca527c50909e9 0x294624480e100f2 0x227e2848445113d 0xc02529c44711e5) (w 0x1bac34c8a5585ce 0x65c0d5819f14af 0x236c4c686f094b3 0x111444f8a590d6e))) (q (q (w 0x14ac24d89e8913f 0x1894319898d89ea 0x3841f785ed0bd6 0x261c37c84110cf6) (w 0x11ec37886b70766 0x1bfc284889f0dea 0xfd437b86ed0dde 0x12fc37c489f8df6)) (q (w 0x103c20a89dd130f 0x264437849e98dde 0x27a437a844507ea 0x227e37e86fb113e) (w 0x22b24f4c8dd0df1 0x13b427b86e90996 0x48c24e8133087a 0x17840c08593128e)))))))) (q (q (q (q (q (q (q (w 0x114c1ca83850ab6 0x193c30584850912 0x18f4319863b0b1a 0xf6427784bb0a56) (w 0x107428483cd07be 0x1adc52c89e90dfe 0x11e423e86f50de2 0x1b4c376889f0de6)) (q (w 0x1bec43183f50dee 0x137427645938dfa 0x1bec2c98701113f 0x22b622289908b27) (w 0x10a24c8c8e10a55 0x17ac2fb8a19070e 0xf841ec84fe93d3 0x127c4d5832514b3))) (q (q (w 0x297626f84ec94b7 0x1be424f8a59064a 0x1bec43186ef0b26 0x297e04082308b27) (w 0x1072032c21500c9 0xddc1ce84eb097e 0x1be42c988630646 0x1ebc22b8a5694c3)) (q (w 0x18ec35b860b0906 0x8c429580830122 0x1bf425d84af0a12 0xe3c26789a509d6) (w 0x139c4d440918df2 0x10f2048c6f90122 0x115c3798699028a 0x14243db89a9888a)))) (q (q (q (w 0x1f404086fd104a 0x135411784d7093e 0x1be41c7809109a6 0x1ba44d489f48123) (w 0xb0441286b70356 0x97403e80830dd6 0x132411782ad04ca 0x12cc25b84eb03f6)) (q (w 0x24437f84bf0a72 0x224437a83ab0e02 0x164c3ca83f50926 0xc941ec83e10df2) (w 0x246377886314c2 0x1bfc2758509125d 0x19ec11784130996 0xfd40c088c500ea))) (q (q (w 0xe2c0be88de8f6f 0x1bfc284898c82fb 0x3841f5867b0826 0x1edc0be8183071a) (w 0x16342f1864f0f46 0x122430786050c12 0x11f435b86f106a2 0xf8444887010dea)) (q (w 0x24437c8a5b0dfa 0x1e544318a61064a 0xfd42c9838f0dde 0x1bac173817482fb) (w 0x65c0cf81ab0d32 0x10ec23e86b702fa 0xc9404883e30dea 0x164c3ca886314c2))))) (q (q (q (q (w 0x21c118417d8dde 0x5f22c9c1fb07d7 0x854117417d88f2 0x5f41ad805d0bc7) (w 0xb1202ec09114c2 0x12bc11840918426 0x17602e86fa82fb 0x15423dbc3d90791)) (q (w 0x1114241492f84be 0x19ec4a786ea931b 0x384425494f8dfe 0x103c4ee84149097) (w 0x26a625f89f0881f 0x218c19780311115 0xf644a8405d80ba 0x10bc42083ec92a3))) (q (q (w 0x13441b8835a93bb 0xc8421149f189aa 0xaac17f44218842 0xb0a52bc2e70847) (w 0xb9c17f4a5b84b2 0x20943e689f294c3 0x145428047cd8dde 0x7341814a63849e)) (q (w 0xb1405d82c094cb 0x29a6038817294cf 0x1a52535c12b0301 0x8fc27b4a6d836a) (w 0x12ec0f9887c94df 0xeaa538c4b30972 0x204c17c4a7386da 0x29d605b80109027)))) (q (q (q (w 0x204a53bc1f9050d 0x6f43434813851e 0xb340d982f694f3 0x29f623286a294f7) (w 0x15442a7837b08ed 0x2a0611f84f894ff 0x1512541c23f04ed 0xc425c497f92fe)) (q (w 0x14242964031805e 0x1502543c7a3150b 0x3f43f645418a12 0x2c0814a8981fe) (w 0x3fc53a4a8b800a 0x150a546c2870506 0x102c2b146358c6a 0xe3c47045638a12))) (q (q (w 0x2446431891091c3 0xdc6268837109a9 0x1972547c0ef07dd 0x2a4639186bb0352) (w 0xc92549c4570909 0x296420089ab10c6 0x235254ac4ff0626 0x97429d4a9781de)) (q (w 0x25ba54ac501152a 0x25be117822d00b2 0x14b254cc2c514ce 0x3ec14446358c6a) (w 0x9a42804a9b83ee 0x2a7e0438802953b 0x13ac277837709c9 0x21404380109543)))))) (q (q (q (q (q (w 0x2a7e0428a9e9547 0xcba3d5c7ab0a5d 0x127c25c4aa59362 0x2aa613282c0954f) (w 0xf22555c3270971 0x9745544aad87b6 0x111422386b29553 0xeae19183aa955f)) (q (w 0x2ac63b3840b0d0d 0xa22559c86d09dd 0x111c34d4ab584ba 0x21431f4ab78e1a) (w 0x122a55cc0870106 0x122255dc39908ae 0x115c3b44abd8732 0x19ba55fcaaf0d4a))) (q (q (w 0x285a560c6730a12 0xde403945ef8bde 0x652561c0950136 0x27c2562c14d01e6) (w 0x84c26a4ac78426 0x255628389549593 0x140a432cabf10c9 0x2ab252dca5b017a)) (q (w 0x11e41e44435886a 0x2b360fd82309597 0xe941924acf8062 0xcc118439f873e) (w 0x2b4653a83a5805a 0x11da569c2870506 0x11cc1ba880b1056 0xc841d54ad587ca)))) (q (q (q (w 0x239402f82c28757 0x46256bc26304da 0x21b44dc4ad9807a 0x2b76190831b15b7) (w 0x260e26e89831121 0x2b562a78ad50aa5 0x153a56fc4af0459 0x267c3654ae189ba)) (q (w 0xe9c192499f90b2 0x2b96176855095c7 0x18c265898906b5 0xefc28d84fe9313) (w 0x26241ab8ae7864a 0x1afc12885f5065a 0xf224c4c063093e 0xd5c574c32f000e))) (q (q (w 0xf142fa4aeb864a 0x2bac18f832d124e 0x18c4c485051282 0x249e24f86bf0996) (w 0x26261e283590be9 0xc84196891f1376 0x26ee24f892706e2 0x1afc493837115ce)) (q (w 0x141974ae7893e 0xdc44dd8ae706b6 0x8c2493c49f124e 0x12c424f89bb8062) (w 0x127c35f8037065e 0x2b9e10a84d48963 0x247a493c49f124e 0x100c49c4aeb878a))))) (q (q (q (q (w 0x24e414286b695db 0x2cc08e86770806 0x9a41d680bf1472 0x2bac2008507123e) (w 0x26c436089270bea 0xc8419f832d0686 0x127c35f86cf0962 0x222a258c515065b)) (q (w 0x12c454a488b8062 0xc92196c32d093e 0x17d2258c4df0982 0x13fc28080bf03f6) (w 0x12c249cc515124f 0x12e435f89270a36 0x85419687a7093e 0x1a543f5817495d7))) (q (q (w 0x10a4097843f088a 0x78435d47eb885e 0xff4148811b0d8a 0x1e8c295852d07ea) (w 0x2bb433b87eb0bf6 0x262405e86c30d82 0x1adc0fd87c30bea 0x1b441d68a39050a)) (q (w 0x9a41378519123e 0x1b3c283826304da 0x12e435f8939124e 0xcb43d384bb093e) (w 0x2bac4d28351042a 0x249e24f88890fd7 0x17d402b806102ed 0x1b0c4a4869503f6)))) (q (q (q (w 0x98427f86b9077e 0x250428d824f04be 0x249c36884b11182 0xcb43d384b90d7e) (w 0x134426b84d506a2 0x250202bc49f0fd6 0x1e9c35f84b104a2 0x127c3f584d1065a)) (q (w 0x100c33e405780ae 0x100c33d41778e2e 0x100c344432d8dfe 0xffc3b947eb87fa) (w 0x1a123f5c7eb0d22 0x1fac3ac874f0816 0x24e61318282924f 0x1dc24c4c5690a85))) (q (q (w 0x8b24d2c68f07fe 0x8543ea4aeb80b6 0x2bae57582308fab 0x154c029837d00e1) (w 0x2442577c17502f2 0x14f4550853907c2 0x27de0cc89f69223 0xb0a578c08510b9)) (q (w 0x2bd60a68af3849a 0x2bde15882dd05fd 0x1f2432a81bf0d89 0x9e013803e8f93) (w 0xc9257cc0d30241 0x6dc3f94afb8a46 0x3dc41247f3859a 0xd3c0904afd81e6))))))) (q (q (q (q (q (q (w 0x107a57fc4c50696 0x1292580c31f0646 0xc4c51c44a5862a 0x1f263e48a909473) (w 0x2bda52bc1d314ad 0x3e457e4a9183a6 0x25760cc895c95ef 0x27021ddc30b0775)) (q (w 0x6b455d49c18636 0x1344031835a835b 0x96452d4abb899e 0x270618f89c084b3) (w 0x1aca4d7c1bd135d 0x273252dc775033e 0x14243dd4afd83ee 0x240419747bb9432))) (q (q (w 0x256a480c7a7093e 0xba417e495b800a 0x19ca582c29f1607 0xe643294b078732) (w 0x8b457582189613 0x2c3614f82fc9617 0x2322587c31f09c9 0xdb41ad4b1181fa)) (q (w 0x2c5624486c49627 0x8c258bc1f910bd 0x131258ccaeb0112 0x95c1444b0f961e) (w 0x6c434e4b1b81fa 0x2c7e02f896e963b 0x214117805f0329 0x2c8e3ff897c9643)))) (q (q (q (w 0x2982062c0c51011 0x7dc0084b25838a 0x2ca65888b27951a 0xa12595c26d0a71) (w 0x25f2596c53904c6 0x2a9425c4b2f85aa 0x1d7450b874e954b 0x14243ad4b318ee2)) (q (w 0xcbc4264b338eae 0x3041ec811c966b 0x2d40ab4b37819e 0x26043ff85449673) (w 0x2cee1e0843c8fff 0x13aa59ec0b50585 0xecc27a4b3f8992 0x4ac22689649683))) (q (q (w 0x1ac4226876692cb 0x1abc22687649687 0x2d1e16d82fc968b 0x55a5a4c5090dfd) (w 0x18653382c500c2 0x1bc2162c0e1142d 0x84c54c4a67865a 0x49c092855e9697)) (q (w 0x2d3e0408232969b 0xa125a8c2550581 0x2d4e12a89c30066 0xb025aac0590be9) (w 0x100c50b4b578592 0xbc016828696b3 0x2d6e50a84f8850f 0x2d525aec0b50509))))) (q (q (q (q (w 0x2c3c5504b55805a 0x2d7e23c86c2961f 0x25f25b0c1f90505 0x2d7c36245698ad2) (w 0x15125afc457089a 0x25ba4aac42b12aa 0x15c3654b6382a6 0x21f25b3c6cd16cb)) (q (w 0x21f614a840301c6 0x13da5b4c23f04f1 0xb8c16149899312 0x2db609486a496d7) (w 0x161a5b7c1810f8e 0x144429c4b718c4e 0x2dd61d0832496e7 0x2c0a5b6c13716d9))) (q (q (w 0x8341164b03855a 0x1bc25bcc1f316ef 0x1a125bdc685145a 0x1c25bec0ef01be) (w 0x1c60bc817500a6 0xbc5bfc219045d 0x4dc34a4b81800a 0x4ac34d4b83825e)) (q (w 0x1ae40708708970b 0x3843784b878cfa 0x199a5becb7d0cf6 0x57a5c4c1a1034a) (w 0x9ea5c5c00d001e 0x4a44fb4b8d81de 0x2e460e68300971f 0x2e4e14781a305e9)))) (q (q (q (w 0xadc15c804d041d 0x2b5c59e8010972b 0xa0c142803304da 0x20f256bc26304d2) (w 0xecc5404b3d89ae 0x13e421385449503 0x171431286450572 0x169430e84da884f)) (q (w 0x87c1b485a5841e 0xae415b8545009a 0x18ac32785670c86 0x2e5e16784f71312) (w 0x90c28685ad0c5d 0x121428389ce8487 0x68c364450d8a8a 0xc4c48f45ad8d16))) (q (q (w 0x11343ff462f862a 0x95428147ff85b2 0x2e66041822e939f 0x1762511ca230859) (w 0xa6c4cc4b9b889e 0x114c22785e0973b 0x2e861ac84d4973f 0x2e6a47fc40911fd)) (q (w 0xcf401b4b9b88a6 0x7bc0fa4ba38966 0x8fc5418021172a 0x7be2e1815b16d2) (w 0x29ba5cac1430fd9 0x7d2537c7571666 0x22142f145978b2e 0x12e4018832e974b)))))) (q (q (q (q (q (w 0x1b403240319362 0x1960a4835900fa 0x1d4a42ec07d10b9 0x193c4504ba7893e) (w 0x1014204844508a6 0xbd450d87f50b9e 0x1d545d38500880b 0x2e9e09985549143)) (q (w 0x19262e188270c91 0x22825d4c4bf0a71 0xe3c52e4bab84da 0x14ec1fa89d30f5e) (w 0x182c39887db104e 0x173c5c986850b92 0x1c7c16782b70b86 0xcec30d4bad8de2))) (q (q (w 0x14b4224844b044a 0x25f417985430a5e 0x2ea43ac88271666 0x1d3c23c87530e9a) (w 0x14fc3a8872f175a 0x190c2e785c70f46 0x1d5c11f82b70b86 0x1d5438f82cf0de2)) (q (w 0x2ec620c853a975f 0x9b41328bab175d 0x2eae10686c10e12 0x3ac13d801d0305) (w 0x56c2e182bb1496 0x10242e78b9f0b06 0x209c3d282f50fea 0x1b6c3a8872f0eb2)))) (q (q (q (w 0x1c7c0d582cf0de2 0x83445085070a2a 0x16462c886188f4b 0x150c2a2822508a6) (w 0x190c5d682f70a0e 0x170c145828d0b9e 0x1d5c11f82b70fb6 0x1b6c3a881ab0f4a)) (q (w 0x83438f82cf0de2 0x65c0ba46198eaa 0x173c21582f5087e 0x1a8c2e485c30bfa) (w 0x2f409b87ff0576 0xb3c23c8acb0e9a 0x12c427647a5875a 0x268a5d6c86d1597))) (q (q (w 0x1d5410687530f4a 0x145428d826f104e 0x228428386c10e3e 0x1e9636086190e9e) (w 0x14b424d84bb0969 0x1d640f98a6f1666 0x2ebc14582af1506 0x189c2d987a30a7e)) (q (w 0x173c5c986850b8e 0x1d5c11f82b70b86 0x2286378871f059e 0x2aec19185e50a49) (w 0xcc43988479006e 0x135c1b486130bb2 0x151424d849d07a2 0x141c27b84f90a86))))) (q (q (q (q (w 0x189c32187531142 0x8fc15b85c70b86 0x18643a787a50eae 0x14fc37887510e5e) (w 0x834360871f059e 0x13de3848bab0eaa 0xc9425888f50f4d 0x20f424f84df1282)) (q (w 0x1d5439887530a4b 0x127452586148c33 0x2da415c8a6f0042 0x56c2e1864f0f9e) (w 0xb3c29f86db0e5e 0x186a3d2c757047e 0x8941ea833b06d2 0x14bc296897d0a86))) (q (q (w 0x173c319864305e6 0x1d644138b330f4a 0xb3c29f87510e5e 0xbce37887570e3e) (w 0x126c2f483b909f5 0x8407284b51496 0x9dc5b482b903e6 0x173c0ad85c30c9e)) (q (w 0x271c17a844f088a 0x12fc11f82cf0356 0xdc24d8b968677 0x103c48c89db0a0e) (w 0x1cbc25f833b0e9e 0x8fc3aa87310db6 0x168c0f7433b8eae 0x7be026855d0b3e)))) (q (q (q (w 0x134a19dc33b0ea5 0x274c3a684df06ae 0x12fc4e3853d088a 0xd5e16781ab0e62) (w 0x1d3c20c85e50a79 0xa2c147868506ae 0x1c7c3a982f30676 0x1b04179c6f10eaa)) (q (w 0xcee38484f70c32 0x14940cb822b0329 0x2e42228aa50fea 0xf2405e874f000e) (w 0x141423d874d0a0e 0x127c23e85011282 0xd5e16787310ea6 0x17941b4c9d10a79))) (q (q (w 0xa2c4138753093e 0xd5e38f873106ae 0xadc053802103dd 0x170c5b48a830572) (w 0x8fc17a85cf02b6 0x1d3c22289c68043 0x209c23e847b0e9a 0x1bc436d872f0042)) (q (w 0x2a0a053c71f059e 0xadc0f985c70b66 0x2e64041820d0462 0x11ec3a781bf0cc6) (w 0x7be3ab823f059e 0x179429e89a913a5 0xa2c413828f0d0a 0x1d5c3a980a703de))))))))) (q (q (q (q (q (q (q (q (w 0x1bc4398875506ae 0x4f40ca40a78e3e 0x25041e4435781e6 0x29c38443b98a0a) (w 0x271c3a940a78676 0xcee167874d088a 0x14041d6850712c5 0x12bc27744f78a0a)) (q (w 0x13dc24f87548a4b 0x2aca2cfc137088a 0x1d5424f8941175a 0x1d343a9859f0e9e) (w 0x1fb22cfc6c10e62 0xf142f4c43715ce 0x1d5424f8505159e 0x167e384859f0ea6))) (q (q (w 0xbf230cc1db0601 0x1d4c3aa849f153a 0x167e053859f0592 0x186e5be81d30601) (w 0x1e9646e894b10d9 0x20f6322883f12a9 0x291a30dc61b0f35 0x22860c082bb00ea)) (q (w 0x22c247ac0750461 0x1e4331895583ae 0x16342b388a092c7 0x1f1c1c488f09353) (w 0xae42e485650bfa 0xdfc2434a47826e 0x160c41f860511e2 0xb54351861b0b0a)))) (q (q (q (w 0x8fc2228a470592 0x22c230dc1370de2 0x1e6c5be8a6f83c2 0x8fc15c85c90aca) (w 0x186c3a781370de2 0x18643514ae78e12 0x1d3c57382c905aa 0x1f9230cc7090c36)) (q (w 0xcd428583650142 0x15142a3816702fe 0x15fc2b28487090a 0x26a42e4860f0c9a) (w 0x1a8c09484570572 0x1d44397810714ae 0x1f5c4b186a286cb 0x2de413e461b91da))) (q (q (w 0x161c2e285b3056e 0x1a145be861b0b0a 0xd96378823f06ca 0x1c241b284790e9d) (w 0xd963ab86190e9a 0xa2c331807916f5 0xc0417e8a5703ae 0x1c243788757047e)) (q (w 0xd9416482d50d46 0x20e21b2c6c10e12 0x8bc118820d03e6 0x29c2cf83648c33) (w 0x1a8c52b868486cb 0x186e0cf81a50b3f 0xaec3f2c7fb0309 0x258e0cb88b09073))))) (q (q (q (q (w 0x14ea1b2c0a706ca 0x2c92573c515055a 0x11343a64b25855a 0x2e5e0e488b096f7) (w 0x127c3a688bb09ed 0xb543a9875508fa 0x7143a786a308ae 0xd9438488b1039e)) (q (w 0x42c54144f7814e 0x171c30585b3090a 0x8340f982b70b92 0x62c11782310c32) (w 0x1a8c342845705aa 0x73c0e281c90e9e 0x13dc3ab88b1047e 0xd9405386f10e12))) (q (q (w 0x65c45880a68217 0x11ec3a740a78216 0xd9614782788217 0x2b3c12885e9123d) (w 0x1d343a98755093e 0xb3c053823b148e 0x192227bc7090e3e 0x1d3409b82b90f4a)) (q (w 0x13dc3a784790ea6 0xb3c053823b0e62 0x2e4a27bc7090e3e 0x1a145be828f112e) (w 0x7cc3e745e98de2 0x2b3c3ac85b3154a 0xae424f87a50b8e 0x1d4c3a681370eaa)))) (q (q (q (w 0x1cc40d5874f08f2 0x13dc38f82cf0de2 0x1c24053823b0d82 0xbcc1068bae89ef) (w 0x29c27b826304ba 0x1d52179c6c10e12 0xadc2a3820d167a 0x173c2e885c30c8a)) (q (w 0xcec3a9882705ea 0x1d34222871f059e 0xcee11d810b08fa 0x45c09f80290fd9) (w 0x97406d8261032a 0x20c1ab86190462 0x6fc35186850cc6 0x8ec37881b7037a))) (q (q (w 0xcec0cb871f059e 0x42c38480a705e6 0x7bc010433b85e6 0x9743a98ba9104e) (w 0x1cbc19d875704c6 0xb3c05386f10db6 0x7be17987090e3e 0x28400d83350bb5)) (q (w 0x15141b3804307ae 0x6040bf8485090e 0x182c321816902ce 0x17242e1857f0aca) (w 0xb5409484570572 0x97c12e82fc8037 0x29e0f780a70143 0x7be2c185c31141)))))) (q (q (q (q (q (w 0x1d6c179c4dd0ea9 0x14642a78335814e 0x154c1a384728677 0x21c21b3c73105e6) (w 0xd2427743d78a0e 0xbb419d44f7869e 0x21da19dc0a70eb6 0x9ac08d81170052)) (q (w 0xbc0ff461984ca 0x13744cb88908c93 0x12fc29d84a113a6 0x209c5b985111076) (w 0x173a3d2c7310516 0x1d6c3d282f503de 0x1a8c09482cd014e 0x1b0419d871f0e12))) (q (q (w 0x29c176875a83df 0x8f420383ba8677 0x18142158279090a 0x160c1b0883f0b66) (w 0x232c4da85850b0e 0x1d3419881370f36 0x154421f846508e6 0x1c2439887510a32)) (q (w 0x1d6c3a7833b09e2 0x1a141478b7d014e 0x28ba203c6f10e3e 0x1d6c203846f0676) (w 0xcee05381ef0d82 0x27dc2c185cf1725 0xcec35182cd0252 0x1bc438481ef0d0a)))) (q (q (q (w 0x26a0f7c6c10e3e 0x111c51b433b807a 0xd9e1768366880f 0x209c3d2c9e10ea9) (w 0x1b6c39787530042 0x1bc438f80a70eb6 0x9c2010c7090eae 0xcd42a9483b81a6)) (q (w 0x21c6053875b066b 0x14f2450c0210592 0x7bc45049e193a6 0x15344fe853a9143) (w 0x29c3ad854d8e62 0x209c053875b0a3e 0x170c2e782f50516 0x1bc43ab823f0572))) (q (q (w 0x1c7c35182cd0252 0x2de415b49fd8e12 0x56c2e187cf148f 0x1d6441382f50b9e) (w 0x8ec38f86f10e12 0x1f3c2888ae48f9f 0x86053875b0042 0xa2c41385110a99)) (q (w 0xae42e185cf05ea 0x8435189fd0252 0x1c7c053875b0e12 0x86450823b0d82) (w 0x8416482630aa1 0x86053875b1142 0x8ec11f81ef0ead 0x1b020f7c6f10e12))))) (q (q (q (q (w 0xb2419a454d8bd2 0x29c3ad80210a9a 0x176a010c1ef0e3e 0x12c19ac3cf06c2) (w 0x121424380e501d6 0x1e6c3e3891d0856 0x17242b285fd0c16 0xcc43a781370572)) (q (w 0x1194239846f0e9a 0x1cc436d87510e5e 0x21a22a6c43f0d82 0x22e430745e98252) (w 0x3ac02185548f9f 0x4a4476818101ca 0x15940b482230ab2 0xa3415c85c90afe))) (q (q (w 0x1d4439782f705ea 0x10fc38f86f10db6 0x153435185e90252 0xcd2021c6c10de2) (w 0x121c07280eb0092 0xaf448e842b090a 0x17dc305817f0302 0x173c2ea85830b86)) (q (w 0x1fe448e4335826e 0x1554024804b057a 0x5fc0c080e501d6 0xec42064049826e) (w 0x20fc302842b090a 0x1d5c02485850b06 0x15640f8859b0b2a 0x209c148828d0836)))) (q (q (q (w 0x1b6c3a8872f0516 0x4dc19881070de2 0xe9c19d404b8e3e 0x156411b866303a2) (w 0x1cbc0c0804900ea 0x12609b86db0ea2 0xd842ec85a3041d 0x1214243804f079e)) (q (w 0x181415e891d0856 0x16142c185c5107e 0xcd402582f90092 0x1d34198874f026e) (w 0x1a8c232847308de 0x1cbc02182cb059a 0x1bc439886db0ea2 0x10e21f86c10e3e))) (q (q (w 0x121416583cf13fd 0xbe41b0842b04ea 0x20fc2d986051726 0x161c2c18335136a) (w 0x4dc3cd88cb0b0a 0x11bc3a683310e9e 0x1d44397846508e6 0xa3c21f87310db6)) (q (w 0x4a44698b8e8093 0x2df402486a3059a 0x7bc01080430d0a 0x29c3ad86f10e12) (w 0x28ba010c6c10e3e 0x260c3aa404385da 0x1d6c0ce86a308de 0x840d5874f014e))))))) (q (q (q (q (q (q (w 0x154a010c71f0d82 0xd9c3ad404985e6 0x6fc085404b814e 0x3962838890809f) (w 0x2a0a075c3530775 0x56c2e1810b948e 0x14442a841ef847e 0x8f41e780ea841f)) (q (w 0x101c216848511fe 0x17dc0f7860b0572 0xbd42e785d50b86 0x1bc43a88759104e) (w 0x1c7c0db8447059a 0x3ac3d2875281d7 0x22ec35180a70eb6 0x1c2423e874d0096))) (q (q (w 0x86010847b0e9e 0x12e2e785c31135 0x2652075c2ab1215 0x111c4d482f30c1e) (w 0x226a0f7c7090252 0x20ac3a6423d8ace 0x7be398834703de 0x1e6c5c78a7d0e99)) (q (w 0x249c242860f0b1a 0x10fc378868516fa 0x24ac29842758e9e 0x21c4174875a85e7) (w 0x24ca19ac0a70042 0xcee243860f0b1a 0x186c164854b03dd 0xbf20f7ca570d46)))) (q (q (q (w 0x9d40f783618556 0x1d6c01083350c36 0x7be3a78709014e 0x122c3aa850715c1) (w 0x72433186850732 0xba41808b91032e 0x1bc43a781ef0d82 0x8419a843f0eb2)) (q (w 0xc020f7c0a70eb6 0xd9e248827585d2 0x29c3ad833503de 0x29c3ad8b030042) (w 0xfd448c40218042 0xe3c2a187af0a0e 0x17944ef84ef09ae 0x24444ef40a78ea6))) (q (q (w 0x7be3a987310bca 0x13b4431837b0649 0xdee0988ba6866b 0x12d21d8c9d11231) (w 0xeee24f850107ae 0x227a1e7c8cf1139 0x2df436043d78752 0xcd61ef8334881b)) (q (w 0x843a981f90775 0x127c018884e8777 0x1f6c106875303f2 0x174c3d183bb0476) (w 0x1d3c16781ab05ea 0x1d643aa80210e12 0x7e455a8a768777 0x12d607c87530917))))) (q (q (q (q (w 0x1c2416789af0d0a 0x1d3c22280210e9e 0xeec360847d0e9a 0x12721ddc75b0eb2) (w 0x10142048b9b0c26 0x10160d587f51436 0x1a1449381bd1435 0x82204c7590e9e)) (q (w 0x1d5c20286c1096a 0x1d44384874f059e 0x1d5c59984090e5e 0x1c243ad82cf0776) (w 0x127c55243bb8eb2 0x29dc3aa80fb080b 0xa2c010875303f2 0xeec3ac829b0d0a))) (q (q (w 0x3e453b87528813 0x26a432644b58042 0xb3c222813712fa 0x135c4c4454d8356) (w 0x2a9410a849b09a6 0x3ec11d8a7506b2 0x7e453b8b610eaa 0x1cc42a6874d0ea6)) (q (w 0x1c24167874f0042 0x1b022a6c7590eae 0x1024599854d096a 0xeec145829b0d0a) (w 0x2b8a1ddc75b0eb2 0x2ac2d443a18742 0x2c9a055c2bb056e 0x182c0534409827e)))) (q (q (q (w 0x1d3c2e885d50c8a 0xa2c0f740a7859e 0x1d6c16780a705ea 0x2c9a053c3bb0e12) (w 0xa8c5888aa30bc6 0x1d5401083bb0e62 0x213a053c0a70d82 0x2b420f7c075041a)) (q (w 0x7e453b828315d6 0x29e053871e896b 0x20c1ab84090329 0x1a1433182a901f2) (w 0x6f40df86c10d46 0x29c0cb81ab036e 0x1c7c01087310776 0x7bc15d40a78e9e))) (q (q (w 0x2b4a0f7c1370f8e 0x1cc426e8b170faa 0x153a1ddc7550042 0x1374204c26904ca) (w 0x29c1dd87550a9b 0x15fe15180208777 0x1d3425189ab0b4d 0x26d41fa84470b2a)) (q (w 0x4a414280db11ce 0xbb43f686a30492 0xe3c5698ad503ee 0x12d444f87d5068e) (w 0x84384873109ba 0x2ca2124c7550afe 0x8439884dd0faa 0x15fc12486c10eaa)))))) (q (q (q (q (q (w 0x29e053874f0776 0x2242124c0f50fd9 0xe9c44e43bb887e 0x13041d384ee8aff) (w 0x168e0fb82308b37 0xd5c0ca813f0fda 0x264a2d3c0f90106 0x169c331457f8afe)) (q (w 0x6fc36086a30d0a 0x65c0d581b7037a 0x1c7c3a78021014e 0x97c1328282814f) (w 0x92c54e8b608b4f 0x22bc54445e5893e 0x7bc11d86c10512 0x840fc8709084e))) (q (q (w 0x173c2e185830ba2 0xbd414584b483df 0x7bc3a64427859e 0x179423c87571666) (w 0x1d5401087590eb6 0x29c3988753084e 0x1c7c384875b059e 0xa8c29e41ef8042)) (q (w 0x1cc43a984bf081e 0x1d5401081ef014e 0x109e0fc823083df 0x160c3e380750ea6) (w 0x1796384874d0042 0x8439884b50ea5 0x17942e782f50516 0x11e423d86c10e3e)))) (q (q (q (w 0x11bc02445e5814e 0x1c7c38482cd0d46 0x179416481ef014e 0x45425a84c48093) (w 0x105c03784ef013a 0x8439884190822 0x1a140ce86a3032e 0x69c33183a90346)) (q (w 0x12438f847b0d82 0x166c3a94115814e 0x1264234846d064a 0x1a8c33183a9022a) (w 0x11ec360819d034e 0x1240cb80a70e62 0x244427540498e3e 0x45614882f4814f))) (q (q (w 0x7be3c984450ecd 0x13e220bc3fd0f15 0x8444db446d8766 0xfc41c18488898b) (w 0x17a61c583f08bcb 0x18142c685eb140a 0x3bc242861b8c1e 0x1bc61c583f28db7)) (q (w 0x14323d2c3851409 0x160c30285850c8a 0xc1c18583f28a1b 0x1f6e1c083f08fab) (w 0xa34434c23705f1 0x3bc4108912851b 0x1516222854490e3 0x1eda3edc8190fb5))))) (q (q (q (q (w 0x127c3c64891817a 0x84c3c648a18f0e 0x1b2c02b86c89173 0x22ee1c2848880af) (w 0x1e02465c213169d 0x11f435248cf897e 0x2abc22b88d38d2a 0xfec1ca88de9217)) (q (w 0x1d450249118652 0x12141fe8670923b 0x2c24509492b9492 0x2c1c50949938d62) (w 0x24ac4c984570f26 0x264e1a7803e9257 0x107a4cac3b31301 0x14ec29c83df0696))) (q (q (w 0x26de03e822e9353 0x27f643f8a3d0cf5 0x21fe43f88a30cfd 0x228e5be80e30ced) (w 0x14ea4ffc3990cc9 0x230a51ec51f055e 0xa12461c93f088e 0x206c5024a478542)) (q (w 0x2a261c7889e94fb 0x18e03184cb06b9 0x19921acc35909a5 0x266a1aec673088a) (w 0x11442f044cb85c2 0x91c523445188aa 0x266e25f876088ab 0x2abe25684a90a55)))) (q (q (q (w 0x134c44f834714e5 0x12fc29e4a7389ba 0x1d3407786f295a3 0xc5418784b295a7) (w 0x243648685f295c7 0x482588c1471729 0x3540b94b17807e 0x34c08b445f88be)) (q (w 0x34c1768174964f 0x2cf603680949653 0x2d3e35b847d0de5 0x2dce0db81bf0ca5) (w 0x16625bcc2630a9d 0x137c4914b95855e 0x2e6e22287869247 0x2e9e14883fd0a61))) (q (q (w 0x2eae1ef83e70231 0x2eb611f83b309f5 0x2aaa2ddc5bb0539 0x67c34e4aab83e6) (w 0x2ece2718930975f 0x2ed60cf81a90ca5 0x14025dbc0330231 0xc0a5dcc25f04da)) (q (w 0x29b432a4bbb83ba 0x127c5dc4a6d976a 0x2ef60cf88ec976b 0x230a5dfc19b0d4d) (w 0x16ac0ab48c3833e 0x26a42a841578586 0x6ac0d2867e9783 0x6ac0de86769787)))))))) (q (q (q (q (q (q (q (w 0x6940cf8674978b 0x19dc0d88694978f 0x102c3284bc7978e 0x121424383990ce2) (w 0x2f2e1518a249793 0x2f3634281bb0cc5 0x2f3e349840b0f25 0x1ac25e8c481124d)) (q (w 0x11145834bd388ae 0x2f3a5eac489090a 0x1e4a5ebcbc9088a 0x2f5c5ea4bd397a6) (w 0x6a40dd867697ab 0x19540d2865097af 0xffc3454bd797ae 0x285c40d879a97b3))) (q (q (w 0xd745588abc97b7 0x1da21aecbc917aa 0x19ba558c719026e 0x2adc3854bc98732) (w 0x2f7e5dd866c97bb 0x2f8634d812b0e15 0x1a92464c0f51191 0x2c225f1c8ed0f36)) (q (w 0x1025f2cb0708ae 0x25604a80990692 0x228a0c6c18d16a9 0x7041ab48a384e6) (w 0x242e29f890a86af 0x1642596c2a31659 0x67c00d44ab8956 0x164624f84fe8037)))) (q (q (q (w 0x2d1a0c6c0b50319 0x6dc4814b55853e 0x3fc07e80109207 0x3fe0978a5281fb) (w 0x13fa5f3c0e111d9 0x5dc3844be98626 0x1c2c226869a97d7 0x2fbe0cc88ec97db)) (q (w 0x1a325f8c7d50e5d 0x1d825f9c7550806 0x1c325fac6ab025e 0x402384c70907fa) (w 0x215c25a4bf7816e 0x2c3c42f4bf983f2 0x2fee3228a44961f 0x19aa27bc4f7007d))) (q (q (w 0x2efc3624bfd80f2 0x1b22536ca6d0cce 0x1c4434586ab17ce 0xff43ad4bbf8ea6) (w 0x11142424bff8eea 0x182c0c18b149803 0x18ee31e863b0b1a 0x19c258ac1990d4d)) (q (w 0x1e43374c038342 0x301e2228760980b 0x302636880790ce5 0x17dc15c8957146d) (w 0x4a415c49578b86 0x2982606c2d51817 0x11345974a61853e 0x303e1528302965f))))) (q (q (q (q (w 0x1aaa608c7090e2d 0x178a609c6c911da 0x2f1435d4c1580fa 0x6ec32e4c179786) (w 0x2a7c0df8ab89833 0x2ae622385ee953f 0x306e0a681410c21 0x19fa60ec29b0d1d)) (q (w 0x2ebc35d4c199832 0x2e8610a8ba0975f 0xb1a60fc1d102e1 0x1a52610c21304a6) (w 0x2ebe5d781b70356 0x308e39281ab0d91 0x21de08d8877022d 0x309640181ab0be9))) (q (q (w 0x27ca613c03d012d 0x53c30f425784ae 0x7b427d49f3829a 0x27a430241ed83d6) (w 0xbd24f4c3b3090a 0xa644344c298442 0x7a60f485a08533 0x26b22d0c29b1155)) (q (w 0x142431148698a12 0x2fe05f89148c47 0x47248ac263125d 0xaea19fc33f0686) (w 0xb643554343859a 0x1cb422b869c925f 0x21a616a88689857 0x2ee05d80bd0a09)))) (q (q (q (w 0x30b60df81bd0ca1 0x1972617c1b70c21 0x2dce5b9869d036a 0x117c04c803d16e9) (w 0x26dc036807d10ce 0x1ee415c407d801a 0x117e2ea85c905ea 0xb1a3dcc1db1341)) (q (w 0x18e444d4b758422 0x30c61458b688c73 0x1fd2206c8a30819 0x2742619c2d90a12) (w 0x7cc5414c35897e 0x464133811e986f 0x30ee26e8aba9873 0x194a61ec87f0dd5))) (q (q (w 0x6743294c3f80f2 0x4dc2154c41834e 0x311616789ae9887 0x2f5c3448b890d89) (w 0x1dbc0d5872697af 0x19940df8720988f 0x312e0df866c9893 0x1a92623cc470d95)) (q (w 0x1aea626c6c3033a 0x313e34e867f0332 0x288a628c1a30ce9 0x1c82629c12f05aa) (w 0x6f43464a7994f2 0x1e43eb4c558e4e 0x315e14a8a708faf 0x31665c980df0f31)))))) (q (q (q (q (q (w 0x11d618f832108e9 0x2462625cc4b0edd 0x6e43334c5b8a2a 0xcea616cc2d0d12) (w 0xdd4483433b8732 0xb9c1de865886eb 0x31460ce8c50920f 0x1dba19ac7950669)) (q (w 0x6743624c5598aa 0x2ebe5d787230d4e 0xd1a40bc81702fd 0xc7c500434789ba) (w 0x30b460c87229403 0x31762a485029833 0x255a62fcb830571 0x133c3a04957825e))) (q (q (w 0x19dc0d7869498c3 0x1cb2627cc4f18a2 0x1a1a628c6b3033a 0x4ac4fb4c638536) (w 0x28762628a1c98cb 0x297a633c24f0585 0x50c0084a5f83f6 0x31a2635c14718d3)) (q (w 0x2d465a889f900be 0x28720a1c1430b99 0x50a50ec4c518d2 0x8440084143828e) (w 0xbd41648a98828f 0x1a540d9865498d3 0x1dcc0d586ce98db 0x1bd40d586b698df)))) (q (q (q (w 0x20de26e883698e3 0x318618a831118c1 0x23aa620cc4118d9 0x243a439cb2f10e6) (w 0x121a487c38906fe 0x18140c08b2f870a 0x10b42ff85f70b1a 0x8ec435490f921e)) (q (w 0x7e453b82890516 0x13a6274841490d7 0x8ba636c5f90859 0xc545f44c7380ea) (w 0x2df420686b697d3 0x2df618a886c881b 0xfca629c44d18a5 0x7fc58c4c759036))) (q (q (w 0xe742738aba9633 0x31e63fc8a3698ef 0x8ba24ac4950a75 0x2e12324c22d0c92) (w 0x16125c2c17f0f36 0x18426a497392e6 0x1b40b940618426 0x2ece1ce8bb298f7)) (q (w 0x31f63e3879713c5 0x14f429d84c307b9 0xe44221848687bb 0x31fe09481808723) (w 0x2ea2640c60b0911 0x402641c2a31272 0x176a002c0050016 0x2462056c3d1015a))))) (q (q (q (q (w 0x271c3c743d18a3a 0x434051817e8a3b 0xe8461340a381ba 0x183206ec47108e6) (w 0xc0a2edc0f701e6 0xe1c1f849c78556 0x32160b78096984f 0x1bf210bc14f042d)) (q (w 0x2c58f4c878522 0x5cc089809c963f 0x4fc0b9411380de 0x86c2b04c8980da) (w 0x77c20884989917 0xbd410082d6991b 0x285c390420185f2 0x32461d689ce991f))) (q (q (w 0x94e12980b5058d 0x2d64284881f1155 0x207e2838c90858f 0x22aa648c1f90971) (w 0x54c23f4c938a12 0x13140304c95829a 0x18623c847b158e 0x61201ac1fd0069)) (q (w 0x2aac1f941fd98ea 0x2aae2d9881904fa 0x13ac27684a318ed 0x1db264bc47913be) (w 0x21c264cc327096e 0x13a264dc23f0252 0x17c450c44e98926 0x327e1d9842e993b)))) (q (q (q (w 0x14ec650c2650aa1 0x28541f94ca38a3e 0x18e631c8a80942b 0x10ba652c99f0d9d) (w 0x98408d45f98bf2 0xd2e1a58538994f 0x2b8a534c00b14d1 0x38c3754ca9897e)) (q (w 0x87c15d4cab8cfe 0x27f461e421f844e 0x30f611f82bc844f 0xda656c86d1261) (w 0x32be25f803795c6 0xfa21e8c3d11959 0x32b613580110782 0x1c8c38688ef0d4d))) (q (q (w 0x2f8c5c2870a9963 0x13743e28ad49967 0x133c1b68aba8f8b 0x32d6554853a86db) (w 0x31a262cc1a318b1 0x15242004cb78426 0x127c23c836f08ce 0x1526201897686df)) (q (w 0x18624f8bb900c1 0x23124bbc44d1079 0xbd43d08cb98346 0x1e860d185d70b1a) (w 0x14ec2468a2b0829 0x9b412f8502882b 0x19d4070893a9457 0x78c0f086531977))))))) (q (q (q (q (q (q (w 0xb741de4cbd832e 0x84c16d8a98997f 0x20401d809a9983 0x1fb45888af29987) (w 0x13160cb84c51986 0x2bce3a7847b0d81 0x1a8c588c1b7033a 0x65c180871f098a)) (q (w 0x2c4417086a2898b 0x131626282db0e3e 0x2c460248c0f0041 0x652662c2db0601) (w 0x2bc41ab82311482 0x1a8c36081410106 0x331438f81b70356 0x2c4426283a90e9e))) (q (q (w 0x2bca262c1970e62 0x1c7a520c1bd0346 0x1a140cb8a41198a 0x22c402444c5898a) (w 0x18da262c197098a 0x10446468af902de 0x295c351416f80de 0x198c0df871f036a)) (q (w 0x2906262874f179a 0x1b040cd81a10b3d 0x2904262866308f6 0x69c02786c08b3f) (w 0x1314331859f0e3e 0x13161328b2a809f 0x250405e84390791 0x93c5dc82c30a0a)))) (q (q (q (w 0x1416223842c8793 0x153e17188e50a9d 0x2b6a2cfc2131111 0x12f2444c80b08ce) (w 0x167c3aa42098412 0x1cc41d844bd8042 0x24b21d8c759097e 0x1d64398853513b6)) (q (w 0x12fc39883b106d2 0x209c31a43698eb2 0x12ec54c82c905b6 0x135c29387310042) (w 0x1cc45d184ee8763 0x8410984d10762 0x1d6c1b48b330eaa 0x2dea1b4c753097a))) (q (q (w 0x1a8c51f87f516c6 0xb8412f871f104e 0x2ccc54c82c905b6 0x1d6402787310eb6) (w 0x128c55488e51752 0x841b484a50426 0xec426e854e8763 0x841b484a50426)) (q (w 0x319c21a850286d3 0x1d521d8c259049e 0x843988a990426 0xda45da87528043) (w 0x2a02010c0210eaa 0x3bc5478b690a52 0x189c40c85ff0b6e 0x1c821b4c3b30bf6))))) (q (q (q (q (w 0x83426944358f82 0xb5452282bb09ae 0xfdc1fd85e0897b 0x14d631988e28a53) (w 0x153e244882f142d 0x4bc282459f87fe 0x1f0628489688a0b 0x81c00a822110dd)) (q (w 0x60c08782f90146 0x8d411b8558802b 0x127c4f840a385ee 0x15660ce88ee8443) (w 0xbd200ac01505e9 0x128446347998f32 0x84c4e181f91472 0xecc31647f58422))) (q (q (w 0x209e1678a228c5b 0x1ab2437cc4d0e41 0x1b0a471c78d089a 0x24b650c83f115a6) (w 0x25a638b82910e05 0x10d24e1c12b0d59 0x1ac221ac70b10de 0x1c8a4edc72b033a)) (q (w 0x152c46c4a239786 0x14bc27983ee91b3 0x27dc2c387a31032 0x290620180df10e2) (w 0xe24dec9bd18c9 0x20545b44039840e 0x2056071820787e2 0x4a43f24a998806)))) (q (q (q (w 0x20444f147e5981a 0x38c2cf481196d2 0x1c3433e871515b7 0x28a43c84af38e16) (w 0x1e3c4e98ad09453 0xa2c14782910d1e 0x3bc1f94b118e86 0x2cce02880729657)) (q (w 0x2b624b6c0b512d9 0x3ec1244ad983a2 0x46c1a688a68493 0xb944a148a7822e) (w 0x250e2f5858e85cb 0x2720b6c16d1909 0x31d45024b7b83ba 0x2d6c1f74bc381de))) (q (q (w 0x2f36219847e96b7 0x1b243b681a50d15 0x1b140d18a22981b 0x1942511cc170d12) (w 0x157c2944c1787fe 0x3196647871e989b 0x10c42004c858e52 0x2a4a218c8c109fe)) (q (w 0x1a445e88be70f62 0x11f4367819f0eb2 0x77460744ff8ece 0x67c19d867109fe) (w 0x11f436784570252 0xe6452844ff8ece 0x74c338869117a2 0x1ac4530819703ae)))))) (q (q (q (q (q (w 0x11f4367875909fe 0x4dc19d44ff8ece 0x75c0e286710d9e 0x13fc2228a61032e) (w 0x2c143c98b550e2e 0x4bc222833a8f63 0x1e4c27f87b10d62 0x65c5aa8717160a)) (q (w 0x255c3c74a518ce2 0x28d430283b30a0e 0x1d644938bd501fe 0x19c452886cf0392) (w 0x1ac416a84ff088a 0x1e4c5aa87170f62 0x90a4abc197160a 0x26b405783d309e6))) (q (q (w 0x2be16a844501fe 0x255c0e6890f0d9d 0x1ac40978445032e 0x2c143c984ff0f62) (w 0x249a121cb550e2e 0x2bc3e743d3981e 0xb5413983d31526 0x1c5c358812f0f26)) (q (w 0xa9453240af96aa 0x67c34886710d9e 0x90c05781b1036a 0x1e4c27f87b10d62) (w 0x2be5828b550e2e 0xa12121c24b148d 0x72418142a58142 0x1acc63f86d087a7)))) (q (q (q (w 0x12d43b644f38e32 0x8341a88c52896b 0x12d227fc4d1099e 0xa9225ac29f0e72) (w 0xff454942a5853e 0x143430280af0f63 0x304c3a984570b06 0x2d5438887870d56)) (q (w 0xa940c480db096a 0xb9c1648b05032e 0xa7c5fc829f05fa 0x1962057c29f0606) (w 0x26ec55242a580f2 0x21b420f44b583f2 0x2b4446e83e110c6 0x2fe437783e19752))) (q (q (w 0x1436147828b020e 0xa2c2868bf90dfd 0xfc2286c28f0536 0x255e1ff87cf81c6) (w 0x26ee16d82ad05f9 0x161251ac12302e5 0xc4c4634a4797f6 0x27e2528c0110b9a)) (q (w 0x298612a828504ca 0x26c215fc2bf16c5 0xff424249b183f6 0x2d5603c8670960b) (w 0x2f462f9858d0309 0x1a7435d819b0cb9 0x53c60d4bfb9882 0x2f9e0cc8be6829f))))) (q (q (q (q (w 0x26fa464c2a11191 0x3458f446188c2 0x303e0e18c88963f 0x27421e8cca907a1) (w 0x6a419d49d195c6 0x2e8e5718ba28677 0x8221eec31307b9 0xa5454c42098952)) (q (w 0x2a661368cac8953 0x44a056c30b0159 0x74403e411383a2 0x3760e880dc80fb) (w 0x5ba0f3c1e70401 0x32a461a416f83a2 0x2a6618e8a988403 0xfca03ec14900f9))) (q (q (w 0x12fc0534149864e 0x306e4bc83ee9827 0x2dd261ac3fd0f55 0x224c35b4b7582aa) (w 0x314e3f88b049127 0x2ba644c12f0d4d 0x17ac6134c8f88f2 0xa14321894901b6)) (q (w 0xb6c12f85470d72 0x113414f8b0d0592 0x227c36884ed09ae 0x76c34a8c8f0d86) (w 0x1b3c3608403092e 0x2bc0e781e10cee 0x252605781cf0d96 0x29ac0ed8cbd0d45)))) (q (q (q (w 0x28ac17e4b0d832e 0xa1414180051472 0x73c0f0829f0496 0x25943c14c27815e) (w 0x1aac3b087850d16 0xbf2656c7530f0e 0x32b40fc829f0b4e 0x76c0f08c8f184e)) (q (w 0x227c14fc0af1292 0x2642613c0af092e 0x161c3d1868d0806 0x2c3407086869323) (w 0x2c360f081970306 0x264428382e90aa1 0x25240f08c8f161a 0xa7c0578491092e))) (q (q (w 0xa7e6138755184e 0x1e2a4c8c2e9145d 0x207214fcc27053e 0x198c20180e10716) (w 0x7843288671032e 0x19940ed86530256 0x323c4a4829f00f2 0xa7e45880af03c6)) (q (w 0xc0a48bc20d122d 0x304a4a4c29f054e 0x9b424a4b0d9952 0xa9c4e480af1292) (w 0x318c3b340af853e 0x2f1c58a8688853f 0x2b1c442888c854f 0x221e4438c00892b)))))))))) (q (q (q (q (q (w 0x13b249bc9370855 0x1c024a4c4df06da 0x1dd43c986930b96 0x56402981788b97) (w 0xa6c38b415982be 0x17dc214415f8cfa 0x2db44688b6e9393 0xdf41b984ce91a3)) (q (w 0x2dbc5f0818086e7 0x1c005808886fb 0x2dbe637872a962b 0x1ba2449c8930d9d) (w 0x252461d496992d2 0x2f8614889e29293 0x304e27684c90c91 0x2e265c4893b0ccd))) (q (q (w 0x309e28a85190f25 0x19c4307858d0fad 0xd7634881a506ba 0xa601480250461) (w 0x214434d82d90e31 0x5660ac817490a3 0x8fc21787f90579 0x8ec41447f98766)) (q (w 0x13c424d84a309f6 0x23243df801098c7 0x2d143c847bf8542 0x1be407786c8968b) (w 0xf7c3ca8a3298df 0x124057802087bf 0x1c8c0d986668093 0x2a520d9cb730d4e)))) (q (q (q (w 0x71c08c47958a2a 0x86c0f44a338076 0x13615c82b7009a 0x7a633b829b0d9d) (w 0xae634a82cd18bd 0x2a5635f8b4b0d95 0x2b1a5b9c26102e1 0xea41168525057e)) (q (w 0x1b2c36487c3147e 0x97c42e82b30d7e 0x2a540cb8cc5175e 0x323e0fd82328a4b) (w 0x149629282e11529 0x21ca05bc0b704b5 0xecc576425b847e 0x25740958c6c90e7))) (q (q (w 0x1d8435587530d16 0x2df444f4c6d8d92 0x11ac23387811876 0x2674364445b88b6) (w 0x3aa4cec7610d56 0xa4437d40eb85d2 0x32f616686ac995b 0x48413080cd02ad)) (q (w 0x1cd4444845a998f 0x2ccc04e4cc988f2 0x1244247846b0136 0x31742694b3388de) (w 0x8ec1a886cd041a 0xeb41d986cb0576 0x4bc16682b9085a 0x1a5435c86bb146e))))) (q (q (q (w 0xae62fb85c3087e 0x202a1b7c36f08b5 0x11e435084d39382 0x29aa62ec48f08de) (w 0x674216c42d0712 0x332e2fb85830256 0x10fc6658c5d0d59 0x25b40ab4c5d88de)) (q (w 0xc5461d874082af 0x332e57087129877 0x331e090826b198d 0x55c13f83a50209) (w 0x9fe6638c3912da 0x9fe13f854b09d9 0x59c17a80c30fdd 0x4bc16685cf0af6))) (q (q (w 0x1aec13f86b90572 0x10fc23c86c10d2a 0x33242468491091e 0x11bc23d8b3317f6) (w 0xe945fc81048187 0x48408f80cd08b6 0x9fe23d848d0922 0x1a6437588ef0dd1)) (q (w 0xa2c0f98281171a 0x160c2d985cf0462 0x46406d8b850b0e 0x1244024827f04ce) (w 0x2ccc5fd8cc9091a 0x30e061846f08f6 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14499438098204019736582),(2,86871620378763),(10,239478555724302879372056982676053456799775627191435274),(13,2535548817783202240660741470543901),(16,1491030),(19,109961297395849),(20,1122439),(24,127008760971407),(26,1040455771018903687),(27,127558852821192),(28,9740205157030922625030),(33,139104530170013),(36,1523798),(37,11843327642267988451354),(38,94904366458811548715851816),(39,704545),(43,16308748318),(46,14564114486),(48,1094503917571285179),(49,15906463915),(50,1058466319492587659),(56,66498447197151379519078544),(62,986374640325763211),(72,129205234262170),(74,5903642730454540451974),(80,1581235),(81,960738188240665845361017094161),(83,1135044010865868984),(84,846853145309220565352855535686),(85,6368958896100940945218756199923752),(86,2028471242300489109506482273075206),(87,1581239),(91,1089973376620322967),(93,133605830647955),(95,116010826260627),(97,626465670110081415962961232008),(98,16616891588724640494861850376637980693),(110,626464460187979977224034041996),(114,139103993299061),(117,139103321989273),(126,873798943695364234),(127,29319808829438023770046493),(133,777520040665260331767880409138),(137,544759209186050273497125691537),(138,11806461178467179749408),(161,1022419930287661190),(163,873801143523885190),(164,1540340479806816278),(167,842260551895662620),(168,842260551895662682),(171,65893393987040002270527639),(172,4462669911486872350414054800654482),(173,3383607),(175,9150422813657874776121),(182,66800826086393288456257672),(183,4564057202517770604324835789217928),(187,9150422813659485626426),(190,128108608643214),(198,85222285762590),(214,309521584107469915760302956561),(217,1008911880117420065),(243,1012731670813146649329471381536),(244,9150296712868308394014),(246,203417369329699),(247,9298276025712023183453),(248,1819509227992186914),(250,161630893957126),(254,26297162157915291007500302),(256,136904701657305),(259,284752808613717738307371589654),(260,472917546581196834),(263,1139547611231649980),(267,1058448728715944075),(271,1414190210337841178),(272,8966176092743498285194),(275,1116998272919207993),(276,560806112327559904653583697038207839625245),(284,3689569515315591921680),(286,15975398314778928013338),(289,133602944950422),(290,282280554242609088729612304402),(292,824242854582894678),(297,842273747041968275),(299,1094498968963309715),(300,1099011912359174291),(301,37783396492986988307603485),(314,16980123808),(323,101167351849095),(326,11806208971389213605905),(332,11806461178465904492561),(335,9150566928847628410937),(338,819734300642762767),(339,8264852999535111446559),(348,68626527279253538477656331776439279646),(351,986394983707140251),(354,103367400738063698075312153),(355,309521584070549423609117614102),(363,123617277192009961460531234),(370,1139513522008613021),(377,1693483210384277560),(396,14794739153262386675778),(405,2028456387322249135360833805762570),(406,9150404799260976144438),(407,13423403142),(410,14832836802),(413,436899743470403601),(415,7416487435122425118868),(417,11584848044703789326362),(418,139103993274569),(419,16980467913),(421,1121530462198112440),(427,716158662683549838),(428,1062978719373934731),(429,119860459298954),(430,5111781304271772123231078563897375),(432,12953551001),(434,11437274089915626496022),(435,139103322218689),(436,859166961513258265664530341919),(438,1062978719844090065),(439,9335147005214201716930),(440,129207784546474),(441,129207784546445),(442,1810637),(445,117570471193471488694116358),(446,86446239720617418101612558),(456,1585320401255899168),(463,1013426478418247825),(464,116562259886225),(466,1237127),(469,123159598211216),(472,1099011914573775035),(476,1094498968896159890),(477,139104597401693),(478,106115489833105),(483,133055538430163),(484,16309305531),(485,133055538421906),(487,129757875871910),(488,9335174027362124439768),(489,106115221414041),(491,139103993340049),(494,1121515068632694968),(495,1044956624149086402),(496,1121523313828888728),(501,11141374087),(508,122408203798455938494070850),(512,1099011914909565140),(514,1094503917570801798),(515,12765583798204147130397),(516,16980476089),(518,100066162573335),(519,9187537022178238865602),(520,1013429226861772953),(522,76473745668181519452618936),(523,1117021356958621783),(528,136354476007576),(529,106115489857689),(531,15503646862),(534,856740948776196350939100323866),(536,134156727894237),(538,792347518684199853932508037176),(552,123314123386407213708361757),(554,102816619372694),(557,139103657795805),(559,1059731987518848873676346228762),(560,16980336845),(561,995415927595483293),(566,13651113095329869389874),(569,1139532215182966941),(570,1135030266232520905),(581,15503646870),(586,129207784652987),(590,2900067),(592,15705358563),(593,16242229475),(594,16242262243),(596,36574249186331140179812377),(597,490934143778357282),(600,8744815164959368052930),(602,15503999159),(606,7708093146764150929878369727389722),(610,16712007869),(613,134702725046426),(617,626470808561472250234340507842),(621,200118431744044),(628,9335174021314072223938),(633,708177871660773688811612012558),(635,9664798854),(639,71335294344860006166781981),(642,12765583798203610259485),(646,126997955551257),(647,307044495029306091031447011394),(651,1139544312227045589),(654,40213832418633430493436151540079886368),(658,842260001467932702),(660,123314123386405015691821122),(665,1121515067424571552),(666,15201053931985523187737),(672,14020088512500852424796),(674,14020088509750865256508),(676,12618117929806504124441),(678,16980467897),(679,284755528844466904000756973590),(682,14351864145614343323654),(683,13651153631026661179442),(684,11806208973589243486237),(685,14315123807345938333762),(686,14942159955973048975366),(687,15089733908562725388294),(688,1842027226129039394),(689,309521584070576447955929595929),(690,3514655),(691,3547451),(692,13688047119174080364604),(693,3285257),(694,3350797),(697,3350805),(699,3514649),(700,3547417),(702,3416349),(703,76473265994266265376759953),(704,3547421),(705,3383583),(708,2744607),(709,9150593972441799458873),(710,3547423),(711,12618009843415447429145),(712,1099011915513651410),(713,15503450247),(714,1139547611231617208),(715,213857696276486),(716,136905506881720),(717,15503794321),(719,284755528844462396549617623062),(720,13872496542762008059929),(721,12282085511),(722,490934143778381834),(723,12685074598),(724,34458075451054093767082002),(725,103366643826827),(726,1035914785914888225),(727,2892087),(729,3449143),(731,3547447),(733,297135834935421602510680637464),(736,3350841),(737,3383611),(738,3416379),(741,931007081019835655304376189044),(742,124804368777350),(747,3547457),(748,14942313105852063088706),(749,8928940288138948984946),(750,80273610948643),(751,80273610948675),(752,15052993570294320398402),(753,15771746443),(754,871613154393549479221185921039),(755,3187027),(756,1540279456910983183),(757,3383639),(759,284755528881373903497283764246),(760,3514711),(762,711649014735487006),(763,3383643),(764,1292583126337929242),(766,3514715),(769,126453636219014),(773,3514721),(774,1089951383434608754),(776,702641815480746012),(779,3652752582862803386374),(780,6973621448971180490896),(781,106690950599791403847639062),(783,1116972981198831736),(784,1292586425543950368),(785,37783396492987539606962226),(786,3416435),(787,3449203),(790,86744892187379471762055193),(791,1990851),(792,128652659474566),(794,37783396497499936803749944),(795,12550873242),(796,287236849089221411937397956634),(797,933474495296642634549762899982),(799,657604719695413264),(800,26296350451642499535708185),(802,3416445),(803,436897544447148049),(804,15436529834),(807,3383667),(876,3579060201952221806617),(877,29319845722928919699783711),(888,1540278906819624975),(900,1008908579233275962),(970,136905507037410),(971,2629919),(972,19647258430245742634549270),(973,10551947470165694996502),(974,5801383230797183359292692140400662),(975,19647110820264355939139598),(976,1072112597870639041122626953241),(977,3449209),(978,10551929467863356932127),(979,1094503917638443206),(980,26599578134303431016497166),(981,36574286124867380446691360),(982,36574286124865180886564896),(983,12986944725439260139551),(984,106390084357094681826557981),(985,1589788262728384526),(986,3088695),(987,119861331779730),(988,139103321989277),(989,309521584070549424160954171448),(990,129205166981262),(991,106664910069898),(992,37783396492986989851140125),(993,1058439931279917086),(994,1139539912368390332),(995,10551947470165694996494),(996,1008911880251637793),(997,106393515631670464040673360),(998,601707171482019217629267410998),(999,12617969311017995788313),(1000,136355079839911),(1001,109962371203209),(1002,188022327369750),(1003,10551974489564368805905),(1004,2629947),(1005,1896063827473735702),(1006,139103993397456),(1007,127558852821175),(1008,1139547611231568050),(1009,139103993348298),(1010,37781108803954885181751310),(1011,37782916796570231252451357),(1012,1139513522008596634),(1013,1117015863091470423),(1014,80273610948694),(1016,2892097),(1017,29319845686888028321480733),(1018,8965959894120512446615),(1019,2892123),(1020,284753715308100463677694885914),(1021,2580767),(1022,981864992377716826),(1023,37783211917454912755327005),(1024,1134987379708313724),(1025,864771402066083904),(1026,1008886590141939808),(1027,837749804301860922),(1028,247613398103517356856353030178),(1029,1139534415615557826),(1030,15503646890),(1031,36574286156372784414244886),(1032,309519768837001462063827255318),(1033,19647073926779507122053142),(1034,284752808613717738307371589657),(1035,16926990787607296603275286),(1036,3449175),(1037,2810143),(1038,26599578080260235488083990),(1039,1094477526070108243),(1040,1292563883072307222),(1041,10588949044705714552854),(1042,819735405792378934),(1043,309512818472836928721450778650),(1044,127005875388566),(1045,1139532216458084546),(1046,1117015865104736310),(1047,2892119),(1048,29319845722916825407553568),(1049,8264983612170240573536),(1050,15772115110),(1051,139103993151675),(1052,18136064199188363872485390),(1053,9002857885867223261337),(1054,1032515441575152628765896966170),(1055,3416411),(1056,2842967),(1057,1094503917571162290),(1058,138555177115772),(1059,12765664863547799822362),(1060,1139547611231748312),(1061,26599578080260235488075790),(1062,127558852591799),(1063,127005875323022),(1064,1135009371148263485),(1065,8929061886975671803965),(1066,1135035759427330109),(1067,15503745190),(1068,136904835317790),(1069,8265123215508995563547),(1070,12550545547),(1071,16644931814),(1072,1035930179481075739),(1073,1777865),(1074,1135030266030686301),(1075,770203506942501000),(1076,2535600816706162261670368614023197),(1077,571983612040409045366091284506),(1078,123709286916290),(1079,8043645194137707954209),(1080,26296202859679909463449626),(1081,36574286205931623916429337),(1082,9298275992726473170974),(1083,55616491349509745386061958),(1084,1117021363333701687),(1085,1400686011545747512),(1086,4464580488031405129753),(1087,1116998270905163831),(1088,129207784136843),(1089,129757406134416),(1090,129207784038539),(1091,309521583664748077786442694688),(1092,1139537714419048642),(1093,127008761241735),(1094,15772115086),(1095,139102985822269),(1096,119861331779739),(1097,9150449851754554531870),(1098,1116999922856960055),(1099,1445686270402904086),(1100,16980476124),(1101,11585073225236054728730),(1102,129757875929289),(1103,16980467920),(1104,138554774413436),(1105,711652309847171095),(1106,7084252354570109820987),(1107,547231159739103878495264227476),(1108,16712007896),(1109,13872496542762007986201),(1110,4612203985716957085783),(1111,129203757637771),(1112,1581216),(1113,1094477526070542490),(1114,139104060407869),(1115,1139539912905294018),(1116,138551015858300),(1117,1585320401054203919),(1118,14564253830),(1119,1094477526070509718),(1120,133605831188693),(1121,29319808829440772280672285),(1122,10551929440923711389721),(1123,1094498968359362743),(1124,12282175635),(1125,1058448727910523015),(1126,247615514018863101733507317766),(1127,16712024297),(1128,539789007449265794708884676622),(1129,85767947010076),(1130,16926990841650492131688462),(1131,11806479192865420607517),(1132,130307833176253),(1133,819742551074037814),(1134,16711999696),(1135,29319698144468883111936022),(1136,860241),(1137,1135035759427559515),(1138,16443203754),(1139,29319698112917294823981078),(1140,29319698112917294823981070),(1141,11585118278274758623261),(1142,10551803340134145040406),(1143,11806208973589243494429),(1144,12765709902292852490266),(1145,29319845736440270149648410),(1146,1359887),(1147,5866758253904959512718),(1148,16926990841650492131721238),(1149,26599578080272879938953242),(1150,8966176086144348250251),(1151,1585333595798052896),(1152,1094503917638443208),(1153,4612122915974116999197),(1154,1121530462130856089),(1155,869294794177167376),(1156,62871669612204502599975050),(1157,702630267856855070),(1158,1544764912113598486),(1159,3579082731495297900570),(1160,436896997509955606),(1161,10551929453568162258970),(1162,16980345011),(1163,129207783481387),(1164,136905574113496),(1165,136905506832567),(1166,10552181672741024563231),(1167,16309305554),(1168,36574286156395326617550880),(1169,15772262545),(1170,11437373169657520209951),(1171,136354475475033),(1172,12953518141),(1173,871585959133831136440144814112),(1174,846816880043695580120248672326),(1175,1035913684591321149),(1176,136905037242576),(1177,1288047087694594065),(1178,101167352135815),(1179,27808651527870649867649038),(1180,134702523932838),(1181,1288047087694561297),(1182,1292599620488855608),(1183,86441553801710807428620317),(1184,133605831123122),(1185,15237447501882203758617),(1186,66497229585940075653529739),(1187,8296213655892576140887563882840074),(1188,139103993348314),(1189,1121529913382019285),(1190,1022417731398590602),(1191,6490985149463174725240367836741664),(1192,119861331779735),(1193,10589367913558135283737),(1194,12953297041),(1195,12618009843414642122777),(1196,127558852591655),(1197,981886983818403975),(1198,10551947485558790660121),(1199,12952510521),(1200,1711498158918238300),(1201,1581089),(1202,309521584070549423607439925273),(1203,1292583676697788442),(1204,9150449853955188408377),(1205,1139544860908806301),(1206,103366643605651),(1207,106664037671058),(1208,36573216146123571549315086),(1209,1292596872448065618),(1210,104584701379487791386869786),(1211,1032515441575152628214060523546),(1212,849303339624973870246088081440),(1213,309521584107429388863228280864),(1214,14020088512500852293692),(1215,114857140314784724117061689),(1216,12765709898993713274909),(1217,16980467932),(1218,3039579),(1219,136904835514422),(1220,37783212025555599678210098),(1221,1585320401323098183),(1222,12987070831177367224400),(1223,1933393),(1224,139104530170049),(1225,128102769434758),(1226,104576695600647841765384221),(1227,15839502541),(1228,11806353092076122865689),(1229,136904835809370),(1230,569518310358317663160207933454),(1231,139104932315166),(1232,139101174235293),(1233,133606435250386),(1234,8929233021562488823895),(1235,139104530219186),(1236,9187577550176569983128),(1237,129207784661197),(1238,37783211944482009621430304),(1239,4464548965583463874585),(1240,127008761258119),(1241,12550750362),(1242,29319845686869884500394006),(1243,11409694859),(1244,15503851721),(1245,16711688379),(1246,37782289539703984942719001),(1247,16980345037),(1248,9335142501614104477897),(1249,1053928080818823195),(1250,1139539913844850889),(1251,12953321625),(1252,1860037229746470986),(1253,139104597278925),(1254,12282282134),(1255,1099011913835569335),(1256,127558852821209),(1257,1121515617918664857),(1258,16711999569),(1259,136902150979737),(1260,16711999704),(1261,9150449837458353037343),(1262,27506309415048039130251290),(1263,16712040679),(1264,9187523495984113320089),(1265,11806479192865622130720),(1266,11806479192865622065184),(1267,139104597278907),(1268,34760196396652087829258272),(1269,136905506881719),(1270,103366643867802),(1271,102816619405466),(1272,1058470171877130378),(1273,9150427321111833264248),(1274,616563959642325039907743424544),(1275,10551785325185745502233),(1276,1094478076094898330),(1277,136905506832571),(1278,1116992773347090489),(1279,981863890114265169),(1280,1008927827197239452),(1281,93696068076206599713513494),(1282,10551929453568162258958),(1283,86441553801713007995387935),(1284,109962371137673),(1285,1117020815726682324),(1286,106115489849501),(1287,1094477525197996179),(1288,27808651491856696255627278),(1289,12987052816778589241376),(1290,1670883296013762582),(1291,12618090910408166268950),(1292,12618090910408166268998),(1293,309521584070535900715876286496),(1294,8965991421517195616390),(1295,284753715345052483775252078606),(1296,27808651550416138681237526),(1297,1008911880251703329),(1298,139104932790456),(1299,139104932823228),(1300,9187568547372878233714),(1301,16309174461),(1302,16926990841650492131713038),(1303,139104530170044),(1304,139104530301116),(1305,65287861012938631364616327),(1306,8117288054694178029595),(1307,12765561280206010277917),(1308,116009685147786),(1309,6715331001493094449206),(1310,139104932790425),(1311,129205167079578),(1312,20106906128769766346185588702034739225),(1313,1094503917571096746),(1314,14020088505352482938909),(1315,10588994107642506338333),(1316,1585320401322639377),(1317,123615100291544634567647238),(1318,1013431425616593053),(1319,13651153631026661310546),(1320,8965959893568273334406),(1321,29319808829438021958082586),(1322,12953321629),(1323,12953297049),(1324,133605831155925),(1325,9298167905236373741599),(1326,15772287181),(1327,15503335559),(1328,1094477526070411414),(1329,136905506963643),(1330,106115221414033),(1331,1116992773347287094),(1332,544755278406032920444407013520),(1333,10551947455322220896270),(1334,1008893188419747873),(1335,15101075609),(1336,571996609764109550677930729494),(1337,1139539913374777488),(1338,873796744135131270),(1339,127005942538390),(1340,8043645190835213647905),(1341,11806208973588706598929),(1342,12654858277971051143182),(1343,76473561110659443088392348),(1344,111829918476942290041921591),(1345,11437499272096421175334),(1346,13872514559911175979064),(1347,15532721526545035624504),(1348,16980467793),(1349,100065759912075),(1350,7158165463547197513866),(1351,12617969311018801094687),(1352,1121502422637977753),(1353,12987070831177165439005),(1354,103366643662878),(1355,26296202859679909463449614),(1356,66499000725603519577538694),(1357,100617260572807),(1358,133605830893746),(1359,7084265876919165919265),(1360,16913350888),(1361,106663299399823),(1362,127008760971398),(1363,1094503917571063974),(1364,12550873258),(1365,1042415336882693115867868577814),(1366,121510666330258),(1367,206716307021912),(1368,9298140900131283918875),(1369,127558450053314),(1370,101717107851414),(1371,8264979100320718872634),(1372,284755528844466903997535723542),(1373,1062978719844090060),(1374,1585320401054203921),(1375,1135026963334570077),(1376,9298248963432396005392),(1377,5903660744853049917576),(1378,6899802946929194852494),(1379,1058470171877269642),(1380,129207784521915),(1381,8671019180364488376514),(1382,15503310983),(1383,15503999111),(1384,136904701575352),(1385,981884780364947479),(1386,9335115465721481019580),(1387,134703195054263),(1388,65289410557456870878118033),(1389,284755528844462396551161184281),(1390,15503990985),(1391,128108608643242),(1392,139104597401788),(1393,15571148995),(1394,139104597278877),(1395,136905506881729),(1396,981901281160921287),(1397,1360011),(1398,4464634531228745654297),(1399,76472675504782428916056208),(1400,12550660235),(1401,40213690672043000916755063430053290016),(1402,103366643671187),(1403,716156463526002742),(1404,7969822190145430036616),(1405,1139545409590984898),(1406,12282151047),(1407,74961998034774437586477204),(1408,123159866613912),(1409,16980582593),(1410,12987052816778924843040),(1411,1134986279256858705),(1412,702640713217220636),(1413,15704998054),(1414,138555177099448),(1415,138555110015206),(1416,73148535401244119391477815),(1417,119860794843274),(1418,86871284777103),(1419,534850550051387489403224064134),(1420,1035927980457721990),(1421,1094475325906346131),(1422,7084252339176946802713),(1423,1269899),(1424,87971601760395),(1425,12802603403636021887036),(1426,136902150971549),(1427,6789122481387425939592),(1428,9335043381186522202265),(1429,12617964804669589348383),(1430,136904768413846),(1431,1585320401322639375),(1432,103372086810108639601950742),(1433,1139534415615107208),(1434,1044962120566235270),(1435,527418073891008798754985894024),(1436,8043492070650799120522),(1437,8117553797862142460051),(1438,5903665248452677296264),(1439,129208187379883),(1440,13651113095330339184727),(1441,9150566931049000927325),(1442,9298249004116675018845),(1443,12953542840),(1444,9150404784419448447030),(1445,129205636923579),(1446,123615100178952994481725446),(1447,100061598367774),(1448,73449401725068868234485894),(1449,1094477526137757831),(1450,1116971880478400527),(1451,102816283967549),(1452,103367622207080622914215958),(1453,35063091916325800731099158),(1454,828762948696760467),(1455,711637466842644509),(1456,127005942538418),(1457,986394983572783259),(1458,133606166216734),(1459,127004197142558),(1460,11437499272096421175318),(1461,139100771729562),(1462,981870484633411611),(1463,9150593972440189042721),(1464,3039519),(1465,6936782004019558301836),(1466,120409074057355),(1467,1359915),(1468,139104060145843),(1469,7674714813513627435144),(1470,124809670983889),(1471,128655343861898),(1472,128655344066695),(1473,711654509138894875),(1475,837756402310529047),(1476,86446460892362132850679830),(1477,981891933634019483),(1478,11437373169657520111647),(1479,10551803352778528759833),(1480,106115489849489),(1481,11806208974138932191257),(1482,136905506881689),(1483,12953313433),(1484,11409809553),(1485,1135033556444880987),(1486,11806461196059701379097),(1487,123315045737123898500644930),(1488,129207784661131),(1489,127558852821201),(1490,15772434571),(1491,113643491624268673533354039),(1492,136905574113464),(1493,8154420235271450837128),(1494,111829881506892948957519927),(1495,1008911880251736097),(1496,1121530462734844057),(1497,1139547610426384589),(1498,133606435250365),(1499,65288156192370657376403591),(1500,16309305533),(1501,106115221364881),(1502,10551974491763392094230),(1503,86446682442476294964969504),(1504,76473745668175469655556248),(1505,26297162157928485549760526),(1506,711652310518341665),(1507,711654513232846881),(1508,1089950282312065105),(1509,139104932790455),(1510,123160134664347),(1511,9298275989428407902297),(1512,1544751716363321358),(1513,9298275991627162722397),(1514,871585959133813122041635364896),(1515,1008893188151312417),(1516,1035911483689214039),(1517,284753715345052498618726211606),(1518,8265123232005697019962),(1519,1053948428026060816),(1520,96718677800160054364004384),(1521,86446239585456102966550550),(1522,9297861653862831333457),(1523,10551929455767118389273),(1524,16376553667),(1525,1116994972370542650),(1526,8043618171438351753274),(1527,10551803339584254976022),(1528,22951780374),(1529,128653061988441),(1530,1035947771532107803),(1531,806231204919697542),(1532,15503655095),(1533,864778000343892001),(1534,126453501124623),(1535,1135030259722166361),(1536,12987070831177367224352),(1537,9150233644879191466009),(1538,1089950282311524367),(1539,1035947769452044381),(1540,1134993977180651535),(1541,11584825526706189361181),(1542,1035951070201970721),(1543,8117283551094550700171),(1544,1117015865373171770),(1545,1058472371504677046),(1546,15771771019),(1547,5608458770086332391440),(1548,1008911879848984609),(1549,42041297796418856933272514776873041942),(1550,8928908745346887721017),(1551,56825306493165181198278796),(1552,1058448729051447443),(1553,1035933478015475745),(1554,58034269170230913495998497),(1555,134706482872440),(1556,11806208971939506397216),(1557,9298023790046486437952),(1558,1008889889078911009),(1559,47153494035810483368894497),(1560,11437814554856864014358),(1561,309521584070553915114117136413),(1562,36574286124867380379582496),(1563,11437733490063571353655),(1564,972865490711134344),(1565,139102852317379),(1566,11585073224686030372890),(1567,702640708787601423),(1568,711654512695713825),(1569,12765561280206010277919),(1570,37783396411922745173434393),(1571,1053965470993203233),(1572,8043645186437167136801),(1573,1053965467771215905),(1574,16617317561422626556905373725637033990),(1575,864778000343957537),(1576,9298023790048297885727),(1577,11843354684208932642848),(1578,1053965470993154081),(1579,571996609764109550677863374870),(1580,2398346975798534291481),(1581,136905507004632),(1582,1022614945937052295455700426783),(1583,94906506713487256108621874),(1584,1933507),(1585,13651613032275862511698),(1586,103371201222221288081719318),(1587,133603280773274),(1588,96721223748137526451699744),(1589,873801142584434822),(1590,69521278119911828142915658),(1591,1035927980457254935),(1592,8264961087019841667105),(1593,1392655),(1594,1292580927314640918),(1595,8671019177616581804241),(1596,11621863147636018077725),(1597,66496823744058005491163275),(1598,309512515282083774287235506190),(1599,10551803340134145040398),(1600,1932097572362125344),(1601,136904701304998),(1602,103372086783072747649499158),(1603,8929043853335708835897),(1604,8264843959346414444571),(1605,15089887039198071160866),(1606,68010194857576208979402897),(1607,127005002678407),(1608,127008761233591),(1609,113643639274792352479641625),(1610,123157852938387),(1611,1121529363961831649),(1612,1044958269993123911),(1613,284752505349182113926925770781),(1614,15827824379233628250182),(1615,12765664862997775466522),(1616,139104597278905),(1617,139104932823256),(1618,139098825097246),(1619,7969822200590991827094),(1620,16711999683),(1621,7084369463005371957271),(1622,1053942376483528761),(1623,136904701657288),(1624,792349332072929274772731658272),(1625,86446239720617418101612566),(1626,1121530462130888874),(1627,96722736412686113875361824),(1628,10551929459065653248025),(1629,708148856186404516949664170001),(1630,1053928079074238523),(1631,106115422724241),(1632,129205636964539),(1633,936836693692129415),(1634,12953542816),(1635,4422100140217106626165108502634632),(1637,1139544858761314362)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2088310,get4 s2088310 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2088310 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x331c61c8b390c6d 0x11e4061822f0422 0x11bc23d848d0922 0x9845b0845a8187) (w 0x30e401681050242 0x123459980c3162a 0x8b2090c47b0922 0x22402d81210502)) (q (w 0x2c5461c802d020a 0x12342488b330186 0x173c477405b88f6 0x1aec35c82b90113) (w 0x2e0c34d40c38d2a 0xecc49b41058256 0x48632d871500f2 0x13ba044cc5d0111))) (q (q (w 0x16e02d834f091e 0x11ac23c8c3b1015 0x2b8c39e405b80b6 0x2db4082870a84ff) (w 0x16e075805a8503 0x1abc38a850d11dd 0x10ac1d987290d1e 0x160c41f85cf08b6)) (q (w 0x1240828cb30b0a 0x11ec1b38c4f087e 0x41623c846f00b6 0x134a15cc96702fd) (w 0x13745708c610a32 0xd3e171848f08f2 0x1e241d989c30571 0x8420687630d96)))) (q (q (q (w 0x20a422d446b989e 0x11e4235824702ae 0x16c23d8367087e 0x55e1a782e308de) (w 0xb8c0ab85190761 0x12845f4888882af 0x119c23c85190802 0x30e06186c2869f)) (q (w 0x14645f4836f069d 0x1bcc64d870a869f 0x30c08286a50eca 0x2f2c512840d0516) (w 0xd9c627848d08f2 0x124237805b08f6 0x1bca1b7c34f02ae 0x1a1c3b287671482))) (q (q (w 0x30c14081050d4a 0x313c23c840d044e 0x11bc02d847b06ce 0xdbc1a781570092) (w 0x32cc3cb843488b7 0xd9c6278479020a 0x55c237805b08f6 0x22433a4467869e)) (q (w 0x3845c386870cfe 0xd9c627847908ce 0x124237805b08f6 0x117a044c34f02ae) (w 0xecc21582cd0bfa 0x2e1c343867f0cea 0x12462780db01c2 0xa7c39044678502))))) (q (q (q (q (w 0x11ec0448467020a 0xd9c02d846f087e 0xdbc23c834f02ae 0xa6c061410588b6) (w 0x313c33b86bb0d9e 0x1e3c60e87288187 0xdbc0618089020a 0xd9c0ab8049069e)) (q (w 0x11e423d846f00b6 0x24d404f801080b7 0x86c002823b0b52 0x190422f82f718be) (w 0x1d1c3b386b1059a 0x1594113815f0efa 0x160c2e785850b8a 0x313c1408049118a))) (q (q (w 0xa6c14b828f0516 0x1f843bd85a88113 0xa0c0808a39013e 0x86c002823b126a) (w 0x190422f82f718be 0x16142e28565059a 0x12446285830b9e 0x41627485948187)) (q (w 0x55e02d87070e2a 0x30c35081050d5d 0x313c140805b02ae 0x11e40448297051e) (w 0x412061c28b08f6 0x41602d86fd0dde 0x165422f89511235 0x30c3528765059a)))) (q (q (q (w 0xa3c044810502ae 0x12446285650516 0x11ec62784790502 0x1ac42ac87168113) (w 0x154410785071156 0x22417a82c910a6 0x173c2c387a300b6 0xa0402488c50b06)) (q (w 0x22623d8c4f08f2 0x10bc061c38707e5 0x1bca0abc3b3020b 0xa2c147876117f2) (w 0x3840448157086a 0x161c40c8585107e 0x12446285830b9e 0x11ec62784790502))) (q (q (w 0x20fc07081568113 0x23142c388190b0a 0x127c4a4420f8092 0x83c39487250e4e) (w 0x11e414080890e42 0x1a32044c47b189e 0x22602d80891306 0x1e0431c8b610df5)) (q (w 0x9a426e87630f12 0x141c0248479122a 0x83e02d85530aa2 0x83c4c18cbd0e4d) (w 0x11ec02d84790502 0x83c26e8712841f 0x2522107c05b0aa6 0x2b4210dc7810946)))))) (q (q (q (q (q (w 0x2aac2e3429f8832 0xd3e077889b047e 0x7e443580fb1549 0x1ab41a7819d0df6) (w 0x12943b187890766 0xb24024821b1306 0x11ec23c828100b6 0x1c4a107c20f0112)) (q (w 0x83e02d820f1306 0x16c10789830e4d 0xd3e0ce871c841f 0x1a821b3c39f1919) (w 0xea4646434f869e 0xdf41c4842e86df 0xbd21bec5650bfa 0x1c9c1be85d5195a))) (q (q (w 0x2fec5b087630f16 0x10441d683dd06de 0x140c25082c904ca 0x14644d3855117d2) (w 0x16c26e84e3122a 0x22423d84790502 0x18bc4364089841e 0x83c044851709da)) (q (w 0x83e4c186ca8113 0x2241bec05b08f6 0xe7e20185348113 0xf7602d89910111) (w 0x17145b4895f1135 0x10d62c385b30b0a 0x1e02075c0eb0111 0x8fc1d985871556)))) (q (q (q (w 0x1e24356876313ee 0x11e41be82810d1a 0x224057840d0092 0xf7425280eb08f6) (w 0x116e04480af0df6 0xfbc1fa8ca30659 0x25741d985871032 0x19ec37e86f30d32)) (q (w 0x226c4478a80865b 0x154a22fc6250b8a 0x612233c2e909ba 0x116a235c28111ea) (w 0x116e044805b08ce 0x285c38b83f51945 0x19f4385871516b2 0x11ac2c3881908b6))) (q (q (w 0xf741be804900b6 0x224057840d08f2 0x105222dc0eb08f6 0xa5438b87130a3e) (w 0x1ba40cc88170516 0xa04383867d0d36 0x2bc206847906fa 0x7cc075847b0112)) (q (w 0x16c413e441588b6 0x1e22235c23f08be 0xa0402d846b08ce 0x1241ee847906fa) (w 0x11ec04480af081a 0x105422d81f301d6 0x1d944118bee88cf 0x11e423386a50d0e))))) (q (q (q (q (w 0x3ac20683dd06fa 0x7cc23d8089015e 0x1034196841508b6 0x2bc1be83dd01d6) (w 0x12402d84790112 0x55c3b1408988f6 0x20fc02484790f12 0x3ae2c388190b0a)) (q (w 0x3ae075805b1305 0x3ac09b89830ec5 0x5d2075c47900b6 0x764176855104de) (w 0x1c840d1893b0cca 0x48c09b86f3015e 0x55e044805b08f2 0x5640ba8b5d0dd5))) (q (q (w 0x1544134826f05fe 0x5fc0cb891505da 0x11e407581571972 0x22423d804900b6) (w 0x56405a817481d7 0x1544134826f050a 0x1e6c0cb891505da 0x206408241578d0e)) (q (w 0x55c2c28587107e 0x19ec34781370766 0x11ec02d80eb0d0e 0x3ae02484790112) (w 0x18a43468c631291 0xf541c38a18820b 0xd542aa860108b2 0x17f42178c4306a6)))) (q (q (q (w 0x4dc1d981050be2 0x1a1c33c86810d1e 0x103407680e101ce 0x120429f80eb01b6) (w 0x11e4044816108f6 0x11ec02d820f0092 0x3ae044805b0086 0x416044805b0085)) (q (w 0x68439383d70cb9 0x117c2d841578346 0x1a1c347813716d2 0xe2c254876682b3) (w 0x8fc4388a2d026e 0x137445a8c5882c3 0x1d943948789026e 0x16c23c815702c2))) (q (q (w 0x41443f805b02b2 0x11e407580491146 0x394439415788f6 0x19dc36686cf0d96) (w 0x16c23c81570d86 0x41423d804901d6 0x1c82072c0890f72 0x392075c687051e)) (q (w 0x22402d8ae50a3e 0x137445b83d081cb 0x1c1c38887131766 0x41438a415781ca) (w 0x1c5c0af8979142e 0x1c0c0d1815702ee 0x1ae433e804900b6 0x3945c384790e16))))))) (q (q (q (q (q (q (w 0x39604487b908f6 0x5e4577806f06cd 0x22407281d500b6 0x1bac0d38658820b) (w 0x1c840d3866482af 0x2e2c291810482b3 0xbb459480d30aa2 0x75402d847908f6)) (q (w 0xc92044c08901ca 0x1d04291886d1372 0x86c17189830aa2 0x22402d8479137e) (w 0x1d9c2d0868681cb 0x2fea082c74d0e42 0x2220afcc4f06de 0x67449f408985c6))) (q (q (w 0x5865b286ad0df6 0x5de5358a050d31 0x16c0728089145d 0x1b3c20186768113) (w 0x83e1348ca081cb 0x20641f883810f5d 0x86e2c186050b0e 0xcb62758adf09a1)) (q (w 0xb34094886b0f09 0x1ac438b80af0e56 0x1c5c094817f01b6 0x244c02443678d62) (w 0x1c5c09483670dfe 0x210451b43678d62 0x19c21bec3b3142e 0x20c1e8c773037e)))) (q (q (q (w 0xf560cb819508f6 0x84c18a831109a9 0xfba1eeccb707af 0x10562f5815b1406) (w 0x23720f3c1e704f5 0x2ea1bbc9df06ee 0x6bc3534459893e 0x117e4a3852888b7)) (q (w 0x310a0abc1570d6d 0x2a02233c3b306d2 0x1f143ee446b8a12 0x124601d8bb6891b) (w 0x1a32254c137085d 0x13463aa86cb1972 0x1d42269c92f0f0d 0x129c3af877b1682))) (q (q (w 0xff41f644e9895a 0x145e2eb8cb68a1b 0x1db22a5c1590d85 0x15ee3a987851426) (w 0x1b3a2cac2470511 0x1e3c3b38691058a 0x68c36742c58eb2 0x1e5c3cd45a18d22)) (q (w 0x19e6145860193c6 0x1a4c3688ab11189 0x2f405c8a608e9b 0x1d4612a88c70772) (w 0x1ebe51f825f0121 0x2bf23dccb8d0d31 0x112c2f047dd81f6 0x1fbe3f889e28fc3))))) (q (q (q (q (w 0xee23f8cbd90ed9 0x292432d480b8496 0x65c0e581c70e1a 0x3dc4ad81948397) (w 0xb6c1b04823810e 0x2106205888686c3 0x1a321aec35d0dfd 0x14fc1ae88539082)) (q (w 0x2a143c4435d884a 0x2f5430487a30f16 0xd743b7487f8a7e 0x1b3c420867686bb) (w 0xbf4145835d0d8a 0x12ec05781e505ba 0x14fc0cb83611542 0x21fc0c38c6686bb))) (q (q (w 0x65c16d82fd0516 0x2a8425d835d0ede 0xd764dd83610a7e 0x9642c38a870ee1) (w 0x1dcc42d883313ee 0x1b1435386f50d12 0xd86429878a84b3 0x37c11681f3102d)) (q (w 0x1bd4344885b04b2 0x9a452f83610d8a 0x12ec05782ad161e 0x7740e68cbf032e) (w 0x22c417d828b06ba 0x2d1c29f84251542 0x1a2443e877284b3 0x1dc1bd42fb8dea)))) (q (q (q (w 0x18321aec18302fe 0x30021b0c087010a 0xa54410437b8c16 0x2562410c0df13ee) (w 0xa544ab827b064e 0xbc4055485381c6 0x216e5d386fc8157 0xce019802d0f79)) (q (w 0x30a243fc29504f5 0x21f40ad82090b9e 0x7e437e827b1026 0xa6c3c186e503e6) (w 0x204e15789e08dcb 0x9ec3c8837b0b69 0x22a407181bd116e 0x2c44409868f134a))) (q (q (w 0x12fc0fc86fd06ee 0x7cc39487710e86 0x38c59686fc86f7 0x239429c488781b6) (w 0x121a444c2131552 0x19bc0ef877108ae 0x2e3c347838500f2 0x17242b2860b18fe)) (q (w 0x8340fc82bb0dfa 0xb540cb822f0462 0x1b343c887830252 0x16920efc7150d5e) (w 0x151c10e804500d2 0x11e43b8406982d2 0x1abc3c88b4508ae 0x136c2b6861c8b4b)))))) (q (q (q (q (q (w 0x874022836b00d6 0x16940b4854700d2 0x171415d86450afa 0x1e4416a81290b0a) (w 0x1b340cb807518fe 0x11638a81df0d5e 0x7343c789af0e51 0x1ae1c78bc91262)) (q (w 0x77e14a840b05e5 0x1e8c0ef89df0f1d 0x135c03584870c12 0x1dc422b81970a8e) (w 0x23743c7406b8d5e 0x121c549838f0816 0x1bf4035864b0c16 0x65c118878303f2))) (q (q (w 0x1a3c357877108ae 0x2ae14880aa83bf 0x170c05585d511ad 0x1e0c10689f50f1e) (w 0x8dc302860b045e 0x2f243f98487046a 0x7240e387290cde 0x1dec3b8845703be)) (q (w 0x2ae35782d5032e 0xe2c0efc4030f9d 0xbce23d8044843b 0x72437e806b0d1d) (w 0x16a4026406b815e 0x8d43bd82990522 0x1ca43f982f50a3a 0x175c2b3864500d6)))) (q (q (q (w 0x121c30786070f06 0xd843378bc9013e 0x1dc405584570106 0x1abc16a804505e6) (w 0x1163c881970e2a 0x602035c21311c9 0x32042e440ab980a 0x1b34489875685e7)) (q (w 0x159405786fd08f6 0x1121b0c2bb0b92 0xb24180440b83b6 0x14fc159840b06c2) (w 0xa441bb878e86c3 0x1e0c5fc86fd1622 0x170c2e782f50516 0x1ca426dc2cf0576))) (q (q (w 0x2ac366436186c2 0x22c402281c503ae 0xacc15d85c90aca 0x11626d87290a7e) (w 0x1a3c32383ff0ead 0xc0450681d30d9a 0xb5435783bd0cde 0x136c39480450592)) (q (w 0x1e3a022c3610ee2 0x227c3c440ab990e 0x277c5fc80aa877b 0xa2c3c484dd0f06) (w 0xba456a40ab85ea 0x1e2426e889f068e 0x173c3a180ab0e52 0x1143c882bb0b86))))) (q (q (q (q (w 0xd1e1a387c48157 0x2ac16483bd0f12 0x1bf2022c0450f22 0x2ae1458b1116c2) (w 0x1ca21dec2a90509 0x6ac26dc68f138e 0x1c5228ec197034a 0x4ac09b86af05c2)) (q (w 0x4dc38a87890122 0x97c51f456d8246 0x17541c28c808b4b 0xa4410d82f50306) (w 0x1bf43c780ef07fa 0xb9c5fc8b0d0e52 0xb243c1826505da 0x169438a81290d5e))) (q (q (w 0x14743ab87890246 0x15b43b284790ee2 0x2fe442d87288b4b 0x1e8c298828b05fa) (w 0x1e3c1fe84890c12 0x13ac4ef838f0976 0x118c59d45a989da 0x13ba2e1c4c10962)) (q (w 0x2b3c30685c31746 0x1d0c10a80630992 0x2c4417e872880c7 0x161c2d9827b0516) (w 0x7e437e80ef140a 0x18c1168c7303e6 0x4a435785a909be 0x1e0c2d28b4b0e2a)))) (q (q (q (w 0x1e243b887570a3a 0x1d0c2b6876508f2 0xa8453b40638246 0x3bc34786fd0adb) (w 0x2422d2c0db01c2 0xabc56845a985c2 0x26941fe878f0b87 0x239a30ec48107ea)) (q (w 0x187440e877b8702 0x14743c180630b4a 0xd8438a451d8eae 0x102a1b0c20d0426) (w 0x1ca417e830305b6 0x205c11d828b0156 0x7e426f86fd04fa 0xd84116832d03e6))) (q (q (w 0x18c0bf85870b66 0x16943c480890f22 0x1e0c28e87710eae 0x166c526836e80c7) (w 0x1a3c33780ab9246 0x6740d181a70d5e 0x18c0cb88b10e52 0x1d0c3c4851d0ee2)) (q (w 0x12fc5d140638f06 0x18743c1436191ba 0x1b3423d87710eae 0xabc053440b80c6) (w 0x14fc3c184bf0e86 0x1e0c25f82af1452 0x2c945888728814f 0xddc37e86af04f6)))))))) (q (q (q (q (q (q (q (w 0x12dc426850503e6 0x221c46f8327070e 0x222438a80a70d1e 0x16dc3ab8765097e) (w 0x122430285f70c1e 0x11f420587890f06 0x1b3423d87710732 0x97441440a780c6)) (q (w 0x1f7c4578a8d129a 0x1d0c42986fd03f2 0x1b3423d87710eae 0x2bc394450580c6) (w 0x14c414a829b0dfa 0x29da282c5050976 0xb3c3c8451d81f2 0xf74164871515c2))) (q (q (w 0x2e5c366453f85ea 0x141c29f45a580c6 0x183c2eb87890f5a 0x1b3423d87710912) (w 0x147437e453f80c6 0x1ca429f828b0522 0x1e3c282868f0b4a 0x16dc2f587a3014e)) (q (w 0x183c30286090f06 0xe6420584890f12 0x18c366847b0ee2 0x6fc0dd84da814f) (w 0x11ec3b880a7032e 0x22c2053c0630d9a 0x19bc03186cd039a 0x244437241bb814e)))) (q (q (q (w 0xdec37e878f01c6 0x6f43c4878303f2 0x1a3c11881bb0e52 0x1dc43ab847d0eca) (w 0x29c337808308f6 0x1121bdc0630d9a 0x176c38a81950246 0x20c3c48c15111a)) (q (w 0x2e64106837b038e 0x29c33780630d9a 0x18340fd8782808b 0x1abc1ab8789182a) (w 0x6ec3948045036e 0x20c23d87710462 0x1b34053866f06f6 0xd1c44f404580c6))) (q (q (w 0xb840a0809080c7 0x29e16480628123 0x232a0ddc07918f9 0x297c59a434783f6) (w 0x102e109880c86f7 0x1c84642813717a1 0x288c3d98b0489b7 0x10f421f84790e46)) (q (w 0x2a9415184cd0e56 0x7e438f80db16c2 0x200c07a80b50172 0x1c7410a80fd0d76) (w 0x2d60578829101a 0x1c7c20182a30e55 0x210c26d4505815e 0x102c38180b50a0a))))) (q (q (q (q (w 0x1aec05c80db16c2 0x3d433f871d01fa 0x20a440682151006 0x7e41188075015e) (w 0x2fe205ac829074a 0x1c9c05ac0b504ba 0xeb44b844db815e 0x14fe0ed86748a0b)) (q (w 0x1696167897f13c5 0x8fc2db85670215 0x139c0be8aba8217 0x5f459f803682fb) (w 0x176e3e9809b02fb 0x166c5cc82311246 0x11f4346868b0106 0x11d617684748c1b))) (q (q (w 0x1faa30ec2e112d9 0x112337c3f51152 0x4f4008468f954e 0x111441346af827e) (w 0x1104221855a8d9b 0x1a243068bc48dcb 0x2f32306c197185a 0x22431b820f030e)) (q (w 0xb7e16f82fd0602 0x1d9a180c28b1719 0xfcc1d986870806 0x38c59846fd87e2) (w 0x10d40bf47158d12 0x1ca6613804482ff 0x4dc5d68b710309 0x2c4c44f474381de)))) (q (q (q (w 0x89411c4757906e 0x1d5c3c9844d0a8e 0x173c63482f7040a 0xb242c285830c8a) (w 0x2d8c5a581810ece 0x1cac4ed822f00ea 0x22c3a386e70efa 0x48c36786b10426)) (q (w 0x27ca045c7471982 0x31ac0454239810e 0x8e402c87470102 0x2c544b740818f5e) (w 0x8e410987470102 0x22e3c580818f5e 0xfa211cca0f0089 0x3444d988e5017a))) (q (q (w 0x12c4460836e81a3 0x166c01b84ed1246 0xea43938725093e 0x1c745d78c4f17f6) (w 0x1bac12d872a8eaf 0x1cb439284db11ba 0x11e439083a90112 0x11434e8baf17f6)) (q (w 0x2304192425b8eae 0x166c24f892306de 0xd3c0ce86ad0d56 0x2fec6278baf00ae) (w 0x1c9c0308724869f 0xd3c12d87030eaf 0x135c523425b975e 0x1c0c55d86eb140e)))))) (q (q (q (q (q (w 0x1c943ab849f016a 0x11e4390844d0e3e 0x1aec39380890e5a 0xff43ca872a869f) (w 0x186a3b2c49f0e3e 0x2a24615461b81de 0x1dc630d84850912 0x1bac3b887650e49)) (q (w 0x1c9238fc7230e3e 0x1c7e393871f016a 0x1a7435d825b069e 0x1aec12d871e869f) (w 0x240425884fe8e3f 0x1d5c3928703093e 0x1cb423c87210e3a 0xc8c38f87270112))) (q (q (w 0xd3e34e834f063e 0x584213c075084d 0x12aa0b0c6ad14d6 0x235c17b8223040a) (w 0x19142e781690a8e 0x5842c285830afa 0x1ab442a88e30256 0x1d8c3aa81698dc6)) (q (w 0x96c1af87810f1a 0x88e0448479069e 0x58418b85830451 0x1de4371873f0d5a) (w 0xc944a5878b02d2 0x1d8c3aa862f15ba 0xd3c11187810f1a 0x15c044847904b6)))) (q (q (q (w 0x151c26b885e82c3 0x10b20b4c2d90c86 0x4ac0b485830bee 0x84c4594169889a) (w 0x96c0b487608447 0x1aac02b8479069e 0x31b410a87be82d3 0x1cf403a8389045e)) (q (w 0x12f412a87108453 0xd442e2864512ee 0x8a4535899d0b0a 0x1aac3b082d9089a) (w 0x58423c834f04b6 0x10645ca422980ae 0x1be40958c590d16 0x5a4355876109a6))) (q (q (w 0x15c23c8089069e 0xa020b4c0890f0e 0x58423c81230446 0x1e1a111c16900ae) (w 0x88c0b480890452 0x88e24f8ace82d3 0x127c1288ba50021 0x2acc63b8aca8453)) (q (w 0x18bc11182291282 0x5840b4849f08f2 0xc5e306867e82d3 0xd4643684e718c1) (w 0x2c621c4cc970f01 0xfa40b483cb000e 0xe7448c835100e2 0x99415185370752))))) (q (q (q (q (w 0x11e4156826904ce 0x125c249848f08f6 0xd442898388873b 0x14f42738ad10a76) (w 0x1c21a8c39d0926 0x99c132817906f2 0xd24013811a8713 0x1942013caf901a6)) (q (w 0x19da1a4c6550346 0x6e61a481b9034e 0x11e43a08c7704fd 0x7f21a4cb7d10da) (w 0xe7664f81fd870e 0x97c4398b610d6d 0xe2401380710cee 0xecc3e0869501b2))) (q (q (w 0x15c364804510ea 0x1b3c36886c30d72 0x123c23d808908f2 0x1241a884970926) (w 0x29a2216c3490646 0x9b41f483cb017a 0xf2e19180d900e2 0x125c249848f08f2)) (q (w 0xe7225ec3490963 0x194c1b480ef00f2 0xecc09b87c10d32 0x3bc11f87e4873b) (w 0xe7437f86b116aa 0x1241a88045097a 0x22c40b4439d885a 0x1a3225ec49708f6)))) (q (q (q (w 0x146c01383e90a0a 0x19b403c80d90712 0x125c249848f0f16 0x10b41a4804906a2) (w 0x1c45da868a89a7 0x9e19180d9004e 0x146c013850507d1 0x125c249848f01b2)) (q (w 0x12f41a484d30092 0x1c62168079073a 0x36624b848f0711 0xe2624f8c771201) (w 0xe243c280710cd5 0xe7425e84d301b2 0xd24190835108f2 0x8fc3f286a480e3))) (q (q (w 0x1d841c480450796 0x1bcc569876300f2 0x123c23c80710cca 0xd2419084970926) (w 0x126c5554071885a 0x161c1d9823f0e86 0x3bc03c8185008a 0x1e343b48ab10712)) (q (w 0x1c43c387010ce6 0xc84024808908f2 0x482038c42d0692 0xa0434d8bed0336) (w 0x1c4438983890796 0x11ec38c870b0cb6 0x12424b8493091e 0xd2419084790112))))))) (q (q (q (q (q (q (w 0x30c64f40d9885a 0x16142c3883f1032 0x21ac06d8cb30187 0x136c16783cb02be) (w 0xc7424b8493091e 0x4dc03880af0646 0x1141d980d9085a 0x11ec23c83490092)) (q (w 0x1f041e586aa8243 0x123c23c81210f0a 0xd241a884970926 0x12402283b301b2) (w 0x69c14581ba8243 0x1e04336872717f2 0xa6c013415f815e 0x1c940d381bb0516))) (q (q (w 0x57c1c487850cd6 0x123c23c812102d2 0xc841a884970926 0x1c4057842d0692) (w 0x2342013c47b01b2 0x7e41c483cb16ee 0x5643b08079059e 0x9c33287630e42)) (q (w 0x11e424b8493091e 0x2bc21683490642 0x2c5a013c0d900e2 0x1a4c3ee80d70542) (w 0xe2402283b312e2 0x19cc3c6876900f2 0x1c401387870f26 0x124c044847901b2)))) (q (q (q (w 0xc840248351092e 0xa22013c42d0692 0x194a038c1191412 0x2b041d983cb0ffe) (w 0x22c41c4865d008a 0x19ac33683a310da 0x19cc33286550cc2 0x11ec04484790ce2)) (q (w 0xd4424b8493091e 0x25bc4d940d98042 0xf5c249848f01a2 0xf5c068c86d0426) (w 0x1f820acc0270243 0x16cc2e7842903ce 0x160c1c38329107e 0x28145e185850b0e))) (q (q (w 0xf3439381a70522 0x1d0443688b101de 0x1e3437d87790e7e 0x1e4010849702b2) (w 0x9120afc08901b2 0x1e7c54b8235046e 0x3bc39381a70522 0x1bec37187791162)) (q (w 0x32da0ddc0210566 0x4840dd41e78b9e 0x125c0af83b3076a 0x36403c8021004e) (w 0x1d1c068878a81b3 0x366013835101b2 0x3420afc4790ec5 0x57c068c4790e6a))))) (q (q (q (q (w 0x1b2a06cc02701b2 0x36623d80d902b2 0x18f42a4881f1155 0x11412a87a10be6) (w 0x57e070829b058e 0x1ac45a1812b126d 0x56435641bb96aa 0x2fec0dd85090ffe)) (q (w 0xd4423c80d9015e 0x6ee23d80450766 0x2df40068ac70e81 0x9c0dd84b110da) (w 0x5643c641bb88f2 0x22ca0ddc0890376 0x3d42e68143128a 0x21b406a807101f6))) (q (q (w 0x125c249848f0746 0x11ec05781690c5e 0x9c23c875104aa 0x3443b1407181b2) (w 0x1c423c80270376 0x1c40ac875480e3 0x34626d872480e3 0x1c606c80af00e2)) (q (w 0x1a3206ac0af01a1 0x56603880270242 0x3640fc8595004d 0x1e2c045888c8377) (w 0x354013815902be 0x1e320acc35101b2 0x287c3c3804500c2 0x5643c986930806)))) (q (q (q (w 0x36406a81b9004e 0x1c423d808906a2 0x173c1ee406180f2 0x24ec3aa81598b06) (w 0xa6c3a981bb01b6 0x9c03087590d0a 0xd4406c80d50372 0x1942030c07108f6)) (q (w 0x198c338867302be 0x35401380610112 0x186038835101b2 0x8c41d28b150ff9) (w 0x1d840fc81bb15d6 0x36423d847900c2 0x15e02b804480c3 0x18423d81210d95))) (q (q (w 0x9f2013c3a9004e 0x1d4c11d86f918de 0x4415f8a3f1842 0xbc44281f306b6) (w 0xdc45a5888d045a 0x16d439e84a31592 0x26ca030c7810426 0x1922038cb4b057e)) (q (w 0x4863c082131166 0x2f403589cf0c91 0x1cf4109812112de 0x1860bd80610f02) (w 0x486102823f0099 0x60c1c5838511bd 0x3841ff815f8436 0x1a2c39e87be8377)))))) (q (q (q (q (q (w 0x9163a9876d0376 0x18141fa85990af5 0x36c0c185830436 0x11fc5d084a30486) (w 0x1a2c1508bfd02f6 0x19ac1cc87530376 0x9143c08215136e 0x188449d42458eda)) (q (w 0x127c3ca42bf8732 0x92e12580448653 0x112127c24f0089 0x1454022425184a2) (w 0xd4628c80448693 0x1121adc5010089 0x127c02243718a06 0xe7627884a48713))) (q (q (w 0x1121d1c5110089 0xf0c02243a5877e 0xed627883c68753 0x1121dfc3c50089) (w 0x95402243c389fa 0xf1627884a284ab 0x1121e3c91f0089 0x246c02243cb917e)) (q (w 0x123e4d18044885b 0x112249c7a70089 0x100402244979282 0x127e4f580448803) (w 0x112251c4f11381 0x298c02244a594b2 0x12f63e680448963 0x2b02269ca9d0089)))) (q (q (q (w 0x2d4c02244e789e2 0x13fe317804489fb 0x112280c9fb0089 0x20f402243b98772) (w 0x141652180448a07 0x112288c8a10089 0x164402245139772 0x95e12b80448a2b)) (q (w 0x11205dc0bb0089 0x2d440224519943a 0x14de63380448a37 0x1122a4cc5b0089) (w 0x2fa4022457b9166 0x165642480448b23 0x1122cccae70089 0x88402243c98792))) (q (q (w 0x18863fa80448443 0x112317c4f115e5 0x27e402243b18762 0x198e51580448cc3) (w 0x112218c4310089 0x2984022471f94a2 0x2de27880b68e7b 0x1123acc9910089)) (q (w 0x1e5402240438086 0x1dc640580448ecb 0x13a222cc4590089 0x13c416244e989e2) (w 0x1e0e47e8044858b 0x1123a8c7510089 0x101402247899636 0x13c62788714880b))))) (q (q (q (q (w 0x11238aca310089 0x90c022478f972a 0x1d5e3ab80448487 0x11212dc25b0089) (w 0x584022434f869e 0x88e111804482c3 0x112114c2290089 0xca4022416982d2)) (q (w 0x36606c8498808b 0x2c32194c2691271 0x9643c647919606 0x2f3c3ba42598ec6) (w 0x1e861488c328f2b 0x19fc39582270ac5 0x1e9e4c388a88ac7 0x178a3d9cc7911d5))) (q (q (w 0xe7455247c5810a 0x85437d47cd842a 0x15442718afa8f9f 0x1e8c64945538aa6) (w 0x1f864178a188fbf 0x1f963b984070d61 0x23123f5c1bd0c19 0xbac211462d8c5a)) (q (w 0x1bac4d086988847 0x1fce0cb81bd0362 0x6643fac47b0d6d 0x1fcc37a846f0d32) (w 0xaac53247f38cf6 0x6d402d86f49017 0x16e3f9880b0cb2 0x6dc406c0890de9)))) (q (q (q (w 0x207e0cf880c902f 0x1bac40f805b0d6d 0x295c375405b902e 0x11bc37a87f3037e) (w 0x2bda413c05b0d32 0x5b404b819500da 0x11cc01e8083074e 0x108c37540978dde)) (q (w 0x196404b816d98e2 0x16c34c846f104e 0x5b202dc1970fe6 0x2ca204bc089032e) (w 0x2bda0b6c03b1476 0x108e0418195167a 0x108c0c7820f164d 0x16c0cb809702da))) (q (q (w 0x1bac40586b680b7 0x16c34c8817103e 0x25e23d86f480b7 0x1a640cc81b10d6e) (w 0x2e420b6c05b0cf6 0x6f404b42eb85d6 0x16c33d82eb0dd6 0x694406416d82da)) (q (w 0x16c33d816d0d6e 0x1adc0d4880c80b7 0x26820b6c05b0cb2 0x6fc04b42eb832e) (w 0x19640b682eb0dd6 0x6d4406416d80b6 0x16c32c816d0d32 0x5b61558bba80b7))))))))) (q (q (q (q (q (q (q (q (w 0x65c4e342eb8cb2 0x19ec0d880968847 0x1bca04bc6990846 0x66c175442388f2) (w 0x1adc34c81990cf6 0x6743fa4097812e 0x25c37581b70dea 0x17408c40978d32)) (q (w 0x66e52b80968233 0xd5c4128c150df5 0x1bd40df86590106 0x25c0cd86eb18e2) (w 0xec07b811885d7 0x19640cb80d305d6 0x1bac63886f5037e 0x55a01dc0970336))) (q (q (w 0x46601d847b0336 0x7f20abc4190f1d 0x4dc50883710766 0xb441286e90172) (w 0x9a4036816f00ea 0x27404d80db04ba 0x293401e8ad915f2 0x34c02e8499087e)) (q (w 0x9c04b81970dde 0x11e4379847b0d6e 0xee08c803b0042 0x68c0d089070dd5) (w 0x1fd401d867b012e 0x25c0cb8a548137 0x26c37a81bd0dd6 0x146201dc03b0cf6)))) (q (q (q (w 0x166c52640979986 0x17424c86f90137 0x27601381d90dde 0x258208cc03b129d) (w 0x29344ec889d1692 0x1be402e86ef087e 0x5be0448701004e 0x19ec1cf87a70dfd)) (q (w 0x3640ed81d50dd6 0x27402e864302de 0x1ba20b7c021004e 0x24cc3e381230f5e) (w 0x11e4379816f0b06 0x1bec04e8659054a 0x5be23d86b70076 0x5bc02e85490df1))) (q (q (w 0x1f1c04e82a48337 0x1ba423d86b70076 0x13dc57c41d98846 0x1be437d809d0446) (w 0xa2c0ea816f00ba 0x160c2e789e30232 0x66c01d86eb03b2 0x123c37c41198dd2)) (q (w 0x19ec4b883ad0df6 0x1964152802114ae 0x11ec35b8119013a 0x4660cd86ff02de) (w 0x1c020b7c0a705e9 0x1be208cc1190112 0x11a4377886d1372 0x1bbc02e80d9149a))))) (q (q (q (q (w 0x79c37d40d9813a 0x1bbc206893b0b06 0x11ec11386b70076 0x1bac04e86590232) (w 0x66c06c81d503b6 0x3661c486f8813b 0x4663b184470d59 0x1c320cdc3d10e55)) (q (w 0x766381869b036e 0x1c3438488c30d71 0x9cc010869b0e16 0x18f4298878a83cf) (w 0xbae3f2876683fb 0x4bc47782cd0095 0x1d8c35687270e26 0xf462c58cb08097))) (q (q (w 0x2c12211cc890eb9 0x1e2c39386ad036e 0x11be26c854688d3 0x240068c250e71) (w 0x1c54251878089b3 0x137462344a385da 0xe8423284a30a33 0x1f24007847308e2)) (q (w 0x11c428c857e88e3 0x11c63e4800f05da 0x128e00782ab114d 0x11c60cb89a108e1) (w 0xe84192803d16f5 0x14662338370807b 0x2e435182df0d36 0x2c007800714ea)))) (q (q (q (w 0x128a2a4cb030d62 0x11743528549019e 0x10fc039803d07ca 0x265a2a4c00b001e) (w 0x14640f344e389c6 0x128c53a804f05be 0xf9422e875d0ee6 0xf40cf80cf07b6)) (q (w 0x1c21f82a70a92 0x29b42718073001e 0x16c581800b032e 0x14662388baf015e) (w 0x79c1fe837d06e1 0x36c53a804f05be 0xf9422e84a30d86 0x2f1c01e80cf07b6))) (q (q (w 0x146465286c50d2a 0x2bc02d84e300e6 0x2c2388baf14da 0x10fc0cb8007001e) (w 0xf61278370800f 0x1c8a02dc1bd08b5 0x16e18b805b163a 0x178a067cbc70d89)) (q (w 0x46a0f3c0111546 0x206c0c0437d84de 0x157c2f3807b0152 0x3b42f0855b1496) (w 0x2714380407b81ce 0x1ec1e6844f064a 0x23fc2448363071e 0x1bb436986f7160a)))))) (q (q (q (q (q (w 0x8421286ef0076 0xf1a03dc3891356 0x18142f583ed075a 0xd8437f882d00f6) (w 0x1be424080210712 0x11e437a407b8dd2 0x98c28a407b80f6 0x130419283a5092e)) (q (w 0x1be41c484931356 0x1ee377807b064e 0x42054c3470285 0x39e661809900da) (w 0xd1e161826102e9 0x2140438a9f1009 0x3e465383bc86c7 0xdf60e3837c878f))) (q (q (w 0x3dc1188ad103fd 0x20c29d83c706fa 0xab43c8437d838e 0x147c1748bc0878f) (w 0x2a0c2d78b04879b 0x1e2c389876f0232 0x8c4031828b03e6 0x18c37d819705fa)) (q (w 0x11f40c580af0042 0xba423d82df038a 0x14240d643e59606 0x1a6c386865b0cfa) (w 0x13c20d6c7170e32 0x116e2f8860b1256 0x1724541895f056d 0x6b411f845b0b6a)))) (q (q (q (w 0x1a620d6c0af0042 0x2d3c46d86f501fe 0x8340d686e908b7 0x5ec118822f03e6) (w 0x65c057847b08fa 0x62c0e481cd038a 0x6b44468258835b 0xf940c5847b08fa)) (q (w 0xf1c49341ad878e 0x22c423d81c9035a 0x7362848aec835b 0x19cc58381b5090d) (w 0x1a432c41b58eea 0xb5444d82bb0076 0x159c3028643036a 0x4bc2ff85f70b02))) (q (q (w 0x2da2034c3b3146e 0x96637a870d01c6 0xf9613282691995 0x14bc1c389c90c65) (w 0x1c5c60885090f76 0x1c3422280490766 0xf9438c82af08e3 0x11f423d870b0cfa)) (q (w 0x262c50c43e58516 0x17ec2fb88190c0a 0xe1c3f0898c8947 0xecc251842906fe) (w 0x30541ab80108983 0x278c0cd808314be 0x3c4466419b8e8e 0x17dc5b4842901d2))))) (q (q (q (q (w 0x1df42e783b302b6 0x1ecc358878b0336 0xfdc41686e7047e 0x6b426083fd07f6) (w 0x13020cdc3b308f6 0x66c39584e387fa 0xb3c311419b835a 0x1bd43918773047e)) (q (w 0x11ec15082af0336 0x1241d9828b035a 0xe1c3f084828337 0xff4251842906fe) (w 0xdfe1d982af0f26 0x1bd438084450335 0x18e2241c2a108f6 0x1dcc0ba85090246))) (q (q (w 0xb3c157826504ce 0x111443287230382 0x6b423e819b087e 0x66e241847b0092) (w 0x1fe42e483871939 0x7ec119820d057a 0x48c09e81910022 0x5e40ba83fd00a6)) (q (w 0xabc13282670f26 0x70421f874b047e 0x11ec3ba837f157e 0x124241819b08fa) (w 0x14bc085863c80a7 0xabc3b383fd0a12 0x1d743908769059e 0x6b423e80530de6)))) (q (q (q (w 0xa8423d80490516 0x42e2b4846a80a7 0x111426089f5124d 0x19fc34986890d0e) (w 0x11f423d8053062e 0x14e1f28049035a 0x215a0bcc54d0d19 0x5e20cdc6ef186e)) (q (w 0xed21bfc053055e 0x64411743e587b6 0x2c07980c10432 0x64458f8b7e8907) (w 0x70402587ce8947 0x8641158195032e 0x9fa28ac1ad08fa 0x2a8c61c8bab1416))) (q (q (w 0x2e6411784f70316 0x128c1ce8acf0a2a 0x12c37d451988f6 0x219c02a81710366) (w 0x624088822f0432 0x120c25185190326 0x99c1f280631616 0xa84132820f04ba)) (q (w 0xa2c0d6847d08f6 0x14e029837f02f2 0x44621f820f10c9 0x29fc18e8acf028d) (w 0x18dc64a826904ca 0x5e65548213073a 0x27cc40084e302a1 0x2b3423d8c951066))))))) (q (q (q (q (q (q (w 0x5040c8811102f2 0x18dc55480210b56 0xa84157826504ba 0x249a0a8c47b08fa) (w 0x44447983f51232 0x9a431b81230282 0x1a141d9847d08f6 0x54418b86890d0e)) (q (w 0x6b423e847b00a6 0xfd4568892680a7 0x1a1c3448693115a 0x147c5e041118d0a) (w 0x48c529867482a3 0x1a320bcc2c305ca 0x249c0bc8b7909ba 0x1a1c1d9868902a2))) (q (q (w 0x6b418b81110d0a 0xb8c23e847b00a6 0x14c23e847b0222 0x54642284ee8223) (w 0x22241ce4179871e 0x2b4425f820104cf 0x46c1a6841c86ff 0x2dac0c3818f022e)) (q (w 0x11ec131826f0a46 0x9c41f38a7e869b 0x154423d847d05ca 0x2b3c30f42e585c6) (w 0xf9625d853115e2 0xc9c19f80db07e1 0x1e8c1f284b3006e 0x121430286090bd6)))) (q (q (q (w 0x8420b851d0042 0x1dbc1ce851d06fe 0x10fc172824d04c2 0xdfc171834d0aa2) (w 0xff4456426188f6 0x1ff430f88051002 0x47c06b841c867f 0x1e843c543e5822e)) (q (w 0x1e3435687270df6 0xac1f281c110ca 0x3dc0fd89b10972 0x14740d6847d073a) (w 0x13dc59b402b88f6 0x30411583b511ee 0x3cc066824d1366 0xac552833f192a))) (q (q (w 0xdfc578802108fa 0xae1ce847b0a3a 0x2b3c00888951049 0xd3413082e5049a) (w 0x147457881ad0056 0x1ef2015c39d06fe 0x3254008826183f6 0xf5c10989b30322)) (q (w 0xae23d8af10056 0x84c5cc80910365 0x5044d9409188f6 0x18c2172cb990366) (w 0x9341b1819501ee 0x132c06982e104e2 0x9c60cb847b0282 0x2b3c4198c2f1005))))) (q (q (q (q (w 0x9c40d98083158a 0x65c048839d05ca 0x11ec0888af10056 0x11a2015c053035a) (w 0x16d4305876f0232 0x32bc0ca80db04fa 0x11f423d839d0946 0x2422048c049035a)) (q (w 0x3054138c92302fa 0x166c11881f30122 0x7640d9823f0106 0x65c0d6847b08fa) (w 0x12ec43d82768123 0x22543a3823f07fa 0x201c4028ca904fe 0x12423d8c1503ce))) (q (q (w 0x8c40f98a5f035a 0xadc38942e58106 0xd3613e85b10b8a 0x1c2c4b484710e31) (w 0x374164834d047e 0x1b460780db183e 0x8646578195001a 0x7cc172839d0946)) (q (w 0x20c2cd823106ae 0x34c0cb820d08fa 0x11ec0d6803b0122 0xdd446c888281bb) (w 0x4fc02a817302e2 0x200a1a6c47b0432 0xd5c31f8805037e 0x45a1bfc1fb0456)))) (q (q (q (w 0x132407983cf007e 0x215c10a8aa50022 0xd3410a837f07d6 0xec04880d301ba) (w 0x6b4029851d032e 0x185a048c47b0056 0xfcc5d680f101d2 0xd541c385f10c4e)) (q (w 0xaf43fc85c90b8e 0x13da06ec23f0766 0x3a60ca8117010e 0x3a407980f70021) (w 0x48c21181c101a6 0x1ce438686f501ba 0x11f436f87370eba 0x11ec10a820d0092))) (q (q (w 0x32a43f1833e869b 0x3dc2e680110622 0x11ec10a847d01e6 0xc406685cc86ab) (w 0x3a60ca80e90456 0x177c308812f01b9 0x209440385dd0ffa 0x22b44c186b2876b)) (q (w 0x13dc08e83f5066a 0x3c462643cf825e 0xd4c1c383f31432 0x18142f585f70852) (w 0x1a6c5ee812d0396 0xf3c38787050daa 0x3c1aa834d0766 0x7041da80cd013e)))))) (q (q (q (q (q (w 0x11ec28e820d042a 0x11f4015804900a6 0xfd45688766813f 0x172430584890f96) (w 0x8fc1cc82cd056e 0x1c8438586650d4a 0x8340d6847d013e 0xac28e834d0122)) (q (w 0x1a6204fc1c100a6 0x27c5a786e9025e 0x14c28e802b02f6 0x280401f409f8382) (w 0x1a41fa8983023a 0x1a61d9844701fe 0x1a5c34f80dd0d31 0x1fdc0e5406980d2))) (q (q (w 0xecc0348bdd0856 0x70423d804908fa 0x4741fa848880d3 0xaf42e484f70c16) (w 0x1c2c332823f0732 0xd3404f80690de6 0xed4066809106aa 0x147410682150382)) (q (w 0x11f4015804900a6 0xd5410a80e900d3 0x246015804900a6 0x48c1fa82f30579) (w 0x21c07b81950236 0x11f40488762813f 0x27c35780f1820e 0x8fc39a820d01a6)))) (q (q (q (w 0x1474379802b0e16 0x6b4624810700a6 0x11f43ae86650732 0x2c443b409f88f6) (w 0xd5441183b501d2 0x8343b18215013e 0xac02480530a3a 0x9c204fc47d020e)) (q (w 0x166c5cc800b06ae 0x1bcc015876305ca 0x11f408380530a3a 0x21da005c083038e) (w 0x21c0c98aa3019a 0x2c39a809f045e 0x27e23e810700a6 0x61c117859301e1))) (q (q (w 0x2e005809f0316 0xe74025820110f1 0x6b423e805d00d2 0x65c01580530a3a) (w 0x12e08385930382 0x1bec43c85151549 0x14740348ad1073a 0x61c01581ad00a6)) (q (w 0x12c08385930312 0x1bd421180dc8097 0x1a636f87370e1a 0xaec11f82cd0dd5) (w 0x101c2ff8567057a 0x12c117409f825e 0x20b42a7404b8316 0x1f3400840e98076))))) (q (q (q (q (w 0x11d401f40f190ae 0x34c57c817102e6 0xfc57c412d80aa 0x11f409680110636) (w 0x3cc025810700a6 0xfe23d80f7031e 0x17450b823f1219 0x854356412d87ea)) (q (w 0xecc034809f0c22 0x105c3b74171841a 0xb24283883a82e7 0x171431282b708da) (w 0x83411f827d0b62 0x3a41c780e68397 0xdf40e586ef0dea 0x11f40968171007e))) (q (q (w 0x36c0058049035a 0x147401580b70312 0x3c40f9810700a6 0x11ec079819301ee) (w 0x201c10a8712807f 0xac07980f7007e 0xa44c9403f820e 0xdf429e804b023e)) (q (w 0x201a014c10700a6 0x2c40ae8a3b187a 0x23dc08d812300be 0x83423e81c70106) (w 0x9fc0668010816f 0x46c08f8b211326 0x164c08380530096 0x22540cd40cd807e)))) (q (q (q (w 0x171c00888070b66 0x17c058815d1476 0x20c47b80b70236 0xa42c980cd038e) (w 0x147401581ad08fa 0xa601f810700a6 0x201c2ee85df01b9 0xc2434b80dc8163)) (q (w 0x2de1d987f9013e 0x2dc0ec8bdd11e5 0x17c058813d00d2 0x2de10683b30246) (w 0x8ac08b8993096d 0x7041ab80cb0106 0x7645ee89e8819b 0x20c47b40e98e1a))) (q (q (w 0x27c04886ac81e3 0x8341d980e900d2 0xfd402e80b701e2 0x1474024800b0052) (w 0x6b4083802b00a6 0x1a623d803f08fa 0x1a459080cd0b99 0x12c0ca822b0062)) (q (w 0x11f445e80b701e2 0x2c0158049035a 0xa402e83f5007e 0x41c029847b0a3a) (w 0x21c647400b8b26 0xae005822e8053 0x107465483770649 0x12e1f18863007f)))))))) (q (q (q (q (q (w 0x21dc02584f7023d 0xac041818b0326 0x41c029800b0052 0x225c4cc400b88f6) (w 0x1a9411f80e3059a 0x1bcc390868701d6 0x1a645848ada8053 0xa41d980ff0cea)) (q (w 0xb3411e85f28053 0x1bd427886a70846 0x8460c80290e46 0x249c25f866e8053) (w 0xe64317402b8042 0xa438686e90cb6 0xa60108c190056 0x12e5848ab913fd))) (q (q (w 0x1c8407585170ec5 0x12242cf860f0e6a 0x29ca025c0e30096 0x22b438086fb0426) (w 0x12e60c804b169e 0x1dbc14785170be5 0x1c8c39c86f509e2 0x12c034c0211832)) (q (w 0xa4088802b0042 0x2c0d6847d02f6 0x305c333402988f6 0x97407e82888097) (w 0x215c0fc8bf915d6 0xa6014809183f2 0x8c4109839d0061 0xbb40314031845a)))) (q (q (q (w 0x1a1c45686930d1a 0x5bc37d409f8042 0x167c2c787011956 0x183c2eb83b3115a) (w 0xe6424486050bd6 0x4140718414816f 0x181411380210de6 0x122405b86090f46)) (q (w 0x2de01082270732 0x19cc2f7843f1835 0x19741d988ad01c6 0x2dc33286710cb2) (w 0x27641138021013e 0x2c60c847d0056 0x6b4048802908f6 0x1a42db82588053))) (q (q (w 0x1c8c14784f10be6 0x1a634480210dea 0x2c23e80290056 0xa6048847b035a) (w 0x1d8c5b48cb70e15 0x167c632873501d6 0x183c2db85d701c6 0xae24486050bd6)) (q (w 0xac029868307c1 0x11f4010805d00d2 0x27541fa81ad1832 0x11ec00580290842) (w 0x23741d5803e8053 0x244014402b90c6 0x28ec05887fc8053 0x2c840918141027a))))) (q (q (q (q (w 0x8423e81c3032a 0x14e041822f041a 0x17c4305848509e1 0x27e074870a80d3) (w 0x12244328a890231 0x17c4305806909e2 0x89c04f8a830b6a 0x1a602d8021124e)) (q (w 0x139410783df1151 0x277c1f084bf02fa 0x166c117837711ba 0x1a422d809e8163) (w 0x8423e817b124e 0x16c041823103e6 0xa452f805308f6 0x2c2034c1ad0016))) (q (q (w 0x158c396409f9952 0x2dac164886505ea 0x89c02d824d15ea 0x1ff40718ab88163) (w 0x175c0588611104a 0xdc25d82fb03fa 0x2234561839d030e 0x89c034811110ba)) (q (w 0x166c020809f124e 0x8c40f9805300b6 0x6b423e847b14be 0xa404180210016) (w 0x1cc18f87d28083 0x297c11880951586 0x2a2c0c480290106 0x176a029c00b0082)))) (q (q (q (w 0x864118822f0b36 0x40c04a806f0c3a 0x2a2c0298a5f045e 0x11f404180410312) (w 0x1dca014c0290016 0x244014404183de 0x16e1eb8b4a80a7 0x1a642888a50e59)) (q (w 0x452039c8dd0f15 0x3c080409198a6 0x4dc2fc40958012 0x74463d409f8f36) (w 0x2de5ff87928163 0x1a603488510e05 0x2042066c79d0e55 0x27c38c40e9851e))) (q (q (w 0xbac38b40eb8ed2 0x1e2c0b9853081fb 0x21fa080c6090f46 0x714458410381c6) (w 0x4462838370820b 0x160c08fc91d0461 0xb0c16481150b9e 0x24945c6823b03e6)) (q (w 0xefc3318174825b 0x1494620415d828a 0xc2c1868a4e82df 0x1c6c52b868082e3) (w 0xe320bec1ab034a 0x1e41cc87d70b12 0xc4c309060e 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14499438098204019736582),(2,86871620378763),(3,9335061429120203382817),(5,127004264570995),(10,239478555724302879372056982676053456799775627191435274),(13,2535548817783202240660741470543901),(16,1491030),(19,1843409),(20,127005808124019),(21,1121523315842424976),(24,127006143725683),(25,129205166858375),(26,1040455771018903687),(27,127558852821192),(28,9740205157030922625030),(29,12214255649),(30,134154512982130),(31,1040454673789255880),(32,9298276029017134923869),(33,139102986150002),(34,136904970133618),(36,1523798),(37,8264825971336050040848),(38,94904366458811548715851816),(39,704545),(41,15503450227),(43,10604134430),(45,15772123323),(46,14564114486),(48,235310924914719),(49,16980467900),(50,1058466319492587659),(52,1135012671697158205),(53,16443596987),(56,1058466321975959722),(57,128658364301432),(61,581898014015761143377825095703),(62,986374640325763211),(64,1117021912754675832),(68,2072801),(69,136351992373368),(72,299610809352780439751368302624),(74,107212988154007),(75,4219221575121203500561090022088818),(77,8523409193479026483345),(78,123707273224246),(79,27506087995559712257204246),(80,1581235),(81,960738188240665845361017094161),(83,16980467773),(84,71032915320541448114495633),(85,71032915311538097150435473),(86,2028471242300489109506482273075206),(87,1581239),(88,66496713050082214595928203),(90,129208119910464),(91,1135043460572610649),(93,124255217016946),(95,116010826260627),(97,86744670718361996831703062),(98,16616891588724640494861850376637980693),(102,5801383230797404846343258486087702),(103,8264852999535111446558),(104,12886401088),(106,1499200),(108,1058470719216566326),(110,2332702435803663850542497152647194),(114,9150296712869919252510),(115,515041695148634756724001218702),(116,309519768837001461512527880214),(117,5111707018196975146580953457221654),(120,716157013416132753),(126,856729468851422489244722987090),(127,29319808829438023770046493),(128,106696854220017049692463160),(129,11437526309087280939033),(130,12953313437),(133,2535600816705977789725482202652727),(136,115460667252850),(137,544759209186050273497125691537),(138,11806461178467179749408),(140,1053962170041901149),(143,10552285255532454084639),(144,777461104978151796384394043441),(150,51511378028583478253358502514576850975),(161,1022419930287661190),(163,873801143523885190),(164,1540340479806816278),(167,842260551895662620),(168,138555176910972),(171,136904298406002),(172,10589489547030414426144),(173,3383607),(174,66499000473371151367823474),(175,29319698144460634224582678),(176,8634089641975949262962),(180,1013415479879106674),(182,12953264273),(183,6899793938074766155806),(184,1666400589724934211),(185,1117021365481447511),(187,708156714351824009264122552334),(188,138555176222801),(190,707118472307679263),(191,477879613958434222971333853206),(196,3578970121713337180177),(198,85222285762590),(217,1008911880117420065),(218,106394770293986006678601757),(220,711652313672458273),(221,3579060199203509887001),(230,37783396492984790827851801),(239,12618117929805699014681),(243,1058452575731466374),(244,9150296712868308394014),(246,203417369329699),(248,1819509227992186914),(250,161630893957126),(254,15939103901042480971832),(256,136904701657305),(259,284752808613717738307371589654),(260,472917546581196834),(263,16980345017),(267,1058448728715944075),(269,86744006622064543264923670),(270,12618117929804692135951),(271,1414190210337841178),(272,8671010166015588909170),(273,129208119517298),(275,1116998272919207993),(276,8671010152822053322866),(284,842266599142613106),(289,100615582826610),(290,8486511180832601014303),(292,824242854582894678),(293,12282388594),(295,12550824050),(296,12013690994),(297,842273747041968275),(298,102816619585650),(299,1017933924591100018),(301,864778000343646241),(304,1058472918575595655),(307,1121523865799319667),(314,16980123808),(319,1900739),(320,8043618172539943247899),(323,101167351849095),(326,11806208971389213605905),(332,11806461178465904492561),(335,1121523315909263513),(338,819734300642762767),(339,8264852999535111446559),(348,27808651527870649867649046),(351,3579082699059637698577),(354,846825948315508283489259511896),(355,309521584070549423609117614102),(363,123617277192009961460531234),(367,16980123835),(384,11437814539463432650783),(395,1008911879848075288),(396,14794739153262386675778),(404,16443170982),(405,2028456387322249135360833805762570),(406,129758144553130),(407,13423403142),(410,14832836802),(413,436899743470403601),(415,5111781306087595831887849329680471),(417,11584848044703789326362),(418,139103993274569),(419,8117414171977224265882),(420,16712114290),(421,1121530462198112440),(423,864778000343646272),(424,16980549746),(427,716158662683549838),(428,1062978719373934731),(429,134155586650226),(430,7890565457472423925014783756255249),(432,16711999714),(433,8265006123571307733025),(434,11437274089915626496022),(435,86447346525261846580297759),(436,859166961513258265664530341919),(438,1062978719844090065),(439,8302025737250526142609),(440,134154512908402),(441,129207784546445),(442,1810637),(443,16711999693),(445,1044962120566235281),(446,9187451427392610050193),(447,314458129313475187757675505992000907329569),(452,129208120270962),(456,1585320401255899168),(462,15705333875),(463,15201053931985456078873),(464,116562259886225),(465,139104933027954),(466,120410819158130),(468,117112149532786),(472,1098999817731268722),(476,1017933374499733618),(477,139104597401693),(478,1121496924475826326),(479,120410684416114),(481,134704335839346),(482,15436898419),(483,16711999681),(484,15168135282),(485,842273746773524594),(486,9335174020762504200344),(488,6490985159134950370192605347315744),(489,106115221414041),(490,74959267574359262509932577),(491,15772180667),(494,11806974655895244832800),(496,1121523313828888728),(508,122408203798455938494070850),(512,1099002568523808882),(514,1058472917166243954),(516,16980476089),(517,129208119943351),(518,100066162573335),(519,9187537022178238865602),(520,1013429226861772953),(522,1022573837773095336522956595222),(529,8265123215508995792923),(531,15503646735),(534,136903292018802),(536,134155587002482),(538,86747548518508491603918870),(552,123314123386407213708361757),(554,102816619372694),(556,1058472916428152946),(559,3189142692455342283396361881810283811928391690),(560,16980336845),(561,995415927595483293),(563,299616249518986732075724759071),(565,916113412467674390415538610231),(566,13651113095329869389874),(567,14020088496555383291949),(569,1139532215182966941),(581,15503646870),(582,1139539913911894204),(583,129208120131698),(584,65288156192370657376477319),(585,1058473471284658290),(586,129207784652987),(587,124259109585010),(590,2900067),(591,136903694671986),(592,15705358563),(594,124259378307186),(596,12765556771658043711519),(597,490934143778357282),(600,136904365793394),(602,15503999159),(606,559615093345517799776568885302),(608,37783175050993862403883095),(610,16712007869),(616,10552591539346287894554),(617,124257230536818),(620,8265019652512937033761),(621,15503646784),(627,9297807598024261525520),(628,203424281813093),(632,6937138747478536632515552084680759),(633,708177871660773688811612012558),(635,9664798854),(638,842274297670066290),(639,1597554),(640,136903292051570),(641,1032495794575179479632694444058),(642,1058472919582457970),(646,12618117935304398225478),(647,307044495029306091031447011394),(648,138553699827826),(649,15168151666),(651,130874890816799388060811296),(653,58639839069354975934070898),(660,123314123386405015691821122),(665,1121515067424571552),(666,15201053931985523187737),(667,103366643630194),(671,8301904116418267545624),(672,14020088512500852424796),(674,14020088509750865256508),(677,8043645194136902647841),(681,1139531665427153084),(682,14351864145614343323654),(683,13651153631026661179442),(684,11806208973589243486237),(685,14315123807345938333762),(686,14942159955973048975366),(687,15089733908562725388294),(688,1842027226129039394),(690,3514655),(691,3547451),(693,3285257),(694,127005875183766),(697,3350805),(699,3514649),(700,3547417),(701,842273747041992818),(702,3416349),(704,3547421),(705,3383583),(709,9150593972441799458873),(710,3547423),(712,16376160370),(713,15503450247),(714,1139547610493419634),(715,213857696276486),(716,136903694753906),(717,15503794321),(720,9150296712871999447073),(721,12282085511),(722,7708108006276379231926934898696224),(723,12685074598),(724,129205166907546),(726,1035914785914888225),(727,2892087),(729,3449143),(731,3547447),(733,297135834935421602510680637464),(736,3350841),(737,136904701575321),(738,3416379),(741,931007081019835655304376189044),(742,124804368777350),(747,3547457),(748,14942313105852063088706),(751,80273610948675),(754,871613154393549479221185921039),(756,1540279456910983183),(757,3383639),(759,284755528881373903497283764246),(760,3514711),(762,711649014735487006),(763,3383643),(766,3514715),(768,309512515282083774287235506198),(769,126453636219014),(773,3514721),(774,1008889883777048600),(776,702641815480746012),(780,6973621448971180490896),(781,13023797680638599102495),(784,6899911046515599270002),(786,3416435),(790,299616249482075199291347124249),(792,128652659474566),(794,37783396497499936803749944),(795,12550873242),(796,287236849089221411937397956634),(797,933474495296642634549762899982),(799,657604719695413264),(800,26296350451642499535708185),(802,3416445),(803,436897544447148049),(804,15436529834),(807,3383667),(816,846779546565034098),(817,14094409842),(828,458075596825053846703043764246),(839,1058472919313989746),(855,873785749421645958),(870,309514329630111447007919161370),(876,3579060201952221806617),(877,29319845722928919699783711),(882,117269494288334069109948482),(888,1540278906819624975),(894,846825948315481241548315213846),(911,6899906522572792053874),(916,134698496884850),(926,842273745968218226),(929,284755831075917288663582760974),(934,5801393134317497642352485331558432),(936,1017933375104016498),(939,1013415481824919616),(940,139102986444914),(946,136904970092658),(952,1017933374835277938),(957,29319698072384898177646614),(961,8670956105778502656114),(964,824250001945419890),(967,136903694426226),(970,9298276029012705771609),(971,2629919),(972,19647258430245742634549270),(973,10551947470165694996502),(975,19647110820264355939139598),(977,3449209),(978,10551929467863356932127),(980,26599578134303431016497166),(981,36574286124867380446691360),(982,36574286124865180886564896),(983,15772115098),(984,106390084357094681826557981),(985,37782326473739374294351901),(986,3088695),(987,119861331779730),(988,767577836237504231018743455772),(989,309521584070549424160954171448),(990,129205166981262),(991,106664910069898),(992,37783396492986989851140125),(993,1058439931279917086),(994,15771885707),(996,1008911880251637793),(1000,136355079839911),(1002,188022327369750),(1004,2629947),(1005,1896063827473735702),(1006,12282175623),(1007,127244054745456930695086105),(1011,37782916796570231252451357),(1012,1139513522008596634),(1013,1008889885924794401),(1014,80273610948694),(1015,13023964301730452537376),(1016,1035951069798801495),(1021,2580767),(1023,37783211917454912755327005),(1024,1134987379708313724),(1025,864771402066083904),(1026,1008886590141939808),(1027,837749804301860922),(1028,247613398103517356856353030178),(1031,36574286156372784414244886),(1032,309519768837001462063827255318),(1033,1121523864255873177),(1034,284752808613717738307371589657),(1036,3449175),(1038,26599578080260235488083990),(1040,36572035410387666330664985),(1041,65893320078456071998611591),(1042,819735405792378934),(1044,127005875388566),(1045,1139532216458084546),(1046,1117015865104736310),(1048,29319845722916825407553568),(1050,15772115110),(1052,18136064199188363872485390),(1055,3416411),(1056,309521583664748077784295014425),(1059,12765664863547799822362),(1061,26599578080260235488075790),(1063,127005875323022),(1066,1135035759427330109),(1067,15503745190),(1068,136904835317790),(1071,16644931814),(1072,1035930179481075739),(1073,1777865),(1074,1135030266030686301),(1076,2535600816706162261670368614023197),(1077,571983612040409045366091284506),(1079,8043645194137707954209),(1080,26296202859679909463449626),(1081,36574286205931623916429337),(1082,9298275992726473170974),(1086,4464580488031405129753),(1088,129207784136843),(1089,129757406134416),(1093,127008761241735),(1094,15772115086),(1096,119861331779739),(1097,9150449851754554531870),(1100,16980476124),(1101,11585073225236054728730),(1103,16980467920),(1108,16712007896),(1109,13872496542762007986201),(1110,4612203985716957085783),(1112,1581216),(1116,138551015858300),(1117,1585320401054203919),(1122,10551929440923711389721),(1124,12282175635),(1127,16712024297),(1129,85767947010076),(1130,16926990841650492131688462),(1134,16711999696),(1135,29319698144468883111936022),(1136,860241),(1139,29319698112917294823981078),(1140,29319698112917294823981070),(1142,10551803340134145040406),(1143,11806208973589243494429),(1144,12765709902292852490266),(1145,29319845736440270149648410),(1146,1359887),(1148,16926990841650492131721238),(1149,26599578080272879938953242),(1153,4612122915974116999197),(1154,1121530462130856089),(1155,869294794177167376),(1157,702630267856855070),(1159,3579082731495297900570),(1160,436896997509955606),(1161,10551929453568162258970),(1162,16980345011),(1163,129207783481387),(1164,136905574113496),(1168,36574286156395326617550880),(1169,15772262545),(1170,11437373169657520209951),(1171,136354475475033),(1172,12953518141),(1173,871585959133831136440144814112),(1174,846816880043695580120248672326),(1176,136905037242576),(1177,1288047087694594065),(1181,1288047087694561297),(1182,1292599620488855608),(1185,15237447501882203758617),(1188,139103993348314),(1190,1022417731398590602),(1193,10589367913558135283737),(1194,12953297041),(1195,12618009843414642122777),(1201,1581089),(1202,309521584070549423607439925273),(1204,9150449853955188408377),(1205,1139544860908806301),(1207,106664037671058),(1209,1292596872448065618),(1210,104584701379487791386869786),(1213,309521584107429388863228280864),(1214,14020088512500852293692),(1216,12765709898993713274909),(1217,16980467932),(1218,3039579),(1219,136904835514422),(1220,37783212025555599678210098),(1223,1933393),(1226,104576695600647841765384221),(1229,136904835809370),(1231,139104932315166),(1236,9187577550176569983128),(1237,129207784661197),(1238,37783211944482009621430304),(1241,12550750362),(1242,29319845686869884500394006),(1243,11409694859),(1244,15503851721),(1246,37782289539703984942719001),(1253,139104597278925),(1254,12282282134),(1256,127558852821209),(1257,1121515617918664857),(1258,16711999569),(1259,136902150979737),(1260,16711999704),(1261,9150449837458353037343),(1262,27506309415048039130251290),(1263,16712040679),(1265,11806479192865622130720),(1266,11806479192865622065184),(1267,139104597278907),(1270,103366643867802),(1271,102816619405466),(1272,1058470171877130378),(1278,1116992773347090489),(1282,10551929453568162258958),(1283,86441553801713007995387935),(1289,12987052816778589241376),(1290,1670883296013762582),(1291,12618090910408166268950),(1293,309521584070535900715876286496),(1296,27808651550416138681237526),(1297,1008911880251703329),(1299,139104932823228),(1305,65287861012938631364616327),(1306,8117288054694178029595),(1308,116009685147786),(1310,139104932790425),(1311,129205167079578),(1314,14020088505352482938909),(1317,123615100291544634567647238),(1318,1013431425616593053),(1323,12953297049),(1325,9298167905236373741599),(1326,15772287181),(1327,15503335559),(1331,1116992773347287094),(1334,1008893188419747873),(1335,15101075609),(1336,571996609764109550677930729494),(1338,873796744135131270),(1339,127005942538390),(1340,8043645190835213647905),(1341,11806208973588706598929),(1342,12654858277971051143182),(1351,12617969311018801094687),(1352,1121502422637977753),(1353,12987070831177165439005),(1354,103366643662878),(1355,26296202859679909463449614),(1356,66499000725603519577538694),(1357,100617260572807),(1360,16913350888),(1362,127008760971398),(1364,12550873258),(1366,121510666330258),(1367,206716307021912),(1369,127558450053314),(1370,101717107851414),(1371,8264979100320718872634),(1372,284755528844466903997535723542),(1373,1062978719844090060),(1374,1585320401054203921),(1375,1135026963334570077),(1378,6899802946929194852494),(1379,1058470171877269642),(1380,129207784521915),(1381,8671019180364488376514),(1383,15503999111),(1385,981884780364947479),(1387,134703195054263),(1390,15503990985),(1392,139104597401788),(1396,981901281160921287),(1397,1360011),(1407,74961998034774437586477204),(1408,123159866613912),(1409,16980582593),(1410,12987052816778924843040),(1411,1134986279256858705),(1412,702640713217220636),(1413,15704998054),(1414,138555177099448),(1425,12802603403636021887036),(1428,9335043381186522202265),(1429,12617964804669589348383),(1430,136904768413846),(1431,1585320401322639375),(1441,9150566931049000927325),(1444,9150404784419448447030),(1446,123615100178952994481725446),(1450,1116971880478400527),(1451,102816283967549),(1453,35063091916325800731099158),(1455,711637466842644509),(1456,127005942538418),(1457,986394983572783259),(1459,127004197142558),(1460,11437499272096421175318),(1463,9150593972440189042721),(1464,3039519),(1465,6936782004019558301836),(1466,120409074057355),(1472,128655344066695),(1475,837756402310529047),(1476,86446460892362132850679830),(1481,11806208974138932191257),(1483,12953313433),(1484,11409809553),(1485,1135033556444880987),(1486,11806461196059701379097),(1487,123315045737123898500644930),(1488,129207784661131),(1490,15772434571),(1492,136905574113464),(1494,111829881506892948957519927),(1495,1008911880251736097),(1496,1121530462734844057),(1502,10551974491763392094230),(1503,86446682442476294964969504),(1505,26297162157928485549760526),(1513,9298275991627162722397),(1515,1008893188151312417),(1517,284753715345052498618726211606),(1519,1053948428026060816),(1520,96718677800160054364004384),(1521,86446239585456102966550550),(1522,9297861653862831333457),(1523,10551929455767118389273),(1525,1116994972370542650),(1526,8043618171438351753274),(1528,22951780374),(1529,128653061988441),(1530,1035947771532107803),(1531,806231204919697542),(1532,15503655095),(1533,864778000343892001),(1536,12987070831177367224352),(1537,9150233644879191466009),(1539,1035947769452044381),(1540,1134993977180651535),(1541,11584825526706189361181),(1542,1035951070201970721),(1543,8117283551094550700171),(1544,1117015865373171770),(1545,1058472371504677046),(1546,15771771019),(1548,1008911879848984609),(1551,56825306493165181198278796),(1553,1035933478015475745),(1560,11437814554856864014358),(1562,36574286124867380379582496),(1567,702640708787601423),(1570,37783396411922745173434393),(1571,1053965470993203233),(1573,1053965467771215905),(1575,864778000343957537),(1576,9298023790048297885727),(1578,1053965470993154081),(1579,571996609764109550677863374870),(1585,13651613032275862511698),(1593,1392655),(1594,1292580927314640918),(1599,10551803340134145040398),(1600,1932097572362125344),(1601,136904701304998),(1605,15089887039198071160866),(1608,127008761233591),(1609,113643639274792352479641625),(1610,123157852938387),(1612,1044958269993123911),(1613,284752505349182113926925770781),(1615,12765664862997775466522),(1624,792349332072929274772731658272),(1626,1121530462130888874),(1627,96722736412686113875361824),(1628,10551929459065653248025),(1629,708148856186404516949664170001),(1630,1053928079074238523),(1632,129205636964539),(1634,12953542816)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2088310 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a040c489550cbd 0xb8402d418994ae 0x173c2f58bf08317 0x1d220c9c0df1726) (w 0x64c16482cf00c6 0x1c6c39f818b0e0a 0x2f0c397418b8312 0x5d20c9c30b060e)) (q (w 0x1b320bac463028a 0x5d4399419b826e 0x166c2ef819b0196 0x83410a81fb03a2) (w 0x1e463982310cbe 0xc14184819300ea 0x1a040c4871b02fa 0x1cfc03187490316))) (q (q (w 0x62c02d87048317 0x2c343a2418b8e7e 0x175c1768265022a 0x1cbc07787d50be6) (w 0x62438d818b0592 0x1c120bec73702fa 0x17cc2c688ed111a 0x3bc5e187d500ea)) (q (w 0x67c397830b060e 0x1cdc39f817d0d3e 0x4dc2d4870482fb 0x20fc34f842f0246) (w 0x1f5451085ed089a 0x1d24397873301de 0xc1c0be808908f2 0x5f639f830b0612)))) (q (q (q (w 0x16a053c0a70229 0xc24254405b85b6 0xe241e441898616 0x1d220c9c73f0317) (w 0x10a421f84450086 0x17b4097883f0d3e 0x1d141fe83ed13ba 0xc2c18483070eca)) (q (w 0x11ec23e87370e66 0xe240c987050e5e 0x14c0be86bd0e7e 0x4be39d817d0d7a) (w 0x5f618583070a19 0xe245fc824b09a5 0x4bc376873f0327 0x67e25284008337))) (q (q (w 0x1cea0cdc19b0e75 0x29da0d6c19b00a6 0x1d1434081c38552 0xfb40be80db07fe) (w 0xc2c183872f17e2 0x302a0bec12f0dda 0x17c40be41c5859a 0xc3411d84fb0c52)) (q (w 0x1cec39b819b0616 0x163447a81828397 0x7642f9817c83b3 0x6ac0e5882901b6) (w 0x2bc38d81ad0d7a 0x4bc37681f90e6e 0x20d439f417d8e76 0x1cec09786ed03f2))))) (q (q (q (q (w 0x6244c28170825f 0x22435e87330e92 0x66c0be805308f2 0x1d1439d812f0e0a) (w 0x5c601388dc825f 0x4be39d812f02fa 0x5f63ba82df0e45 0xee20c4c1fb0d1d)) (q (w 0x66e27f83890452 0x66c12884971595 0x124c1c4802709fe 0x2ba424741898312) (w 0x222c197419b8312 0x6b61c483210312 0xd04559419b8336 0x66c0d68189061e))) (q (q (w 0x17c02a8c1e8313 0x17e170853680ab 0xc920cdc3a109d9 0x83432441ad8a42) (w 0x2bc09482d51072 0x1c4206fc0df078e 0x1aac03c80df00b6 0x1b2437c866b0d16)) (q (w 0xf1c58180af0f0e 0x76c0f081e3039e 0x1edc1d4832481bf 0x1314331853b0986) (w 0x1b0a0e5c34904ca 0x29e40d1875d08f6 0x1aea0e7c7210d0e 0x6e433f865d0342)))) (q (q (q (w 0x6e62d687248343 0x420f0c00f09b1 0x84c04381910472 0x143a0f1c3d7111a) (w 0x7be09784430882 0x12142448531066e 0x1dfc3ba87950b96 0x23ba11cc527020e)) (q (w 0xb2c40441af835e 0x182c14682b70722 0x18ac31485d70ace 0x141c33584f9037e) (w 0xabc11f853b06fa 0x27c4563820d0e22 0x1b843c087850f8a 0xecc392868b0eee))) (q (q (w 0x8423e8053078a 0xfec1fe83f5025e 0x1be401083f707fe 0x704495423d80a6) (w 0xf54078811b0c16 0x151405e80b90c96 0xf0c13782cf0772 0x141c13483510e52)) (q (w 0x8a41ad40bd88fa 0x3044111848f017a 0x11f41fa8389092a 0xff4348874708f6) (w 0x1cac3c5802107fe 0x8f401083fd0f0a 0x233c2ca8aa0817b 0x92e11e80bd07ea)))))) (q (q (q (q (q (w 0x92c022878f0d15 0xfd41ff823d017a 0x1143b640bd8042 0x8f623d876f08f6) (w 0x5ca125c50706b5 0xdcc04c424d88f6 0x71c23e836d1576 0xe243b641c78106)) (q (w 0x11ec49381c704a3 0xc941d481e6838f 0x88c247859b09be 0x71c23d87390eda) (w 0x10020e3c021049a 0xea4059811d04d2 0x8544028a3909ee 0x88c202848f045e))) (q (q (w 0x71c49383f50eda 0x8423d824d08fa 0x8ac202876c8167 0x11ec043808513e2) (w 0x8412680b308fa 0x2f411e824d04a2 0x1db2042c02108f6 0x2f4042808780a6)) (q (w 0x14c3b0408588f6 0x1d9c343878f08fa 0x2143ae83fd07fe 0xfd423e847b0042) (w 0x2ce170851a810b 0xb64356814109a1 0x181c22281230a06 0x2d8205ec60f0b1a)))) (q (q (q (w 0x198416482f50516 0x183c2eb8255017a 0x2f624084db0fd6 0x1c4c4f1828b17f1) (w 0x120426d87eb017a 0x249a05ec60f0bae 0x2f4243848513aa 0x111424084db0fd6)) (q (w 0x71e3f88752817b 0x1b84364801b0d55 0x4bc3b687870eee 0xa2c015853c847b) (w 0x1db41e384bf1962 0x4a449985830b9e 0x11f436286a70e1a 0x144a126c4790cce))) (q (q (w 0xbf421a82518712 0x2fe437a83d101de 0x1a9c38681290092 0x160c2e7847d0d8a) (w 0x96623c876f0eda 0x11e414582ab1961 0x24cc2c185cf04b2 0x1b14353870d0252)) (q (w 0x199c126847908fa 0x93623c847d14da 0x1e1443083fd11d1 0x11e44c1817284b3) (w 0x191c21f8bd304df 0x1ac433881290676 0x11f402487170d9e 0x21d44904271849a))))) (q (q (q (q (w 0x13ac44184bb08c2 0x1b42144c47908fa 0xa2426b84dd0fce 0x1ae434a86cb00ae) (w 0xff423c847d14da 0x1a62146c24d0092 0x15b437442b78ada 0x96406d82b718fe)) (q (w 0x12423e80791276 0x36c166886a84b3 0x2ef409482b789b6 0x196c329866b0cb2) (w 0x1634146861b04b2 0x11f453684890c1e 0x9c412683fd08f2 0xadc32c42598092))) (q (q (w 0xe0433588fb103a 0xe6432d86550252 0xff412c828d9612 0x11f4536804904e2) (w 0x242a12cc24d08f2 0x9c66048457187e 0x1aaa15bc5c30f0d 0xfd415b84570b86)) (q (w 0x122216acbe50912 0x12451e83f5051a 0xa3623c847d14da 0x29b416a8259049a) (w 0x93412c847908fa 0x135c498866a85ab 0x196c51e81b5148a 0xfd41c78b090732)))) (q (q (q (w 0x193416a8485090e 0x93423c847d14da 0xef415241b584b2 0x31fc11d891301b6) (w 0x19a400d8129177a 0x2c1c32d86550cae 0xb560978b090732 0x604099845f0911)) (q (w 0x114c354869b0d2e 0x9c427984571216 0x29b402482d5090e 0x964126847908fa) (w 0xa3409781b50b1a 0x7120c0c259049a 0x2bc1de865d0476 0x31fc48980db054a))) (q (q (w 0x19543298129177a 0x70c43041b58cb6 0x281463f80db0dd2 0x9c603c89331276) (w 0x11f442c802b1151 0x6d413886c908f2 0x604307858d0ace 0x11e4536824d04b2)) (q (w 0x1a62015c47d0092 0x281443080db0386 0x234c03c89331276 0x16342b381b50056) (w 0x93412c81810c1e 0x11f45368049084a 0x32ec469402b88f2 0x24ec63f8b868303))))))) (q (q (q (q (q (q (w 0xa2c1f041b580f2 0x93635f88ef0387 0x2efc12688b10d75 0xffc244860f0bae) (w 0x1b1435c86770732 0x1242128181036a 0x11e401581e514da 0xffc24441e588fa)) (q (w 0x1b1433b8399049b 0xf1c0e18cb084b3 0x12412687390eda 0x8dc06281628387) (w 0xb3453d808d046a 0x160c2e785850afa 0xf1c3b6408d825e 0x1c34094808d0e46))) (q (q (w 0xe5c1c986df0ed6 0x18142e781c30732 0x147c349408d8b06 0xfd40e384571232) (w 0x1a241cc8489090e 0x160c3028259011a 0x124536802b03ca 0x19d2046c47d08f2)) (q (w 0x2343538b09049a 0x1240f285830c0a 0xac23c847d14da 0x1c8c14d8cb0811b) (w 0x8fc08888aa818b 0x1bd441082950476 0x173c1d680c5015e 0x4a42c187a90c76)))) (q (q (q (w 0x1a9c5c4877300f2 0x234493824d0e1a 0x29b4015825901c2 0x316024847d08f2) (w 0x4a4088c3811039 0x124070870d0d4e 0x12412c80c50732 0x234493847d14da)) (q (w 0xa22062c4790056 0x1b3c365805709ba 0x11e423e86c50732 0x70e22b886882c7) (w 0x15c0e181630da1 0x11f436784790d8a 0x16340c081b50d72 0x29b402484250c1e))) (q (q (w 0xac046892708fa 0x2af4344416388f2 0x2344938163018a 0xac23c847d14da) (w 0x239c0888048811b 0x1954329812901c2 0x199c02586510cb6 0x11f4536802b011a)) (q (w 0x322a025c04908f2 0x156432082f7052e 0x1ddc3928451059a 0x4bc58188dd0dc2) (w 0x173c1ca838f02a2 0x160c3028a93090a 0x267c368408d8092 0x237438840c588fa))))) (q (q (q (q (w 0x2a4c062808d0223 0x2361c785830c0a 0x1ae446288dd10c1 0x135c4c741518092) (w 0x2a4c3038645148a 0x5445f380c508ae 0xe3c024847d011a 0x23446e86aa811b)) (q (w 0x2374345408d871e 0x2361c7808d018b 0x2bc10683430cfd 0x23b463f840d18e6) (w 0x19f433a86770252 0x2c0c368416388fa 0x135c0d787e70d76 0x1afc1f089df0516))) (q (q (w 0x16342eb8be70d92 0x1ba20c0c4890c1e 0xdec1f081f30602 0x218403a84bf0462) (w 0x5444738183074e 0x11f435c8707170e 0x58c2db804b0092 0x1224307858d0ace)) (q (w 0xa2c3dc4151811a 0x8c41f081f303f2 0x239c0c1886100ea 0x60446986a101c2) (w 0x11f4212816302a2 0x159c2db858d0092 0x23604684890c1e 0x1e020a8c1dd13ad)))) (q (q (q (w 0x2120b1c3c5092a 0x2fd426081c714ae 0x1d4c4f8820d01ba 0x120437c86e10f8a) (w 0x1e1c22281630e22 0x1d841e287811292 0x295c6114181825e 0x1b2409b890f181a)) (q (w 0x1e1c2228181047a 0x58c388823f1292 0x1d841e286f90f02 0x4bc19541818902) (w 0x12f412b87ec835f 0x281403a888c836b 0x8d630d8b0483cb 0x1e6211ec1a9057d))) (q (q (w 0x71212bc2830516 0xfc20e2cbbd0ff6 0x9661c0838514fa 0x2812138c1f90f11) (w 0xfe2144c1150f2e 0x4bc2ae428d825e 0xafe097855e852f 0x1762166c12f0631)) (q (w 0x4bc2ad42d5825e 0xb96097855485b3 0x292a001c12f0005 0x4bc5a642eb825e) (w 0xbde0978b9e85e7 0x5200dc12f0035 0x4bc2944015825e 0xc06097835c85f7)))))) (q (q (q (q (q (w 0x372182c12f0dc9 0x8ec13c40dd825e 0xa9e0bd82a6825f 0x5a2140c17b0501) (w 0xa9c067416988f6 0xa9e0578906819f 0x1120ddc1a50375 0x2e04585430780a6)) (q (w 0xc2e60984a08613 0x244a186c4f10e9d 0xfc218cc0ef18ea 0xe7c0c185eb0706) (w 0xe3c070879312a6 0xc861548bf8863f 0xcae3ad861b0e01 0x122419583210f0d))) (q (q (w 0x11e43ba847d0da2 0x6ec34982b707ea 0x1d6c0bc83c70e5a 0x11e43ba847d0da2) (w 0x1a4c0a8872c82f3 0x6a40d281ab0ce6 0x6a40bc87868353 0x11f436884790eea)) (q (w 0x183c0fc81d882f3 0x1cb40d5824d0f0e 0x1a4c18f80e1015e 0x2bc39681ab0eb6) (w 0x3ec57588008353 0x3ee0fc848b01ea 0x11f436881a90f0e 0x11e40bc80b70eea)))) (q (q (q (w 0x122410d87a48353 0x6ac3ad80ef0656 0x5e405b87750e02 0x11f436881a908f2) (w 0xc7e1958488856f 0x296c18f816d160d 0x47a190c77514ae 0x21f431e81f30b1a)) (q (w 0xe3c27784bb0a62 0x1a4c0d28295063e 0x1d6c15b872d0642 0x1e4c3ba847d0da2) (w 0x1c0423c8179016e 0x2fc3db40b78352 0x2fe24f842d0546 0x1e1c08fc1f91905))) (q (q (w 0x1c641098aa882f3 0x22343c641a58f1a 0x15ec129880100b2 0x95427e82850c42) (w 0xa1a02cc2b3034a 0x168c017802d156a 0xb4c10f8546805b 0xce40478038805f)) (q (w 0x23e1c484d28073 0x12040cb88b11831 0xa424741a5820e 0x1abc40181950172) (w 0x1c7405a8c1514be 0x20c45887270e4a 0x2d60d281bd032e 0x65c05a88b10d39))))) (q (q (q (q (w 0x33a05ac1bd0362 0x2d45118bd712aa 0x101205ac1070902 0xd5c00582210456) (w 0x1f142c9863f08fa 0x6cc3e4866d0cd6 0x2eb41d98a148173 0xc5a067c49b0712)) (q (w 0x12044b180b50172 0x1f2402983888173 0xdfc1118aa4834b 0x1f1423e800b0442) (w 0x1c9c0d281b30f92 0xc5c05c81bf0e4a 0x2e605a848112c6 0x3cc078800b08b1))) (q (q (w 0xc4c029848e8017 0xc5c0058c150022 0x2e424080b514be 0x33c1c58742834b) (w 0x33e1c4849b01de 0x6a638181ab0d71 0x1cb2003c0071305 0x24620d8c6d10356)) (q (w 0xc8c18e89d30a42 0x6fe27f8010837b 0x276440085410e8d 0x10f401f843f08ca) (w 0x4a439a861108f2 0x191415e8123026e 0x135c13e85b10b8a 0x18c42fa84cf01de)))) (q (q (q (w 0x83411881f30052 0xc74189831b0b9a 0x6fc11f80110622 0x215a014c807104a) (w 0x9cc00880290456 0x9f43da852a8053 0xa60148048837f 0x17340148c910ddd)) (q (w 0x18c2014c011061e 0x87e30180290426 0x1b2a129c21506b1 0x12bc41a428789ba) (w 0x301c3c342b3892a 0x226c3ec8114856f 0xa2c0f98276822b 0xb2410682fd045a))) (q (q (w 0x16d42e4889b057a 0x11cc2a94277847e 0x27bc38b42bd85da 0x1c0a187c123026e) (w 0xdc2189c721026e 0x1b3a18dc26904ba 0x308c3b6431d9806 0x6a60d4870c863f)) (q (w 0x1b420d8c1b10ee9 0x67435c432198a2 0x69c336419d8d36 0x80c2dd432396ce) (w 0xcde2d0872a8657 0x2c460f8aad0cc5 0x1b43c0805301a6 0x3c4079847d0c62)))))))) (q (q (q (q (q (q (q (w 0x4fc09e863080db 0x7ec3c0406d80da 0x1ab4036807f0462 0x311c62a8c4b036e) (w 0x22c4036c4810e4e 0x724662407f832e 0x2e5c240847e8163 0x1714494889a81e3)) (q (w 0x244c43885850516 0x2e5c365875500fe 0x2bc37d8713047e 0x1ab40e98b2881e7) (w 0x1b2c07981230252 0xcaa079c713172e 0x226c13e8b0505a2 0x160c2e285b30c0a))) (q (q (w 0x2ef464d85850b0e 0x10fc23286ad0252 0x1fc3bc86e301e6 0x1d54077810705de) (w 0x8fc0788b970d96 0x3ce05786fb0e26 0xbc13e8b050655 0x171432285b30c0a)) (q (w 0x21c42c285870b06 0xbe11f80ef1226 0x16f4169846f0599 0xfec09ec29d0b76) (w 0x2c14242820307ee 0x16cc3028b6904fa 0x16142c385830c8a 0xfdc5ad413f847e)))) (q (q (q (w 0x24420dbc3af0a16 0x1bec3aa80ef00fe 0xb465cb86cb015e 0x192c195c60b165d) (w 0xcae19585b48677 0xb4409e820304fa 0x41c09f8a050676 0x3cc3c681b705de)) (q (w 0x1d540778713047e 0x2bc37d8b970d96 0x4f6371877900fe 0x7c413e801d052d) (w 0x25f430782d30b6e 0xcec09e8b050526 0x4c4099813f140a 0x1e341778107005e))) (q (q (w 0x3bc389823f01e6 0x1bec5cb86cb0eaa 0x1b8c3bc807f015e 0xbc1958924805f) (w 0x1de4371813f140a 0x1e3408382ef00fe 0x3bc389823f01e6 0x2e5c36580af0df6)) (q (w 0x544336402f8eaa 0xfec16c8301027b 0x3bc03f87790dc6 0x1b2c05786fb0eaa) (w 0x7c056413f972e 0x2a3c056c4890666 0x2a5c02380ef040e 0x16d430585f110e2))))) (q (q (q (q (w 0x1e2a103c23f124a 0x81c09fc3fd027e 0x1b8c49285b50aca 0x8fc0db807f0ef2) (w 0x2bc37d80ef0e26 0x114c3aa8b970d96 0x81e079878d005e 0x9da09fc13f0ea9)) (q (w 0x16cc13e801d05d6 0xbec09f85870aca 0x8fc0db87790dc6 0x2bc37d80ef0e26) (w 0x114c3aa8b970d96 0x4fe079878d005e 0x160c40c86050bc9 0x7d20dbc07f0b0e))) (q (q (w 0x80c00e80030b3a 0xfc2001c5b504fa 0x17c43058a8f015a 0x244c09881330006) (w 0x3bc03f813f036e 0x1b8c5cb86cb0eaa 0x1bec389823f0ef2 0x1e340178453015e)) (q (w 0x1222001c20701e6 0xbdc17d83f10666 0x14cc3c5401d88a6 0x8c1f883f507fa) (w 0x2bc37d875501de 0x8e0e98b970d96 0xbac44d82d30ac1 0x9f4101801d0046)))) (q (q (q (w 0x17142d988190c0a 0x28142c285870b06 0xbc103828b0006 0x3cc3c6801b0d5a) (w 0x1de43718713047e 0x1bec3aa80ef00fe 0xe5cb86cb015e 0x1e2c1a3843f1609)) (q (w 0x74c54882dd0296 0x3c4001875500fe 0x9f4101829c8037 0x16cc0778871003b) (w 0x19b2011c9130b0e 0xb2403382ff03ba 0xafc063816702ca 0x15cc2e080230482))) (q (q (w 0x15f408382ef0dc6 0x2bc37d89130b0a 0x2f7a017c78b0562 0x54c0a340678736) (w 0x59c16482c30582 0x4c000823b018e 0x16fc2b8802f0046 0x19c16a82cd05f6)) (q (w 0x1e2c4da83f70562 0x2a4c3d8845707f6 0x15f4302801b0d5a 0x1de448985850b06) (w 0x41c177807f0e82 0x2bc37d875501de 0x1e340788b970d96 0xb0a000c00305be)))))) (q (q (q (q (q (w 0x2492009c23b05b6 0x4f200dc0ef003a 0x16cc00d401d80ee 0x4c00e8a050b0e) (w 0x1e2c54886ad05e6 0xbbc03f86e307fa 0x1b2c08380af0df6 0x48c0018755172e)) (q (w 0xafa009c5c10002 0xfc402383b7003e 0x16342f58a05151e 0x3bc242860f0c0a) (w 0x1bec03f86e30026 0x1d545cb86cb015e 0x142461a40138002 0x1fc14582b10f16))) (q (q (w 0xc16f878d0eaa 0x1fc1fe8234803f 0x2e5c36580af0df6 0x1fc36d40238eaa) (w 0x1b2c3aa80af0df6 0xdac2a3402f972e 0xb0c06382c902d6 0x15bc2dc801b0476)) (q (w 0x1914502801d05ca 0x181c2c685810b6e 0xbec03384870c1e 0x49c092802f07ee) (w 0x8c3c58a910d5a 0x1de43718013003e 0x2bc37d82ef00fe 0x1d545cb86cb020e)))) (q (q (q (w 0x48c00182df0f1a 0xb741a340138002 0x10fc22b86ad03a6 0x1e3400081230026) (w 0x1ab2000c00305be 0x1d62001c45714ae 0x10fc001878d0002 0x8f40b6866c8007)) (q (w 0x2bc37d875501de 0xe0018b970d96 0xe3c009c60b0499 0x16dc09783708037) (w 0x121461a860f0a0e 0xe041c2884a803b 0x40a00fc61b049a 0x4640f984850b5e))) (q (q (w 0x8e16f81051616 0x5c10585970609 0x40c58285310672 0x16dc3028633021e) (w 0x237c2f985eb0af2 0x5e14a80e303be 0xda017c8e10911 0xde1ce878115ba)) (q (w 0x11e1518ad70a75 0x19e01080490e62 0xd2421c86370a75 0x27640e340778a02) (w 0xd9a03fc92707ea 0x100c4628767061e 0xe1c37e40ad8092 0x1d9c40c83b3013e))))) (q (q (q (q (w 0x2b420180e10b0e 0x1240728beb08f2 0x95a056c07f08f6 0x7e406d800514ea) (w 0x4dc167868b10d6 0x1a0c34386930cfe 0x224057802d015a 0x1240728beb08f2)) (q (w 0xc62002c07f08f6 0xecc09b809f070e 0x2dc4235409f8ece 0x100c3438693140e) (w 0x14533840d013e 0x11e45f5804901ca 0x1603f847b0112 0x2b63aa840b0ea5))) (q (q (w 0x31e3c5840b0f09 0x100c345840b17e5 0x50a063c0ad018e 0x12543d7808104c2) (w 0x1e141d989bd0d62 0x100c3b387930f16 0x126c4b940818042 0x14245f9849503ca)) (q (w 0x1a4434386930766 0x299c01080e50102 0x11ec0448005018e 0x19a002c07f08f2) (w 0x442033c00507ea 0x30c4624081826e 0x9c1d980e10102 0x20446e87608103)))) (q (q (q (w 0x22a2040c02708f2 0x31e23d80c390b2 0x11c12380950509 0x1fc23d83f50546) (w 0x2564678036808f 0xfd406380470101 0x11e033800500fe 0x20609b84bf0e21)) (q (w 0xe1c063c83f193d 0x20446283190b0a 0x11e44c3899b0766 0x1ac65a40819152) (w 0x22a446780f18426 0x11c23d80c30102 0xfd403f800500ce 0x1fc0138005018a))) (q (q (w 0x66404d86b0800b 0x3943c28747063a 0x276439240478806 0x19c156853280cf) (w 0x11ec02380c30346 0x140cb8499009e 0x11e03f83f5004e 0x2bc526859b0341)) (q (w 0x119c3e0803b0cea 0xecc33b8683087e 0x313c05481a080cf 0x125410988b11366) (w 0x2764348806717d6 0x1a1c349868b0d1a 0x65c0278499008e 0x9c23c83f5000a))))))) (q (q (q (q (q (q (w 0x1603f847b0112 0x11e3c581890f09 0x19e3aa81890ea5 0x1e0424f830b0ec9) (w 0xfd4201804711ba 0x20623c8067004e 0x20434581890d19 0x16002807f08f2)) (q (w 0x1fe46281230f5d 0x1e12040c0ad0091 0x141c236409b80a6 0x1ac43f4896b0476) (w 0x334091843f0082 0x231431285ef1572 0x17cc2f680e10b1a 0x1d9c04d82c50d9e))) (q (q (w 0x1404080af0ee6 0x16342bc80148083 0x31143c3409b8bae 0x1c944a480a9856e) (w 0x14c1e287810e22 0x2b602080af08fe 0x2b423f805302c5 0x4d404d85f2815b)) (q (w 0x384316829b07de 0x21c36287230766 0x2b436f876b0eba 0x1404080af0082) (w 0x1cac0dd86ce8083 0x1e041938c908137 0x17ac26e83f1073a 0x12a056c39f09da)))) (q (q (q (w 0x9fc22e84650742 0x14c416484bb0aa2 0x141c2eb87a3173a 0x9343d6860f0c12) (w 0x31614d80ad071e 0x286c16781bb0d71 0xa6c23e80c5016e 0x154421989ec818b)) (q (w 0x141c2eb8b9d0592 0xe3c12687ad0c1e 0x26c062829b015a 0x15c2056c0af08fa) (w 0x32400c80390ad6 0x43c1f783f1014a 0x17ac22782f9021a 0x1eac3d685d70af2))) (q (q (w 0x1424481863d0c66 0xa6c05680b71926 0x66057847d0136 0x36c070848b0d91) (w 0x204020847d0032 0x12ec64c4019800a 0x17cc31e83f10a62 0x38414d81f903b2)) (q (w 0x6436287730eda 0x204020847d01aa 0x17ac1cf4019800a 0x1c84189862c8073) (w 0x11fc02981808083 0x540be409b8032 0x1c342e785750b1a 0x4dc09a84150be6))))) (q (q (q (q (w 0x103414a830d039a 0x1bd41d9862d10e6 0x1d7404386c50ee6 0x1404d86df0ed6) (w 0x1b3a04dc0190042 0x1b62052c6ff003e 0x1a6437481290ef6 0x1adc17e82e705b6)) (q (w 0x10341458295044e 0x8404d847d014a 0x82056c0050032 0x7c37440c58376) (w 0x18e17480628193 0x1eb434c8399054d 0x18c05b8b490386 0x32400f86eb0df6))) (q (q (w 0x26c23e80a5018a 0x2b400280190042 0x13b400d85d48193 0x255a00dc4dd014e) (w 0xe6193833d0072 0x1bea062c0190189 0x7c37786eb1982 0x8400280c9018a)) (q (w 0x4c2da40c58032 0x4e40a8b690702 0x32dc05b87df0ba5 0x330435d40c98036) (w 0x1b2c00986b90192 0x2b406286b70d7e 0x10340108005014a 0x29600c809b08fa)))) (q (q (q (w 0x205411f838b11a9 0x324c1ee817c815b 0x161c2c187a30b9e 0xa54056870d03ca) (w 0x1b143b986f50ede 0x26c23e840d014a 0x6600280190042 0x2d404388b11445)) (q (w 0x300200cc019032e 0x9c43b8409b8fde 0x1e143c580a58712 0xe2442f40ad88fe) (w 0x83a062c94909ba 0x9c45fc831b155a 0x1c42062c0c50f02 0x2f43c640a98152))) (q (q (w 0x31405480a50ec6 0x1cf40fb814e8193 0x95410b894d0796 0x1e0405e8762819b) (w 0x31402c8903019a 0x35414d80c90ea2 0x6400280ad08fe 0xe2401a81b480b3)) (q (w 0x1243c1825504e6 0x15c0dd87550ea6 0x6402c847d01aa 0x1dbc0c9876c806b) (w 0x29c201ac019006a 0xe244a440598712 0x1e4c3c58785015b 0x143b387170136)))))) (q (q (q (q (q (w 0x2f601a89fd0032 0x5e62b8327002d 0x1c3c38880e30712 0x2522062c0210dd2) (w 0x6e010801b01b2 0x14443bf80e3002d 0x26c00d87010152 0x5e0108005018a)) (q (w 0xe2462b8039065d 0x1bcc07187610446 0x8400c8005002e 0x5e05e803513fa) (w 0x7430283ad1285 0x10c08c401d890a 0x38c00e4039887e 0x26c3c686fb0072))) (q (q (w 0x2f400b87630e26 0x8400c800513fa 0x23c17e4017806a 0xe61c480a10a26) (w 0xbf2047c72b0f0a 0xa5411386f904a2 0x2a601a80190516 0x2f637580390df1)) (q (w 0x2abc455833903dd 0x18cc08784851802 0x17cc2f585790c0a 0x326071895711be) (w 0x9e42a382b511e1 0x17dc32284d7070e 0x181430384eb0b6e 0x210460084bb0c1e)))) (q (q (q (w 0x1c940318787056e 0x314064832700b2 0x1d82062c02101c6 0x2f406287210072) (w 0x64002808f0152 0x1e32047c017006a 0xa5400e8023088a 0x1e2c37d872701c6)) (q (w 0x5c047847f0ec6 0xd40108019000a 0x182c6008238802f 0x8e2e985d50f46) (w 0x1e14047c3890929 0x13fc0118cb68153 0x2a44fe80050036 0x6e01a8019002e))) (q (q (w 0x6c011c08f0ec1 0x14da00dc0170032 0x11140a0878d05c6 0x1bec071801d0232) (w 0x6c23f87630f16 0x8400c800513fa 0x78a00dc017006a 0x5c00c847f0f8a)) (q (w 0x1c9c16f878c811f 0x1e2c14a801d088a 0x1404786fb01c6 0x5c01a80210032) (w 0x64011401b8036 0x5e00b801b0ec6 0x40c11181f30809 0xc9c0ef85f30b6e))))) (q (q (q (q (w 0x38c00dc76d00b2 0x1dbc37a82950042 0x6400280170ee6 0x16cc0814017806a) (w 0x794116858703e6 0x6ec05e401d8426 0x11f402b80210df6 0x640028057003e)) (q (w 0xd400b847d0042 0xe942cd83248047 0x212c03c848f0cce 0xe2402c83271356) (w 0x1b1414a876f0eda 0x8c39c87730dea 0x1400b847d081a 0x5e01a80210032))) (q (q (w 0x1400d4023816a 0xa5401080e30032 0x5c01d80230ee6 0x5e011876f006a) (w 0x1c5a00cc0810041 0x3842c6879b00fe 0x1d9c16286cf0be6 0x8e02086ba8037)) (q (w 0x1a6201ac0d1044d 0x1bcc35b870112ca 0xa6c01a4041813a 0x285c6498768806b) (w 0x1c2a02cc5f30c7a 0x1d34167807f858e 0x342011c02305ea 0x163401183d7196e)))) (q (q (q (w 0x22401a80590bae 0x11e423d80190036 0x8e0578005002e 0x175c040ccb70d71) (w 0x324c50d863d059e 0x1b4435f86bb03d2 0x104057802301c2 0x11ec04484790036)) (q (w 0x8e00280170032 0x14d40c185eb0bd1 0x2bc392805712a6 0x11ec01380050df2) (w 0x15a047c4790312 0x6243c2808f01c2 0x6423d84790046 0x1fc3a64023802e))) (q (q (w 0x2da408181f3106a 0xa5402c858d0b6e 0x11ec04484790036 0x5c00c802301c6) (w 0x17ac10e401b800a 0x15c4a985350306 0x38c23d8027000a 0x2f8c25d893c80b3)) (q (w 0x22c438881db09de 0x1643928057003a 0x6c0c48785052a 0x1400c802301c6) (w 0x5c23d802708f2 0x11ec45883368037 0x1b4200ec197002e 0xb1a011c72d0346))))))))) (q (q (q (q (q (q (q (q (w 0x318c6484059806a 0x1fe31983270c9e 0x38464987bb0d92 0x8c02c80db0212) (w 0x1405781cf0766 0x11e4027847b0112 0x8a047c01d002e 0x22423c81cf00b2)) (q (w 0x23c206801d009e 0x65c458801708f6 0x22c423d81b8803b 0x6c0cb801d0312) (w 0x1e3200dc01708f2 0x763c5876300b2 0x74011c0e10d95 0x1e3414a82c6803b))) (q (q (w 0x2bc20680410ec6 0x22423c878b003a 0x5c00d875508f6 0x5c23c8046803b) (w 0x18043894041803a 0x1b2c3c687270166 0x11e4044802d0ec6 0x4b202cc47b02c2)) (q (w 0x32e40ad87130246 0x1c9c4a9839f0c02 0x2743b1878d00ae 0x11e4013803500b2) (w 0x1d54020808909fe 0x11ec00e8161000a 0x1c9a01ac01b002e 0x11ec01a80570346)))) (q (q (q (w 0x8c00b801b003a 0x5c23d801b0eaa 0x7f40f981d8803b 0xa5455084bb10fa) (w 0x1d5402080890df6 0x2bc20680050036 0x258c00b847b003a 0x11ec00d801d0d96)) (q (w 0x2d844fe4017802e 0x155c297823b0516 0x17b42f586250c66 0x6241d98a170a12) (w 0x6e34386910d16 0xa2c3dd807f0a5d 0xecc284868b14ee 0x1a4c3428691000a))) (q (q (w 0x624345401d802e 0x6c06d840d003a 0x1a1c23f80890d26 0x5c33f8685000a) (w 0x86c21381828037 0x1a243428005048a 0x60a00ec0170c1a 0x8e10d861b1176)) (q (w 0x14011801d0cf5 0x183434486770d0a 0x5c33f801b08f2 0x19dc53b8244803b) (w 0x11e4306840d01b6 0x6c26e8409002e 0xd600e80170cfe 0x106122828b14ed))))) (q (q (q (q (w 0x18f402cc5170cf9 0x10450d852f059e 0x1a4434180050a12 0x912020c0170c1a) (w 0xd405b80410326 0x183400e80db081a 0x19fc33b801b08f2 0x14c345401b802e)) (q (w 0x25241c4868a803b 0x5c00d801d08fa 0x11f4052868a806b 0x10600b801b003a) (w 0x13b42ea838f1901 0x164307407f814e 0xd43498c010136 0x18343438041044e))) (q (q (w 0x6c23d847d0d12 0x5c34180050cfe 0x14fa01ac0630037 0x17b441f88b11302) (w 0x1a2c0c483b3142e 0x1433b840d08fe 0x1a4c00d80af0d0a 0x10600b80350d0e)) (q (w 0x10400e80390d15 0x194201cc0170036 0xe6433a88b103ae 0x1a4430d84890f62) (w 0x258c33b80af0cf6 0xd434984790d12 0x11f400280170d0a 0x5c346801b0072)))) (q (q (q (w 0x11fa00dc0bf002f 0x2740b4403582f6 0x107c31b834a8073 0x1dc28083d90872) (w 0x10623c80170692 0x1662458bf716c1 0x1643888bdb0ec1 0x5c002802d0546)) (q (w 0x16602480e102f6 0x5a03bc3450919 0x16405f408f91ba 0x4d400a4059802e) (w 0x16342bc828f118a 0x1c0c36a870f0bae 0x285c5ed85f30dd2 0x173c00a40a581c2))) (q (q (w 0x56c09985770aca 0x8fc5b488f90b6a 0x1c84379870b051e 0x38405286dd0ebe) (w 0x7640f9827a802b 0x8ec1b2805c814b 0xeb418d83710a76 0x142d9881907de)) (q (w 0x1d8a054c0170692 0x1c9c389878d0cf2 0xbd205ec1891752 0x2a414782cf0ba6) (w 0x2f439287870e22 0xd2401a80890072 0x16400a80e1002e 0x17ba00ac0050092)))))) (q (q (q (q (q (w 0x2aa45d440599736 0x5404a821300d6 0x125205ec017006a 0xd404a80bd078a) (w 0x3c205ec015002e 0x12c42508a3f1122 0x5c4062c24f0a02 0x5c00a80bd006a)) (q (w 0x2f608f8016802b 0x7c39180e90e19 0x22a403b805d016e 0x5c00284bf098a) (w 0x124070801508f2 0x22a41ce8200803f 0x5c05e84bf003e 0x12fc1338360803f))) (q (q (w 0x7e00f801700ef 0x1d4c3b681bb0e49 0x5423c801f0193 0x1c9c0dd876e803f) (w 0x5423c8017008a 0x540208049003e 0x5423c80c9003e 0x10341478012802b)) (q (w 0x47c36286b90d6e 0x2164454840f00ee 0x1b0400b80050d96 0x14c35d80530d7e) (w 0x22b43b04013802a 0x2524020c787003f 0x1e0423d847d010e 0x5400286c90ea6)))) (q (q (q (w 0x1dba009c013078a 0x218c20f40778712 0x22a429c831b07b2 0x11ec1a48045119e) (w 0x54009801700ae 0x16444e581ca8193 0x26a2066ca270692 0xd240668ae104ca)) (q (w 0x38c02e40cd802e 0x175c32280a90b4a 0x121430786070c12 0x1c440668787056e) (w 0x11f43b6801b018a 0x1d4c3c0872508f6 0x5c00280c90d92 0x1dba009c013002a))) (q (q (w 0x2d400b8a23060e 0x216420740158026 0x6e04a847b0186 0x5600b81710029) (w 0x11ec36481a30e49 0x4c00a80b50eda 0x5c15683cc8027 0x2a61e38016802b)) (q (w 0x1643b040b58026 0x84002840d0eda 0x21a02cc015015e 0x1400a80590082) (w 0x2d400980af0042 0xbf4173808c802b 0x1db432482ad0426 0x5c00280150f02))))) (q (q (q (q (w 0x5605a8013015e 0x2c042c881cb05f9 0x5c2cc8349055a 0xdc2020c0150026) (w 0x218c20f8059874a 0x1042cc83490142 0x560098017002a 0x254020c0df1161)) (q (w 0x21e00a8013002e 0x1e02039c18900e5 0x9c04380730082 0x5c293801508f2) (w 0x4e00989630026 0x5c06d8b2d0819 0x8c05e867a802b 0x5c00284bf002a))) (q (q (w 0x7433b86850cfe 0x4c18b86890026 0x1a32002c0130d16 0x4c00b8005008a) (w 0x1a2c05480130d16 0x9c04740058026 0x1600980050d16 0x54c0aa81fb0021)) (q (w 0xf5c04587af0f7a 0x84c63981828027 0x5e1788120802b 0x2a943df80650739) (w 0x14c23f801d8fba 0x72020c00503f2 0x1efa00ec00503f2 0x140fc885715d6)))) (q (q (q (w 0x5cc1fe8012808b 0x91c1508b608027 0x1bbc5b14065800a 0x28a039c2131366) (w 0xa5c17281f10596 0x163414c818301da 0x4c4099860f0bae 0x19641cc86470912)) (q (w 0x21e36986f7054a 0x9741f484330181 0xf0400280d704d2 0x227c0e180b68117) (w 0x4740e880930d32 0x209406b808b0236 0x297c60a8923064a 0x8400280870b36))) (q (q (w 0x57c06d86ef00ba 0x1bec37580730dd2 0x11fc37f86f5105a 0x1ce022802100a6) (w 0x3bc60880230e05 0x8407780228117 0x161c3ed8a12811b 0x1cac39380150c36)) (q (w 0x14c23f8013011a 0x114010807301de 0x5c4f280b6811f 0x10fc2e285cf04de) (w 0x235411e85850b06 0x3bc5aa8671140a 0x5e1fe877d047e 0x34c0088a9902e9))))))) (q (q (q (q (q (q (w 0x744192809388c6 0x166c52f892300fa 0x1cac0e286b1002e 0xfd40b983fd0e8e) (w 0x3bc029847f000a 0x84047808b047e 0x284a00bc073008a 0x234395861b04b2)) (q (w 0x8403980ef002e 0x56400a4017808a 0x56c2e780a6802b 0x1c344088b69016e) (w 0x1c8c2c5876f002a 0x1cc07780170ee6 0x14c23f80450042 0x5e011805c802b))) (q (q (w 0xfa011c4e11131 0xfe4ec841b0826 0x21d200ac005002a 0x14bc58285070776) (w 0x174c2ea87a30c16 0x1aec032889307ba 0x14c36086cf07fa 0x2dc167898880bb)) (q (w 0x2b8426b823b10ea 0xca42d3825316c2 0x2a9424d87bf0542 0x1afc00281f90fba) (w 0x1fa032c0530d72 0x1b041fe86cb050e 0x21d44bd80b680e7 0x19444986b700e6)))) (q (q (q (w 0x1b3c1fe805d0d72 0x14c36086cb0d76 0x11fc00a86c5007e 0x115200ac053000a) (w 0xfe00280490492 0x79202ec12b0571 0x52c4d9406582b2 0x14c00a8baf08fe)) (q (w 0x133419640738426 0x12ec0df407f898e 0x1fc55289d103e6 0x1c04981b10a12) (w 0xc940a283c1087a 0x297c49184631006 0x6ac1fe859b00fa 0x3bc23f8197000a))) (q (q (w 0x10401d823f009e 0x6a40f087c9175e 0x1e029801500e6 0x1fc53883f50125) (w 0xc940a283c1087a 0x248c1978463100a 0x162c2cd807d14be 0x10401d80ef000e)) (q (w 0x13c0cb800508fe 0x2dbc0f087c9175e 0x54623801500a6 0xddc4e9400780a6) (w 0x540f0800513b2 0x29c2003c00700a6 0x2dbc44980db07fa 0x97c03f81bd0182))))) (q (q (q (q (w 0x5141e08175087a 0x118c2fa83250196 0xec52f8923065e 0x11fc00e859b00fa) (w 0x1f245d7804f032e 0x1c00a86c503c2 0x1c365800500a6 0xfc010400780a6)) (q (w 0x763df8004802b 0x84c564843b1365 0xc4410f84d4807f 0x1f7400e800f801e) (w 0x13e5d080050083 0x1e141fe808d0df1 0x2e8400a804f0e4a 0x1c1e2817b08fe))) (q (q (w 0x1c200ac0070eda 0x130c0d6405387ae 0x274c15788130a76 0x240074071800a) (w 0x544d580708013 0x5ec23f8ba10012 0xcfa007c007078a 0xf144a488c9174a)) (q (w 0x143ee8049000e 0x60400383c5009e 0x56003876d000e 0x54027c47d0d91) (w 0x1db200ac00f000e 0x98c48283f5003e 0xaa407c8179050a 0x252423f8049000a)))) (q (q (q (w 0x6043b6401f878a 0x13c00a8007003e 0x1252007c007001e 0x1c1e2800f007e) (w 0x560778bda801f 0x3e00780070f01 0x65444080090021 0xf143ee88c906c6)) (q (w 0x3e40078197000e 0x1c940d586c9000a 0x1db400780070f02 0x11f40c0401f800e) (w 0x7c00780071846 0x224a003c0070eda 0x1c62007c28b053e 0x7943b48701140e))) (q (q (w 0x265434c401f8e02 0x12027c09d0de6 0x10644ec40718156 0x22407d800480e7) (w 0x22e44d9407f800e 0xe1c64f80eb0246 0x161c41f881907e6 0x1c0400f80ef0b0a)) (q (w 0x1c23c808900fe 0x60a00fc0190766 0x13ec03a862b0b1a 0xa0c10a823b109e) (w 0xa843df849b01b6 0x7e442b8aa5139a 0x641d9802d000a 0x2d0c077805c80eb)))))) (q (q (q (q (q (w 0x2caa02ec6ff0d62 0x17f40bb804f0716 0x18ac314858d0be2 0xecc02e850909ea) (w 0xe1c09180c6809f 0x24ec5e187af0b0a 0xecc3388b550e2e 0x1bc4502407f81de)) (q (w 0x18ac314858d0be2 0x1fc28484f50117 0x1c404e80ef019e 0x11e418a849b009e) (w 0x7c00c83b3000e 0x5434c407f80ea 0x112c2268bed051a 0x545918846802b))) (q (q (w 0x1a4253849d0c26 0xecc02e804f0502 0x3bc04f8716802b 0x176077808a809f) (w 0xa243cf823705ad 0x1854038865b00f2 0x1274381870712d2 0x13a40f684f508d6)) (q (w 0x3bc027850900ba 0x1fc24a8015013a 0xecc00384790112 0x1cc03a801f0032) (w 0xc200ac007000a 0x2044407871303e6 0x12d437d80ef0522 0x1e2c01b85090976)))) (q (q (q (w 0xe7404a878d0e4e 0x640038089002a 0x145d28040802b 0x5400fc781078a) (w 0x10604e86988063 0x13e16787c1022a 0x141c3ff86390081 0x13c3c282af1762)) (q (w 0x12543888137059e 0x1e043c387250062 0x141d98015078a 0x64003808908f2) (w 0x11e40228760802b 0x1943854031800e 0xa7c3b340419022 0x2b4c020828b0522))) (q (q (w 0x1da43b080310de6 0x1400a87210ec6 0x64003808908f2 0x69c0388672802b) (w 0x224190872d0e96 0x11400f403188f6 0x674038865a803f 0xacc277404188f6)) (q (w 0x33c020802708f2 0x6400f803b062a 0x13e00a81a7000e 0x1a40ce85090c71) (w 0x18e202ec9db0502 0x4dc167867109ce 0x1740d3804100e2 0xec018800500e6))))) (q (q (q (q (w 0x11ec00c8015003e 0x10600384790112 0x1254020800d0011 0x260038479009e) (w 0xfcc091838b0309 0x84c2c685f11366 0x13d4381862b0c52 0xec077849b019e)) (q (w 0x641d98015003e 0xda448b8c9e801b 0x1254381831301ba 0x1b5c3958509001a) (w 0x7c01d80190012 0x1400a80730062 0x12e2004c00708f2 0x18cc0f985eb0292))) (q (q (w 0xa4425d852d101e 0x1c9c3c580370a12 0x241ce80950f1a 0xec07780070112) (w 0x641d98015003e 0x16cc6188bb08013 0x141c28485c70f0a 0x4dc16786391136)) (q (w 0x1e1c39284950e22 0x1400483c50f02 0x3bc003808908f2 0x6400a801f0076) (w 0x1d8c03887608013 0x2439a886f0a96 0x1c23d8479002a 0x1afc5f080808013)))) (q (q (q (w 0x1ae43e18b56801b 0x155c23585430476 0x173c2e8864f0c8a 0x3c27684d7001a) (w 0x9c002801f0d6e 0x1b4436586bb0d92 0x1b3c00c86c30766 0x11e435f801b10ea)) (q (w 0x1c23d80090112 0x6340288b72801b 0x169c1198b6117f6 0xa842458215136e) (w 0x1afc00287bf03f2 0xfd4496400f832e 0x4ec24c81af0be2 0x112c22486290272))) (q (q (w 0x42c2358639087e 0x9408b4015859e 0x50c0fd80330466 0x125455489b301a6) (w 0x5435c87c302de 0x340cb800f0076 0x1b4400d86cf10ea 0x1ad435d86cb0d86)) (q (w 0x2436486c70d7e 0x9c044847b0032 0x1e002800708f2 0x23ca004c16d0009) (w 0x1bd44168063157e 0x1c05780210766 0x5fc55b82b8801b 0x841d9800d01de)))))))) (q (q (q (q (w 0x361408007015e 0x1bcc569817f0e15 0x16c0158281001a 0x1452b83c70012) (w 0x12006c007015e 0x24536400f94ae 0x1c006800514ae 0x29bc002400d82f6)) (q (w 0x3400cc007002b 0x14000876e801b 0x1c00a800d000e 0x2402580348003) (w 0x26002800714ae 0xd41e2803f0f01 0x600c80010012 0xfd41fe8a3d0d9d))) (q (q (w 0x111c3d980ff0da2 0x1ae434a83b3047e 0x8436286c30d6e 0x1c52b8001015e) (w 0x1c15583d3000a 0x2d7c3d54009800a 0x21d414586d107fa 0x54418182750d9e)) (q (w 0x295c34a802b03ba 0x84004847d0d8a 0x140008007015e 0x244b180068013) (w 0x2405880048013 0x2a52006c47f000e 0x24006847d05b6 0x1c00a8001000e)))) (q (q (q (w 0xabc1a48ba88003 0x292003c001000a 0x405640098b6e 0x46465e8090801b) (w 0x1c9c37d87130f16 0x114024800d0033 0x8a4125852a8037 0xfb419384930976)) (q (w 0x123c11183ad01fa 0x17ac2fb87a30712 0x121430286090032 0x427f801b10ca) (w 0x11fc02280850092 0x1dbc1d6848e8033 0x108c2f585f712ea 0xf443ae870d0b9e))) (q (q (w 0x21402480010032 0x1b200cc47f008a 0x2c0f3401b834a 0x6cc411801b0ede) (w 0x427f8019032e 0x822005c00508fe 0x4042eb82f90dc6 0x244148860f0596)) (q (w 0x1e2c37d8713090a 0x3421f83310e4e 0x2140058043057a 0x402284ff0092) (w 0xd88fe 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,115),(1,128655813714017),(2,152),(3,2040039),(4,15975132599650321948694),(5,74961924220795238829473948),(6,5132063717807089371855145625460768),(7,1581213),(9,614088083216759097335925645399),(10,1843393),(11,4401733523486410504877251034865686),(14,13020618890),(16,1491030),(17,139103993299149),(19,1843409),(20,8523233525602546958470),(21,986390583445758096),(22,1499271),(23,1585324799705153568),(28,1013415481489375286),(30,134154512982130),(33,139102986150002),(34,1892535),(35,1117016417276723314),(36,1523798),(38,94904366458811548715851816),(41,129207314636970),(42,56825823015510043947835531),(43,10604134430),(44,1098998719897288818),(47,102814874550386),(48,235310924914719),(51,123709688791126),(52,1135012671697158205),(53,16443596987),(59,1040456323525656672),(61,581898014015761143377825095703),(62,986374640325763211),(66,105565331382361),(67,247749491676779078896100525565442441609247),(68,2072801),(72,299610809352780439751368302624),(75,4219221575121203500561090022088818),(77,309514329630174497402702463008),(88,106115422740633),(89,7158178974345475440754),(92,9664471073),(93,124255217016946),(95,136903828889714),(115,515041695148634756724001218702),(137,544759209186050273497125691537),(171,136904298406002),(174,66499000473371151367823474),(175,29319698144460634224582678),(180,123707944304754),(182,12953264273),(184,16711999713),(185,1117021365481447511),(196,1058472921126355058),(197,129208119943282),(205,129756600746129),(207,1099002568523849842),(210,8671010151721199214625),(217,1008911880117420065),(242,86446866914381592246091807),(254,15939103901042480971832),(267,1058448728715944075),(271,94018043199622),(272,8671010166015588909170),(273,129208119517298),(289,100615582826610),(290,8486511180832601014303),(295,12550824050),(298,102816619585650),(301,864778000343646241),(347,1135033564565086301),(350,139101644275869),(388,15704998023),(389,126459072610486),(399,1035951072483721249),(401,70730683554865774145839137),(407,13423403142),(410,14832836802),(420,16712114290),(423,864778000343646272),(424,16980549746),(427,716158662683549838),(439,8302025737250526142609),(440,134154512908402),(442,1810637),(452,129208120270962),(464,116562259886225),(465,139104933027954),(472,1098999817731268722),(479,120410684416114),(484,15168135282),(514,1058472917166243954),(520,1013429226861772953),(536,134155587002482),(561,995415927595483293),(583,129208120131698),(584,65288156192370657376477319),(586,129207784652987),(592,15705358563),(594,124259378307186),(597,490934143778357282),(639,1597554),(642,1058472919582457970),(649,15168151666),(690,3514655),(691,3547451),(712,16376160370),(717,15503794321),(742,124804368777350),(747,3547457),(768,309512515282083774287235506198),(780,6973621448971180490896),(794,37783396497499936803749944),(802,3416445),(804,15436529834),(817,14094409842),(911,6899906522572792053874),(926,842273745968218226),(936,1017933375104016498),(939,1013415481824919616),(967,136903694426226),(987,119861331779730),(994,15771885707),(996,1008911880251637793),(1000,136355079839911),(1041,65893320078456071998611591),(1045,1139532216458084546),(1046,1117015865104736310),(1048,29319845722916825407553568),(1066,1135035759427330109),(1071,16644931814),(1074,1135030266030686301),(1134,16711999696),(1162,16980345011),(1207,106664037671058),(1217,16980467932),(1238,37783211944482009621430304),(1244,15503851721),(1257,1121515617918664857),(1259,136902150979737),(1267,139104597278907),(1305,65287861012938631364616327),(1306,8117288054694178029595),(1311,129205167079578),(1318,1013431425616593053),(1326,15772287181),(1327,15503335559),(1336,571996609764109550677930729494),(1357,100617260572807),(1360,16913350888),(1378,6899802946929194852494),(1383,15503999111),(1392,139104597401788),(1407,74961998034774437586477204),(1413,15704998054),(1466,120409074057355),(1483,12953313433),(1484,11409809553),(1488,129207784661131),(1543,8117283551094550700171),(1546,15771771019),(1610,123157852938387)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2088310 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x884008822b06ad 0x143e28223080a 0x26a00cc00109fe 0x1bec38987630522) (w 0x64393878b0f1a 0x2c0228085001a 0x643b7400d88fe 0x11fc005800d0033)) (q (w 0x12bc1368430801b 0x8645508c0f00aa 0x166c1178231057a 0x13fc0d280b90106) (w 0x14069800108fe 0x11fc00c800d0016 0x10c42a8400b8016 0x36000851306a2))) (q (q (w 0x400280f90485 0x11dc1ed86628033 0xd444c18ae106ea 0x24437c401b8002) (w 0x1243928785003f 0x9623f80190016 0x208c04181ff0461 0x6400281970366)) (q (w 0x1a4012803188fe 0x6e005801b10ca 0x961a882ed15c1 0x1e1c15b82cf003d) (w 0x12439287110f0a 0x12941d040198032 0x39c26480f71466 0x8bc1ab885f0022)))) (q (q (q (w 0x140e080010106 0x2c05c8018803f 0x34c012801f08fe 0x1f1400084ff0036) (w 0x1db423f80050016 0x2e00587810016 0x140058b9708fd 0x8a00cc0070017)) (q (w 0x344e984a1066a 0x164400c80050f1e 0x36000800b0746 0x89402681eb0955) (w 0x12b417a8547040a 0x26b42eb85670c8a 0x1e1c30786071062 0xc424287250e22))) (q (q (w 0x214006886500d2 0x13fc4e9835f08fe 0x2c002878f017e 0xaea00dc0190002) (w 0xdd41068379146a 0x183c2b3864909da 0x1e1c15b82cf090a 0x66c39287110172)) (q (w 0x137c00d81c101a6 0x104c4e9819f0942 0x1e3c1a484ff010a 0x2c23f8005017e) (w 0x1db400680190002 0x7244eb400d8032 0x1423f800b001a 0xd441d889e68017))))) (q (q (q (q (w 0x242006c00105c6 0x1c9c3c586fb10aa 0x2b14108821e8033 0x6cc0418b9914be) (w 0x6e0058005032e 0x341c488650031 0x8400580010792 0x3623f801b008a)) (q (w 0x50400cc00100bd 0x1c005847f001a 0x9ac3db8490801b 0xb041b885cd0c32) (w 0x6440c781870466 0x28fc109806b029a 0xf2412784a1042e 0x3423f8001000a))) (q (q (w 0x1dc1e4400d8016 0x6e006800b0002 0x3600d800d0ed9 0x2c00680b108fd) (w 0x2b3c014400b800a 0x2e8421b83bf0a0a 0x2c0008389091e 0xe8448a8058801b)) (q (w 0x2a84277882b06a2 0xa44538401b8002 0x1e2c37d80ef003f 0x6c257805702e6) (w 0x166c5858309065e 0x13fc23e834f0092 0xac0068001008a 0x6e003800b000a)))) (q (q (q (w 0x8e00084650085 0x1ba441680870dfd 0x1e2a012c0490dd6 0x3bc0b98727003e) (w 0x1f240228049004a 0x12bc02b800b08fa 0x45858aa10fa2 0x2c00d802308fa)) (q (w 0xc240ae8010803f 0x74403e859b08c6 0x6c069800b003e 0x34000800509fe) (w 0x343b74011800e 0x305400e40118022 0x7600080568037 0x8e005801f88fa))) (q (q (w 0x4401182450e49 0x6c005847d0f92 0x1ea011c00109fe 0xff40af402581de) (w 0x9439280490f0a 0x8c00880490002 0x11f400080570016 0x4423e831f0016)) (q (w 0xa6008876d0016 0x441fa80170e49 0x40248023004a 0x43c740178016) (w 0xc7c0148017000a 0x15c008800b08fa 0x1db4005847d0002 0x4600887810022)))))) (q (q (q (q (q (w 0x1cf200bc0010e3d 0x2a6c00b80f5192a 0x14000825516ea 0x52c00c40178016) (w 0x11f4000834f0033 0x62a011c0110016 0xbc0fe40258002 0x3bc14880090c1e)) (q (w 0x4c01186fb0f16 0x9400b80210016 0x1dbc005801f0022 0x1e0038011004a) (w 0x4e10980530015 0x1c00880170df1 0x7942b280608047 0x5c0108023000e))) (q (q (w 0x7c00387810022 0x6412d40078016 0x4005847d000e 0x5b401540078022) (w 0x2e003800b000a 0x3c00580250005 0x32001c007000a 0xe001876f004a)) (q (w 0x4c005800f000d 0x2c2a001c0030f02 0x400184790312 0x11ec00e400783f2) (w 0xa44300400b8006 0x1d8c393878b0f1a 0xe400580ef0e26 0x6240248089000e)))) (q (q (q (w 0x2374000800308f2 0x13ba006c003004e 0x9c15080d315fe 0x34002816903aa) (w 0x1d82007c0010006 0x1e143c382910c02 0x2c07787250e22 0x11e4000800f0072)) (q (w 0x3402480030112 0x2c0ab80048017 0xa005c0030002 0x2e005800d802a) (w 0xb43a883150165 0x3e000800308f2 0x4600180270615 0x14bc1d685070079))) (q (q (w 0xfd42f9863d07de 0x293414884990012 0x26e40b884ff0f16 0x7543ab80270312) (w 0x3c01c80ef000a 0x19c006800b02d2 0x26000800308f2 0x243c080110929)) (q (w 0x40068169001e 0x15c005800308f2 0x26001847b0002 0x13fc208802714b9) (w 0x2e00280030002 0x1e040d3801b0cd5 0x13fc00480070e4a 0x2ec4b740078002))))) (q (q (q (w 0x44c04c84af0456 0xdbc03784ef1616 0x1c9c52683230932 0x9c00281891372) (w 0x5a4004819708f6 0x4e00184790002 0x135c21885070c69 0x13bc276830b0976)) (q (w 0xa4400582cf0932 0x1c943c087110f0e 0x240cb80270026 0x1c27f80390112) (w 0xc23c8001008e 0xc000800502ae 0x2e00083c8800f 0x62419182e1012d))) (q (w 0x65c23d8027000a 0xc23c80010012 0x3c27f800b0022 0x5a400387570002) (w 0x11ec00e80010006 0xd0006 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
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
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h39 h55 h59 h87 h88 h90 h95 h107 h120 h123 h125 h128
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u90 (R u82 Z903 82) 90)
  have u84 := (R u90 (R u82 Z907 82) 90)
  have u86 := (R u90 (R u82 Z910 82) 90)
  have u114 := (R u90 (R u82 Z914 82) 90)
  have u23 := (R u87 Z1129 87)
  have u26 := (R u90 Z1288 90)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u119 := (R u55 Z2806 55)
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u61 := (R u63 (R u55 Z3238 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u53 := (R u63 (R u55 (R u39 Z2820 39) 55) 63)
  have u51 := (R u63 (R u55 (R u39 Z2823 39) 55) 63)
  have good : Claims4 f s2088310 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u18 Z971 18),Z2231,Z3742⟩,⟨(R u87 Z332 87),Z1375,Z2435,Z3926⟩,⟨(R Z560 u107 107),(R (R (R Z1656 u88 88) u95 95) u128 128),(R (R Z2960 u123 123) u125 125),Z4049⟩,⟨(R (R Z748 u31 31) u47 47),(R u55 (R u39 Z1964 39) 55),Z3458,(R (R Z4153 u51 51) u53 53)⟩⟩,⟨⟨(R u1 Z102 1),(R u18 Z1087 18),(R Z2272 u107 107),Z3830⟩,⟨(R u1 Z408 1),(R u90 Z1423 90),(R (R Z2537 u81 81) u114 114),Z3948⟩,⟨Z617,(R u98 Z1736 98),(R u90 Z3007 90),Z4069⟩,⟨Z782,(R u120 Z2053 120),Z3521,Z782⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),Z1251,Z2330,Z3868⟩,⟨Z455,(R (R Z1495 u95 95) u125 125),(R u120 Z2679 120),(R Z3970 u107 107)⟩,⟨Z647,(R u98 Z1828 98),(R (R Z3198 u61 61) u64 64),(R Z4094 u53 53)⟩,⟨Z804,Z2097,Z3587,Z804⟩⟩,⟨⟨(R u65 Z238 65),(R u90 (R u82 Z1322 82) 90),Z2363,Z3905⟩,⟨Z519,(R u90 Z1532 90),Z2787,(R Z4005 u51 51)⟩,⟨Z671,(R u34 Z1906 34),Z3328,(R Z4127 u51 51)⟩,⟨Z822,(R u98 Z2157 98),Z3641,Z822⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u18 Z983 18),Z2240,Z3760⟩,⟨(R Z348 u103 103),(R (R Z1393 u95 95) u123 123),(R (R Z2460 u47 47) u64 64),Z3931⟩,⟨Z571,(R u34 (R u1 Z1666 1) 34),Z2966,(R Z4054 u107 107)⟩,⟨(R u111 Z757 111),(R u55 (R u39 Z1974 39) 55),Z3464,(R Z4159 u53 53)⟩⟩,⟨⟨(R u65 Z117 65),(R u18 Z1095 18),(R (R Z2297 u47 47) u61 61),Z3840⟩,⟨(R u1 Z421 1),Z1430,(R u34 (R u18 Z2557 18) 34),Z3953⟩,⟨Z621,(R u39 Z1751 39),Z3087,Z4076⟩,⟨Z786,(R u120 Z2057 120),Z3553,Z786⟩⟩,⟨⟨(R u1 Z206 1),(R u90 Z1264 90),Z2335,Z3876⟩,⟨(R (R Z484 u2 2) u26 26),Z1500,Z2733,(R Z3975 u51 51)⟩,⟨Z653,(R u98 Z1838 98),Z3220,Z4101⟩,⟨Z809,(R Z2112 u107 107),Z3595,Z809⟩⟩,⟨⟨Z262,(R u90 (R u82 Z1329 82) 90),Z2368,Z3910⟩,⟨Z528,(R u90 Z1539 90),(R (R u120 (R Z2906 u119 119) 120) u128 128),Z4034⟩,⟨Z695,(R u34 Z1922 34),Z3341,Z4132⟩,⟨(R u18 (R u1 Z836 1) 18),Z2166,Z3706,(R u18 (R u1 Z836 1) 18)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),(R u87 Z1063 87),Z2262,Z3765⟩,⟨Z388,Z1401,(R u111 Z2465 111),Z3938⟩,⟨Z599,(R u98 (R u65 Z1692 65) 98),Z2992,(R Z4059 u51 51)⟩,⟨(R u111 Z765 111),(R u39 Z2013 39),Z3489,Z4166⟩⟩,⟨⟨(R u65 Z127 65),(R (R (R (R u87 Z1180 87) u88 88) u95 95) u119 119),(R u111 Z2303 111),Z3854⟩,⟨(R u65 Z437 65),Z1439,Z2630,Z3959⟩,⟨Z630,Z1799,(R (R Z3096 u59 59) u64 64),(R Z4082 u107 107)⟩,⟨Z790,Z2070,Z3574,Z790⟩⟩,⟨⟨(R u65 Z221 65),(R u90 Z1271 90),Z2342,Z3895⟩,⟨(R u90 Z495 90),Z1508,(R (R Z2748 u119 119) u125 125),Z3980⟩,⟨Z660,Z1852,(R (R Z3226 u125 125) u128 128),(R Z4116 u107 107)⟩,⟨Z814,(R u34 Z2122 34),Z3615,Z814⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),(R u90 Z1337 90),Z2374,Z3916⟩,⟨Z532,Z1617,Z2912,(R Z4039 u107 107)⟩,⟨Z718,(R u98 Z1937 98),Z3417,Z4138⟩,⟨(R (R u18 (R Z900 u2 2) 18) u26 26),(R (R Z2195 u47 47) u59 59),Z3722,(R (R u18 (R Z900 u2 2) 18) u26 26)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z1074 u81 81) u86 86),Z2268,Z3813⟩,⟨(R Z403 u88 88),Z1412,(R Z2487 u128 128),Z3944⟩,⟨Z613,(R u34 (R Z1729 u2 2) 34),(R u90 Z2998 90),Z4064⟩,⟨Z778,(R u39 Z2020 39),Z3496,Z778⟩⟩,⟨⟨(R Z164 u2 2),(R (R Z1205 u23 23) u56 56),(R u111 Z2315 111),Z3861⟩,⟨(R u65 Z447 65),(R (R Z1470 u31 31) u61 61),(R (R Z2646 u119 119) u123 123),Z3965⟩,⟨Z637,(R u34 Z1812 34),(R (R Z3119 u123 123) u128 128),Z4086⟩,⟨Z794,Z2086,Z3581,Z794⟩⟩,⟨⟨(R u65 Z231 65),Z1280,Z2355,Z3901⟩,⟨(R u90 Z504 90),Z1516,Z2773,Z3990⟩,⟨Z667,Z1898,Z3319,(R Z4122 u107 107)⟩,⟨Z818,(R u98 Z2145 98),Z3620,Z818⟩⟩,⟨⟨(R u39 Z309 39),(R (R Z1364 u31 31) u59 59),(R u127 (R u111 Z2411 111) 127),Z3920⟩,⟨Z544,(R (R Z1631 u31 31) u64 64),(R (R Z2935 u59 59) u61 61),(R Z4044 u51 51)⟩,⟨Z723,(R u98 Z1944 98),Z3439,(R Z4143 u53 53)⟩,⟨(R u87 Z961 87),Z2226,Z3735,(R u87 Z961 87)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u18 Z972 18),Z2233,Z3756⟩,⟨(R u87 Z334 87),(R (R Z1389 u95 95) u123 123),(R (R Z2456 u47 47) u64 64),Z3927⟩,⟨(R Z562 u107 107),(R (R (R Z1657 u88 88) u95 95) u128 128),(R (R Z2961 u123 123) u125 125),Z4050⟩,⟨(R (R Z749 u31 31) u47 47),(R u39 Z1965 39),Z3460,(R Z4155 u51 51)⟩⟩,⟨⟨(R u1 Z104 1),(R u18 Z1088 18),(R Z2274 u107 107),Z3833⟩,⟨(R u1 Z411 1),(R u90 Z1424 90),(R (R Z2538 u81 81) u114 114),(R Z3950 u107 107)⟩,⟨Z618,(R u98 Z1739 98),(R u90 Z3010 90),Z4070⟩,⟨Z783,(R u120 Z2054 120),Z3524,Z783⟩⟩,⟨⟨(R u1 Z195 1),(R Z1259 u26 26),Z2331,Z3873⟩,⟨Z459,(R (R Z1496 u95 95) u125 125),(R u120 Z2690 120),Z3971⟩,⟨Z650,(R u98 Z1829 98),(R (R Z3199 u61 61) u64 64),Z4098⟩,⟨Z805,Z2100,Z3589,Z805⟩⟩,⟨⟨(R u65 Z239 65),(R u90 (R u82 Z1323 82) 90),Z2364,(R Z3907 u107 107)⟩,⟨Z522,(R u90 Z1533 90),(R u120 Z2793 120),(R Z4007 u53 53)⟩,⟨Z692,(R u34 Z1916 34),Z3333,(R Z4128 u53 53)⟩,⟨Z823,(R u98 Z2158 98),Z3680,Z823⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u18 Z986 18),Z2242,Z3762⟩,⟨Z353,Z1394,(R Z2461 u64 64),(R Z3934 u51 51)⟩,⟨Z575,(R u34 (R u1 Z1668 1) 34),Z2971,Z4055⟩,⟨(R u111 Z759 111),(R u55 (R u39 Z1977 39) 55),Z3465,(R Z4160 u53 53)⟩⟩,⟨⟨(R u65 Z118 65),(R u87 Z1167 87),(R (R Z2299 u47 47) u61 61),Z3841⟩,⟨(R u1 Z423 1),(R u90 Z1432 90),(R u34 (R u18 Z2560 18) 34),(R Z3955 u51 51)⟩,⟨Z622,(R u39 Z1764 39),(R (R Z3092 u59 59) u64 64),Z4077⟩,⟨Z787,(R Z2059 u103 103),Z3559,Z787⟩⟩,⟨⟨(R u1 Z207 1),(R u90 Z1265 90),Z2337,Z3878⟩,⟨Z486,Z1502,Z2736,(R Z3976 u53 53)⟩,⟨Z654,(R u98 Z1839 98),Z3223,Z4102⟩,⟨Z810,(R Z2116 u107 107),Z3596,Z810⟩⟩,⟨⟨(R Z270 u2 2),(R u90 (R u82 Z1331 82) 90),Z2369,(R Z3912 u51 51)⟩,⟨Z529,Z1542,(R (R u120 (R (R Z2907 u88 88) u119 119) 120) u128 128),Z4035⟩,⟨Z697,(R u34 Z1924 34),Z3355,Z4133⟩,⟨(R u18 (R u1 Z838 1) 18),Z2185,Z3716,(R u18 (R u1 Z838 1) 18)⟩⟩⟩,⟨⟨⟨Z88,(R u87 Z1064 87),Z2265,Z3773⟩,⟨Z397,Z1403,(R u111 Z2466 111),Z3939⟩,⟨Z606,(R u98 (R u65 Z1694 65) 98),Z2994,(R Z4060 u53 53)⟩,⟨(R u111 Z768 111),(R u39 Z2015 39),Z3491,Z4167⟩⟩,⟨⟨(R u65 Z128 65),(R (R (R u87 Z1181 87) u95 95) u119 119),(R u111 Z2306 111),Z3858⟩,⟨(R u65 Z441 65),Z1447,(R (R Z2641 u119 119) u123 123),Z3960⟩,⟨Z632,(R u34 Z1800 34),Z3111,Z4083⟩,⟨Z791,Z2076,Z3575,Z791⟩⟩,⟨⟨(R u65 Z225 65),Z1273,Z2343,Z3896⟩,⟨(R u90 Z497 90),Z1509,(R (R Z2750 u119 119) u125 125),Z3983⟩,⟨Z663,(R u39 Z1854 39),(R (R Z3227 u125 125) u128 128),(R (R Z4118 u51 51) u107 107)⟩,⟨Z815,(R u34 Z2125 34),Z3616,Z815⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),Z1341,Z2375,Z3917⟩,⟨Z539,(R (R Z1628 u31 31) u64 64),Z2922,Z4040⟩,⟨Z719,(R u98 Z1938 98),Z3420,Z4139⟩,⟨Z917,(R (R Z2196 u47 47) u59 59),Z3724,Z917⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u18 Z1077 18),Z2269,Z3816⟩,⟨(R Z404 u88 88),Z1413,Z2488,Z3945⟩,⟨Z614,(R u98 Z1730 98),(R u90 Z3001 90),Z4065⟩,⟨Z779,Z2026,Z3498,Z779⟩⟩,⟨⟨Z172,Z1235,(R u111 Z2317 111),Z3863⟩,⟨(R u65 Z449 65),(R (R Z1471 u31 31) u61 61),Z2647,Z3966⟩,⟨Z638,(R u34 Z1813 34),(R (R Z3120 u123 123) u128 128),(R Z4091 u51 51)⟩,⟨Z795,Z2088,Z3582,Z795⟩⟩,⟨⟨(R u65 Z232 65),(R Z1287 u81 81),Z2358,Z3902⟩,⟨Z512,(R u90 Z1527 90),(R (R Z2776 u53 53) u56 56),(R Z3995 u107 107)⟩,⟨Z668,(R Z1900 u103 103),Z3324,(R Z4123 u107 107)⟩,⟨Z819,(R u98 Z2148 98),Z3632,Z819⟩⟩,⟨⟨(R u39 Z315 39),(R (R Z1366 u31 31) u59 59),(R u127 (R u111 Z2418 111) 127),Z3923⟩,⟨Z546,Z1644,(R (R Z2938 u59 59) u61 61),(R Z4045 u53 53)⟩,⟨Z724,(R u98 Z1948 98),Z3451,Z4147⟩,⟨(R u87 Z962 87),Z2228,Z3737,(R u87 Z962 87)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u18 Z981 18),Z2235,Z3758⟩,⟨(R u87 Z340 87),(R (R Z1390 u95 95) u123 123),(R (R Z2458 u47 47) u64 64),(R Z3929 u107 107)⟩,⟨(R Z564 u107 107),Z1659,(R (R Z2964 u123 123) u125 125),Z4051⟩,⟨(R (R Z750 u31 31) u47 47),(R u55 (R u39 Z1968 39) 55),Z3462,(R Z4156 u51 51)⟩⟩,⟨⟨(R u65 Z115 65),(R u18 Z1089 18),Z2276,Z3835⟩,⟨(R u1 Z415 1),Z1426,(R (R Z2539 u81 81) u114 114),Z3951⟩,⟨Z619,(R (R u98 (R Z1745 u66 66) 98) u114 114),(R Z3012 u114 114),(R Z4073 u51 51)⟩,⟨Z784,Z2055,Z3525,Z784⟩⟩,⟨⟨(R u1 Z200 1),(R Z1260 u26 26),Z2332,Z3874⟩,⟨Z472,(R (R Z1497 u95 95) u125 125),(R (R Z2697 u84 84) u114 114),Z3972⟩,⟨Z651,(R u98 Z1836 98),(R (R Z3200 u61 61) u64 64),Z4099⟩,⟨Z806,Z2109,Z3591,Z806⟩⟩,⟨⟨Z244,(R u90 (R u82 Z1325 82) 90),Z2365,Z3908⟩,⟨Z524,Z1536,(R (R Z2804 u86 86) u114 114),Z4011⟩,⟨Z693,(R u34 Z1917 34),Z3337,Z4130⟩,⟨Z825,(R u98 Z2160 98),Z3684,Z825⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1023,Z2247,Z3763⟩,⟨Z369,Z1399,(R u111 Z2462 111),(R Z3935 u53 53)⟩,⟨Z588,(R u34 (R u1 Z1669 1) 34),(R Z2989 u26 26),Z4056⟩,⟨Z761,(R (R u39 Z1980 39) u47 47),Z3467,(R Z4161 u53 53)⟩⟩,⟨⟨(R u65 Z125 65),(R (R (R (R u87 Z1177 87) u88 88) u95 95) u119 119),(R (R Z2300 u47 47) u61 61),Z3848⟩,⟨(R u1 Z424 1),(R u90 Z1433 90),(R u34 (R u18 Z2561 18) 34),(R Z3956 u53 53)⟩,⟨Z627,Z1782,(R (R Z3093 u59 59) u64 64),Z4078⟩,⟨Z788,Z2064,Z3561,Z788⟩⟩,⟨⟨(R u1 Z211 1),(R u90 Z1267 90),Z2339,Z3879⟩,⟨(R u90 Z488 90),Z1503,Z2745,Z3978⟩,⟨Z656,(R u98 Z1840 98),(R (R Z3224 u125 125) u128 128),(R Z4114 u107 107)⟩,⟨Z811,Z2117,Z3613,Z811⟩⟩,⟨⟨Z275,(R u90 (R u82 Z1332 82) 90),Z2370,(R Z3913 u53 53)⟩,⟨Z530,(R u90 Z1545 90),(R (R u120 (R (R Z2909 u88 88) u119 119) 120) u128 128),Z4036⟩,⟨Z701,(R u98 Z1932 98),Z3380,(R Z4135 u51 51)⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z2191 u47 47) u59 59),Z3718,(R u18 (R u1 Z840 1) 18)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u87 Z1065 87),Z2266,Z3774⟩,⟨(R Z400 u88 88),Z1404,(R u111 Z2468 111),Z3940⟩,⟨Z611,(R u98 (R u65 Z1695 65) 98),(R u90 Z2995 90),Z4062⟩,⟨(R Z771 u95 95),(R u39 Z2016 39),Z3493,(R Z771 u95 95)⟩⟩,⟨⟨(R u65 Z129 65),Z1196,Z2309,Z3859⟩,⟨(R u65 Z443 65),Z1453,(R (R Z2642 u119 119) u123 123),Z3961⟩,⟨Z633,(R u34 Z1810 34),Z3113,Z4084⟩,⟨Z792,Z2077,Z3578,Z792⟩⟩,⟨⟨(R u65 Z226 65),Z1274,Z2344,Z3897⟩,⟨Z498,Z1510,(R (R Z2752 u119 119) u125 125),Z3985⟩,⟨Z664,(R u39 Z1867 39),Z3317,(R (R Z4119 u53 53) u107 107)⟩,⟨Z816,(R u34 Z2128 34),Z3618,Z816⟩⟩,⟨⟨Z300,(R Z1362 u31 31),Z2376,Z3918⟩,⟨Z541,(R (R Z1629 u31 31) u64 64),(R (R Z2933 u59 59) u61 61),Z4041⟩,⟨Z720,(R u98 Z1942 98),Z3432,Z4140⟩,⟨(R (R Z940 u23 23) u51 51),Z2223,Z3730,(R (R Z940 u23 23) u51 51)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u18 Z1082 18),(R Z2270 u107 107),Z3817⟩,⟨(R Z405 u88 88),(R Z1420 u26 26),(R (R Z2511 u51 51) u53 53),Z3946⟩,⟨Z615,(R u98 Z1732 98),Z3003,Z4066⟩,⟨Z780,(R u120 Z2051 120),Z3500,Z780⟩⟩,⟨⟨Z185,Z1247,(R Z2327 u125 125),Z3864⟩,⟨(R u65 Z450 65),(R (R Z1473 u31 31) u61 61),(R (R Z2670 u51 51) u56 56),Z3967⟩,⟨Z645,(R u98 Z1826 98),(R (R Z3122 u123 123) u128 128),(R Z4092 u51 51)⟩,⟨Z796,Z2089,Z3585,Z796⟩⟩,⟨⟨(R u65 Z233 65),(R u90 (R u82 Z1316 82) 90),Z2361,Z3903⟩,⟨Z513,Z1529,(R u120 Z2781 120),Z3997⟩,⟨Z669,(R Z1901 u103 103),Z3325,Z4124⟩,⟨Z820,(R u98 Z2151 98),Z3637,Z820⟩⟩,⟨⟨(R u87 Z329 87),(R (R Z1367 u31 31) u59 59),(R u127 (R u111 Z2424 111) 127),Z3924⟩,⟨Z550,(R (R (R Z1654 u88 88) u95 95) u128 128),Z2948,Z4047⟩,⟨Z735,(R u98 Z1950 98),Z3452,Z4149⟩,⟨Z963,Z2229,Z3739,Z963⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u18 Z982 18),Z2236,Z3759⟩,⟨(R u87 Z343 87),(R (R Z1392 u95 95) u123 123),(R (R Z2459 u47 47) u64 64),Z3930⟩,⟨Z565,(R u34 (R u1 Z1663 1) 34),Z2965,Z4052⟩,⟨(R u111 Z754 111),(R u55 (R u39 Z1970 39) 55),Z3463,(R Z4157 u51 51)⟩⟩,⟨⟨(R u65 Z116 65),(R u18 Z1094 18),Z2283,Z3837⟩,⟨(R u1 Z417 1),Z1427,(R u34 (R u18 Z2551 18) 34),Z3952⟩,⟨Z620,Z1746,Z3071,(R Z4074 u53 53)⟩,⟨Z785,(R u120 Z2056 120),Z3546,Z785⟩⟩,⟨⟨(R u1 Z205 1),(R u90 Z1262 90),Z2333,Z3875⟩,⟨(R (R Z483 u2 2) u26 26),(R (R Z1499 u95 95) u125 125),Z2732,Z3973⟩,⟨Z652,(R u98 Z1837 98),(R (R Z3201 u61 61) u64 64),Z4100⟩,⟨Z808,(R Z2111 u107 107),Z3593,Z808⟩⟩,⟨⟨Z249,(R u90 (R u82 Z1328 82) 90),Z2367,Z3909⟩,⟨Z525,(R u90 Z1538 90),(R u120 Z2897 120),Z4013⟩,⟨Z694,(R u34 Z1918 34),Z3339,Z4131⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z2161 98),Z3697,(R u18 (R u1 Z833 1) 18)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1046 u23 23) u53 53),Z2261,Z3764⟩,⟨Z372,Z1400,(R u111 Z2463 111),Z3937⟩,⟨Z590,(R u98 (R u65 Z1689 65) 98),(R Z2990 u26 26),Z4057⟩,⟨(R u111 Z763 111),Z2011,Z3488,Z4165⟩⟩,⟨⟨(R u65 Z126 65),(R (R (R (R u87 Z1179 87) u88 88) u95 95) u119 119),(R (R Z2302 u47 47) u61 61),Z3849⟩,⟨(R u1 Z426 1),(R u90 Z1436 90),Z2624,Z3958⟩,⟨Z628,(R (R Z1794 u103 103) u107 107),(R (R Z3094 u59 59) u64 64),(R Z4081 u107 107)⟩,⟨Z789,Z2067,Z3572,Z789⟩⟩,⟨⟨(R u1 Z213 1),(R u90 Z1268 90),Z2341,Z3881⟩,⟨Z489,Z1504,(R (R Z2747 u119 119) u125 125),Z3979⟩,⟨Z658,(R u98 Z1841 98),(R (R Z3225 u125 125) u128 128),(R Z4115 u107 107)⟩,⟨Z813,(R u34 Z2119 34),Z3614,Z813⟩⟩,⟨⟨Z288,(R u90 (R u82 Z1334 82) 90),Z2371,Z3915⟩,⟨Z531,Z1606,(R (R u120 (R (R Z2910 u88 88) u119 119) 120) u128 128),Z4037⟩,⟨Z706,(R u98 Z1936 98),Z3412,(R Z4136 u53 53)⟩,⟨(R u18 Z890 18),(R (R Z2193 u47 47) u59 59),Z3719,(R u18 Z890 18)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1069,Z2267,Z3794⟩,⟨Z401,Z1411,(R u111 Z2470 111),Z3941⟩,⟨Z612,(R u34 Z1719 34),Z2997,Z4063⟩,⟨Z777,(R u39 Z2018 39),Z3495,Z777⟩⟩,⟨⟨(R u65 Z130 65),Z1199,(R u111 Z2313 111),Z3860⟩,⟨(R u65 Z446 65),(R (R Z1469 u31 31) u61 61),(R (R Z2645 u119 119) u123 123),Z3964⟩,⟨Z634,(R u34 Z1811 34),(R (R Z3118 u123 123) u128 128),Z4085⟩,⟨Z793,Z2080,Z3579,Z793⟩⟩,⟨⟨(R u65 Z227 65),Z1277,Z2345,Z3898⟩,⟨(R u90 Z501 90),Z1515,Z2753,Z3987⟩,⟨Z666,Z1886,Z3318,(R Z4121 u107 107)⟩,⟨Z817,(R u34 Z2137 34),Z3619,Z817⟩⟩,⟨⟨Z305,(R (R Z1363 u31 31) u59 59),Z2377,Z3919⟩,⟨Z543,(R (R Z1630 u31 31) u64 64),(R (R Z2934 u59 59) u61 61),Z4042⟩,⟨Z722,(R u98 Z1943 98),Z3437,(R Z4141 u51 51)⟩,⟨(R u87 Z960 87),Z2224,Z3733,(R u87 Z960 87)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u18 Z1083 18),(R Z2271 u107 107),Z3823⟩,⟨Z406,(R u90 Z1421 90),Z2525,Z3947⟩,⟨Z616,(R u98 Z1735 98),(R u90 Z3004 90),(R Z4068 u107 107)⟩,⟨Z781,Z2052,Z3505,Z781⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),Z1248,Z2329,Z3866⟩,⟨(R u65 Z452 65),Z1481,(R u120 Z2678 120),Z3968⟩,⟨Z646,(R u98 Z1827 98),Z3177,(R Z4093 u53 53)⟩,⟨Z797,Z2096,Z3586,Z797⟩⟩,⟨⟨(R u65 Z237 65),(R u90 (R u82 Z1319 82) 90),Z2362,Z3904⟩,⟨Z518,Z1530,(R u120 Z2782 120),Z3999⟩,⟨Z670,Z1905,Z3327,Z4125⟩,⟨Z821,(R u98 Z2154 98),Z3639,Z821⟩⟩,⟨⟨Z331,Z1370,(R u111 (R (R Z2430 u103 103) u107 107) 111),Z3925⟩,⟨Z555,(R (R Z1655 u95 95) u128 128),(R (R Z2959 u123 123) u125 125),Z4048⟩,⟨(R (R Z747 u31 31) u47 47),(R u55 (R u39 Z1961 39) 55),Z3456,Z4151⟩,⟨(R (R Z967 u81 81) u84 84),Z2230,Z3741,(R (R Z967 u81 81) u84 84)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
