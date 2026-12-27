import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s2568064 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 102264782405656) (lf 90119) (lf 90119)) (lf 837765199746654346) (lf 7583899665) (lf 16309313747)) (node (node (lf 43433863536647) (lf 117661569302606) (lf 43433863536647) (lf 43433863536647)) (lf 133603213615283) (lf 48934106505241) (lf 139104127525053)) (node (lf 14429642887) (lf 11584825526706189451290) (lf 121510733455517) (lf 3473719)) (node (lf 368681) (lf 729161) (lf 136905372803241) (lf 3342697))) (node (node (node (lf 11208302727) (lf 119857237147676) (lf 11208302727) (lf 11208302727)) (lf 11879686285) (lf 120410819158163) (lf 139104664576213)) (node (node (lf 113811198697607) (lf 138552827412566) (lf 113811198697607) (lf 113811198697607)) (lf 12685090997) (lf 123709622493337) (lf 8657969249)) (node (lf 32437539397643) (lf 68723570860061) (lf 6510338127) (lf 3227973)) (node (lf 100617059377319) (lf 58829174300683) (lf 129758144512170) (lf 3359091))) (node (node (node (lf 900812294652502150) (lf 1490998) (lf 900812294652502150) (lf 900812294652502150)) (lf 792729753094504590) (lf 14832804051) (lf 1892535)) (node (node (lf 14161191059) (lf 133056342933606) (lf 14161191059) (lf 14161191059)) (lf 11437260579116744491030) (lf 12765561280206010400794) (lf 3375377)) (node (lf 14698111123) (lf 178126521466952) (lf 15705358563) (lf 3408215)) (node (lf 7046766601) (lf 1679437) (lf 139104127639757) (lf 3539321))) (node (node (node (lf 11476885643) (lf 126456320278586) (lf 11476885643) (lf 11476885643)) (lf 1080961229026328720) (lf 12617996332616565440534) (lf 16712016057)) (node (lf 47830433718291) (lf 66524279119897) (lf 51133398294557) (lf 3195179)) (node (lf 14832607389) (lf 127007486189767) (lf 15504007335) (lf 3440993)) (node (lf 32438747488267) (lf 113813078204559) (lf 16175169768) (lf 100065222246416)))) (node (node (node (node (lf 1204359) (lf 119856968712216) (lf 1204359) (lf 1204359)) (lf 1053944579064422538) (lf 63227757764691) (lf 1099011914909499570)) (node (node (lf 113809185431691) (lf 128656685744206) (lf 113809185431691) (lf 113809185431691)) (lf 1089973376620331187) (lf 66526963769417) (lf 139104060407996)) (node (lf 48929945346069) (lf 103916399583387) (lf 139103322218709) (lf 3359035)) (node (lf 1482921) (lf 14564270279) (lf 1117020816129196200) (lf 3457387))) (node (node (node (lf 13355835527) (lf 136349911810076) (lf 13355835527) (lf 13355835527)) (lf 8707709976289488486540) (lf 1089990970954121427) (lf 1135043461982863540)) (node (node (lf 1140973581) (lf 131956025983066) (lf 1140973581) (lf 1140973581)) (lf 16443220149) (lf 136904298930329) (lf 3219847)) (node (lf 50031738707979) (lf 139100906021045) (lf 1843297) (lf 3162439)) (node (lf 127005875364007) (lf 120410416455883) (lf 68727060930667) (lf 3506547))) (node (node (node (lf 1812062219) (lf 123157516910646) (lf 1812062219) (lf 1812062219)) (lf 1450033) (lf 14564368533) (lf 66528306077785)) (node (node (lf 12013756563) (lf 133056611369066) (lf 12013756563) (lf 12013756563)) (lf 12416639127) (lf 121510733373595) (lf 3522841)) (node (lf 120409073868947) (lf 14228750536) (lf 57731273482311) (lf 3539287)) (node (lf 15637749927) (lf 761933) (lf 132507057627309) (lf 3391869))) (node (node (node (lf 24740957921293) (lf 136351925076026) (lf 24740957921293) (lf 24740957921293)) (lf 32439284441139) (lf 14564384919) (lf 1121530463204868280)) (node (lf 47832446984211) (lf 101717107875993) (lf 53332555767837) (lf 3359023)) (node (lf 10403111055) (lf 127008023109831) (lf 66528037642343) (lf 3162467)) (node (lf 10994520702001000833034) (lf 13893157006) (lf 1990771) (lf 117657408552976)))) (node (node (node (node (lf 4764803079) (lf 131951596797976) (lf 4764803079) (lf 4764803079)) (lf 7315267629) (lf 50033618214931) (lf 66528306159669)) (node (node (lf 11745239183) (lf 138552290541646) (lf 11745239183) (lf 11745239183)) (lf 3825639475) (lf 123709622509781) (lf 1056831)) (node (lf 10330573028832560971784) (lf 103366643826842) (lf 139103322218653) (lf 3506491)) (node (lf 30239724216359) (lf 15638012041) (lf 58830516477995) (lf 3244397))) (node (node (node (lf 7305658333200028598407) (lf 117659421818926) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11142112670088899641358) (lf 1089990970954113170) (lf 2040051)) (node (node (lf 11879456909) (lf 126458870415456) (lf 11879456909) (lf 11879456909)) (lf 31339772796951) (lf 9150562459341049888920) (lf 3350935)) (node (lf 12550643867) (lf 139100905971869) (lf 12987084341976450695256) (lf 3244363)) (node (lf 1035923583082487942) (lf 129207314800843) (lf 68727060930637) (lf 3309941))) (node (node (node (lf 5033385995) (lf 133053121708086) (lf 5033385995) (lf 5033385995)) (lf 97318524526737) (lf 1761367) (lf 66527500640313)) (node (node (lf 15944596496403) (lf 136355548954736) (lf 15944596496403) (lf 15944596496403)) (lf 12282290327) (lf 120960977617050) (lf 3178789)) (node (lf 51131384569883) (lf 56630687899719) (lf 1612345848116297766) (lf 3440987)) (node (lf 12416524425) (lf 15906480331) (lf 1135039063399170220) (lf 3383707))) (node (node (node (lf 918828892453707914) (lf 1785946) (lf 918828892453707914) (lf 918828892453707914)) (lf 32439284424723) (lf 14430036119) (lf 14020102025498824900700)) (node (lf 118207768879251) (lf 136901614182553) (lf 68725718491165) (lf 3522863)) (node (lf 1843357) (lf 1035945575865450695) (lf 66528037642313) (lf 3424615)) (node (lf 96218878664843) (lf 5302198289) (lf 1666395641519816786) (lf 128652524994576)))) (node (node (node (node (lf 2617434119) (lf 102265050841116) (lf 2617434119) (lf 2617434119)) (lf 12684992683) (lf 12470512453668838203410) (lf 13724918087124272185396)) (node (node (lf 13892706443) (lf 128657222615126) (lf 13892706443) (lf 13892706443)) (lf 7852171285) (lf 136904298930391) (lf 8658067569)) (node (lf 7969822186296669536392) (lf 33539064504349) (lf 9298154428528259072156) (lf 3350935)) (node (lf 56628540203047) (lf 58829979623499) (lf 1630361895557480490) (lf 3375473))) (node (node (node (lf 92919001325703) (lf 133052584837166) (lf 92919001325703) (lf 92919001325703)) (lf 97318524477583) (lf 5704933397) (lf 1990887)) (node (node (lf 5570224147) (lf 136354475212896) (lf 5570224147) (lf 5570224147)) (lf 34638307581975) (lf 50033349713947) (lf 3514795)) (node (lf 102814874558603) (lf 4228341815) (lf 63229100089443) (lf 3457359)) (node (lf 3825541159) (lf 981897982156300426) (lf 13429788193594314162220) (lf 3408249))) (node (node (node (lf 13624254603) (lf 113262180548666) (lf 13624254603) (lf 13624254603)) (lf 132503030849681) (lf 52232641470535) (lf 13872528070709319761976)) (node (node (lf 954862087519248530) (lf 138555109113976) (lf 954862087519248530) (lf 954862087519248530)) (lf 66524279136309) (lf 53332555817045) (lf 3309861)) (node (lf 10537361549) (lf 56630687883271) (lf 15638257863) (lf 3244381)) (node (lf 1400875) (lf 1695823) (lf 62129722695729) (lf 3506559))) (node (node (node (lf 25839664226311) (lf 1966192) (lf 25839664226311) (lf 25839664226311)) (lf 11289668611578937106450) (lf 48934106603545) (lf 14020088509751603462204)) (node (lf 118207768879239) (lf 32439015923739) (lf 123709890977997) (lf 3326259)) (node (lf 15100780697) (lf 1035945575865442438) (lf 136905372803303) (lf 3178857)) (node (lf 102816082649227) (lf 6510190609) (lf 16443662563) (lf 138548129792016))))) (node (node (node (node (node (lf 155659) (lf 1245208) (lf 155659) (lf 155659)) (lf 1053944579064430763) (lf 7584096273) (lf 16309313715)) (node (node (lf 9961593089371192508422) (lf 119860592590926) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 102816619585683) (lf 66526426882073) (lf 139104597410012)) (node (lf 14429905047) (lf 11584834533905444192282) (lf 139103053766861) (lf 3506487)) (node (lf 434217) (lf 860233) (lf 132506789159081) (lf 3359083))) (node (node (node (lf 13355786375) (lf 123155772080156) (lf 13355786375) (lf 13355786375)) (lf 15906250925) (lf 133605361377491) (lf 139104664576181)) (node (node (lf 13892968591) (lf 123159932829786) (lf 13892968591) (lf 13892968591)) (lf 12416622741) (lf 136903762026649) (lf 3162371)) (node (lf 50029725442059) (lf 68723570810909) (lf 6376087639) (lf 3260741)) (node (lf 96218610196615) (lf 58829979607051) (lf 129758144315562) (lf 3391859))) (node (node (node (lf 900812294652559497) (lf 113261912113206) (lf 900812294652559497) (lf 900812294652559497)) (lf 96768768688270) (lf 16443416787) (lf 1761463)) (node (node (lf 10403111059) (lf 136354877866086) (lf 10403111059) (lf 10403111059)) (lf 101717107957927) (lf 12765570287405265141786) (lf 3277079)) (node (lf 12550627467) (lf 1679561) (lf 16242229475) (lf 3424599)) (node (lf 11879653543) (lf 630859) (lf 139104127639725) (lf 3187075))) (node (node (node (lf 13624369291) (lf 128655343566906) (lf 13624369291) (lf 13624369291)) (lf 1080961229026295952) (lf 14564384979) (lf 16711884985)) (node (lf 30238247673863) (lf 11511308765289616048152) (lf 51133398229021) (lf 3244331)) (node (lf 1269911) (lf 113812943986823) (lf 15503777959) (lf 3490145)) (node (lf 58827831894059) (lf 13893189830) (lf 132506990739632) (lf 102264245534736)))) (node (node (node (node (lf 1204363) (lf 123155503644696) (lf 1204363) (lf 1204363)) (lf 3288703019) (lf 63228026200147) (lf 2007157)) (node (node (lf 9731956871) (lf 131955220676686) (lf 9731956871) (lf 9731956871)) (lf 1089971177462849682) (lf 53332287234073) (lf 1139544861982818492)) (node (lf 48932092846103) (lf 102816351084699) (lf 123709890928797) (lf 3391803)) (node (lf 1482925) (lf 15638012103) (lf 1925227) (lf 3506539))) (node (node (node (lf 11208417415) (lf 138548935098396) (lf 11208417415) (lf 11208417415)) (lf 1433647) (lf 981902380739747986) (lf 1117027414004367540)) (node (node (lf 3288473615) (lf 133055537627226) (lf 3288473615) (lf 3288473615)) (lf 16443154581) (lf 136903761928345) (lf 3285391)) (node (lf 10404368996933625331722) (lf 103916399599773) (lf 6510321753) (lf 3211591)) (node (lf 127005338427527) (lf 129206509478091) (lf 62129722712141) (lf 3178869))) (node (node (node (lf 2885804043) (lf 126456051843126) (lf 2885804043) (lf 2885804043)) (lf 26941189365777) (lf 16443482325) (lf 66528306077753)) (node (node (lf 14161240211) (lf 136355146301546) (lf 14161240211) (lf 14161240211)) (lf 100617327796375) (lf 120410684874907) (lf 3162395)) (node (lf 120409073868939) (lf 1630279) (lf 57731273482279) (lf 3178841)) (node (lf 12416589993) (lf 893005) (lf 139104127393965) (lf 3416479))) (node (node (node (lf 42333143965709) (lf 138550948364346) (lf 42333143965709) (lf 42333143965709)) (lf 63225610018867) (lf 14430134471) (lf 2072701)) (node (lf 47832446984199) (lf 136901614297257) (lf 68725987057741) (lf 3408175)) (node (lf 10335993998) (lf 118211393151111) (lf 62129454243881) (lf 3342691)) (node (lf 10994736874783114616842) (lf 113813011087502) (lf 64329148555347) (lf 119856431841296)))) (node (node (node (node (lf 1543626759) (lf 133051108442136) (lf 1543626759) (lf 1543626759)) (lf 7315365933) (lf 63227757748243) (lf 68727329415253)) (node (node (lf 13892722831) (lf 119861129461846) (lf 13892722831) (lf 13892722831)) (lf 7852171315) (lf 136903762043093) (lf 778303)) (node (lf 12416393367) (lf 103366643761306) (lf 139103053717661) (lf 3522875)) (node (lf 56628003282983) (lf 1044953874296258696) (lf 1630362445917470794) (lf 3309933))) (node (node (node (lf 13745036271623) (lf 119858445107246) (lf 13745036271623) (lf 13745036271623)) (lf 11142112669538808283150) (lf 1744981) (lf 2040039)) (node (node (lf 792713258540826760) (lf 128657893703776) (lf 792713258540826760) (lf 792713258540826760)) (lf 34638441930791) (lf 9150593986187843141784) (lf 3416479)) (node (lf 14698127515) (lf 139100905906333) (lf 15101305049) (lf 3342667)) (node (lf 1035927981128999046) (lf 120410416439435) (lf 68727060930605) (lf 3342709))) (node (node (node (lf 9597722763) (lf 136351656640566) (lf 9597722763) (lf 9597722763)) (lf 132503030849709) (lf 48934106587207) (lf 13872528070710125199448)) (node (node (lf 46731190542357) (lf 138554572243056) (lf 46731190542357) (lf 46731190542357)) (lf 828762948696850582) (lf 120960977551514) (lf 3195173)) (node (lf 51131384569869) (lf 56630687948871) (lf 1612345848116068390) (lf 3473755)) (node (lf 15637881001) (lf 15906611405) (lf 1974385) (lf 3408255))) (node (node (node (lf 918828892453732493) (lf 1835104) (lf 918828892453732493) (lf 918828892453732493)) (lf 63225878470707) (lf 972895731106496662) (lf 14020102025498824900668)) (node (lf 10268893319) (lf 833265998702641304) (lf 105180088500219139439820828) (lf 3211569)) (node (lf 1253521) (lf 963883583378350214) (lf 66528037642281) (lf 3457383)) (node (lf 129204361732267) (lf 7584096335) (lf 1666395641519816754) (lf 131951059927056)))) (node (node (node (node (lf 4764917767) (lf 1277980) (lf 4764917767) (lf 4764917767)) (lf 11611234445) (lf 120410953392339) (lf 13724936101522781667380)) (node (node (lf 113811198697611) (lf 131955757547606) (lf 113811198697611) (lf 113811198697611)) (lf 12416622771) (lf 136903762043081) (lf 8658067553)) (node (lf 1269787) (lf 68723570860085) (lf 9298167940976408625308) (lf 3547567)) (node (lf 56628003266567) (lf 58829040082955) (lf 130307900334283) (lf 3408241))) (node (node (node (lf 110512261177481) (lf 136351119769646) (lf 110512261177481) (lf 110512261177481)) (lf 96218744414351) (lf 7852466261) (lf 1990871)) (node (node (lf 5570256915) (lf 138553498501216) (lf 5570256915) (lf 5570256915)) (lf 11437260579666835947558) (lf 12765570287955625001034) (lf 3547567)) (node (lf 120407060603019) (lf 4228341807) (lf 194620672491619) (lf 3490127)) (node (lf 7046766631) (lf 1053955576194228362) (lf 139104396091627) (lf 3424633))) (node (node (node (lf 10403045515) (lf 117660227125306) (lf 10403045515) (lf 10403045515)) (lf 132503030833297) (lf 12617996333166656897094) (lf 16712114409)) (node (lf 954862087519273109) (lf 31339772715033) (lf 53332555817037) (lf 3326245)) (node (lf 12684861595) (lf 12027664488512367419398) (lf 15638257831) (lf 3318163)) (node (lf 32438747504683) (lf 5302214727) (lf 8657969261) (lf 3539327))) (node (node (node (lf 43431850270727) (lf 1982578) (lf 43431850270727) (lf 43431850270727)) (lf 102816619602099) (lf 53332287348809) (lf 139104664527069)) (node (lf 12282159251) (lf 11584834534455804051498) (lf 139103322218715) (lf 3359031)) (node (lf 15100780689) (lf 1646665) (lf 132506789404873) (lf 3211625)) (node (lf 129205167055019) (lf 7583932433) (lf 16443662547) (lf 85772107743256))))) (node (node (node (node (node (lf 141838208024582) (lf 113259898847256) (lf 141838208024582) (lf 141838208024582)) (lf 1053937981860438154) (lf 1728595) (lf 16309182643)) (node (node (lf 9731956875) (lf 123159127523406) (lf 9731956875) (lf 9731956875)) (lf 133603213631667) (lf 66526963769429) (lf 139104597409980)) (node (lf 7896026202252887867526) (lf 103916399648939) (lf 121510733389981) (lf 3522871)) (node (lf 160532187676712) (lf 7047159881) (lf 136904835670185) (lf 3391851))) (node (node (node (lf 10134610055) (lf 128653330300956) (lf 10134610055) (lf 10134610055)) (lf 15906349229) (lf 120410953375891) (lf 139104933028053)) (node (node (lf 7600842263877932630150) (lf 126458467762266) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 16443187381) (lf 136904298930377) (lf 3187075)) (node (lf 50031738724379) (lf 68723570745373) (lf 6376087631) (lf 3293509)) (node (lf 127005338443943) (lf 12175328513094859710474) (lf 129207784521898) (lf 3424627))) (node (node (node (lf 1138699) (lf 117659958689846) (lf 1138699) (lf 1138699)) (lf 96768768655502) (lf 14832836821) (lf 1117025763931635894)) (node (node (lf 12013723795) (lf 138553901154406) (lf 12013723795) (lf 12013723795)) (lf 12416639155) (lf 121510733439179) (lf 3293463)) (node (lf 14698111115) (lf 1745097) (lf 16242262243) (lf 3473751)) (node (lf 12416524455) (lf 6241755211) (lf 139104396091597) (lf 3219847))) (node (node (node (lf 13624500363) (lf 131953878499386) (lf 13624500363) (lf 13624500363)) (lf 1080961228892078224) (lf 14564384967) (lf 136905641238745)) (node (lf 47830433718279) (lf 101717107974297) (lf 68725718605853) (lf 3326251)) (node (lf 1269903) (lf 127008023060679) (lf 1044962122311188646) (lf 3514795)) (node (lf 58827026554891) (lf 113813011087502) (lf 16175169712) (lf 1179664)))) (node (node (node (node (lf 9799024774) (lf 126454038577176) (lf 9799024774) (lf 9799024774)) (lf 3020251149) (lf 63227623530515) (lf 68727597867123)) (node (node (lf 96216999387271) (lf 133054732320846) (lf 96216999387271) (lf 96216999387271)) (lf 1089973376486105234) (lf 66526963769369) (lf 1139544861982818492)) (node (lf 10330573028832560988180) (lf 846779546229620890) (lf 139103322218701) (lf 3440955)) (node (lf 12081004712) (lf 15638143177) (lf 59930565173323) (lf 3539307))) (node (node (node (lf 13355901063) (lf 1425454) (lf 13355901063) (lf 13355901063)) (lf 11142112670088899674150) (lf 1089988771796639890) (lf 1135041812513849524)) (node (node (lf 10035244958226898321416) (lf 136354072559706) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 1499191) (lf 9150593986187843240136) (lf 3293443)) (node (lf 10537361555) (lf 139100906021037) (lf 8657838173) (lf 3260743)) (node (lf 127005875298439) (lf 129207314784459) (lf 62129722712109) (lf 3228021))) (node (node (node (lf 5033287691) (lf 128655075131446) (lf 5033287691) (lf 5033287691)) (lf 62125695688721) (lf 16443416725) (lf 66528305946681)) (node (node (lf 14161436819) (lf 138554169589866) (lf 14161436819) (lf 14161436819)) (lf 12282388647) (lf 120960977617098) (lf 3391773)) (node (lf 8043618171440365453450) (lf 47834058006599) (lf 57731273252903) (lf 3359067)) (node (lf 11879653513) (lf 7315628109) (lf 1080994218401956012) (lf 3441021))) (node (node (node (lf 774704907479523466) (lf 1687630) (lf 774704907479523466) (lf 774704907479523466)) (lf 63225878454323) (lf 118211661586583) (lf 68727329366077)) (node (lf 10256777027746147745798) (lf 136901614297241) (lf 68725987057693) (lf 3440943)) (node (lf 1286297) (lf 127007486173319) (lf 66527500755017) (lf 3359079)) (node (lf 10994736881380184383498) (lf 5302231057) (lf 64329148424243) (lf 123154966773776)))) (node (node (node (node (lf 2617368583) (lf 136349643374616) (lf 2617368583) (lf 2617368583)) (lf 90673421238059478307651596) (lf 63228026183699) (lf 68727329415221)) (node (node (lf 113811198713999) (lf 123159664394326) (lf 113811198713999) (lf 113811198713999)) (lf 7852204085) (lf 119311441764505) (lf 210015311609918)) (node (lf 12416393365) (lf 102816283967642) (lf 139103053652125) (lf 3162431)) (node (lf 56628540153895) (lf 1663051) (lf 1630362445917470762) (lf 3342701))) (node (node (node (lf 22541666230281) (lf 123156980039726) (lf 22541666230281) (lf 22541666230281)) (lf 97318524510375) (lf 6241820755) (lf 2040023)) (node (node (lf 1204243) (lf 131956428636256) (lf 1204243) (lf 1204243)) (lf 34638307680295) (lf 1794139) (lf 3449251)) (node (lf 102814874558611) (lf 851282596235411612) (lf 15101296856) (lf 3408207)) (node (lf 1035927981531652230) (lf 129206509461643) (lf 13429788193594314408012) (lf 3252619))) (node (node (node (lf 10403029131) (lf 138550679928886) (lf 10403029131) (lf 10403029131)) (lf 97318524493969) (lf 48934106587159) (lf 13872528070710125199416)) (node (node (lf 117108257235091) (lf 136355683172466) (lf 117108257235091) (lf 117108257235091)) (lf 1515577) (lf 120410617757850) (lf 3227941)) (node (lf 10478164980977407000588) (lf 47834057990151) (lf 1612345298024710182) (lf 3490139)) (node (lf 15637749897) (lf 15906480269) (lf 70926084186217) (lf 3441023))) (node (node (node (lf 1171471) (lf 1884262) (lf 1171471) (lf 1171471)) (lf 63225610002451) (lf 1777753) (lf 14020102025498824769596)) (node (lf 12282175639) (lf 1116994424628740264) (lf 105181121517887267174711324) (lf 3162419)) (node (lf 1843353) (lf 1035941177416278150) (lf 13282160193960348811304) (lf 3506535)) (node (lf 102815948431499) (lf 6510206993) (lf 1666395641519685682) (lf 133050571571216)))) (node (node (node (node (lf 4765048839) (lf 113260167282716) (lf 4765048839) (lf 4765048839)) (lf 15906218155) (lf 118211795902611) (lf 13724936103172250435636)) (node (node (lf 11745222791) (lf 133055269191766) (lf 11745222791) (lf 11745222791)) (lf 12685058227) (lf 119311441666201) (lf 8658034801)) (node (lf 32437539397651) (lf 33539064438813) (lf 6510338139) (lf 3178821)) (node (lf 56628540137479) (lf 58829979639883) (lf 130307900137643) (lf 3441009))) (node (node (node (lf 756688309946753158) (lf 138550143057966) (lf 756688309946753158) (lf 756688309946753158)) (lf 792729753094504590) (lf 7852499029) (lf 1990839)) (node (node (lf 10403094675) (lf 128658296356966) (lf 10403094675) (lf 10403094675)) (lf 11437260579666835947542) (lf 12765570287955625000986) (lf 3383707)) (node (lf 120409073885339) (lf 4228309039) (lf 194621209395299) (lf 3162451)) (node (lf 7046832169) (lf 1053962173263995018) (lf 132507057873101) (lf 3449251))) (node (node (node (lf 11476787339) (lf 119859250413626) (lf 11476787339) (lf 11476787339)) (lf 132503030800529) (lf 12617996333166656897046) (lf 16712114393)) (node (lf 1237015) (lf 66524279136297) (lf 68725987057755) (lf 3309863)) (node (lf 14832345243) (lf 12027736546106405347334) (lf 128108608413863) (lf 3375457)) (node (lf 58827026571307) (lf 52232104534087) (lf 13577380161132188991536) (lf 83572547584016))) (node (node (node (lf 43433863553039) (lf 2031736) (lf 43433863553039) (lf 43433863553039)) (lf 100617462112403) (lf 66526963769431) (lf 139104664527037)) (node (lf 14429642899) (lf 11584834534455804051482) (lf 123709890977949) (lf 3408183)) (node (lf 15100747921) (lf 598087) (lf 132506789404841) (lf 3260777)) (node (lf 129204361715851) (lf 7584096329) (lf 16443662515) (lf 95667712540696))))) (node (node (node (node (node (lf 1138823) (lf 117657945423896) (lf 1138823) (lf 1138823)) (lf 1053944578930204810) (lf 50033618231379) (lf 133605898215603)) (node (node (lf 96216999387275) (lf 126457662455886) (lf 96216999387275) (lf 96216999387275)) (lf 133603213598867) (lf 53332287332377) (lf 139104597278908)) (node (lf 1253401) (lf 103916399648923) (lf 139103053766813) (lf 3211577)) (node (lf 1417385) (lf 7047028745) (lf 1080992019110232232) (lf 3441003))) (node (node (node (lf 11208351879) (lf 131951865233436) (lf 11208351879) (lf 11208351879)) (lf 15906218125) (lf 133605361344659) (lf 139104933028021)) (node (node (lf 1187857) (lf 128657491050586) (lf 1187857) (lf 1187857)) (lf 12685058197) (lf 123709622395033) (lf 3195139)) (node (lf 50031738707987) (lf 103916399665309) (lf 6376054863) (lf 3342661)) (node (lf 100617059360903) (lf 12175328519691929477130) (lf 1941613) (lf 3473779))) (node (node (node (lf 2885787659) (lf 119858981978166) (lf 2885787659) (lf 2885787659)) (lf 96218677297294) (lf 16443449557) (lf 2039929)) (node (node (lf 14161207443) (lf 131957099724906) (lf 14161207443) (lf 14161207443)) (lf 12416639143) (lf 121510733439131) (lf 3375385)) (node (lf 14698373275) (lf 1745101) (lf 1892455) (lf 3490135)) (node (lf 11342766217) (lf 7315497035) (lf 139104396091565) (lf 3375485))) (node (node (node (lf 7453250302387237781643) (lf 133053390143546) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1466419) (lf 119311441649815) (lf 136905641238713)) (node (lf 47832447000599) (lf 136901614297269) (lf 68725987057749) (lf 3375405)) (node (lf 1237135) (lf 118210990497927) (lf 1908841) (lf 3539297)) (node (lf 58827831861259) (lf 13893189774) (lf 16175136944) (lf 113259361976336)))) (node (node (node (node (lf 1105927) (lf 128653061865496) (lf 1105927) (lf 1105927)) (lf 7315234859) (lf 63228026216531) (lf 66528306159701)) (node (node (lf 113809185431687) (lf 136353267253326) (lf 113809185431687) (lf 113809185431687)) (lf 1482805) (lf 103972048137830297449857048) (lf 1056863)) (node (lf 10330573028832560988168) (lf 103366643826858) (lf 123709890863261) (lf 3473723)) (node (lf 1368103) (lf 14564270217) (lf 59930564976683) (lf 3178861))) (node (node (node (lf 13356032135) (lf 113261375242286) (lf 13356032135) (lf 13356032135)) (lf 11142112670088899674126) (lf 1089990970819895442) (lf 1135043461982617780)) (node (node (lf 11879456911) (lf 138553095848026) (lf 11879456911) (lf 11879456911)) (lf 34638441930803) (lf 9150593986187843240088) (lf 3326211)) (node (lf 10537361547) (lf 139100906021021) (lf 8657838169) (lf 3162443)) (node (lf 819750800968704134) (lf 120410282221707) (lf 68726792478765) (lf 3277173))) (node (node (node (lf 2885902347) (lf 131953610063926) (lf 2885902347) (lf 2885902347)) (lf 11216124826914795126824) (lf 9003002018649834406036) (lf 70926621024345)) (node (node (lf 7748434236364146507923) (lf 133057014022256) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12282388631) (lf 990912328639266970) (lf 3522845)) (node (lf 1286173) (lf 56630151028807) (lf 1612345848116297798) (lf 3391835)) (node (lf 15637815465) (lf 14832738507) (lf 1135037413930401964) (lf 3359103))) (node (node (node (lf 918820095555379338) (lf 1753174) (lf 918820095555379338) (lf 918820095555379338)) (lf 63225475784723) (lf 14430134423) (lf 68727329235005)) (node (lf 10268893331) (lf 136901614280857) (lf 68725718556701) (lf 3457327)) (node (lf 1286289) (lf 127008023044231) (lf 66527500754985) (lf 3408231)) (node (lf 102816082665643) (lf 6510207049) (lf 63228563054643) (lf 126453501706256)))) (node (node (node (node (lf 4764852231) (lf 138548666662936) (lf 4764852231) (lf 4764852231)) (lf 11879686315) (lf 12470404365078758055954) (lf 68727597867093)) (node (node (lf 11745222795) (lf 126458199326806) (lf 11745222795) (lf 11745222795)) (lf 7852236853) (lf 123709622509769) (lf 8658067577)) (node (lf 12416393353) (lf 1548349) (lf 8265136760400524181660) (lf 3211583)) (node (lf 30239724199943) (lf 50033081294923) (lf 1630362445917274154) (lf 3285391))) (node (node (node (lf 40133852274697) (lf 128654538260526) (lf 40133852274697) (lf 40133852274697)) (lf 97318524510351) (lf 7852433491) (lf 2039991)) (node (node (lf 3422740499) (lf 133055940280416) (lf 3422740499) (lf 3422740499)) (lf 30239992635415) (lf 51133398278171) (lf 3482023)) (node (lf 120407060603027) (lf 1135011022027194524) (lf 1859683) (lf 3440975)) (node (lf 1384489) (lf 129207314768011) (lf 13429734148749316948012) (lf 3375481))) (node (node (node (lf 11476770955) (lf 1523770) (lf 11476770955) (lf 11476770955)) (lf 132503030849705) (lf 48934106488855) (lf 13872528070710125068344)) (node (node (lf 810733705035423890) (lf 138554706460786) (lf 810733705035423890) (lf 810733705035423890)) (lf 31339772813337) (lf 1810525) (lf 3260709)) (node (lf 10478164998020038606860) (lf 56630151012359) (lf 15638257891) (lf 3539291)) (node (lf 8560118009301034123400) (lf 1062970472097464460) (lf 7584194665) (lf 3473791))) (node (node (node (lf 43431850270731) (lf 1917034) (lf 43431850270731) (lf 43431850270731)) (lf 63225878437907) (lf 53332287348821) (lf 14020102025498287898684)) (node (lf 14429659287) (lf 1531963) (lf 123709890978005) (lf 3309875)) (node (lf 1843345) (lf 1035945575462789254) (lf 13282196226605859799080) (lf 3539303)) (node (lf 129205167038635) (lf 7583948817) (lf 1666395090623021106) (lf 136349106503696)))) (node (node (node (node (lf 9597689991) (lf 117658213859356) (lf 9597689991) (lf 9597689991)) (lf 12685025453) (lf 133605361361107) (lf 139104933028083)) (node (node (lf 13892706439) (lf 136353804124246) (lf 13892706439) (lf 13892706439)) (lf 16443154611) (lf 136904298930389) (lf 8658034785)) (node (lf 50029725442067) (lf 68723570860077) (lf 6510338135) (lf 3195205)) (node (lf 10847144907794660253702) (lf 50033081278475) (lf 129758144512202) (lf 3482023))) (node (node (node (lf 900812294115631238) (lf 102266795671606) (lf 900812294115631238) (lf 900812294115631238)) (lf 96768768688294) (lf 14564368595) (lf 1892567)) (node (node (lf 12013707411) (lf 131956831289446) (lf 12013707411) (lf 12013707411)) (lf 11437260579666835849238) (lf 12765570287955624935450) (lf 3211535)) (node (lf 12550627475) (lf 1432179320012849198) (lf 133606435250403) (lf 3359063)) (node (lf 7046897705) (lf 1053962173398212746) (lf 132507057873069) (lf 3506553))) (node (node (node (lf 13624270987) (lf 123157785346106) (lf 13624270987) (lf 13624270987)) (lf 797232803100295312) (lf 12617996333166656798742) (lf 16712016089)) (node (lf 30238247673875) (lf 66524279136281) (lf 53332555816989) (lf 3162411)) (node (lf 14832345237) (lf 118211393167559) (lf 15504007367) (lf 3408225)) (node (lf 58827831877675) (lf 12322848423038629232654) (lf 132507057856689) (lf 85771570872336))) (node (node (node (lf 43433863536651) (lf 2064508) (lf 43433863536651) (lf 43433863536651)) (lf 102816485367955) (lf 53332287348761) (lf 139104664395965)) (node (lf 12282159239) (lf 11584834534455803985946) (lf 139103053766869) (lf 3424567)) (node (lf 123155772539024) (lf 7047028807) (lf 136905372803273) (lf 3309929)) (node (lf 129205167022219) (lf 6510157841) (lf 134706483716275) (lf 100065759117336))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x236e3f2824d1059 0x1bb246ec7d10ed9 0x1741f348df8f7a 0x22c42b488b891c3) (w 0x2396246880c91c7 0x234445a848d1021 0x230c47288b091cf 0x23a63de87ba91cb)) (q (w 0x1e763dd87bd0f39 0x1d8224ec49d0691 0x23b63dd88eb8f7a 0x1a52477c5690ca5) (w 0x1eda478c6bd0f9e 0x1f443e748f38fa2 0x23d634a875d0f9f 0x23bc2a788dd0f6d))) (q (q (w 0x1f4438448f78ad2 0x22fc20187ee91f3 0x1c943ad86d891f7 0x1dca47ec341030a) (w 0x24062aa88ff8d6e 0x1a543e7c7cf0f6d 0x1bea482c8ef1207 0xec426648f391e6)) (q (w 0x24261b483e2920f 0x134c485c05b07cd 0x7ec123490d8766 0x24460cc822c921f) (w 0x209a489c1d90625 0x1a5248ac8a909be 0xd2c1f549178fb2 0x246e1a583e89233)))) (q (q (q (w 0x20b248ec4030fc9 0x109c1de491f8676 0x147c4494921801a 0x148c45149238a3a) (w 0x8ba491c923112a 0xa1c006492583c6 0x1bd63e186f4924f 0x1622494c10302d5)) (q (w 0x1022aec38b0aba 0x1e742ee492b8042 0x874342492d8cb2 0x5e4439492f8432) (w 0x21cc27d887e9263 0x16ec2f0493390e2 0x1d643da8720926b 0x167a279c4f30682))) (q (q (w 0xcbc42b49378b76 0x1f2c3af493990fe 0x1af43e3493b8f92 0x1d8e3b28762927b) (w 0x1cea39cc79f0e71 0x1ad437f473b8eca 0x4dc09d800c927f 0x4ee3e8874c826f)) (q (w 0x1ae438849418eba 0x250e3e5870a8e23 0x21fa388c7110ea9 0x24c649889458d36) (w 0x324a3c13b0f8d 0x1f5434a4949884a 0x143428483488fab 0x25361d9886c9297))))) (q (q (q (q (w 0x220a24ac4950939 0x220a24ec8330146 0x1bba419c00d0132 0x264442494f8d6e) (w 0x2640064951801a 0x254428f888112a7 0x1484293889492ab 0x20d24aac95512af)) (q (w 0x13524acc8850146 0x147c437495b9292 0x28c418495d90e6 0x257e4ac851f1102) (w 0x5044b0c1450019 0x1494293889312c7 0x22ec28e88ae92cb 0x25a63e886fa92cf))) (q (q (w 0x1d0a35cc6b90e05 0x1f4439f496b8f7a 0x1f5a4b6c7b70e7f 0x1bbe34a86ef0f3e) (w 0x1aec378496f8462 0x25c63a482310de3 0xd224b9c96b0e6d 0x11f442949758a06)) (q (w 0x1f224bbc849108a 0x1f1436949798f96 0x5aa383c1850e0e 0x28c121497b8146) (w 0x25fe38e834092fb 0x1b6a4c0c2d1048d 0x134a358c1850d62 0x31c26846db8766)))) (q (q (q (w 0x26160a3816a9307 0x261e42f851f10b5 0x20ba4c4c1f90019 0x324c5c099012e) (w 0x263e0a1898d827e 0x5aa4c8c1fb047d 0x26560a18993812e 0x20b24a9c95310d9)) (q (w 0x21040518997867a 0x7ec2d1499990da 0xbf44a186fc9337 0x1edc32b499d8582) (w 0x26863e5874e933f 0x269625e89a38e82 0x14d24d3c69710f9 0xda41f449a99296))) (q (q (w 0x26b634e887c9357 0x26be439869f10f9 0x154c4d8c8ff0e89 0x1bfa4dac45f1367) (w 0x1ef439b48df91be 0x26e60d48246936f 0x26ee460840f1149 0x26f6438840f10f5)) (q (w 0x21c24dfc5690aa5 0x254c43781410a46 0x14e4459496592ca 0x1f663b287d89383) (w 0x228a4e1c38d0bcd 0x208e41188bb09ca 0x168a4e2c57b0725 0x1e0a4e3c219044a)))))) (q (q (q (q (q (w 0xdb41f447838fa2 0x272e2b385e69393 0x179c45a49cd8cb2 0xc4c064828a939f) (w 0x1ef43d249d1861e 0x159c47189ce93a7 0x1e8435e87b70caa 0x22c429c868f0be6)) (q (w 0x22e445d860d1166 0x1f463e887a0939f 0x179a4eac5a70bc5 0x16242f349d783a6) (w 0x17942e7834313b3 0xfa24ebc9d713b7 0x5b419b49dd86d6 0x61c0c582f493bf))) (q (q (w 0x278e1e783ba93c3 0x28c4f2c4d109aa 0x27a6115849d13cf 0x97a4f5c2830621) (w 0xdac01849ed8396 0x27c628e887093df 0x1484436809f0019 0x148443649f390e6)) (q (w 0xf8424a847293eb 0x109407884d50752 0x1e0e3c187c693ef 0x1f2c37e49f98b26) (w 0xf8c23584d493f7 0x19d449e87a093fb 0x1a3c13983210be6 0x27fe1b583ea927b)))) (q (q (q (w 0x11142394a01801a 0x13441d483e10a36 0x3f40a0842509aa 0x28163db86589407) (w 0x1eec33a86b50f99 0x134402e89e28f77 0x21640a3831509aa 0x17c41338273080a)) (q (w 0x3f400649e38be6 0x5ac1d98a078202 0x27740064a0989aa 0x2302505c141028a) (w 0x2272506c63f0c76 0x283650688970c72 0xc42507c02d07d1 0x1ee2508c29b0542))) (q (q (w 0x28563388a1392f2 0x28260b5846f1411 0xe5448c4a0b9416 0x285e31a895c9233) (w 0x78c11988df0575 0x155250cc69304e6 0x1e8c3b985f708b2 0x1bf438086b30d6e)) (q (w 0x81222cc6930576 0xc4418a8a1b8432 0x26404f898f143b 0xc5402e8a1a943f) (w 0x14944514a1b8622 0x287c0a38a21910a 0x1f0c3514a239436 0x61400286d1144b))))) (q (q (q (q (w 0x28a60ee81e5144f 0x22dc50c8a2310bd 0x28ae133822b00ea 0x15da516c60f0cad) (w 0x442517c1850b5a 0x16e430985f10872 0x28bc0c081c10ad6 0xe6c1a08487145a)) (q (w 0x3b40f285950b32 0x1e3c35386c3000a 0x1aac368871d0ef2 0x1cac39686a50d52) (w 0xdfc00d835b0e52 0x1dc415f85510aaa 0x1edc3c287a30dfe 0x1af435986b50d8e))) (q (q (w 0x1a3c37486eb0dda 0x14e428f85210d26 0x60650b887c8223 0x79642c80930fc5) (w 0x76413381650629 0x9ac088823310ae 0x1d43498a1904ea 0x218a088ca2b10f6)) (q (w 0x14841398889143e 0x8ac08888b31192 0x123432b411184ce 0x10e631d895c8737) (w 0x116444a41118222 0x151c4e785390c6a 0x27c4a844599166 0x255c4428a23050e)))) (q (q (q (w 0x217c22c88b70c76 0x8cc11588b303c6 0x1ad437682310492 0x1d408882bb0dfe) (w 0x179c44d44598d26 0x1fa42a8824d0ace 0x220444e80930a72 0x185446c46ab8492)) (q (w 0x1a9436881850c22 0x10dc0de84170e7a 0x14e42fb85f30aa2 0xa7414580b510f6) (w 0x27c4c783150626 0x14e44f144178c6a 0x224444688830c1a 0x1aac31a8417111e))) (q (q (w 0x1bf435987a3055a 0x76438086b70ee6 0x148428e82310416 0x8cc22c84390a3e) (w 0xaec37f86b50dda 0x215c03a86930222 0x1bb4119887703c6 0x44415d86ff0d6a)) (q (w 0x1e8a088c0750d26 0x10944f244178f96 0x274451800d0282 0xf642928957012e) (w 0x27a221cc959106a 0x2740068141084a 0x11664c5849d105e 0x99c32b88f30575))))))) (q (q (q (q (q (q (w 0x57c3fe80cf091a 0x109450189f709a2 0x34306814101fa 0x27c41c883d1076) (w 0x18d431d84590146 0x14844af849d1316 0x1a3c08884390a3a 0x1f443db41118d26)) (q (w 0x123413386570be6 0x13440af87fd019e 0x3f42128a0313ee 0x3429c860d0282) (w 0x20dc41c883d1076 0x18ec22c80a3013e 0x257c24e898b0c6a 0x1a3c21c851d0a42))) (q (q (w 0x21d2088c1110332 0x9242f2415f8c7e 0x4440af895c8d57 0x1834319889e8223) (w 0x1b0e50688a1112e 0x444396c6431081 0xa0c50f411192ba 0x1ff62d385e08ef3)) (q (w 0x20d63d187cb0edd 0x21b443889f71005 0x27c436483792a6 0x148428e8165106e) (w 0x191408882df10e6 0x17a415686470a8e 0x57e0af886e8223 0x604439851f0222)))) (q (q (q (w 0x20e6306887e8223 0x16042f341818302 0x20f631d887a9077 0x147c088895790de) (w 0x18f444e411190e6 0x18ec4284959908a 0x2572428c9590c86 0x12088c1110e5a)) (q (w 0xf9a4acc6a50d46 0x3ec00649cf8766 0x1e6a4f4c0ff13c7 0xbc1f4479b92f2) (w 0x5044c1816a9407 0x285e30685f49307 0x1baa50fc217040d 0x273c4f44a238f96))) (q (q (w 0x280e50182469457 0x287e1238a1f0489 0x282a517c4410a35 0x2232088c95d0222) (w 0x210a505c8b70a42 0x223a518c8490a42 0x22ea519c8b90a42 0x134251ac8910a42)) (q (w 0x27d44394a37828e 0x28ee03284d49473 0x220a088c1111471 0x2886510851d0a42) (w 0x21ca51ec9dd131d 0x4460888a3f93e2 0x76433a87830b31 0x1a3c1888315062e))))) (q (q (q (q (w 0x166418b89128f07 0x1ad43e387870cea 0x17cc3d087a50d7a 0x135c1ca878304ce) (w 0x1e0e34784d109aa 0xc0a489c199057d 0x8ca520c69304e6 0x1aec3894a438332)) (q (w 0x167c2d386768d77 0x207c2a184ed0642 0xfac1b5836d1142 0x19d2389c51f0d1e) (w 0xc845198a458c1a 0x28d440e863509da 0x4cc00687131102 0x1484088868f0282))) (q (q (w 0x2082389c5e90a3e 0x34339812d0642 0x167c1b5860d0b4e 0x18fc2a183eb115a) (w 0x248c4b38a210c6a 0x1474088868f0e26 0xc8433a47138bd2 0x195a523c68f09da)) (q (w 0x11d44048a4985be 0x4041b5847302da 0x291c410812d001a 0x22b430685f5080a) (w 0x248c4b38a210c6a 0x1edc139851d0d1e 0x1e9438486bd0f8e 0x28ca4b3c70d0d6a)))) (q (q (q (w 0x207431a8a470c1a 0xec40998881146a 0x444030871312ce 0x1af43e3851f0a42) (w 0x150c2cf47138e12 0x282440f49678762 0x28244364a47903a 0x2022525c52112ba)) (q (w 0x18d407b88ad05be 0x37415e8a4b1246 0x1474349871302d6 0x1c2c35986fd04e6) (w 0x127452188a48e27 0x20da525c0750d26 0x20bc16f8837813a 0x101426a83b1111e))) (q (q (w 0x147408881810bea 0x20ba0c0c6350a42 0x20de290851d106e 0x256e1d8809f12b5) (w 0x223c41b860d0735 0x1a3c0c0895b146a 0x1af43db82730222 0x1c3435a87a50e12)) (q (w 0x18fc525863500ba 0x1c2c35986eb0e26 0x60628e852103b2 0x3404e809f105d) (w 0x292c02e81810282 0x1acc37587130c7e 0x147429081d90e16 0x221c10e89668303)))))) (q (q (q (q (q (w 0x8ac11981990402 0x1a4c31f8a4b0302 0x764290851d0222 0x1acc37582f70bd2) (w 0x1c4c02e80750e16 0x17cc29b859e8303 0xec410086c3043a 0x220411582330332)) (q (w 0x444349892312be 0xbdc0ec851f0a42 0x1c2c35986eb04e6 0x1d438686b50f4a) (w 0xe6a389c71300ba 0x604389439b85be 0x1744ad886c8303 0x32389c5210222))) (q (q (w 0x3f441bc46f1476 0x21c4389816b0202 0x290408d895d0a3a 0x150a0c0c1d90302) (w 0xf4c2cf83e30abe 0x33418881610a36 0x13542698441085a 0x220442d83b1028e)) (q (w 0x147c29081111246 0x256e4ad89f48e27 0x44400580fd02d6 0x257e2f481810e26) (w 0x4440b5805d12b5 0x256e2f481810e26 0x257c4ad8101106d 0x20de2f481810e26)))) (q (q (q (w 0x341d8809f13fd 0x51c030814110b2 0x1c4c2908111106e 0x27720c0c5e90302) (w 0x256e4c78837813e 0x27c24afc0dd02d5 0x190c42341818302 0x28c4ff49679246)) (q (w 0x1840a08201001a 0x167c10e89fd028e 0x210c4ffc5430762 0xf9a51ac6430c7e) (w 0x1841008a3b8146 0x167c10e871305ee 0xec442286410a86 0x14842f48a351102))) (q (q (w 0x14740c089670a3e 0x25ec1004a4d8222 0x1104216800b01f6 0x87452684d509a6) (w 0xbdc32085430b3e 0x220438988450762 0x17a40c08967146a 0x147c290851d0222)) (q (w 0xf9c04f89548303 0x4441d884d5084e 0x293604f83e6946b 0x1840a08a4f801a) (w 0x220444e83b1146a 0x147c0c085210222 0x18ec4ff888c913b 0x151c2908111113a))))) (q (q (q (q (w 0x227628f8181141a 0x22ae491863b1155 0x60628e8181113a 0x22341d885430b49) (w 0x248e0cc8554913b 0x1af4123876d1062 0xfac3e3834b005e 0x34190809f0cee)) (q (w 0x51426b8987103e 0x13340a381410266 0x14dc30085a709aa 0x22041d885a50b46) (w 0x22ac44e863b1142 0x1a3c50688510a8e 0x147c290851d0222 0x135c33848318302))) (q (q (w 0x50435e84d30f8e 0x27c2f989550f42 0x1b0c42283eb04e6 0x169c2a386410abe) (w 0x16942d185370a86 0x228444087130762 0x147c29081110d1e 0x1b0e41885e90302)) (q (w 0x1694389c3b113e9 0x17a4361863f0a86 0x44641881110302 0xbf40c0c8f90f8d) (w 0x44608889f08d87 0x21ca418c6b70e01 0x18c2d241118222 0x1b0c33a485180c2)))) (q (q (q (w 0x152c15d46c38642 0x2276349868f0caa 0xf9a4aac3b11499 0xec44fe49878762) (w 0x17402f85a493fb 0x222e201888a93ff 0x1962506c5691409 0x16ec2d04a358ad2)) (q (w 0x28fc389887294a3 0x294e30586828e27 0x295630583170d0d 0xc41c781cd0085) (w 0x16ec3414a5788ca 0x5040b28a0094b3 0x148443689fd028a 0x1c4e389887312ba))) (q (q (w 0x27f642486371171 0x280631986310a85 0x296e31e86410a85 0x802389c713147d) (w 0x13fc4ba4a5d8622 0x135252fc4cd12eb 0x11ac1b38a6192c6 0x131c237816a86cf)) (q (w 0x299621284d494c7 0x24ba521c6931485 0x18aa533c18b0c56 0x4dc2684a69888e) (w 0x169c52941378a0e 0xca41454a6b8be2 0x1342536ca1b0626 0x1e7c3c44a6f8292)))))))) (q (q (q (q (q (q (q (w 0x1a0a539c70f14e3 0x90a53ac6890552 0x90a53bc219043e 0x29ee0d98a798386) (w 0x91c0e1802b0365 0x1841234a7d8486 0x20c43b94a7f943e 0x140c1b383489063)) (q (w 0xf9c51084cd09fe 0x18aa540c46b0222 0x2a0e34486830552 0x13241a38a8587a2) (w 0x1c4c0888a210776 0x2a1e031863b0c6a 0xef41a383cf1509 0x18ec31a87130222))) (q (q (w 0x2a1c1b5800c950b 0x2a040318a850282 0xbf2540c47102d6 0x29cc17f4a8584e6) (w 0xfa45434a738b2e 0x14744b34a879502 0x28c44248a091513 0xfa45104a8b8c86)) (q (w 0x445144a8d9502 0x155414c80d10382 0x43c1cd86590b32 0x1edc3c28773021a) (w 0x1af435986b70d8e 0xafc37d86fd0e02 0x14e424682df0332 0x22244438805105e)))) (q (q (q (w 0x4dc5238a331416 0x1a3c2908a8d1412 0x114438981110d26 0x3741ca863b0c6a) (w 0x29f454580f708de 0x40407e800d00ca 0x190c31f8a8702d6 0x1f2c3c2401190e6)) (q (w 0x135214cc6fd0383 0x27d21cdc16b08de 0x21cc540801107d6 0x110c216401192ba) (w 0x18e42a086088d8f 0x20be14f828a8ee7 0x27d607980ef0019 0x1e1a504c5390b31))) (q (q (w 0x17c42c987a50f7a 0x282e35d82fa8f4b 0x5fa519c57b0bc1 0x63c2b24a478126) (w 0xf40e385649503 0x1e124e2c9c50af6 0x16641178a239446 0x27dc5234a878d26)) (q (w 0xcbc4528887148f 0x1474290898f0626 0x4408888b110c2 0x27c2545c0090c7e) (w 0x44049817f13ee 0x279451049f192ba 0xc4c19780cd13e2 0x8ac3898111143a))))) (q (q (q (q (w 0x270c23949f18016 0x9341f0897510ca 0x79421284d509a2 0x4444f8885d10b2) (w 0x9244ae80fd0022 0x21720f2c5210a3a 0x14740f28141131e 0x66411888730012)) (q (w 0x2a2c00880750d26 0x27dc0bf41e592ba 0x263c189832f12ce 0x212441f80930a3a) (w 0x44400481e51462 0x7964ae86430022 0x259e31d864314d9 0x259c42c852110bd))) (q (q (w 0x444006805b0132 0xc52518c0110e26 0x14744194a6d828e 0x28841ec809f12a2) (w 0x148404f88589067 0x2546008885f1462 0x20cc4a8814712cd 0x20ce00887130222)) (q (w 0x13441e78a470775 0x2c008871309aa 0xcbc51f895192ba 0x44450d8313019a) (w 0x8ac41980110e26 0x169c2c9496792ba 0x135443283950bc2 0x21742b38569084a)))) (q (q (q (w 0x66428e85390aa2 0x20fc42f886710d2 0x18ec31a864312ce 0x1bac35987851516) (w 0x79437686b50ee2 0x7964ae822b1066 0x4fc42e851d10bd 0x20cc0f28a1b8282)) (q (w 0x764115895d03c6 0x9242f388c69067 0x1ad437682310806 0x11cc15d838d0dfe) (w 0xf844ba82df04e6 0x1354268880f10c6 0x50421289f713e2 0x24c503800d0fe2))) (q (q (w 0x229c4448099013e 0x232428e85210332 0x22cc42688cb117a 0x44434981d91066) (w 0x190c00880750e26 0x257431d863f0c6a 0x2409b89509067 0x23264ae84250222)) (q (w 0x2546458851d1149 0x28fa4f8ca891091 0x147445548c99192 0x1acc3858a41116e) (w 0x25444f88a430dd6 0x1d4464811b0282 0x18ec31f86430022 0x218a419c83312ba)))))) (q (q (q (q (q (w 0x286c38981e512ce 0x112c34441e59066 0x24bc10e8a671067 0x2c0f282050432) (w 0x18ec31a87130222 0x420f2c22b12ba 0x26451c48ab93e6 0x7960f288ab0022)) (q (w 0x1cf638e87c30e79 0x10944fb813702fd 0x27c049800d0282 0x148422c849d1316) (w 0x25740f284390a3a 0x4600887130222 0x1cba088c5670a9d 0x5d440141378f86))) (q (q (w 0x39c21cc01103cb 0x116634986fd057a 0x792389c4fb0a69 0xec426a472f81ce) (w 0x22a424189cc9157 0x18cc1268249115a 0x127452587eb045e 0x148c29386930d1e)) (q (w 0x24c03a87b90dd6 0x23260a0800c893b 0x2546438814710ad 0x284415486690c89) (w 0xd2419b838b06c2 0x13dc27d84f907d2 0x283c08289830a66 0x91410b88570622)))) (q (q (q (w 0x5ac0088171048e 0xec450e885692cf 0x21c44e7896707ce 0x15641f1496792a2) (w 0xec443a88790bce 0x8bc12488db143a 0x1274416819910ae 0x259c03a80a30132)) (q (w 0xafc0c7817712a2 0x1a4c21c810701ce 0x1bf437585230022 0x9cc13382ad0bd2) (w 0x41e293886d08b2 0x159c21cc5e710f1 0x8bc32c8459849a 0x200c3f2882d0906))) (q (q (w 0x5d40bb80a310fa 0x1a4c34788410c6e 0x1d43dc86eb0022 0x1566051882c893b) (w 0x1bac3498249045e 0x1276083849d00ea 0x21c451584c902d5 0xfa41c485351082)) (q (w 0x41c2918011093a 0x25463478a34820f 0x24cc19085a90ced 0x22724b3c68f09ae) (w 0xb7c2d385f3142a 0x150c43e85a10c1a 0x18ec31a884110f6 0x200c26884d70c86))))) (q (q (q (q (w 0x21c44378175084a 0x1484292852710e6 0x59404b886d001a 0x1bec34780a3013a) (w 0x21ba44ec5470f42 0x39c43e898b8c6a 0x1a4c15d82c105be 0x134c0658960939b)) (q (w 0x29742d249f1899a 0x6240668543066e 0x6c426a8427030e 0x28c04c896512a6) (w 0x13ec1a4836107ce 0x27c427e84f709f2 0x21b41d8895d005e 0x21bc29188710a4e))) (q (q (w 0x149c43683b107c6 0x27ce437852310e2 0x21bc29383e310d9 0x28562f0887893ef) (w 0x21e250dc5a70b52 0x14e4306848311ee 0x70c43d887d0bce 0x6d40d884270c6e)) (q (w 0x21dc34780a312a6 0x24cc26a834b13e6 0xd8443a838b0a3e 0x13e41a481751006) (w 0xbc4b184d309ee 0x21b4291887113ee 0xf9c4ae886f0a4e 0x23de437852710da)))) (q (q (q (w 0x21b2510c2df10f9 0xbc2938a2b87d2 0x1a2443f4a3190de 0xcdc1884a358b4e) (w 0x29f40c38189040e 0xfa42b181b50366 0x3140b884d109f6 0x340b580c701f6)) (q (w 0x27cc4ae8a3112c6 0x149c43688f70766 0x28c6437852310e2 0x78c18b89d110ad) (w 0x18342d485970ce6 0x1a0a51cc87b0d1e 0x24cc43f853514d2 0x1acc3e387851472))) (q (q (w 0x8c437486eb0d7a 0x179c43c85cd11b6 0x6240e1887d040a 0x156c31c8633030e) (w 0x63c34981b5035e 0x27cc43b851f12ba 0x21c41d483b3072a 0x27c05180750a46)) (q (w 0x21b451885590126 0x156e47b886f0a4e 0x179c543824d10f1 0x14e40e181c903c6) (w 0x21ec43a81b110ae 0x156c31e86410ef2 0x1d41ca89f310ee 0x27c4a985590146))))))) (q (q (q (q (q (q (w 0x28c404987e511ee 0x936437852710da 0x156e03180cb0019 0x23de21f84410a69) (w 0x21c44f9c4cb02d5 0x190c1264a318a4a 0x16641ee85549473 0x1acc35a87850ee2)) (q (w 0x78c11986eb0dda 0x21e21eec6930a72 0x1ef43b84a3f87ee 0x291e27c83488f7b) (w 0x206a525c4f70a69 0x11141a44a5d8642 0x2a1e29c855494cf 0x28e4544ca3b0369))) (q (q (w 0xf92545c24d1212 0x2a2c546c027005e 0x11cc29984cc9517 0x21c4530802b005e) (w 0x21b4290852510e6 0x254a530c24d1516 0xf9c4a9c86d013e 0x21c4292886d1517)) (q (w 0x2984126841b083a 0x24245468a88951f 0x242651c824d10da 0xe4a544c09714c5) (w 0x6bc1b281c9038e 0xd2424b8a89036a 0x28e44f8800d09f2 0x14944388425151e)))) (q (q (q (w 0x2a261268a611212 0xc84305868710fd 0x1e8c17e85f5062e 0x273437e86b30e16) (w 0x215c40d880304e6 0x46c0a3813302ea 0x2a24013839b14c6 0x1494438842310f6)) (q (w 0x9340c786931212 0x29842028a391082 0x21b42128a8a8f47 0x21cc28e852110e2) (w 0x1e8e1268a610f46 0x9cc386893f1399 0x200c31d887b1482 0x21c428e887302ea))) (q (q (w 0x46c4c7814110ae 0x1940068a0702d6 0x9340c7824303b2 0x70c3d18a391082) (w 0x9341b481b50366 0x5aa484c02f1472 0x6d2520c02f12c6 0x292c1a44a6194f6)) (q (w 0x1941d78a6106ca 0x21c45208a0708ce 0x21b4290852510e6 0x1e8c51c824d1212) (w 0xfdc3f24365805e 0x13ec2e885a088cf 0x18ec26885e70a86 0x8ec11c81870776))))) (q (q (q (q (w 0x6d40d983430716 0x3421283e106ea 0x21e2484c02f00be 0x18fc4844a4188ce) (w 0x149443988710282 0x17c436800d0a42 0x934017836507c2 0x9321b2c7a31472)) (q (w 0x14cc26849098c7e 0x21c4212814108e6 0x21b4290852510e6 0x24240da8a070146) (w 0x28e4126805f001a 0x5aa0dac3650f46 0x149451549098282 0x934503890910e2))) (q (q (w 0x292e00681b506ca 0x6d4032863f14c1 0x292c3d1824d1472 0x292e0c58264836b) (w 0x6d4013836507d1 0x25442b38a1494c3 0xf4435e87b70cb2 0x125c4e683490df6)) (q (w 0xb7c13984750922 0x132c401885708e6 0x21f443a8175028e 0x18d431f816b10f6) (w 0x149443988710c76 0xac530886d0a42 0x1e8c1b281b5004e 0x63c1268a391082)))) (q (q (q (w 0xf7443b41b58d1e 0xeb4436819900fa 0x9141a483e9105a 0x11cc52b838f0922) (w 0x190c42081b50062 0x18fc43a863b10f6 0x5dc3f2896302ea 0x5ac0a388570022)) (q (w 0x9342328534849b 0x936008816b0992 0x9cc43f860d0d85 0x14d442b84d71296) (w 0xdac232835f131e 0x46c0b8881b07d2 0x21c4292886d02d6 0x44349868f049a))) (q (q (w 0x18ec43d86431082 0x28aa126c63510fa 0x934518824d08d6 0x17940e78588849b) (w 0x16a443c83658bc2 0x1adc3c485970b4e 0x1a4c19082ff0e1e 0x169c18b8a7287bb)) (q (w 0xf7443f86830d0e 0xd2429a849f088e 0x78c1f4836d06c6 0x215c43b8a1f105a) (w 0x51c40d83b10752 0x46c03189630992 0x5ac0b8886d10e2 0x93443785270a46)))))) (q (q (q (q (q (w 0xe540da86930022 0x124424b8348849b 0x1ade252834887bb 0x18344cf46c3887e) (w 0x1a0c37d887f0d7a 0x9fc1338a69139a 0x66450c8857143a 0x210443d887505be)) (q (w 0x1a3c321863b0c7e 0x21f423a8877105a 0x5940ba84991006 0xf3c1e883ab0a6a) (w 0x148c437805f00ea 0x93405183d912a6 0x15a41e585b48df7 0x1a41258553042a))) (q (q (w 0x1e3c395818506b6 0x1a9c35286a90da2 0x9ac07180050d46 0x13044e682bf0246) (w 0x1b9c3a786ff0ee2 0x1bb435e86b30d6a 0x290c0db86e90dd6 0xc5c19481d9031a)) (q (w 0x1a4c1888315065a 0x21d40cc863b10f6 0x210416f866b0c7e 0x21bc31a887d0c86) (w 0x27ec3a740698a46 0x49413984c1139a 0x200c1bd806910ae 0x5d41a4881b0a32)))) (q (q (q (w 0x10142ad80cd02e2 0x14d423984d70882 0x21ec43a819907ba 0x190c31d863f1082) (w 0x2d437d83bd0b16 0x27c4a9882d0fca 0x148c43780a30126 0x17c03a839510e2)) (q (w 0x1a612683e107b2 0x1aaa071c3dd08e5 0x8bc43c81b78b4e 0x1f1c37589670cee) (w 0x1c2438586bd0d66 0x78c26b86930d1e 0x210210ac9330642 0xb4c43d835b84e6))) (q (q (w 0x36c15582a30ee6 0x85417d8267019e 0x6d434981e30642 0x85640d893310ee) (w 0x21d4260c63310f9 0x127452182df0ab7 0x156443780750dd6 0x21d44e28878893b)) (q (w 0x16642cb85390b52 0xe5424e86b30f0a 0x200c04f809307c2 0x19dc3cd85dc893b) (w 0x21e42b388db0b52 0x89401e85e50726 0xc5c19b8187043e 0x151424e81d90626))))) (q (q (q (q (w 0x249c13f884110f6 0x85442b8779143a 0x17c03a868f02ea 0x13f426b83b110ee) (w 0x14a425a89330992 0x156427b834909f6 0x254c04f80930146 0x1a41d484c501c6)) (q (w 0x14cc1ec824d07c2 0x1e143e58106842b 0x14e4169859905aa 0xe342b288750c8a) (w 0x1b0c43d85450692 0x134449080cd0842 0xf8402f8395036a 0x27c43783b110ee))) (q (q (w 0xf740b283d912a6 0x85403483a90a6a 0x3342684107849a 0x7640f18857062a) (w 0x15644a98165020e 0x1a41d88877042a 0x1a6008824d07b2 0xfdc083c5a71429)) (q (w 0x1ee435987c90ce2 0xc5442b42158d1e 0x227424ec26704e6 0x167433887c70d7a) (w 0x15a443c85e10b4e 0x183416f82150caa 0xeec40187e5014a 0x5d40bb84d71266)))) (q (q (q (w 0xdd426883430716 0x1a3c235802912c6 0x1484439824d00be 0x190c420852510e2) (w 0x18d443e863b10f6 0x149c437863f10ea 0x38a10ac06910da 0x1342235c3cf098a)) (q (w 0x14d22dac46b02ca 0x11ac2da86a388c6 0x21cc438886f042a 0x21b429085250a4e) (w 0x14d2034c24d00d2 0x169443b421587ba 0x11ae0f18856849b 0x27dc03486a30999))) (q (q (w 0xf8a2dac01100d2 0x1494351c86d00d2 0x41a2dac5b510e2 0x195433885670ad2) (w 0x41e34787b70f8e 0x7640fd8a431059 0x9cc43b88570b4a 0x1e842f885f50a72)) (q (w 0xb7c08386bd0dd2 0x1d40ba860d1006 0x150c420887d10ea 0x18d431f8a6310f6) (w 0x38c20284230c86 0x21cc438893309f2 0x1a435185210a4a 0x1a44fb85b509ae))))))))) (q (q (q (q (q (q (q (q (w 0x108e27b8a4681c7 0x8c42a9824908b1 0x116634986e90eda 0x21c443783670845) (w 0x38c03485250a4e 0x1af416f810686cf 0x18340ba84591006 0x21ec43e887f0332)) (q (w 0x18d44a588751082 0xd7c1b486430c76 0x215a083c4d70696 0xc5c19085218622) (w 0x21dc2d488788b6b 0x1a8e2d3859f0bc2 0x1834352c4830cad 0xb4c43e82d50d53))) (q (q (w 0x1ee40cc88410c6e 0x1f2435e86b308b2 0x16d435186770f8e 0xe2c1b088750a86) (w 0x109c066834910f6 0x13dc27c881b1006 0x24cc0b8817509aa 0x21bc4b2852310e2)) (q (w 0x254c41687e5020e 0x6d43478a3b0126 0x1d426b85290696 0xd9c43683e70052) (w 0x27c2083c0e300d2 0x21b443883e70052 0x119443785270a46 0x38c03481070a6a)))) (q (q (q (w 0x98c0c3826080d3 0x1a6034801081c7 0x41e43a853910ed 0x21ca0daca6b0b25) (w 0x20c415f42618a6a 0xedc26a42638aa6 0x21c4503810112c6 0xd9e034846f0a4a)) (q (w 0xd9c436816707d1 0x215a1b3c06908e2 0x18343c1881b127a 0x135c49984fd0992) (w 0x44294806908de 0x18d443e86431082 0x21ec31f88750a72 0xfa222cc8710c76))) (q (q (w 0x1a42388a070132 0x134422c84d488cb 0x1494438810112c6 0xd9c43b846510da) (w 0x1a21b3c06908de 0x27e433b445982c6 0x120c52444658d1e 0x18c43b9887d0c16)) (q (w 0x14e4359887b0f72 0x286c33b84650f92 0x3443a80c50b6a 0xfa4016838b06c2) (w 0x21dc1ca868f02ce 0x21044fa88030762 0x135c03483b313d2 0x13dc1a4851f1266))))) (q (q (q (q (w 0x206c293886d0752 0x1164268895d09fa 0xd9c437852310e2 0x1196538859688b3) (w 0x31c0828953141d 0xecc4fa89e908b2 0x21c4293886d00d2 0x11661b3886f0a46)) (q (w 0x21b403480c71515 0x11641b3886f0a4e 0x5a401683e488e3 0x11c426a416992c6) (w 0x149c436806902d2 0xd9c437852310e2 0x28c1f5406988b2 0x1af43e3867682d3))) (q (q (w 0x14512871c86cf 0xdc01984598682 0x43408780d301a2 0x19fc154862e8067) (w 0x3462238682806f 0xcda069c43f0999 0xd22086c67f0552 0xec41f1403b8076)) (q (w 0x16d627d868688e3 0x18be26a83cf09a1 0x1a3e34a87cf0cad 0x23d429846a38c1a) (w 0x1ace4d087d28d57 0x137435ac6950976 0x150a35ec51d0d36 0x1162361c63b0c7e)))) (q (q (q (w 0x1a0a373c397073e 0x18c1dd46e9844a 0x173a37dc4d1099a 0x51c18846ff87a6) (w 0x12ec1b3874c8e13 0x159c305865286cf 0x1c3e2bc85e68e17 0x101e208840708b1)) (q (w 0x104625384a10691 0x1bfa35bc49f0d6d 0x1c762f385e10446 0x12ec3c4879f0ea5) (w 0x1d361ce872b8b32 0x91a3a7c4dd097d 0x18c485476d94f2 0x12f44a085308ee7))) (q (q (w 0x17c43b287a88f07 0x1c6439947858eaa 0x1e2600283a50d5e 0x1e6e1d585c10b3d) (w 0xaf435cc6b90e8d 0x1d0c47585308f3f 0x1e8626f86aa8e87 0x1d1a3d1c48d0a61)) (q (w 0x1a523e7c6950fb2 0x13b435547d38fa6 0x20c610e82008fb3 0x22763e487cb0fa5) (w 0x137435548eb8ce2 0x1c9e393834091eb 0x1f243e5875f0a61 0x242e04c816a8f93)))))) (q (q (q (q (q (w 0x1d1a490c08907cd 0x1aec3ed493d8eca 0x257634a830312a3 0x1f6c382c71b0e09) (w 0xb7c4b2c695057a 0xc8417e496781ce 0x27160bb825e933f 0xdda4e6c4750a69)) (q (w 0x14d24f8c3e3149a 0x5d425849f58932 0xf4c29a49f78a6a 0x27ee2b4854e93f3) (w 0xd0250ac3950b49 0x24c1f347218e42 0x286e30f86829433 0xd24512c3ab13e1))) (q (q (w 0xeb427c84cc9457 0x1c9639283409463 0x15da3ebc7d70d29 0x28e62a785550376) (w 0x178239ec73d0681 0x29262a78a438ace 0x13523aac7650ea9 0x254434a4a618296)) (q (w 0x17843ba811092a3 0xee23a3c7470eca 0x1d962d0859f00ca 0x27c24a8c95105f9) (w 0x26dc3b84a638762 0x1a5435984bc8ee3 0x26de04f83e88d67 0x1efc32c82b30aa1)))) (q (q (q (w 0x252c34142b38eea 0x29a62bc85e08f7f 0x24aa535c18f0aa1 0x112c01b41c7838e) (w 0x23be34e88ee806f 0x273a3a7c51d0e9d 0xce44ce492b8132 0x11a62348a56933b)) (q (w 0x1e0a47ac51d11e9 0x1ab400247838a3a 0x1abe35780048d5b 0x612002c6a70009) (w 0x1b4c0c246a78da2 0x1b4e36a81848da3 0x61236ac6d70309 0x1c5c19f41858db2))) (q (q (w 0xcfe38a833e8daf 0xd0236cc71f0681 0x1f6c34a43418e46 0x1b363e586cc8d2b) (w 0x1b3a364c71b0d91 0x1f0c3b446cf8e36 0x1c5e3e187288e2b 0x1b7a365c7c30d95)) (q (w 0x1f0c19f46df8f86 0x1b863e286e0867f 0x1b42002c7c50009 0x1f1436c46d18f8a) (w 0x1c6e3da87ac8db3 0x1c82369c7b50da5 0x1e5c3be471f8f6a 0x1b563cb86d48e43))))) (q (q (q (q (w 0x1b121a0c7970681 0x1d6c35646c58eb6 0x1c8e3ad87248d5b 0x1be2372c7190dc9) (w 0x1c6435746f98e32 0x15760e4855c8d5f 0x1de238cc69b11e9 0x26c42a747258146)) (q (w 0x1d6e08f86e68e53 0x27623b4c9a10e69 0x1de62e78223030e 0x19ca3bec125133d) (w 0x26843e941818302 0x1ad61ce86b48f2f 0x23f23d6c3d30bc9 0x28723dac56d0ade))) (q (q (w 0x11723e1c00b0196 0x27c23e2c65712da 0x101430447cb8752 0x23d647486588fb7) (w 0xd924b9c97307bd 0x268c261499f8b8a 0xf8c02f83bc9363 0x88c2e749cf87d2)) (q (w 0x17324ecc5e10bce 0xf9a52bc687044a 0x1741024a79872a 0x2a26004814c94f7) (w 0x97a545c1c10b25 0x1794344857d043e 0x1b9a546c5c50bc2 0x1da425d4a8f882a)))) (q (q (q (w 0x2a464bc876e8ed3 0x11724a3c9470979 0x12f2549c4bd1346 0x1f1254ac7a90eaa) (w 0x2a2c39a47c581ce 0x12ec3aa87749517 0x2a5e1ce83530a9e 0xc8409289470ce9)) (q (w 0x17c42c68670928f 0xfa22c6c9790976 0x17c0038a9986ee 0x27c454ec3bd1537) (w 0x1df42f684bc953f 0x169c2cf477d8cea 0x2a8e22186869543 0x1742552c32f0d0d))) (q (q (w 0x39c22e4aa7843a 0x2aae013800c9553 0x195a3e2c2df0f89 0x1c8c3bf47bb8f76) (w 0x2abe3578780955b 0x1d12558c4170be1 0x14e422d859314e2 0x2ace207839d06a6)) (q (w 0x2ad600380991531 0x293e2658773149d 0x251a55bc03f0231 0x16c447e494789ca) (w 0x124429a45b18b66 0x295e52b86828b67 0x18943414ab98c4a 0x1394092877c9577))))))) (q (q (q (q (q (q (w 0x2af615486888efb 0x12ea55fc9d30ea1 0xf3c2cf47858f0a 0x2b0e0df85749583) (w 0x144e28985150691 0x87c34445158d12 0x1e52563c5e5158b 0x111406847958d62)) (q (w 0x19c2564ca8301a3 0x84c2db4acb8b52 0xd922dbc6710cea 0xe2c2f04acd8c7e) (w 0x117c00983de959f 0xa5430d435586aa 0x1bea568c6530cb2 0x1062569c5bb0b8a))) (q (q (w 0x106622d845f0172 0x134256ac3d10775 0x2b0c32b4ad78266 0xac413c4ac38ca6) (w 0x1c7c3ac84f495b3 0xf341e2859289eb 0xf363588780878b 0x16da3acc7c90ce9)) (q (w 0x2b2a2dbc7230f26 0xedc26947938c1a 0xcb410247c98296 0xa741454acb862a) (w 0xc5456ec31315b7 0x2b861c6893495bf 0x2b8e38282670579 0xc4a572c38d0bc1)))) (q (q (q (w 0x2b9e0ff81398272 0x3c607c80f10019 0x3e626980cb0859 0xd1c27c83ad1462) (w 0x28c61a9845a875b 0x27523e1c0cd0f85 0x27624eac2490ace 0x134a574c3430af6)) (q (w 0x2c0658aeb8776 0x150a576c6fb085a 0x16ec49a87650af6 0x2bc6196818c95df) (w 0x141628285010691 0x167c2d283d3154d 0x1b4c37181ea954f 0x1b8e2bf89348da7))) (q (q (w 0x6d2579c5c50d05 0x13442698405072a 0x2bd62de85e0836b 0xd2257bc5bd0b3d) (w 0x124c1a44af98afe 0x128c1a444938936 0x3e426644a38956 0x170c196868881f3)) (q (w 0x189c194868695f7 0x1f544e985f095fb 0x2c060e585e695ff 0x24d2154c2a90c59) (w 0x85c12f4b038ace 0x2c1e26b8534960b 0x12fa547c40b151d 0x28c2584c5311282))))) (q (q (q (q (w 0x1f3e3e78a31881e 0x1332585c4e108b1 0x1a12586c3d307a2 0x171450d4b0f8b8e) (w 0x2c4620f89750692 0x27c23bec3210ef9 0x3e2589c3e30712 0x14e42a74b158752)) (q (w 0x4dc1d24b178696 0xa4c30e413792fe 0x2aa258cc5f10bee 0x2ae41a44aa988fe) (w 0x25d455d83489573 0x2c6e30586689577 0xddc01680230231 0x2c7e194818c963b))) (q (q (w 0x2c8630a826b0be5 0x117422d801b06b9 0xd242e08a8286bb 0x19c41e585b68b83) (w 0x2c8e47085a48b6f 0x2bda592c36107c5 0x32c5274af78756 0x293e1d8890709a6)) (q (w 0x145a476c8ed0a61 0x6542a84517868a 0x17b415e456f8ade 0x155e2ab8934964f) (w 0x175e2eb834b0a9d 0x186639187b10c31 0x1862533c3cf14cd 0xf8a14bc2970876)))) (q (q (q (w 0xed41f346198716 0x19dc14b86709653 0x109c0a484d4852f 0x2cb61e885e09657) (w 0x2cbe1a4857f13b1 0xd22512c3431449 0x2cc62dd8ae101a2 0x12b61a183470959)) (q (w 0x27623bcc3d10ef1 0x1de41b24b33965a 0x2cd614383148ef3 0x196259bc5bb0bc9) (w 0x1c8c3d849039206 0x2ce626b8a4e8f63 0x166259dc42109a1 0xe545264b3d83ce))) (q (q (w 0x2d0604983e8967f 0x2d025a1c93d0f51 0x17145414b458696 0x70c0d74b47868e) (w 0x2d261a385cc835f 0x11725a5c36307d1 0x103c22d4b4d881e 0x2d464938310969f)) (q (w 0x2d4e306840f0f89 0x1182506c8f11419 0xbfa5aac4bb1346 0x13e458a47118e22) (w 0x126427c80f8962b 0x252c2e044f98d6e 0xe2457089ce8b83 0x1be43934b578686)))))) (q (q (q (q (q (w 0xa4e14986f984f2 0xbfa558cab10e81 0xf4c2f04b598d76 0x9cc4ce4b5b8692) (w 0xd2421f86fa933b 0x2d7e066842c96bb 0x171434186650bc1 0x2d8e111868496c3)) (q (w 0x9e25b2c4ed0eb1 0x17c42f9840d055e 0x1a9c3b586f50a76 0x1eea13cc5b10d62) (w 0x9e2157c6910c1a 0xc8c19085730ae2 0x195c32988ef064a 0x183433a87930ce2))) (q (q (w 0x25e43ae87d10d22 0x9e63b088e90ebe 0xc4a191c1250979 0xfd4424432583f2) (w 0x15ce0fd83148ae3 0xc522d8c3210ced 0x142c1a4467583fe 0x51c26a450b8a1e)) (q (w 0xc4c14e83148a1f 0x9c11c81ae8deb 0x1dae26f8782835f 0x90a3c9c1fb0625) (w 0x3bc0b54b6784a6 0x26c1f54b698282 0x1db40d9824696d7 0x2dbe14e868696db)))) (q (q (q (w 0x26965a7840f1349 0x291a5b8c02f048d 0x32c2664a47888a 0x81c11f4b7389a6) (w 0x2bd657a86b696eb 0x1f825bbc0a307d1 0x182432245718ae2 0x1cfc5024b798a82)) (q (w 0x14c44a084ba940b 0x28c25bdc4df1283 0x28c24b9c35312e6 0x116a4d8c40f1362) (w 0x2dda4d1c4c31346 0xf441dc4b7d805e 0x2db25bfc5a50b42 0x23d2501c0a31406))) (q (q (w 0x12ca47ac7870ad2 0x2b42257c4af068a 0x9644e144b38f62 0x2b4604a82448f63) (w 0x6ca5c0c5630365 0x3241874b838392 0x87c2f24b858626 0x2e261b08348970f)) (q (w 0x2e2e2fd84430c55 0x1342524c8ff1491 0x8840364b8d92ea 0x2e4641a85f0971f) (w 0x8ba5c9c2530bc9 0x3f44844b958de2 0x2e5e14e83369213 0x3140064b99843e))))) (q (q (q (q (w 0x2e760328a3a9737 0x16bc3394b9f848e 0x2e8e1fb87ec9743 0x27725d2c1f915bd) (w 0x1945b649dd8146 0xda61f483e706d2 0x167a5d3c1990461 0x165a418c5a51062)) (q (w 0xd2c2aa4a239446 0x2eae53885989753 0x64e0cd8193144d 0x17d25d6c2730be9) (w 0x1bc41164baf882e 0x2ece13982ba9763 0x1742154c67f0551 0x73408c467f844a))) (q (q (w 0x2ede3068654976b 0x5aa5dcc60d0ce1 0x134a5ddc141018e 0xc425dec1330a0e) (w 0x11042694acb9596 0xecc5dfca61085a 0x1c00581049783 0x284e50986729787)) (q (w 0xfa25e2c4410859 0x2e324ecc9d90716 0x2a8e1a284ff1546 0xce4134831b05f5) (w 0xc6e04f89c884d3 0x16522e5c5cb0d11 0xdda4e4c1e30a72 0xe241bb4bc78716)))) (q (q (q (w 0x2f2e2bf85e09793 0x2f362d083d10b49 0x21cc5e7c3f310d9 0x2f4e1b8803097a3) (w 0x2102377c6ef0465 0x6644b74997932e 0x2f561f9887892df 0x210a5ebc71910e1)) (q (w 0x1f6441345718ae2 0x2f4443c482791a6 0x2f66276853097a3 0x14625edc5bf0b41) (w 0xc4a5eec53502ba 0x19fe5e685a10cfe 0x90a505ca0b0d29 0x1e0a5efc1f9012e))) (q (q (w 0x16c5554be188fa 0x1e0a555c243047e 0xfd43f14be3881e 0x50c1894be590b2) (w 0xc4c5c28aaa97cf 0x10ba5f5c1ef17d3 0x18aa217c4c70882 0x1a24263c6850896)) (q (w 0x1a44509865497db 0x2fbe0f7818c9427 0x1f945f8c3f710d9 0x2fd6201887297e7) (w 0x284e2d485691425 0x21e25fbc09d0019 0x21ec3068a130bca 0x21f418b88750c7a)))))))) (q (q (q (q (q (q (q (w 0x284e0c68225043e 0x1f945fcc3f510e5 0xba45094bfb82ea 0x277a509c2a105aa) (w 0xa843358a1313c2 0x278604e8a7693bf 0x87c4f081b3047d 0xbc44cb818d0432)) (q (w 0x277e15089df05da 0x9441298a411331 0x6345f7823f048e 0x210419c8857132e) (w 0x284e0ba8bf893c3 0x9140488bfb1331 0x5aa5fdc1cb132e 0x9925fec0ef027e))) (q (q (w 0x1f6c43d4bff82e6 0x21bc23e89a50f06 0xd2c1fa886d13de 0x5d408b88730062) (w 0x4c4438881b09ca 0x1a4c348811b028e 0x3cc152858b0a82 0x21f45ff82590fca)) (q (w 0xa6c17782450316 0xce442b8bfb13c2 0x3cc0b589971082 0x215c12381f9001a) (w 0x45e4cb88410672 0x45c3edc09717ed 0x4fc1884117932e 0x2fec4f0829b022e)))) (q (q (q (w 0x277c420833910ae 0x13b423e82ae822f 0x278640d88730642 0x21bc43d816d02ea) (w 0x27ac42b86430c7a 0xbb443e89df05aa 0x18344a349eb822e 0x18f4437887b081e)) (q (w 0x215c40d88710c86 0x27ac09f812d0282 0xbb443e86930d22 0x1f6c53f4947822e) (w 0x27ae42b833b105a 0x103c2728a950be1 0x51c09888711036 0x27ae349811b13d6))) (q (q (w 0x5b40ba89e110ad 0x183429c89eb0622 0x190c31e886f10f6 0x1f6c0b549e18b16) (w 0x27be1fa886c93d7 0x247254ac7e510e6 0xb144f04bfb82e6 0x45c176887d128e)) (q (w 0x45e4ef887505aa 0x1f9443983e913dd 0x251e04e817302ea 0x7144cb81b3005e) (w 0x23b432b49df822e 0x45c16389de91db 0x277e23e886e822f 0x2444f0c3f50fc9))))) (q (q (q (q (w 0xa6c150852097ff 0x148642082f50672 0x215c18a82190621 0x6a40c6882d0676) (w 0x71429082e50586 0xa6c16182f49803 0xcec42b42c3838a 0x6a40d6882d131e)) (q (w 0xce44c78856835b 0x6b44cb88410356 0x300e06684d4835b 0x5ac602c3f51331) (w 0x5d408987e510e6 0x301e08b81ad02e6 0x6b460382ed1801 0x19044cc4c01822e))) (q (q (w 0x302648f8856980f 0xc6c3b9898f143e 0x162c4368c0702d6 0x44c3f2887307ea) (w 0x300408b817302ea 0x45e32088408227 0xb142d08225061d 0x1f92600c1f714b6)) (q (w 0x30040c64c0797ea 0xcec17282e910ae 0x44c43b882d132e 0x302e0ba88729803) (w 0x284c4364c0d89da 0x303e04887e50146 0xd4c4374c119802 0x18e431d8c1390ea)))) (q (q (q (w 0x29dc1898856982b 0x21040c6833903e6 0x305e17682ef05e2 0x5aa60cc9e110d9) (w 0xb944204c119822 0x306e42b818d0672 0x9140fd81f30396 0x303425f4c1d848e)) (q (w 0x5043aa881b10e2 0x15440068775025a 0x15a429b839500c6 0x88c43c85a10b46) (w 0xb940d3818d04a6 0x46c08988770d26 0x6b443a81c5031e 0x6b660082351822))) (q (q (w 0xa84606c30f10ad 0x6b442082f50672 0x21f40e28c01046a 0x7cc60d41ad8586) (w 0x5d45fa4c1b83f6 0x94443c87e517eb 0x6b4177818d04a6 0x30740e28c1b0486)) (q (w 0x6b6600811310ee 0x6b2128c40310f1 0x14820d6cc1102ca 0x7144c78521982e) (w 0x1f6c19c8c1d10ae 0x3cc07789971082 0x44c43b81ad01ea 0x30740e285208227)))))) (q (q (q (q (q (w 0x1a1430f828a835b 0x6341968223061e 0xa84187452185de 0x148416182f51803) (w 0xce442b81ad027e 0x90c089887f1082 0xb1c60e81c51836 0x2e4c43c41ad983a)) (q (w 0xba40c685c317e2 0x28c089887f05ca 0xb0e0d680910fca 0x14860e581c5047d) (w 0x2e14150832d031a 0x210419c885703f6 0x21fc0d687db0586 0x131c57d41ad8226))) (q (q (w 0xc3c142832d0b86 0x215c0c681f7065a 0xcec17282ed05d2 0x21fc0d6882d132e) (w 0x18f431541ad8226 0xbb434486850896 0x634089887f065a 0xc3a142c2e505d2)) (q (w 0xcb4142821d058a 0xba40c6811310fe 0x29fc4f5428585ca 0x303c50f42c38fb6) (w 0x3d40d682c30016 0xa1442b833b105a 0x103c5f04285858e 0xdac43742c38d22)))) (q (q (q (w 0xfd4161894710da 0xc4443e811b131e 0x265c14d82ef0542 0xa14420833910ae) (w 0x21cc26f81730fca 0xb160b6881b02ea 0x91c12281cb17dd 0xba619689d0858f)) (q (w 0xb1c0e2818d17de 0x21cc60282c505db 0x265c0b981750fca 0xa14420833910ae) (w 0xb1643d811310fe 0x265c04889e11331 0xbb419dc17510e6 0x187c5b18242898f))) (q (q (w 0x63417a8bef065a 0x28ea163c2c7038a 0x1a1443683d3077a 0x1f9443983f50d0e) (w 0xc3c0fc817302ea 0xb1c14d82a50542 0x6b443882c50676 0x210419c8857132e)) (q (w 0xb16089887f050a 0xa6c14387db058d 0x109c08a80ce8677 0xa8416387db01de) (w 0x21fc4cb833b0622 0x215c16281470226 0x45614288410672 0x44c43f82a1098d))))) (q (q (q (q (w 0x210419c8857132e 0xbb2163c115050a 0xa6c14580cd13ce 0xb1c189831103f2) (w 0x215c1628147022a 0xa144cb88410672 0x44e0d6811310fe 0x119a08ac8330c55)) (q (w 0x7cc50f41ad8122 0x171c5c94285848e 0x7cc2e185a0858b 0xbb604e816a858f) (w 0xcee0f78a770625 0x18a2263c29b1801 0xfd44454115822a 0x137426f882a8c53))) (q (q (w 0x1f8c201885e9067 0x50c5f247e390ca 0x3409f8be49117 0x263c42f488b9116) (w 0x1dae348876a928f 0x1fee414848d0ff5 0x27ae456848d1011 0x215c57dc3391081)) (q (w 0x217c26f881896c7 0x30062dd85e297c3 0x8fc04e81c50365 0x2f3c43c4c058486) (w 0x72c0e28244981f 0x305e1f987f29823 0x242260dc10105d9 0x306c006842513ce)))) (q (q (q (w 0x279e0fd81f9028e 0xc4a60ec3f512a5 0xa40b54c1f828e 0x308e5cd816a9843) (w 0x3082612c0a502d5 0x1da41ef4c218202 0xfd43f847698d26 0x220c1fa87ea8fe3)) (q (w 0x208427688ae984f 0xfd444148219066 0x1fe430687f49067 0x30a614583148feb) (w 0x120c349869116a5 0x2a4e3498a9296a7 0x2d32615c61f0d09 0x14e442547438e86))) (q (q (w 0xb7c24182ae985b 0xe7c1cb8406985f 0x17361e985cc872f 0x1f92618c27f0619) (w 0x7ec5bf425184a2 0x30d660a887a9867 0x243a61bc1fb0b49 0x2741234c398056)) (q (w 0x30f631c8b789877 0x2e8e4428ba31169 0x18a63148c170fcd 0xd1428c47e79746) (w 0x208441145198686 0x1a142e686869047 0x9125d1c2a50b9b 0x2f6a60bc0250056))))))) (q (q (q (q (q (q (w 0x1741034c3f83e6 0x7140c38521048a 0x15a42ee41c58396 0xa4405b8ad88a43) (w 0x16ec55e8a58816f 0x189c19486848523 0x2b6612b85e6957b 0x12fa620c5bb0d09)) (q (w 0x4f42684c43873a 0x1dc63b8854e988b 0x16525c8cb910a9d 0x120c3e24c4783c6) (w 0x312602b80708f8b 0x1f5a4a2c94510e5 0x2d52480c5391202 0x120c43e4c4b881e))) (q (q (w 0x21ba627c803189b 0x314e4208c518c86 0x315642984830ffd 0x314e19c8c4f18a5) (w 0x210262bc40f0645 0xce46298c598c6e 0x3fc0d380308673 0x120c4054c53813a)) (q (w 0x11fc45c4c5b88fa 0x201a62ecc5b102a 0x17da403c895091a 0x21b241ac54f106a) (w 0x179451f416982d2 0x3174403889e98bf 0x201423f8880900f 0x2a46548855098bb)))) (q (q (q (w 0x3186459847f101d 0x21f2631c05d047d 0x319631b864313be 0x5d417b8b6310e6) (w 0x26c1b443398672 0x318e631824486d3 0x103c5a68b430bed 0x73c0e482449687)) (q (w 0x27661a189d88393 0xf9a633c0fd02d5 0xc52634c343077a 0x3ec141816b0476) (w 0x31b64c7816a98d7 0xc4418981f91735 0x1b96372873298df 0xaa2399c0f30019))) (q (q (w 0x32c21742a98896 0x2e060178b80885f 0x2d32522c6971489 0x1f6c4cb4b4d8a46) (w 0x28c62928a3098e3 0x1f3a566c6351599 0x1c1b447cf8a4a 0x1eee34887ba86d3)) (q (w 0x1a8a482c69d1209 0x1a4415946a38d2e 0x1d36292874c8567 0x1f2a1aac52706a9) (w 0x14944d847cb8686 0x268e29189a29363 0x2d925aac52316a9 0x127c27c4c738d36))))) (q (q (q (q (w 0x2a5e2938a9689f3 0x2d3a554c51f1551 0x2c5d24b4f8a46 0x1ad629286b4974b) (w 0x2692577c34315dd 0x149c4b949a58a46 0x312e2918c4a92e7 0xef2293c5271565)) (q (w 0x179a559c0630992 0x103c3b54c7584b2 0x31e626b84d098ef 0xce4348812517c5) (w 0x31ee29c855097c7 0x1fe2544c0071511 0x207263ec89107ea 0x81a3efc7df07ea))) (q (q (w 0x16740328c7f843a 0x32060518a3b0486 0x31fa641c6370b11 0x21ba63fc23f18c6) (w 0x18f4321887b0a4e 0x134a642cafb0672 0x59464288711266 0x302410383bb0486)) (q (w 0x21b4335887705ee 0xb440b54c858a52 0x25c1218061190f 0x321417b8c0915f6) (w 0x21d464085a70b8a 0x179463f85c70352 0x321617b8c0915f6 0xe440e3c173038d)))) (q (q (q (w 0x90c10380570166 0x21cc1fa87e50122 0x31fc2e3886d190a 0x30242f285e71902) (w 0xd0c0e34c8585ee 0x81c02b85cf0166 0x31fc0488243043a 0x6840d48c82838f)) (q (w 0x87657d82f71812 0xc8429c8a911489 0x135c31e881b10f6 0x15fc29a887d02e2) (w 0xfd4439821d071a 0x6a443a81c70fca 0x320463f886d031e 0x2bec2f385e50ace))) (q (q (w 0x21fc43b82f71812 0x5bc62441c7990a 0xe4405983430436 0x1f9404882430b12) (w 0x15745bb886d07ea 0x306210dc1a90342 0x86c12280a30122 0x102419084f28437)) (q (w 0x116c51886730ce2 0x1edc3dc873f12f2 0x21bc30683530ca6 0xfb41f8887510f6) (w 0x1f94320863d0c86 0x1a4c34882450122 0x21b42d38afb0672 0x17942dd887f1902)))))) (q (q (w 0x8760e382f71812 0x21bc46e83530aa5 0xc8433b86430f8e 0x14d40b884d71036) (w 0x68443a85891386 0x21fc10e818f0352 0x169c64085bb10da 0x1a4410d88730bca)) (w 0x71c17b8c0915f6 0x179c31b887d0ace 0x1c795f6 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,216055242899462),(8,1835103),(25,5679292589441038684265956960772106),(27,136355885326525),(29,954875282531164297),(52,95),(91,1378133375638200343),(104,139104060383445),(105,990912329109119178),(113,131953275027600),(120,118207768879242),(124,8929215044004330766538),(131,128658296430691),(134,1103503417425625244),(136,1612416766616289350),(137,12416393279),(138,9150688575525389566132),(139,1892406),(155,32039633624114613744893962),(156,846779545692643467),(157,3383643),(175,835670),(180,111063963394126),(192,11622025295916583190588),(194,222104838832168),(201,31131758528153741401669642),(214,96216864923727),(215,100067437764751),(218,7505387898412236316570225952514146),(219,16174129201),(224,3416427),(226,1053944579802652841),(227,132502962823227),(228,128104850071694),(242,1843224),(266,123709823836364),(294,124258371321962),(296,16107307105),(304,14765719648),(305,257522660594037598166517596182),(308,11585118260682304167978),(316,7160000111673110308158931550593053),(322,6862977020473640075402),(328,1139543212648267957),(329,289703359439220281805547921426),(331,63140926257734053179022696360545189960),(332,2974007),(340,134706416558269),(343,309521584070553927758970847288),(345,1059713247471715549821366951991),(353,299616249703458678613350015002),(354,139104395583661),(355,1139539913509036205),(372,76473487157030168680571050),(374,96217603424391),(397,15503843463),(401,104575551798932480008347677),(402,846779546028163211),(412,5973205051),(413,842269349196808334),(415,1751934893556154414),(416,220457719136328),(426,103375480398456633684475911),(429,100063276130355),(430,6937391252185562137352696987500616),(434,1117025214578606280),(435,2596457946921700691196017059119164),(436,968387731553378443),(459,27506272503543844001349638),(461,986406529451376782),(470,8929282601297611768013),(482,1630361895557636173),(486,198465338834984),(494,123709622509772),(515,27506272503542194532073478),(520,123709622419609),(523,3416435),(524,6937420966373282454330931436748870),(529,123709890977992),(535,133055739748507),(540,15570698352),(556,3099395317538511470598),(562,1914089222441615402),(563,9664602191),(564,537330963343554408828233695367),(565,102261762416683),(568,129207314800838),(585,136903762043084),(586,119311441690777),(590,765696606766293043),(593,136903761952921),(598,1117015867454570701),(599,1117015867454570648),(601,62476312257366017395436919340032163912),(608,1892472),(611,102816753819818),(634,37480131907821365445066780),(636,9187568543526937108682),(642,121510733349021),(645,123709890822301),(647,120410617757883),(649,139103053611165),(650,1139540461520126109),(651,8265136760399987286172),(652,1135028616763613340),(656,111225898316026438285582384),(659,284758853980834210783664201807),(683,1139543212648358115),(684,13892706350),(685,983142),(695,13208413748962376736809),(696,1008919578443644982),(697,1058448728716075162),(710,4650209049288385189583074884517069763633700946),(728,114852675792881974466011165),(729,123709823836373),(730,1139544861244612796),(731,7707632599820903830494030546501704),(736,76473708765686172778922184),(741,1139531665762648237),(742,9335151511563211866284),(747,13208765035231608365154),(780,128106997825737),(788,131955220938849),(791,120410617782426),(826,1058448728715903115),(831,76171182131347188388020378),(839,38690090862203211029659704),(842,237503102304318),(849,37783396492988639521259576),(850,113643749955257344492765209),(851,213308745809960),(852,930969599781064652067789275161),(853,4722803383716721393726),(854,222652312666118),(855,224851335921670),(856,224853617901608),(857,38689094629935189986885658),(858,38689574245281106435366974),(859,136904298930380),(860,2810167),(861,3547451),(862,4612122917624525439038),(865,1859799),(866,3318039),(867,1103514963975757970),(868,3547417),(869,3186971),(870,3416349),(871,3547421),(872,216057524879400),(873,32038452888361113923944458),(874,220455571390504),(875,1765445692438265902),(876,216059672625224),(877,990912328437547147),(879,3186987),(880,3219755),(881,1139547611097555145),(882,2711851),(883,27506161805062804009533446),(884,1139544860908822701),(887,38689094494803009225408526),(888,3547439),(890,102816485294234),(892,207996898847108949220239237138),(893,8634067138824709456076),(895,1135037413930541228),(898,3547447),(899,172077059768360),(900,120409141239986),(901,13873055053439984148568),(903,136905372786864),(904,12802319643320634392602),(905,139103322202328),(906,3187043),(907,3187015),(908,563003285842886718),(909,3252597),(910,1135039612953886941),(911,218258695880776),(912,3285353),(913,222656742391880),(914,8634008574435555172495),(915,224306009833544),(916,1544791853705740358),(917,264948790558054204299589271594),(918,1761334),(919,123700897046551),(921,84122774159498),(924,3481935),(925,3514703),(926,186372858675272),(927,3383639),(929,2596433184796368979650289248952342),(931,12655551931824233791558),(934,32342381650910976496230442),(935,12765709902292852490266),(938,3514715),(940,316950433269001833483577524284),(941,225330477507074490446836359174),(945,3514721),(946,8707921672962785788108),(948,227808473316528056540720521230),(949,29319808829438024038457370),(950,96218677321870),(952,1508763056686776390),(953,13892804747),(956,76171477306278366437531848),(958,517286693199637728055689100903967705489437),(961,38689205310399632647012378),(962,287236849347507371761057022026),(964,32039412254177976394006534),(969,1058449279075868826),(970,200664362090536),(971,190773858123838),(973,1139539913509298381),(974,3088753),(975,12654745688531666354198),(976,38689205319406831901589533),(977,106390195037559124554121241),(978,35063092006408789468790858),(982,132505983885488),(984,1085486820698218641),(986,36573880323514957748928556),(989,309521584107447415906389950520),(990,3449191),(991,1139544861982859464),(993,1053958323832209555),(994,316949224343168704206558650393),(996,1058466873409495179),(997,1035948325181448397),(999,316947410474810426097557692478),(1000,3383667),(1001,228707009282110),(1002,230906032537662),(1003,233105055793214),(1004,38690238350587407786033181),(1005,11745247375),(1007,927827294809759772),(1009,1080987068354658362),(1011,131956429406352),(1016,1053921484756230223),(1018,9298248963432396005392),(1021,9150287705671201398812),(1022,16175136877),(1027,1117015867252736089),(1040,1135026963334570077),(1041,1135030266030686301),(1043,5111761478491907765276557250854974),(1047,1103514961828012178),(1048,8670987639222433071242),(1049,981897974974726161),(1050,34760454700612563551961138),(1051,14430101639),(1052,138546586230899),(1053,136905372336297),(1054,1761394),(1064,129207784136843),(1093,7600756695484408275002),(1102,209465555796030),(1109,1058466323049865370),(1124,120406926246022),(1133,95667176218673),(1134,3383655),(1135,2548015),(1136,113813010866315),(1137,9150621011627119288416),(1138,9150621011629736509529),(1139,9150666047626010296409),(1140,3449209),(1141,38690238436163497690366014),(1142,316949224343182218854402818104),(1143,13872496542763753201752),(1144,227057741840446),(1145,3088695),(1146,109714741041508151481532472),(1147,15101239507),(1148,3383611),(1149,1080990364070625377),(1150,3099395317540793450536),(1151,3481959),(1152,316947410622438425180156444710),(1153,38690090808160015501213752),(1154,36574286196931022201487422),(1155,1058466873409683663),(1156,120410952851598),(1157,113809789468811),(1158,120960977592459),(1159,1058448728514674830),(1160,91277699689437103546294314),(1161,93695551328666912121282582),(1162,8855419025868775497821),(1163,235304079048766),(1164,113808983547975),(1165,13892698183),(1166,9664602209),(1167,11677458491),(1168,113813010653323),(1169,13208332681418425950255),(1170,91277847263391892245962766),(1171,1094477525801844870),(1172,118209782169742),(1173,14698537099),(1174,316949224232551299505336025136),(1175,139104596893867),(1176,138549002444929),(1177,121504357154906),(1178,139104396075240),(1179,1139543212648317130),(1180,103914385932346),(1181,3121505),(1182,3514711),(1183,3449143),(1184,316941969976585272188461531210),(1185,3416379),(1186,16913268865),(1187,1008891537675518010),(1188,986406530055225478),(1189,139103322218696),(1190,120410147479630),(1191,3481903),(1192,38689094494810157191938074),(1193,9799065678),(1194,129207314800775),(1195,933974),(1196,213856219643910),(1197,118211393052827),(1198,38689094494809606832078874),(1199,10335928343),(1200,120406926311558),(1201,14698111110),(1202,38689094494807957900247062),(1203,316949223531480426020239458329),(1204,3383607),(1205,3449175),(1206,3088727),(1207,316943783365179566349508534286),(1208,12654745684133082873870),(1209,284757342233196325944452268046),(1210,139103053766856),(1211,9150593984536427307062),(1212,3416445),(1213,113811198787734),(1214,113811266068650),(1215,213310893555784),(1216,824254950485975182),(1217,120960977100942),(1218,120409073827982),(1219,129207314800782),(1220,842269349062525062),(1221,2039894),(1222,102814740201606),(1223,12550627462),(1224,1058448728581857446),(1225,96217603424395),(1226,102816082477195),(1227,12215238719),(1228,100065155334207),(1229,1062978718233223343),(1230,34758831188952051053969430),(1231,9335169526511208865992),(1232,3416411),(1233,27506309415048039130251290),(1234,34760011924706101771681818),(1235,16644055165),(1236,139103322177736),(1237,127008023109774),(1238,16644055153),(1239,16644833409),(1240,284757342233196325944452268058),(1241,1544791853705510950),(1242,257522661479598424338324570134),(1243,13893156999),(1244,1040432130981970062),(1245,8929260079443331440723),(1246,133055537406035),(1247,13208413754460270542886),(1248,8634085096041432768608),(1249,132505715417264),(1250,1013407234615771304),(1251,129206173802669),(1252,109412029912708484048576559),(1253,16174678121),(1254,15101296729),(1255,1053962173465329862),(1256,8929070911221921120426),(1257,3449203),(1258,132498466873393),(1259,623996742093032377855052742828),(1260,9298244509316563935374),(1261,623996742093032377854448730280),(1262,118211392954503),(1263,117655865139289),(1264,9664471119),(1265,100615448510598),(1266,8634062630277010899082),(1267,986406528444915883),(1268,12282159242),(1269,9150566928848098377817),(1270,833263249520951440),(1271,13825220625),(1272,1035945575932575944),(1273,986404330495197326),(1274,136904298954967),(1275,9150598491436738052296),(1276,130307229155533),(1277,13208413754460270772294),(1278,123153356161078),(1279,129207784038539),(1280,2040035),(1281,1035941725963935914),(1282,12655042961844489355320),(1283,14429642890),(1284,13355960682153647882282),(1285,38689094494810157191938090),(1286,316949224232528776009641082936),(1287,113809588076679),(1288,102816753819802),(1289,10268303377),(1290,129207784259659),(1291,13651153631026661179442),(1292,13893189777),(1293,1139547611231781084),(1294,8633918497494601515146),(1295,8633913992245169733770),(1296,136343267500057),(1297,1364650067902414890),(1298,1058472370632253645),(1299,1918659564040838266886),(1300,32340684347767820887670790),(1301,8671005660219757420744),(1302,113643749955256794804297784),(1303,9298167940976341516444),(1304,103367400792108542938767439),(1305,132506990731465),(1306,120958896537709),(1307,120960977617083),(1308,891425031574052344718489616454),(1309,13893189807),(1310,968387731888758926),(1311,16106774545),(1312,16107307087),(1313,16175169641),(1314,14020088512500852293692),(1315,1013431426891849928),(1316,15680817959912600256582),(1317,1080963428250878096),(1318,13893189767),(1319,129207382008015),(1320,1139543212648317098),(1321,139104060407925),(1322,139102985822269),(1323,9335151511563212128460),(1324,1139544862318485724),(1325,1859767),(1326,85770296074299),(1327,1139531116342493384),(1328,986403780672577675),(1329,8671005662968670707912),(1330,986406529451376787),(1331,121510599155912),(1332,136905372827879),(1333,1612380482799722594),(1334,120409074057386),(1335,990912328639144083),(1336,3481963),(1337,267427389981714209783853432858),(1338,139104060407989),(1339,103915594293390),(1340,13892698187),(1341,1053937981860438159),(1342,8486322025257252348046),(1343,8633913992245169840270),(1344,1044962122311188519),(1345,9335169527061367455956),(1346,94904919870141509616984090),(1347,13208386729563971436582),(1348,981886983818403975),(1349,1508765255978467402),(1350,76473450461721297264427152),(1351,34759974995184208725999622),(1353,227808473537925018619830550550),(1354,15034073232),(1355,2170475350252355925755882562535503),(1356,8486466158039527440518),(1357,8486466158039729242251),(1358,579425459663930110101102878920),(1359,70730646931632093518201032),(1360,129207784521837),(1361,1139531116543705242),(1362,1139544860908806301),(1363,9298240006267967611082),(1364,12618009843415447429145),(1365,792729753094414482),(1366,198467486580808),(1367,198463056855046),(1368,1544798451580813394),(1369,1053963822531436699),(1370,1035945575932559499),(1371,4381495706021261461097490666356870),(1372,76473745650166570851860680),(1373,9335174027361318961352),(1374,1139547610761617589),(1375,3039579),(1376,1062978719844114637),(1377,7627077366491404415415201427030088),(1378,1139540462862213293),(1379,1139543212715376813),(1380,9335169527061367455961),(1381,76473192009122789901680778),(1382,132506990600392),(1383,132506990485703),(1384,932341891634348177),(1385,76473450488742895968469198),(1386,1067481768373346442),(1387,120960977617053),(1388,132506721837225),(1389,1089975025887764626),(1390,73146911988722182323912850),(1391,8929066404872709161106),(1392,1139543212648243401),(1393,15975686546254390026262),(1394,132506990616777),(1395,1058449279075721355),(1396,1135039612953878729),(1397,70730278001249820706291850),(1398,599233709292125307270466224332),(1399,76473487400253688167121097),(1400,1139514622124392616),(1401,1139544862318362829),(1402,9187564045425740357849),(1403,1085496717980852429),(1404,1121528814004502732),(1405,12214329403),(1406,1139547609687875765),(1407,38689906390261073732845630),(1408,132506721919145),(1409,139104396075113),(1410,797232803033186448),(1411,15101263965),(1412,316941969976585272188461465626),(1413,230284353173706338266110836742),(1414,130306826453197),(1415,1139544862318100653),(1416,76473745663681217957617864),(1417,1035947225669820618),(1418,73148314107924214735036621),(1419,13208765036330985783399),(1420,921139219441970303187357958226),(1421,1121523865061097589),(1422,569517707961641409315949715604),(1423,1139514622124327080),(1424,13651153627726985224245),(1425,1058470171139195019),(1426,127007486197961),(1427,767558189680284468151704805398),(1428,129206508961931),(1429,1094495119531794579),(1430,132506722083019),(1431,9298280541963685626060),(1432,1139543212648243404),(1433,1135039612953886923),(1434,1094477525197996179),(1435,139104396075184),(1436,129207314800733),(1437,990912328840200339),(1438,13355924648406880313355),(1439,13892640843),(1440,13893157009),(1441,284755831186615783449415794710),(1442,13892722759),(1443,9335169527061703000269),(1444,1080994218402029740),(1445,113812943519879),(1446,12618090910408166268950),(1447,12618090910408166268998),(1448,8965964399367460831366),(1449,309521584070549423609587621913),(1450,27808651550416138681237526),(1451,9335137988668561154249),(1452,15975159623998677270554),(1453,1085495068377907400),(1454,70730278001255868154872008),(1455,1089988771796639923),(1456,9335174030110165246157),(1457,12483739711),(1458,316950433269001833483308859421),(1459,1085463729074946190),(1460,120406792102030),(1461,932356186829086859),(1462,8486322025257252274310),(1463,1139544860908757171),(1464,896312544523829383),(1465,120960977551507),(1466,70729023428980979902234762),(1467,13893157039),(1468,614092012594657280801826586802),(1469,316941969976580766939164000285),(1470,113811198894215),(1471,8670987648019868237962),(1472,109413622153383),(1473,1049465169229701254),(1474,103366643761299),(1475,132506990387373),(1476,1040448076048335047),(1477,136355885244596),(1478,1139531116342476954),(1479,797222905616375946),(1480,35063091988392191936053318),(1481,132506990272685),(1482,15975159617400802197518),(1483,1135011021960085660),(1484,1135011021960126620),(1485,98416425255046),(1486,113811198926987),(1487,932341341274357899),(1488,114852675792886373519163437),(1489,76473413581726355199271084),(1490,8929066404873044705419),(1491,91277699689437103546294286),(1492,1612398074918617126),(1493,1914088672081821738),(1494,13651113095329265180727),(1495,1878064824006098994),(1496,15975159617400802197542),(1497,93695994050526330485137446),(1498,65288783458239153595138196),(1499,113643749973274493660758072),(1500,114852675792889122835497052),(1501,120410684416142),(1502,139102919409821),(1503,599229175598864247485581377675),(1504,599229175598886765483718230155),(1505,963870386017198219),(1506,1089992620221554834),(1507,1049465171377447046),(1508,1035947225669755014),(1509,136905372827849),(1510,129207784546474),(1511,13825351777),(1512,16107962574),(1513,4665484109443757495728421985124487),(1514,16106922063),(1515,981853444753784894),(1516,106390195055573523063570461),(1517,1085496717980573866),(1518,76170628652458287556034715),(1519,102816149790859),(1520,8264979100320718872634),(1521,284755528881373902945917558813),(1522,927843787484176442),(1523,103366643761291),(1524,846779546095444138),(1525,846779546095444141),(1526,9335169527061367193780),(1527,842272098110234792),(1528,13825351697),(1529,13825605745),(1530,10268581905),(1531,96217066496138),(1532,15033032721),(1533,10268581985),(1534,102814606057614),(1535,96216864792655),(1536,1139543212648366256),(1537,986399381082292371),(1538,8486335539904828006570),(1539,15033565297),(1540,12483674175),(1541,1253472),(1542,103366039781434),(1543,16107815009),(1544,101716571005070),(1545,126458199138375),(1546,16308101191),(1547,96768768532615),(1548,13825605729),(1549,118209245298823),(1550,80273946189841),(1551,120409141239978),(1552,118210855911559),(1553,806229005225246854),(1554,62266099870727869073277062),(1555,981897978128900186),(1556,73146911988722732079726738),(1557,1139547611231781052),(1558,8486321992267675230262),(1559,2535600816705977771697889553604633),(1560,6936818044362321772691),(1561,71032730812578761746538634),(1562,7651057735),(1563,1058470170803527855),(1564,8670811983991209574535),(1565,96218677297287),(1566,614092012926716688527107997874),(1567,1085496717980590253),(1568,1139544862318485692),(1569,104576031423286146071388186),(1570,990912328639144093),(1571,13355929156955920621615),(1573,34760011924705551143452694),(1574,136345415245849),(1575,136349643120727),(1576,1499222),(1577,891813343278465159),(1578,9150404799260976144438),(1579,856689267271199337875698573341),(1580,2039862),(1581,1008889887535603799),(1582,7896134288640320413774),(1583,129754183884817),(1584,8634085116382599127127),(1585,96768768655499),(1586,12281716825),(1587,118207835955342),(1588,8634058125027780444298),(1589,6899906538517656977555),(1590,102814404690054),(1591,6936818041062713122950),(1592,100065357193279),(1593,37783211944483109133058077),(1594,132506721837201),(1595,284755528844466903999616098330),(1596,120410617364573),(1597,13208386729564038815782),(1598,1135020365459718241),(1603,100616522383502)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568064,get4 s2568064 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568064 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x231210dc39d12e5 0x6c210ec89106a6 0x2d92279c1890c82 0x2bea2aec6930d22) (w 0x5bc48e47b98c6e 0x31a41bb4a919036 0xf9a624cb7716cb 0x137c5f14c7f80ca)) (q (w 0x1a440c0830097c7 0xc060bb87e48303 0x90c0d380610019 0x320606487db048a) (w 0xf9c1a583951345 0xbdc604886d16ee 0x2bec31e887b081e 0x26cc5184c838672))) (q (q (w 0x8ec6414c8586a6 0x21c417b8c0910de 0x321443680a30486 0x63c0d3896310e2) (w 0x190c437811b0672 0x18f443d82f71812 0x2bec32088750ad2 0x1ee443e81c710f2)) (q (w 0x21c44b68a30990b 0xb540a0886d0cb2 0x91416987db0146 0x21d443d8569190a) (w 0xce434886410c7a 0x190c4378c8110fa 0x30243dc81c710f2 0x2aaa640cafb05ee)))) (q (q (q (w 0x3ec0068c8580c2 0x302457d8c8101fe 0x1a4c4da4c8185ee 0xd2c1a98168936b) (w 0x19443a8569136a 0x914121818f0352 0x3ec43787db001a 0xce406e80ff0206)) (q (w 0x21f417b8c0915f6 0x5a63dc81c710f2 0x21b40d68c8102d6 0x3024640816912f6) (w 0x5a60e3887905ee 0x117a0d6c3f5111d 0x1a441a98569140a 0x15a446c41c78d26))) (q (q (w 0x183463947b9918a 0x281619c86930642 0x16842cf80650401 0x32063208afa98e7) (w 0xb4a644c09f1695 0xd442034c8b84fa 0x137c584435186b2 0x29fc0d3800c9613)) (q (w 0x21c426483b11306 0x25ec0b7881b17c6 0x21ec48f809105ee 0x2bec321886f0c7a) (w 0x25ea5f1cafb13d2 0x32363b980651302 0x21b40488a3b17c6 0x2f8e48f8afb0fca))))) (q (q (q (q (w 0x323651d80a31919 0x2f8e20183f317c5 0x15a4647c63710f9 0x21bc43a818f136a) (w 0x24a44dc824701ba 0x1dcc1a5806512f6 0xfdc4368b771476 0xce443981770fca)) (q (w 0x247c04b8be315f6 0x26e620789a2936b 0x6240e5828d05a5 0x3fc142817704ca) (w 0x32463ed800d034e 0x46c0a089b910e1 0x28ec4bd834b072a 0x1f941fb886d16ee))) (q (q (w 0x21bc64880fb02ee 0x190c4da887310f6 0x2bec19c82f70c7a 0x2f8c2e9891f02d2) (w 0x2f8e0508a0e936b 0x1742648c3211489 0x23522e8c5a1179a 0x24ca46ac8c10ad2)) (q (w 0x1a1a62bc4d718ae 0x3fc1694c93866a 0x3ec0b54c95834e 0x32661ce84c2992f) (w 0x2bea64dc39d0b31 0x5c45fc4c9d8c7a 0x94c2d185bd00e6 0x26d443c82590fca)))) (q (q (q (w 0x322a64fc169123e 0x8d40fe800d13d2 0x27a464f80669917 0x94c0c68c8b02d6) (w 0x28ec436816904ae 0x26d443c891f15f6 0x7643fe85949917 0x153c0c78567048e)) (q (w 0x1d1447f8a710aaa 0x21e419c869308be 0x21bc1a9891f136a 0x21d429c8afb1252) (w 0x322c43b895f1902 0x28ec4368c9d10f6 0xb240b547fd923e 0x2602164cafb0ffa))) (q (q (w 0xb240b589e900ca 0x2c22164c91f15f6 0x21ba3fec6930d22 0x50443886431906) (w 0x2bec4368773001a 0x21fa4afc2c90236 0x135c27288770522 0xce44dc89a5073a)) (q (w 0x21e412b8253031a 0x26060b4891f136a 0x26044dcc63d10f5 0x21bc438881b06a6) (w 0x343218141025a 0x46c640887515f6 0x2602584c95f0592 0x21ec628898186a6)))))) (q (q (q (q (q (w 0x4bc438881b193a 0x21d457d8b09028a 0x257c164811b1902 0x21c44c0881a8593) (w 0x257e08d8141025a 0x183443f8c570d0d 0x26843db881b0cae 0x21cc3a0873f02e2)) (q (w 0x33c20283f508b6 0xd4c43e887b12be 0xa9415182e70c7a 0xb4c43782d50542) (w 0x3ec13e864310da 0xb243ed80a30472 0x2bec19c86930d22 0x9643f28c8110ea))) (q (q (w 0x21e412b8253031a 0x8e60b4891f136a 0x10fc43f8a0504c1 0x1b1c216842f14b2) (w 0x9f643d89b510f2 0xa8e1b8804318a5 0x2b3c29a838f18a5 0x602164c4cd0b3a)) (q (w 0xb542d382d304ce 0x135c26487bb0b3e 0x21cc0ba82a30592 0xce450283210c1a) (w 0x21e412c82571902 0x91c0ec8169136a 0x53413e811b10f6 0x5ac31b887d1036)))) (q (q (q (w 0x296c31e864301fe 0x1c57d81a7143e 0x2448f809d05ee 0x13242cf41818472) (w 0x60443f82910b76 0x95c129818d029a 0x240b489b510f2 0x5ac52d82f7143e)) (q (w 0x247c04e8007034e 0x60657d823901fe 0x21cc16184dd10fd 0x5740b888710522) (w 0x298a13ec11b0266 0x9f40a681811912 0x5ac43d887d10de 0x287c31e86370c86))) (q (q (w 0x2404e81a701fe 0x95c0c68239000e 0x2bec17b887904a6 0x32044da891f02d2) (w 0x6062e385e482d3 0x8fa11cc6ff0bc9 0xf5403841f383e6 0x9f604a80b280e3)) (q (w 0x1a22151c0c30621 0x160c2f342c98b8e 0x171c08a8b0e8673 0x1be0378228822b) (w 0x14d21b8c27b0319 0x183442943d58d6e 0x211662a88448f77 0xf9a30cc6190b0d))))) (q (q (q (q (w 0x15a432a491f846e 0x524601831092bf 0x26d61db8a609303 0xdc2502c2590485) (w 0x298618a83130656 0x2e8a13cc2790a61 0x1a443d14a638316 0x14cc25746938d26)) (q (w 0x1e8e2418b4c895f 0x17345f68b490c55 0x18ac1118bec8c57 0x174411185a095f7) (w 0x2c3e1ca84d49613 0x29125a4c40518f1 0x291244ec697113a 0x179a49dc5311276))) (q (q (w 0x5245554ba38afa 0xaa429986689807 0x314e13982bc8553 0x28ea62ac3290621) (w 0x1ba43434c79872a 0x32060f78b848dd3 0x320e44381991085 0x5a40f18a231249)) (q (w 0x217410d885a9447 0x86e431886710c2 0x29ce0b481e314e5 0x20fa645c5391149) (w 0xaea64ec169067a 0x14e40cc8c470532 0x2ab214cc273067a 0x6f42bb83c7086e)))) (q (q (q (w 0x16642fb85f306fe 0xa6411685510aaa 0x23fc4a7853903c6 0x1bf420b870114e2) (w 0xcf40cc82730576 0x1be104806e8533 0x1aaa104c19904c5 0x217c400869f091a)) (q (w 0x5a45d940118022 0x66411688df04c7 0x217c45988b103c6 0x1bf664e88b71092) (w 0x14d2400cbb10d29 0x1a643eb48df8a22 0x5a44a84aad82d2 0x2ec613882c092a3))) (q (q (w 0x2ece4a28627135d 0x21e25d6c40f1759 0x66445e4c9d91b6 0x327e1188925109a) (w 0x12fa650c0911409 0x68c12247118e22 0x1c8e27387228347 0x1c8a651c3b70b49)) (q (w 0x640cf44eb89d6 0x1c8e09a800c833f 0x248209ac1350621 0x7f412149218766) (w 0x329e5388594994b 0x912654c3b116e5 0x329a655c0a1034e 0x5a44784cad83b2))))))) (q (q (q (q (q (q (w 0x2d665ac8694995f 0x95c658c2530319 0x32d608d897a9967 0x12fa65bc0a3130d) (w 0x2c522c7c6770b1e 0x15f46004b15868e 0x32e61c885e69803 0x2e0a65dc6810bc9)) (q (w 0xce41a44b83804e 0x32f621b861c8673 0x2a1265fc57f0bcd 0x9cc4a84a8582d2) (w 0x330618e86a692a3 0x2c8e1d88b231061 0x15442aa837f0aed 0x270c1e983489987))) (q (q (w 0x64415d4cc58bca 0x14f42a84cc785ba 0x5a40f18a0a8a7b 0x1a9c38a853a9417) (w 0x17cc65e85f68a77 0x33162228cc4997b 0x332610b82230b45 0x17942f385c915f1)) (q (w 0x2be60f182fa8b93 0x332e15282a10d09 0x2dd2666c5390bed 0xc5c3464b7598c6) (w 0x73c49a4ccf89ae 0x1e563ca85b899a3 0x1452669c5c714d1 0x7042cc45159466)))) (q (q (q (w 0xd2266ac5390fa6 0x2bbc4a54cd78b06 0x336e564853499b3 0x21fa66ecb571539) (w 0x2e641894bd797ae 0x6b623e81ac9733 0x4e266fc719108d 0x14409b413983f2)) (q (w 0x338620188d2826f 0xcda0d6c1ad0a61 0x338e18883150432 0x248a672c4750231) (w 0x97441d4ce786a6 0x33ae050824699d3 0x14c4676c47d0fed 0x13b463e41ad835a))) (q (q (w 0x6b60d68cef8fbe 0x200a1c8c391007d 0x13744194cf188fe 0x288440148338a62) (w 0x215666f88549443 0x337e12a81a10489 0x17823d0c47d0f41 0x167456a4cf38b02)) (q (w 0xedc2d14ad580ca 0x21b403e87e499eb 0x33e623e887c99ef 0x2f605e844d01b1) (w 0x3663fc84dd0fd5 0xb22226c9590f1d 0xdc462a42c98666 0xf0c09b4cfb831a))))) (q (q (q (q (w 0x14f638a853c99fb 0x4d238ac25d1745 0x2a3c25e41358506 0xc9c0c64a8f897e) (w 0x233426e88a699ff 0x340e10f81809a03 0x1162171c70705c5 0x137c40d47078812)) (q (w 0x341e10b818c9a0b 0x66463d4d09839e 0x34360c782629a17 0x223a3f8c7f11111) (w 0x1f72687c805091a 0x343c1fa87f7091a 0x123446c4d0f8a62 0x208c3554d11902e))) (q (q (w 0x13b44484d138a52 0x137463e4891903a 0x13746884d158a62 0x203268acd151a1e) (w 0x10f42594d1788fe 0x24141fe83c911d2 0x346635587d50ad2 0x2d7a639c5bb18e5)) (q (w 0x141c62283111546 0x27ac4194b5f827a 0x343c68a80d9115e 0x20ce04483e881b3) (w 0x233a316c44b0c59 0x2242467c8d30d46 0x2342448c53107e6 0x1fd447748cf919e)))) (q (q (q (w 0x1fce3fb88fb0fe6 0xa323fac1ff0b49 0x2f8442e48d1853e 0x23ee26e893a91a7) (w 0x28224f5c5390369 0x209a5f0c39503c6 0x209e478875d1122 0x22462698a2f09a9)) (q (w 0x1fee68884ed0ff5 0x2046408847f1135 0x22623fccce10ff1 0x2643144a2f98c2) (w 0x3386306890498c3 0x2aca008c01110d1 0x89c0384ab3879e 0x2f615580bc80e3))) (q (q (w 0xbf2113c22b1939 0x5a417f42ab82d2 0xbfe0b4830285fb 0x1b5a17dc16905f5) (w 0x5a419f430382d2 0x1b5e0b48924867f 0xa8a492c2a114c5 0x1a7429042a3818a)) (q (w 0x4560c581148a43 0x1c42531c13f18d5 0xcf44b7471182d2 0x25760b4895c92df) (w 0x822635c169193d 0x5a45ac4209867a 0x147628e874296b3 0x1df23a1c32f16bd)))))) (q (q (q (q (q (w 0x5a4445477d82d2 0x2d7e0348c569117 0x314a0d6c51f0359 0xcf4663451f82d2) (w 0x310e2928c4298a7 0x2d0a57cc16915f1 0x96c2e445238a46 0x14962928a8e8b93)) (q (w 0x1fca547c05f177d 0xd1c57547f38806 0x11064f2842d0882 0x2a3a558cab108b5) (w 0x105c2c64aeb8016 0x15242f8458d9342 0x23a44e98b438ca6 0x103c25e89a50ea2))) (q (q (w 0x23a45a18b4e98af 0x1f1c3e6873f0fa2 0x49441547cd881e 0xa7427982d29057) (w 0x240c35187b889e7 0x22ec411889c8f73 0x311245bc8b9116e 0xd4c4524b43880a)) (q (w 0x174264ec45f169a 0x1e744774c9f844a 0xa0c00645218a42 0x13743f988a88f3b) (w 0x23c435587f90f6e 0x216c23e885e8fe7 0x216e0fd8be88ff3 0x1ee648187b911a9)))) (q (q (q (w 0x2334462821d1201 0x23be65c803e91ab 0x235646b88d51141 0x233a5f4c09b1651) (w 0x11f445047b98f72 0x13bc33848cf9176 0x247c2d144ef8c2e 0x19c62728c908c2f)) (q (w 0x1482648c5090a69 0x32e630586890b4e 0x22b23fcc7f910d1 0x18443da486989be) (w 0x9e62768278998f 0x3292631c1a118c5 0x15a45db4ca5810e 0x344447387b71026))) (q (q (w 0x1ee4478848d11ca 0x50c0b78b988f73 0x21ec13c881a9027 0x23960b7887910fe) (w 0x24ac3f948e784a2 0x14a44038629001a 0x209c5e088209733 0x20860a1816f0d56)) (q (w 0x209e43f8ce110f5 0x239c5cc88210019 0xcda410c529100e 0xc440c4818702de) (w 0x4fc16981b104a2 0x6c6410828301f6 0x208643a882710f1 0x239c3dc48279812))))) (q (q (q (q (w 0x201c41381b105aa 0xcac18641b18a52 0x1db412382650596 0x50c04b81f917be) (w 0x25c0a1816b02fe 0x1ee60d88529001a 0x209e294880711c9 0xc5416588130479)) (q (w 0x8f6048816b03f2 0xb4a3dcc8270f71 0x204e14180fb14c6 0x5ac4bd80910c51) (w 0x1ee4413c0fb027e 0x2ddc31447b98362 0x1344216834506ee 0x5fc3f98c6f02c2))) (q (q (w 0x1ee4294880702d6 0x8f400646298362 0x263c0d887db0c52 0x20620d8c1b1104e) (w 0x219c3f1827902de 0x201c0b4886b10ca 0x201c41081b10a52 0xfa20d8c63d0a52)) (q (w 0x214630423d96ca 0x6c632181b084f3 0x6c60d8817304a1 0x2ca2314c47d18a1) (w 0x5bc68240898112 0x374081886f0a3a 0xfcc4a68bbe8f73 0x24c5e747e390e2)))) (q (q (q (w 0x20863dc87f382d6 0xfcc006892b10d9 0x208443887f301f6 0x31944c7887b04a2) (w 0xcb467d47f38c7a 0x137c28e48218626 0xc5462a8bee904f 0x239e63b881a91cb)) (q (w 0xcbc09c81350019 0x298e048817e826b 0x21e40b487f310ad 0x21ec41387e28fe7) (w 0x5bc40d863d10de 0x263c07d8103001a 0x123420187e501ba 0x2140b547e39006))) (q (q (w 0x24c0b54b65931e 0x1f8c1f9886d131e 0x33ea3f1c4030fca 0x1f8a410c82103ea) (w 0x1e7418847e397f6 0x1f8e3f188789733 0x100c3f287b91a31 0x135c36d47b990ea)) (q (w 0x21c41f986ab10da 0x40c403866b0f72 0x3d43f981b10a52 0x1b6c13c816a8db7) (w 0x1b6e049891c84f3 0x3407d816b179e 0x2c5c43b427984f2 0xfcc436808907ca)))))))) (q (q (q (q (q (q (q (w 0x1f543de85691a32 0x19ac20187e518ca 0x226031805b10ea 0xf9626f812d1035) (w 0x241c5b98be110ed 0x135c43683e510e2 0x19ac3558d1907e6 0x31943e981c10196)) (q (w 0x215c4168089001a 0x1fcc3f1827910ea 0x328a044c8790362 0x116c62840cb83fa) (w 0xfa41a589fb0bd6 0x100c43687e5012a 0x24f44828d1907e6 0x31943ea87bd122e))) (q (q (w 0x7ec141831484f3 0x17ae682887087cb 0x9e443a47b98d56 0x6c433587f30112) (w 0x6c61978b988113 0x21dc4388c9910d9 0x226044887884f3 0x21f23f1c16f0fed)) (q (w 0x25c49440898112 0x241607d897a8fe7 0x2d940b58c1d0fc9 0x21ec005882701ba) (w 0x24e4186490790e2 0x148c28e826709ba 0xf9c0b5806501ba 0x14e44f782f70132)))) (q (q (q (w 0x5bc3f2886f10ea 0xe5426e83668a3b 0x16942d383171272 0xbdc0ff85a115ce) (w 0xd9c28e887686cf 0x103c23e89071036 0x150c43d887110de 0x206a1b3c6430c7a)) (q (w 0x238228ec86f0f42 0x21c502452380ca 0x14c42c6875e810f 0x21fc314840f0c1a) (w 0x163643d886f10ee 0x2dea279ca1109e5 0x21ec437881b081e 0xcdc2dd859f072a))) (q (q (w 0x21ec47d89388ebf 0x814279875f062e 0x31945cc83150432 0x3414180fb0c86) (w 0x1d7e2a182f70112 0x17dc1be86110df1 0x103c22d80b515fe 0x235c462800d0a72)) (q (w 0x136426d8d011142 0x245c49e86ab0e32 0x333237cc7d513a6 0xd9c3af47a1881e) (w 0x21fc26e858c8ebf 0x44c409800c8b1b 0x278c0b5809102fe 0xd9c2c681b10a52))))) (q (q (q (q (w 0x32089c6430ebe 0x277c37c41b187ca 0x163409a851c8b1b 0x6c408982f7055a) (w 0x21da089c3670ebe 0x4d643a887b1202 0x21c431e86430225 0xd9e0b488568227)) (q (w 0xd2c1ca895307d5 0x2d3c0f18cd510da 0x215c43d88771462 0x11f449e800b10ea) (w 0xd9c416891710de 0x1c6443f451d8226 0x1476321851c8b1b 0xd4622f835108b9))) (q (q (w 0x1be62a189ff02d5 0xd465a683511181 0x136c1a880dd0df1 0x11448b86ab127a) (w 0x1474321886f08fa 0x264a28ec11306ce 0x24f426d835101ba 0x11f402289170d56)) (q (w 0x44c1b387f310de 0xd221a8c63d0a3a 0x1c2c49a451d933e 0x1aac47484d714b2) (w 0x95c63146f98faa 0x2bfc1be82928e17 0x24f42078b4f0bee 0x31443ea89d3122e)))) (q (q (q (w 0xab429884d909b6 0x2d460488f10eba 0xa4e43088630a72 0x14a414986430ff1) (w 0x3352149c867001a 0x21dc4ac81e30746 0x2d3c00d837d12fe 0x2d4006475f969a)) (q (w 0xd44149887b0ebe 0x1d7429884db09b2 0x245c49e886f11e2 0x1d7e0898c09105a) (w 0xd7409483a10985 0xdf44bf871712b2 0x2d45a68b4f0036 0x3446089bb117a))) (q (q (w 0x1d5449e886f0ebe 0x13641a88293122e 0x23c43ae853109b6 0x18a432181131812) (w 0x11f42c642938c7a 0x294410c81148b1b 0x1634628475f98e6 0x44c60485430ebe)) (q (w 0xa4e31e80890526 0x5ac42c80750435 0x5a4006890501f6 0x1636482886c8437) (w 0xf8c1a183d106c9 0x1f3c2c647f9939e 0x86c006887b10ea 0xd44149886f08fa)))))) (q (q (q (q (q (w 0x241410e421b8226 0x24f446b800d169e 0xd9c23e89170e32 0x44c1a8829310de) (w 0x163612b85e48227 0x23062dd8291031a 0x23041e789050771 0xb142dd859f001a)) (q (w 0xa4c1a8821b0226 0x18f432185430112 0x95c0d0823e8227 0x44e08988708437) (w 0xa4e528821918e5 0x2e64032800b177d 0xd4c4a64351983e 0x10143e18ab1001a))) (q (q (w 0x206c26b8c4509a6 0xd4418b855d0eb2 0x21bc43d88770a72 0xc961928b989183) (w 0x86c3d381d91755 0x10140c683950be2 0x3114195832709a6 0x15743ac881b09ae)) (q (w 0x14e44608325062e 0x2d0a460c87b10ee 0x1aac57f881b09ae 0x190c46048d78fb2) (w 0x22443b853911ae 0x2eea460c87b10ea 0x134c00683b1014a 0x135c622816f0f92)))) (q (q (q (w 0xc5c2ae87591036 0xedc5df455d86a2 0x116a1f2c3e50362 0x311432984050a92) (w 0x206c26b87b7127a 0x1aac478891711ae 0x21bc1f2855d0fb2 0x2304321887b0c1a)) (q (w 0x21ec30688750226 0x6d21f2c87f18ca 0xec538841709fe 0x97405987450e82) (w 0x3d4609817f08be 0x1640b5886d01ba 0x2efc54783b3075e 0x21d429c85290016))) (q (q (w 0x6d63a1886f10f6 0x6d21d7c79d1595 0x21dc1d788210c86 0x2940578b36836b) (w 0x7fc4f483b1130a 0x6d42dd8a510b3e 0x27ac43b41b58a86 0x1be426b89d30382)) (q (w 0x21ec35587d50fa6 0x6d41f243af90ea 0x6d663280890226 0x13445a384210671) (w 0x95c385800d1976 0xb141928329031a 0x44c04483e5036a 0xedc4a4886e836b))))) (q (q (q (q (w 0x14e42a4887708b6 0x1344269840515fe 0x1834355865309ae 0x24f442b8caf0f6e) (w 0x215c0b48875122e 0x6d443d8c6510fe 0xa7c5b743e58226 0xf941d781128a93)) (q (w 0x18a40da8c090112 0x264c4bd83ba875f 0x6d60da83668abb 0x101422e80dd0ab9) (w 0x135c26884d3168e 0x245c37c86ab127a 0x190c437847d036a 0x44c04483af07ca))) (q (q (w 0x6d6609886c8227 0x44a1d7cacf07c5 0x50c4c681138c7a 0x18a45eb43e58226) (w 0x235237cc3e51812 0x21c41f383670e32 0x91c0c7806307ca 0x44c03086f900b6)) (q (w 0x344a37cc6290c86 0xd9e0068367025a 0x18a408983e50df2 0x21fc276881a8df3) (w 0x44c4b186f88eb3 0x1be4428898c8df3 0x323e4c1130a86 0x214408947d98292)))) (q (q (q (w 0x1f241b386f90a86 0x23221b3c6290226 0x1be41b3854310a2 0x23745d443678226) (w 0x222c0c7875d16d6 0x21c12385390a62 0x2184433886311a6 0x18c29481691812)) (q (w 0x5343dc806100b6 0x1861f280890226 0x44c030812f0019 0x31dc40c40618c52) (w 0x1ee40b4886710ba 0x46c096864310de 0xf9408980610c52 0x63466582d280c3))) (q (q (w 0x30c2c685e5046a 0x21445c9800d0192 0x1842dd8a510ebe 0x2241b385430226) (w 0x2584089406187ca 0x184089814100c2 0x215c4e4887a80c3 0xcd2064c87710ea)) (q (w 0x18f403041138542 0xa0c3e180ce80c3 0x21b429c8c9a825f 0x21ec4388877029b) (w 0xd9e030887c846b 0xef21f2c4130e0d 0xea435b458d933e 0x1c1e47b842c8df3))))))) (q (q (q (q (q (q (w 0x287a3dcccb90d0d 0xc523e4c1a70142 0x52c5df481983f2 0xf41c948218016) (w 0x219e0a08b3a90bb 0x126424884970a39 0x23060fd825e9117 0x2ca2464c2cf0629)) (q (w 0x109453748d38132 0x235e479851e91ab 0x2db202ac05500d9 0x2f0c0b548e18146) (w 0xe4c0e6803c91e7 0x180426a403d8bce 0x73c10b88c0839b 0x73e2f285a10bc2))) (q (q (w 0x287c10381871701 0x23de3198a2a9183 0x11ca47dc63313e1 0x7e45b6441d883a) (w 0x247656d8314920f 0x23c23b2c5bb0ec9 0x288442048f180d2 0x20ae41588ae9293)) (q (w 0x1e5a4a6c2590fc9 0x4045cd479780d2 0x217e1f9885e92c3 0x1bbe03481990ddd) (w 0x26361e78cc90f59 0x21e24ddcc0710f1 0x1a465749c98d32 0x26b64d6887893bf)))) (q (q (q (w 0x1a44a489651081 0x27ae33d85e093c7 0x145a502c2590489 0x16ec1b245178686) (w 0x1a8635088789563 0x1aaa573c4971295 0x269c43f46ab80d2 0x2c5e520886c934f)) (q (w 0x1f941ce807d07bd 0x2ca6034886d10ee 0x1f863f781990fc1 0x2d4259dc28117dd) (w 0x2cec1884b438272 0x249c50e4b3b8626 0x68e12b81a296a3 0x216642c885f10c9))) (q (q (w 0x4e609c87231685 0x21fa391c1311835 0xf3c4cd485f9392 0x1a43ea49c987a6) (w 0x1ace03486b28fab 0x23b2531ca6302d5 0x1a422d48ed80d2 0x14c6034853088b7)) (q (w 0x12f225fc069097d 0x1a425d44bd80d2 0x117e034845e8977 0x1172230c06908c1) (w 0x1a4261445d80d2 0xf7e03483de8987 0x2592351c0690d45 0x1a44b3496580d2))))) (q (q (q (q (w 0x1a3e034868e92cf 0x1f4a34ac0690d29 0x1a448b47d380d2 0x1f5e03487d6922f) (w 0x1f123c2c0690f09 0x1a44ae47c580d2 0x1066034841892bb 0x1caa3bec0690ef9)) (q (w 0x1a41ae472b80d2 0xc8e034832286bb 0x2bfa480c0691201 0x1a44754aff80d2) (w 0x2276034889c91d7 0x2ab2388c0690e21 0x1a42c74aad80d2 0x282e0348a0a8b1f))) (q (q (w 0x20025a1c06919a9 0x1a44b7480180d2 0x2d660348b5892df 0x25425b2c0691a1d) (w 0x1a468c495180d2 0x28360348a0c96d7 0x22da5b7c06918ad 0x1a464e48b780d2)) (q (w 0x2e4e0348bd896f7 0x240a06cc06901b1 0x1a449d490380d2 0x18603480609277) (w 0x9e209ac0690269 0x1a4044427980d2 0x250603489408113 0x130a034c06906cd)))) (q (q (q (w 0x1ec20343678236 0xe741ef83ed00ee 0x29f40b5407786a6 0x1adc32f8b2c9753) (w 0x2eae53489f0965b 0x117a5dbc65f0bc1 0x1ca422d4bbf927a 0x2c4a394c21d118a)) (q (w 0x15237cc4990df2 0xf5c058822102b2 0x1e7c22e40558bca 0x26cc22d41598d22) (w 0x26ce0b8881a8f3f 0x117a5e0ca3b04bd 0x1a44073819912e2 0xd4c3b883de92e3))) (q (q (w 0x2f66318887a8ee3 0x206c42b832115f1 0x1c4257cc87f10ee 0xde442e4711824a) (w 0xa400f839286f3 0x566073815890bb 0x6ca5efc4230a69 0x1be45ef4be1804e)) (q (w 0x2fee57a866897bf 0x2e0e11f8b830485 0x1c9a603c39d16a9 0x2982243c4870916) (w 0x25c5b3413d827a 0x19d60a186748917 0x3212530c8f10f8d 0x20bc3434b678016)))))) (q (q (q (q (q (w 0x1061c78040905f 0xcd2604c1e312b9 0x239a19ac689170e 0x3fc4bd811b0262) (w 0x21bc3488c6500c2 0x19040b488570c86 0x268a473c63710fa 0x263c5bb834b167e)) (q (w 0x21bc438897b0236 0x2e1e0b488570c86 0x28c1688b9f13d1 0x30762418802973f) (w 0x21cc5cf8175170e 0x190c437840f11ce 0x239e31b887d10e2 0x149c027820f03d1))) (q (q (w 0x5a443b8279046a 0x26843a28a71081e 0x21c443d8a310e82 0xb3c33a41e990da) (w 0x296c6198995059f 0x120c0f28872970f 0x239c5c381e908fa 0x190443d887d10ea)) (q (w 0x190c437863d0c6e 0x1b840b48857105a 0xc020f4c2ad0606 0x137c439430387da) (w 0x1b860b781771036 0x2e7e1a9839d16aa 0x5c440d811f1615 0xfd41f8807b10e6)))) (q (q (q (w 0x9e40248b9f0fca 0x1ce44d083df0792 0x11845aa87450e82 0x12d42c5839d07b2) (w 0x2ca419f407b86a6 0x12043a9897f0e72 0x200c13c89a301ce 0x12d40b581750236)) (q (w 0x273422d433f81ba 0x1d41ef873712d6 0xf6427184e1067e 0x2fe44d980a709ae) (w 0x1ec1a9858b073a 0x1cde0bb8872814f 0x29e05386e10fc9 0x5dc0b98cf110e5))) (q (q (w 0x12ec3a8896b08b6 0x1b861a9839d014e 0x5d419f84791005 0x1f941f683f510e6) (w 0x1d44b5845b0dc2 0x29c25d87690ea2 0xf642c5839d00f6 0x2a43b4407b86a6)) (q (w 0x38408486e702aa 0x1d44367896b08c2 0x120423c84bd0eae 0x2a60a384d2814f) (w 0x21bc070c1751839 0x169450086c310fa 0x120c647410983f6 0x4244cb81751006))))) (q (q (q (q (w 0x4244cb864310de 0x4261ce8877072a 0x3ec07f82cf0019 0x254c04589e082ab) (w 0xcfe141800d059f 0x21f40308009059d 0x1a44320816b0c6e 0x29c51842cf82aa)) (q (w 0x103c25e875112d6 0x21bc4368875036a 0x11e624184c0814f 0x11e454980e7022d) (w 0x103c08d800f014e 0x29e438886f10f6 0x21b40538a131005 0x200c23f8c76814f))) (q (q (w 0x1f940bb817310e6 0x21bc08d887b014e 0xfbc1cb40a790e2 0x21cc23f87830ffa) (w 0x1a440a3817710e2 0x3c08d816910ae 0xe5e0b98802822f 0x2d344384117822e)) (q (w 0x12061ce886c88f3 0x2792370c53910e9 0x130a3c1c149018e 0x1ea509c5f7157e) (w 0x25b43524b0b881e 0x1ec619887692db 0x5a442b84b5081e 0x18344b64b2990da)))) (q (q (q (w 0x7ec5b6496d8f46 0x215c43a8b291892 0x21c44cb845102d2 0x307627289b2973f) (w 0x18cc5cf4c4590e6 0x28446088bee98af 0x265c062813f062a 0x5a442b80fb02ce)) (q (w 0xaa41c58b769823 0xd2c5bb4c618846 0x14c43ae873f08be 0x1a44630887308fe) (w 0x318631884d71006 0x2de456885630725 0x5fc0e4803b04aa 0x2e3427d88e509fe))) (q (q (w 0x30f443d82af10fe 0x21f44a484af0906 0xc5c3c1810d18c2 0x135c0b081fb03de) (w 0x29bc31783150622 0x4fc00580dd08a2 0x200c4cb80c7018a 0x215c07d816701de)) (q (w 0x120201dcc1102d2 0x26844a584bb18d2 0x209c3a0887f10e6 0x21ec3d1896d081e) (w 0x21dc26b88710d22 0xdc4a48c3d0906 0x206c401845110fa 0x151462b410d82c2))))))))) (q (q (q (q (q (q (q (q (w 0x434318825590f6 0x2c0048254821b 0x265c09f85730c62 0x21b212ac16910ae) (w 0x117c1a58b77182a 0x182c32b87b70e7e 0x265c2288691187a 0x12c44fc448190fa)) (q (w 0x295c3418343068e 0x209c122887304ae 0x239440d860b034a 0x2e7c43f89390f8a) (w 0x21ec2a2896d081e 0x21f44a484830902 0x24228869104aa 0x21c440188410016))) (q (q (w 0x215c09f89970ae6 0x2c004810d02d2 0x215c09f89970ae6 0x1374622410d82d2) (w 0xec086831084ab 0x31406380ef02ce 0x5a442b813f01f6 0x2d4c2ad403b81ba)) (q (w 0x2d52086c8771616 0x2fba257c39d182a 0x120443c828104ae 0x21f44a48483038e) (w 0x71e3188a7d182e 0x12bc202863910ea 0x37412a810d10f6 0x5a442b8c711082)))) (q (q (q (w 0x3cc401887110ee 0x340168b7710da 0x71a086c9970076 0x3cc4018c7101ba) (w 0x340168b7710da 0x5a442b89970076 0x10140e3c63910ea 0x21c443b80dd095e)) (q (w 0x340168b7710da 0x1302257c9970076 0x21d43a8896b0f46 0x21ec2078b0b0976) (w 0x3cc40180dd095e 0xb45bb886d073a 0x21c44cb803b001a 0xca441744af90ee))) (q (q (w 0x15940e4818d11ca 0x151458588750676 0x21dc638899710f6 0x1ea2adc16910ae) (w 0x18e40e38875080a 0x12bc26b855b10ee 0x2ddc436810d10fe 0x34015802d132e)) (q (w 0xae01d816310e2 0x1db4086c33b0319 0x71e0fc83150502 0xac5d2816910ae) (w 0x58c01d8c71132e 0x32015c16910ae 0x215c0b18ba517c6 0x2e94220899702d2))))) (q (q (q (q (w 0x58c4cb803b08a2 0x12be0b488570056 0xec0068be3132d 0x1f9412c88788ab7) (w 0x265c60b83f507e6 0x2ccc38e84d2905f 0x120c3db86590ace 0x118443e89490e7e)) (q (w 0x18e419481b50c62 0x1a4412b818d1676 0x5a442b899708a2 0xcec60b8a3f1006) (w 0x3cc638899701ba 0x21cc0bb87e5095e 0x58c4f28405105e 0x342ad886d0056))) (q (q (w 0x71c0b488570076 0xec6388997095e 0xae0b4885702c6 0x1db456d82810319) (w 0x7ec3c985730676 0x265c63881630056 0xae01d816910ae 0x208443841c78c7a)) (q (w 0x3fc00684511616 0xac0aa88770076 0x55643d816910ae 0x21b40aa864110e9) (w 0x59c1f3802b038e 0x215c4c788c882ab 0x340aa806502d2 0xae01d802b01fe)))) (q (q (q (w 0xa0c01dca8f0019 0x51c1a88219062a 0x7dc5ed8a3e82ab 0x22c4a984410fca) (w 0x5540038009013e 0x51c015816b08a2 0x19042a1816910ae 0x13ec3838a3682ab)) (q (w 0x71e4398171066e 0x55418a827b067e 0x51c003802b02d6 0x1144004816910ae) (w 0x284416781c6895f 0x554257830505a6 0x5ac04f8441004e 0x215c0a380070056))) (q (q (w 0x71e228800902d2 0x13ec2da86c7146d 0x105c50b8c8e860b 0xe5420283df0e6a) (w 0x5ac03a80a9146e 0xac0b48857028e 0xe4c2c18a3e895f 0x21fc25785330846)) (q (w 0xdc419f8873060a 0x1f940e3831104ce 0xa400f8953036a 0x1c004809f0116) (w 0x51c015816b08a2 0x21ec320816910ae 0x2844409401f82aa 0x4ba014c14709e6)))))) (q (q (q (q (q (w 0x2a0c2ce83d10aba 0x2a451b88670182 0x21cc0b8833709f6 0xc54014863700d2) (w 0x7c1a8803b0506 0x5ac228869102aa 0x5a442b81470056 0x298a00fc63d0c82)) (q (w 0xd2408c87ad0a6a 0x15fc32f8661064e 0x20ec2f388ef031a 0x2744cc83f710f2) (w 0x30421080910fca 0x265c4bd809713ca 0x51c0b5801f18e2 0xa60b488570056))) (q (q (w 0xee2fb82b50aa9 0x279421380290c89 0xc442b981ef046e 0x25ec04b8c71062a) (w 0x5ac00f8451132e 0xac0b48857028e 0x8943408b968053 0x7ec3c985a102c2)) (q (w 0x3342a18a6f13ca 0x25c6388029050e 0x7c4cb897b02d6 0x5a442b81470056) (w 0x18cc617887c8053 0x21cc49981751006 0x21ec53784d707ea 0x15cc59a8317019a)))) (q (q (q (w 0x31c442081fb0f26 0x265c04887e51332 0x215c0a3816b003e 0x21c4014802b02d2) (w 0x24cc6178802825f 0x21ec420852902ea 0x18cc43e8311062e 0x25c4f28427019a)) (q (w 0x5ac0978c7112f6 0xac0b48857028e 0x21c4014801f132e 0x1f944cc8bf909ae) (w 0x215c0a3816b0122 0x7c4cb802b02d2 0xf4462f402990e2 0x8dc01480a915da))) (q (q (w 0x3342108427062a 0x2443f2812f13ca 0x31c44cc809712f6 0x51c0b5801f132e) (w 0x11440b4885710e2 0x27dc439401f8056 0xee41a1834707ea 0xac228816b00be)) (q (w 0xf64323801f096a 0x21fc12a80a68053 0xd1c1fa88730b82 0xee41df881b0686) (w 0xa40a1898f0262 0x12d4228816910ae 0xf64323801f0bd2 0xcc09184c28053))))) (q (q (q (q (w 0x1d243a086c91342 0x21044a480e70f46 0x19044018647081e 0x11d440d897310ea) (w 0x21cc29a817102ea 0x48e00f83ed07ea 0x16ec43f82551771 0x265a097c6910b4e)) (q (w 0x4bc4cd859f14b6 0x11d45a7874112f2 0xfd443c88730a6a 0xe7443b83db07ee) (w 0x5560b48857003e 0x71e2b98165121d 0x183c37b80b70be9 0x5a437386ad145a))) (q (q (w 0x1e8a05bc39f0d22 0x48a143c80301ce 0x2da014c02902aa 0x1f444748b4f069a) (w 0x14c43ae87610e7e 0x137c08f80e51282 0x316c40d882718ee 0x5cc0b788731006)) (q (w 0x7c207869102ee 0x2ca40038c6c816f 0x5a442b88750a86 0xf642f4801f0056) (w 0x48e0d58c6c823f 0xac0b48c6d10ad 0x95451a859682ab 0x206c3a980a714e2)))) (q (q (q (w 0x46c098830904f2 0x11440b4885702d6 0x103c2f484b50056 0x5540ec8877003e) (w 0x243c1238877073a 0x33dc416811f0246 0x2dc3f2802900ea 0xac0b4885707b2)) (q (w 0xdb45bb4029803e 0x55623e876a8247 0x17a422888e70c89 0x12d44bd898f0246) (w 0x5a442b802b003e 0x89c29042b58c8e 0x1a443e6812f10f2 0x14d2097c5a7003e))) (q (q (w 0x338c66d859d1626 0x1c945cc831509e6 0x254c04f80990506 0x5a442b816b02e2) (w 0x21b4323802b08a2 0x130a182c9970c82 0xc2409d85a5072a 0x15a42ee87b90f32)) (q (w 0x169c2dd8879044e 0x46c0b488570d22 0x29d41848bec867f 0x5a442b833f0b42) (w 0x17a466d433f8c8e 0x29ac169434d8c8e 0x1e6416a830711ba 0x236c2ee892d0f72))))))) (q (q (q (q (q (q (w 0x163452643078ad2 0xd342d3830710f2 0xcfc43b8c690a72 0x7c20784b50d22) (w 0x21d452d882d0c8e 0x254c0a189970c82 0x120c0158177027e 0xc144c781751006)) (q (w 0x5a442b85e9056a 0x2dba183c02910da 0xc1c43f860d04aa 0x46c0ba88030906) (w 0x1a443208875060a 0xad44cb85e9003e 0x206a182c02910da 0x5ac08d813102aa))) (q (q (w 0xac0b48857013e 0x19040344155803e 0x265c182887302aa 0x191c014886d056a) (w 0xa600f840f0d22 0x47a0aac637132d 0x215c09f87db0c66 0x2a1c43b42b582d2)) (q (w 0x2104625890f0572 0x18dc1a5802f072a 0x48c43a8b771476 0x1d4c47f82b510da) (w 0x1f6c40d84df097a 0x46c09f898f0262 0x7c207816910ae 0x2ca215ac15510e6)))) (q (q (q (w 0x21d42a1811f012e 0x47e43685e9003e 0x55415a897b0c66 0xae6014887d0056) (w 0x1d0447f84170075 0x14e41a584610e8a 0x7c207887707d2 0x2f341ea403b8146)) (q (w 0x2104073803b03f6 0x47c0ba88030c6e 0x215c31988750a86 0x21f415c85e902d2) (w 0x95443f403b8052 0x36c06742b98d0e 0xec0aa43058852 0x2782014c02910fa))) (q (q (w 0x4c440d84df022e 0x5ac00f816910ae 0x5a442b802b18da 0x5560148bd88077) (w 0x43c03b83870cb1 0x1cfc36487390f6e 0x1ec22f87490e8a 0x120c00f869106a6)) (q (w 0xc1e31c8874821f 0x21044a480e7021e 0x5d440181770fca 0x71a087c63d10fa) (w 0x23fc2aa8603031e 0x21d4609845f0e8a 0x265461985370a7e 0x18f4420899701ce))))) (q (q (q (q (w 0x43c40188770906 0x12d4015845102ea 0xf640b48857003e 0x59459a410f90fa) (w 0x265c0fd803b18e2 0x18f401dc16910ae 0x265a0e3c10f10e6 0xac19fc16b17fe)) (q (w 0x21ec0aa810f10e6 0x1ff440d434d8052 0x5a442b811b0262 0x21dc1ce863d069a) (w 0x43c439847d038e 0x21ec00f815510fa 0x31e43fe41558052 0xae454941c788fa))) (q (q (w 0x1204202842b0886 0x200c4a4848301ce 0x21f40e3887302ea 0x33ac184830b0c62) (w 0x46c22883e9005e 0xa443d8165027e 0x265c42081311036 0x12d44c7815510da)) (q (w 0x71e0b48857003e 0x265c0e38b7d121d 0x5544368165131e 0x21ec31e816910ae) (w 0x18f44cb41c78052 0x21b40e3897b0573 0xac014887b02aa 0x5d428483048053)))) (q (q (q (w 0x584279887319c6 0x254c5cc80690506 0x1a441ec8099013e 0xa4228816910ae) (w 0x5ac32086370c7a 0x12d40f4822b0056 0x183c3ad4155803e 0x206c09789a507e2)) (q (w 0x2940b88109001e 0xb3c4ff859f10e6 0x1da443b87e5072a 0x21b40da8b0b016e) (w 0x21d4115807502aa 0x19040f4816b10fa 0x21ec207863714b6 0x11440b488570c7a))) (q (q (w 0x135c00f84b50056 0xbb44cb41098052 0xa1a097c02b0212 0x21cc3a8817512d6) (w 0x135c1ce83f50976 0x7c20788410052 0x25ec43680b70fca 0x2de0158109132e)) (q (w 0x266c4e38681066d 0x1e4c13f81610772 0x15cc4e48ba5001a 0x12d409780b710ee) (w 0x5a442b8029003e 0x265c015897b10f6 0x21ec08f84c10212 0xac084899712f6)))))) (q (q (q (q (q (w 0x43c19f8872816f 0x4244cb897b10da 0x2dc31880b70056 0x18c4087886c8057) (w 0x2ddc43640b796ee 0xbc05b88730076 0x4fc3ed863d121e 0x5a442b802b131e)) (q (w 0xfc403b403b8572 0x1ec3a987e50e72 0x135c00f8c43022e 0x206c4c7811b0052) (w 0xec43b802b0262 0x21b203dc16910ae 0xa401d8ab307ce 0x215c31e813f18e2))) (q (q (w 0xc1a01dc02b02d2 0x29a01dc03b00f6 0x7c25a845107b2 0x206c4c7802909ae) (w 0x5a442b802b0262 0xb0c43e407b8076 0x135c00f8873056a 0xec43d811b0052)) (q (w 0x316443e40a78056 0x2d3c230848301ce 0x5d440183e90696 0x1ec4368953014e) (w 0x103c25e875112d6 0x46c09f803b10f6 0x7c01484d70056 0xfa200fc16910ae)))) (q (q (q (w 0x21b41b5802982ca 0x21bc0b48857131e 0x83c663402b803e 0x8d42c98657145a) (w 0x1d5453888e90566 0x14e434887530ea2 0x28fa01dc87b10ee 0x95443f8a830b8a)) (q (w 0xf041ce803b1886 0x11d424883dd10ee 0x18fc29a8c3310ea 0x50c08d86c30c76) (w 0x5dc3f2814710e2 0x5a442b802b07b2 0x252443e89971082 0x5d400f886f13ea))) (q (q (w 0x14cc21784728077 0x190c080803b0c76 0x215c00f886f131e 0x11a429a403b82d2) (w 0xbc0bb8175048a 0x190c4cb81650076 0x215c00f886f131e 0x18ec437407b82d2)) (q (w 0x8d205bc01f014f 0x1d4c538824703b2 0x2dc03d84d71886 0xbc43a890f10ee) (w 0x190c4cb803b06de 0x21bc0b2802b07b2 0x21c44c7811b003e 0xae0b48857028e))))) (q (q (q (q (w 0x19fa01dc01f18a1 0x279203dc5a10b7e 0x13ec5cb807b12f6 0x2b6c4b0842514de) (w 0xc54361863b174a 0xac0b889e7183e 0x5a442b801f10de 0x2b3a05bc03b132e)) (q (w 0xfdc28c88790d02 0x5c4299847306ea 0x2744cc81770fca 0x25ec0b58c71019a) (w 0x265c0158ba512c2 0x5a442b80b70076 0x7c437863f0c76 0x21e447a85928213))) (q (q (w 0x1a44564851d0b4e 0x21d443d853910fa 0x954157410f88ea 0x125c248810f10fe) (w 0xc5c084853508ea 0x252443e887b0c7e 0x21dc1ce81750c6a 0x21c4361897b1866)) (q (w 0x25840b58999016e 0xac4cb863b174a 0x5a442b801f10de 0x331434341098076) (w 0xd2c43f887908e6 0xf7c305860d07ee 0x1e2c4e9873b0be6 0x76411b82350f0e)))) (q (q (q (w 0xe7429c8109170a 0x266461980cd10ee 0x5ac4bd807518e2 0x5dc3f2826712c2) (w 0x21ec36180b710e2 0x215c015863b174a 0x21d401d899702d2 0x21bc31a887d0c7e)) (q (w 0x33c6384109803e 0x281c437410f82d6 0x14242d94117803e 0x43c1538ce301b6) (w 0x36e188817502e2 0x118c087cb070975 0x1e2c3aa80db080a 0x25ec4cc8235073a))) (q (q (w 0x76443b811702d6 0x21d408483150ae6 0xac31d863f174a 0x5a442b801f10de) (w 0x2dc438803b132e 0x1f9401dcbf90057 0x2de4cb89990122 0x21bc0b4895b10ad)) (q (w 0xda408b40db803e 0x21b44cc80db02d6 0x7c4378643132e 0x5bc3f2803b01b7) (w 0x21bc32180b68077 0x21c5ea40b7803e 0x3dc08b817f03f2 0x215c01d80b702d6)))))))) (q (q (q (q (q (q (w 0x265c015887302d2 0x36c00f886f0c86 0x76431882348077 0x1a4c43a8ca110fa) (w 0x1d74401863f10f2 0x4ec0b983f314e2 0xfd462187e50ea6 0xf6432189970b16)) (q (w 0x7c437811b01b6 0x21c4098881b09be 0x5a442b803b028e 0x30ca015c02b10e6) (w 0x51c01588770d86 0x36c1ec803b0286 0x7c4378643132e 0x1aca00fc16910ae))) (q (q (w 0x335c49a402b881e 0x21e20784c28077 0x1a1a05bc94d1059 0x95c41640db8542) (w 0x45e29c8a968213 0x217a08fc1711289 0x23ec4a289a7165a 0x25144d384a50932)) (q (w 0x14e42cf88cc825f 0x23142a185670e52 0x21c453485e1081e 0x2f642f48a4707a6) (w 0x126443784a508ea 0x251442f89a70d6e 0x103c3cf413b825e 0x91c267818f10e2)))) (q (q (q (w 0x2c04b8057085a 0x884058806d04be 0x17941eb85670b02 0x2f642f485e100aa) (w 0x1264437849f08ea 0x251442f89a70d6e 0x149c27c887080ab 0x1542d385bd119a)) (q (w 0x2f642f488c5043a 0x47c24c886f08ea 0x1adc09d812f10da 0x18cc4a2885f134e) (w 0x11342dc4055934e 0x1664107804b00af 0x24f40e083550b26 0x104c3ba876f0e76))) (q (q (w 0x159c394854f0ee2 0x2f6446685390bc2 0x21b41e084750ba6 0x29a410e88c5072a) (w 0x217c35b805507a2 0x25144d3849910de 0x5dc0e7404b825e 0x21c44d8882b10d6)) (q (w 0x23142a1804b075a 0x1541ca83d114d2 0x17a408f812f10da 0x1264437847517b2) (w 0x251442f89a70d6e 0x103c60e84ba8097 0x21b451887411342 0x11d4252849f1456))))) (q (q (q (q (w 0x12c57a857910ea 0x2f642f483ad10e2 0x126443786b710be 0x167a02ac945134e) (w 0x15e42a18055072a 0x2f642f48af50b7a 0x251442f89a70d6e 0x21b43198b1280ab)) (q (w 0x1b624c8395073a 0x2d34058c0e718b1 0x21bc254880308ea 0x25144d38bd90932) (w 0x268403684ba823f 0x21dc60e811f0e82 0x21bc20780550096 0x25144d38bd90932))) (q (q (w 0x47e5dd842c80db 0x69c42080e71339 0x50450f800d031e 0xc84267811b028a) (w 0x2cca097c0a910ae 0x47c097813b8cbe 0x17a403a8cf7105a 0x200c24c886f093e)) (q (w 0x5c440d81770952 0x129403688710846 0x217c5ec804b00aa 0x1dc2025c945134e) (w 0x13e41ca83d11486 0x17a443a85390096 0x21dc24c886f17b2 0x1adc036887100aa)))) (q (q (q (w 0x21b44a2885f134e 0x21c458a89a70c66 0x17a424c86b700da 0x12e4a289a717b2) (w 0x6240e5862d17f5 0x1b611b8b0480ab 0x261c097c5a5015e 0x4bc1f341558762)) (q (w 0x2bc051825e825f 0x1542f0822302d3 0x17a429a85e70e3a 0x217c02589a717b2) (w 0x91c4e241c7928a 0x16740e383e91702 0x88c31b8055025e 0x150c2f385e10e3a))) (q (q (w 0x17a402585350c66 0x25144d3885f17b2 0x71e0bb8944825f 0x312c0ba80b11005) (w 0xe5443884d70696 0x14d431989f10846 0x15fc4a2804b17b2 0x217c4d3886f025e)) (q (w 0x97c5828bda8163 0x17a431985430146 0xfa44d3885f17b2 0xef42c081c70162) (w 0x18cc4f883cf1536 0x269c097857f0846 0x12c42f89450a6a 0x39c24e82c0838f)))))) (q (q (q (q (q (w 0x200c41688410332 0x5d405181650c6e 0x2f6431988750d22 0xfa20f4c945134e) (w 0x17942ce81e90162 0xef43ab8705038e 0x2a6c1e7840f0976 0x108c4f88871072a)) (q (w 0x135c319812f0afe 0x269c42f8bd90a6a 0x2c6437804b128a 0x2512097c3cf0771) (w 0x2a1462c41c78e5e 0xc8c19087570d76 0x103c43f881b024a 0x7a643889a717b2))) (q (q (w 0x5dc3788cf70465 0x6640e384610e92 0x18cc43a83530d22 0x21bc20780b110da) (w 0x21044a289a717b2 0x169441681d90c6e 0x4bc0f488571866 0x17a4319854309ae)) (q (w 0x21c402585350162 0x25144d38bd910de 0x1fd40f48856843b 0x21c40e38c4b072a) (w 0x87462c89a717b2 0x21d41a9854309ae 0x2f642f485350c66 0x21b44d3804b128a)))) (q (q (q (w 0x47a0f4c86f0162 0x2f642f4853509ee 0x8764a2804b134e 0x21fc40d83210cf1) (w 0x147c16a8bfb0c16 0x1c3447c893f0f8e 0x87426a811b05fe 0x150c26b85a503b2)) (q (w 0x15fc5e585a70c66 0x215c139886f038e 0x7a421186371082 0x25145ec85e90a6a) (w 0x71e4d3885f0096 0x6cc0108b810725 0x8864e28944843b 0x91c487859d038d))) (q (q (w 0x16fc02a821d0442 0x15fc5e58cbf0c6e 0x14d431981e90846 0x12c4a28bd90bd2) (w 0x25140b889a710be 0x103c08b8876838f 0x159c2bf842310e2 0x2c4436886f0e3a)) (q (w 0x14d4319887509ae 0x217c025894517b2 0x1541bc4221934e 0x24c42bf8cbf10ba) (w 0x5ee319850b02f6 0x154057817506f1 0x108c2bf8cbf10ba 0x8840e3817b03d2))))) (w 0x2f642f485350c66 0x12c4a289a710be 0x4b8162 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,216055242899462),(8,74961665795205130460053562),(15,63),(20,13893157019),(21,38689869393186286123597850),(25,5679292589441038684265956960772106),(27,136355885326525),(29,9335137998014074421417),(30,596757224602989713222991478918),(32,977373488317800582),(37,16913186945),(43,307042983687456023622700843014),(48,74961887142613322904313953),(52,9150620989088540393569),(54,797231153564221583),(55,321265438430319699119964784956359499186314),(56,130302598029450),(59,6774589757921262547334129345167377),(61,76170997623352613229904026),(67,12765664862997775466522),(68,74962256289190918019350625),(83,1990742),(84,120960977551547),(91,132503029792784),(94,134700644655253),(100,109416715953224384858914863),(101,1058470171944280203),(104,139104060383445),(105,990912329109119178),(108,7140032177226632345236223594332257),(109,1139544860908789941),(112,123703179026519),(113,131953275027600),(120,118207768879242),(124,8929215044004330766538),(131,128658296430691),(132,132503030800430),(134,6899893027718841974926),(135,12766160327676531458122),(136,1612416766616289350),(137,851282596570955932),(138,9335169527061702738093),(139,2332742055024220923773504356761679),(143,8929210537655790100622),(145,127007485976711),(151,995415378242396298),(154,73148646198809848877400102),(155,32039633624114613744893979),(156,8965964399368870273158),(157,9298280541963685667019),(158,8080516178031825715357),(166,109415387251655096578826282),(170,8670987648569691218088),(172,319415129713762427550740922393),(175,835670),(180,932342441188851855),(192,139104395591853),(194,222104838832168),(201,31131758528153741401669642),(207,10847144907794660253719),(209,1085463728806281351),(214,7140032177226189398194074076061783),(215,100067437764751),(216,71031291808897980798419078),(218,126458200178759),(219,16174129201),(224,3416427),(226,1053944579802652841),(228,128104850071694),(230,1094499518719279258),(231,8892393622247847714960),(242,1843224),(249,1058442681200779430),(260,31435871654542306642878486),(266,123709823836364),(269,1085468127255675049),(270,70126184012810431172509863),(275,131951059410991),(284,9298244509317503254700),(286,579425459663930110096941596806),(294,124258371321962),(296,16107307105),(298,8389369947),(304,14765719648),(305,11437499272096421175334),(308,11585118260682304167978),(316,12766200861180406939674),(318,7637744776267170939016),(322,6862977020473640075402),(328,1139543212648267957),(329,76473450479738993235148974),(331,63140926257734053179022696360545189960),(332,2434173912501107104681488659439663),(337,103366643605651),(340,75264561540101164989128888),(341,1414163272303001626),(354,139104395583661),(355,1139539913509036205),(356,1139543211641249949),(369,4427475311459307946008),(372,76473487157030168680571050),(374,96217603424391),(381,1414163272303001642),(382,1414163272302936090),(383,1414162721943142426),(384,1843216),(385,15100141645),(387,1990758),(397,15503843463),(401,12765561280206010277917),(402,6936818045462168944774),(410,76473450484239294126260380),(412,1085484072120484009),(413,842269349196808334),(416,220457719136328),(429,100063276130355),(430,846849518089030855946956030024),(434,1117025214578606280),(435,1558330689328922698),(436,968387731553378443),(440,842273747646120104),(444,38552277366826182302005448295809417350),(456,1049431081818857606),(459,1187864),(461,986406529451376782),(470,8929282601297611768013),(471,1085497266461556937),(482,1630361895557636173),(486,198465338834984),(494,123709622509772),(495,1504245711217672206),(498,34759827421229969580310534),(515,27506272503542194532073478),(520,123709622419609),(523,3416435),(524,846853145309220565352855535686),(526,7969961830873688096915),(529,123709890977992),(535,133055739748507),(540,15570698352),(544,599233709255209296722970951818),(556,3099395317538511470598),(557,1540279456911474758),(558,1540279456911474710),(559,1540279456911376406),(560,1540278906820018198),(562,1914089222441615402),(563,9664602191),(565,102261762416683),(568,129207314800838),(572,12618554794363924963350),(579,1837521980254421017),(581,1085463729074946187),(585,136903762043084),(586,119311441690777),(593,136903761952921),(598,1117015867454570701),(601,62476312257366017395436919340032163912),(605,1558296054712647754),(606,1558296054712647706),(607,1558296054712582170),(608,1892472),(609,1558295504352788506),(611,102816753819818),(629,1824026575072108616),(631,114852675792889122365546525),(633,467997858884264306003884032134),(634,37480131907821365445066780),(642,121510733349021),(647,120410617757883),(649,139103053611165),(650,9335137998565105172637),(651,1008927827197239452),(652,1135028616763613340),(654,9335169526511208923336),(655,11437499272096421175318),(657,13892935819),(658,856689267197407851383156326406),(659,284758853980834210783664201807),(664,1585337444088905816),(669,3911169165217732329512),(670,117581244339748101895807014),(676,139102986346675),(683,1139543212648358115),(684,13892706350),(695,13208413748962376736809),(696,1008919578443644982),(697,1058448728716075162),(711,63145347830456800377835441619514777626),(728,114852675792881974466011165),(731,7707632599820903830494030546501704),(740,1121528812594897041),(741,1139531665762648237),(742,9335151511563211866284),(744,9298240006267967209642),(747,13208765035231608365154),(757,119857237205085),(779,8707921662516351344815),(780,8855486620551492485288),(788,100613434908761),(789,626472622208523650349258932396),(791,120410617782426),(824,114852565094406981922807837),(826,129205167079563),(839,4722911482202137542712),(842,28992077886),(848,16107184225),(849,4612231017210124419128),(850,113643749955257344492765209),(851,213308745809960),(852,930969599781064652067789275161),(853,576514084792107070),(854,222652312666118),(855,224851335921670),(856,224853617901608),(857,4722780864068645797914),(858,38689574245281106435366974),(859,136904298930380),(860,2810167),(861,3547451),(862,4612122917624525439038),(865,1859799),(866,3318039),(868,3547417),(869,3186971),(870,3416349),(871,3547421),(872,216057524879400),(873,32038452888361113923944458),(874,220455571390504),(875,11142315338119512449038),(876,216059672625224),(877,113809050968161),(879,3186987),(880,126451555590243),(881,1139547611097555145),(882,2711851),(883,27506161805062804009533446),(884,139104597278893),(887,38689426536200734379425806),(888,3547439),(890,102816485294234),(892,9187514500331408662735),(893,8634067138824709456076),(894,40213893525861084426401216250113294383),(895,1135037413930541228),(898,3547447),(900,120409141239986),(901,1085468127255666827),(903,136905372786864),(904,27808651491857247890653213),(905,139103322202328),(906,132506654679185),(907,3187015),(908,563003285842886718),(909,3252597),(910,1135039612953886941),(911,218258695880776),(912,3285353),(913,968376735967191175),(914,8634008574435555172495),(915,224306009833544),(917,32342381650910976496189482),(918,1761334),(921,84122774159498),(923,1187936),(924,3481935),(925,3514703),(926,186372858675272),(927,3383639),(929,9335142492817742848157),(931,12655551931824233791558),(934,32342381650910976496230442),(935,12765709902292852490266),(938,3514715),(940,138548934877277),(943,626472622208528154501192302766),(945,3514721),(946,76473450479738995181469900),(950,96218677321870),(953,13892804747),(956,76171477306278366437531848),(958,7708172398800220013494626989596701),(961,70730241049204429214081162),(962,35063091961364546388115530),(964,32039412254177976394006534),(969,1058449279075868826),(970,37480832969660159670714408),(971,23287824446),(973,1139539913509298381),(974,842273747645841542),(976,111829881547431942942285874),(977,103367622207080622914215958),(978,35063092006408789468790858),(984,1085486820698218641),(986,36573880323514957748928556),(989,9150404784419448447030),(990,3449191),(991,1139544861982859464),(993,1053958323832209555),(994,38690090862199362336251929),(996,70729798237272470224715911),(997,1035948325181448397),(999,316947410474810426097557692478),(1001,27918336062),(1002,28186771518),(1003,28455206974),(1004,986391133134340230),(1005,11745247375),(1007,927827294809759772),(1008,8486322008206566809616),(1009,136349978918928),(1011,131956429406352),(1016,1053955572166901857),(1017,968374536943911051),(1020,74962293200719308108980422),(1021,76171476923427309207920729),(1024,4722645732437975711782),(1027,1117015867252736089),(1032,8855401009271242760281),(1033,842274297670394003),(1036,842270998598467723),(1040,8929210537655118815371),(1041,1135030266030686301),(1048,8670987639222433071242),(1049,113812742217867),(1050,34760454700612563551961138),(1051,14430101639),(1052,138546586230899),(1054,1761394),(1058,9150548930945954291766),(1064,129207784136843),(1066,76170370235846239772459062),(1068,1080987069697179706),(1069,1058449279075877039),(1070,1044953874295808135),(1075,120960977641619),(1076,9150566911255912357917),(1093,9335137995266167873751),(1096,76170591763467142023053466),(1102,4612231017210392854588),(1109,1058466323049865370),(1115,5111781311527983705351631355232316),(1120,579416089308092343225110610058),(1124,842273747041992855),(1127,9298167937122211668057),(1128,1103514962096447634),(1129,15772278923),(1130,990912328974688403),(1131,13909362977973501091862),(1133,95667176218673),(1135,139103322177693),(1136,8486434619096563007622),(1137,9150621011627119288416),(1140,3449209),(1141,4722929496601989447742),(1142,38690090862204860565749816),(1144,27717009470),(1145,7896026203352466571403),(1147,9187537012281761718472),(1149,1121513968852615368),(1150,3099395317540793450536),(1151,3481959),(1152,38689869460746876463071270),(1153,4722911475605067776056),(1154,932345739924947091),(1155,69520134529876093897367686),(1156,120410952851598),(1157,113809789468811),(1158,120960977592459),(1159,1058448728514674830),(1160,91277699689437103546294314),(1161,93695551328666912121282582),(1162,8855419025868775497821),(1163,28723642430),(1164,113808983547975),(1165,13892698183),(1166,73146985798218124566413458),(1167,932356185419800747),(1168,120410415964299),(1169,13208332681418425950255),(1170,1139542662825058485),(1171,1094477525801844870),(1172,118209782169742),(1173,14698537099),(1175,139104596893867),(1177,121504357154906),(1178,139104396075240),(1179,1139543212648317130),(1181,316950433453550340663233151036),(1182,3514711),(1183,3449143),(1185,3416379),(1187,1008891537675518010),(1188,136351656902713),(1189,139103322218696),(1191,3481903),(1192,4722884429816101527578),(1193,9799065678),(1194,129207314800775),(1195,933974),(1196,213856219643910),(1198,576493191252230170),(1199,113643749955257346237980728),(1201,14698111110),(1202,4722645736836559159318),(1203,38690090731581227435180057),(1204,3383607),(1205,3449175),(1206,2596457950851484363688857282224150),(1207,4722830383871055749134),(1208,21435890738124688206222996670974730254),(1210,139103053766856),(1211,9150593984536427307062),(1213,113811198787734),(1214,113811266068650),(1215,213310893555784),(1216,986399381686542483),(1217,120960977100942),(1218,120409073827982),(1219,129207314800782),(1220,842269349062525062),(1221,2039894),(1222,1085496717645291693),(1223,12550627462),(1224,1058448728581857446),(1225,96217603424395),(1226,102816082477195),(1227,12215238719),(1228,100065155334207),(1231,9335169526511208865992),(1232,3416411),(1233,27506309415048039130251290),(1235,16913465473),(1236,139103322177736),(1237,127008023109774),(1238,16644964481),(1239,16644833409),(1241,1843228),(1242,1058466323049701515),(1243,13893156999),(1244,1499250),(1245,16107962512),(1246,133055537406035),(1247,13208413754460270542886),(1248,8634085096041432768608),(1249,132505715417264),(1251,129206173802669),(1253,16174678121),(1254,15101296729),(1255,1053962173465329862),(1256,8929070911221921120426),(1257,3449203),(1258,132498466873393),(1259,623996742093032377855052742828),(1260,9298244509316563935374),(1261,623996742093032377854448730280),(1262,118211392954503),(1263,27717009467),(1265,74960116115567355374223382),(1266,8634062630277010899082),(1268,12282159242),(1269,1139545412074275037),(1270,833263249520951440),(1271,13825220625),(1272,1035945575932575944),(1273,986404330495197326),(1277,13208413754460270772294),(1278,123153356161078),(1280,2040035),(1281,1035941725963935914),(1282,1085463728604979342),(1283,14429642890),(1284,13355960682153647882282),(1285,4722848401019082522671),(1286,38690090848697359949873208),(1287,113809588076679),(1288,102816753819802),(1289,34760233285631686878838810),(1290,129207784259659),(1291,13651153631026661179442),(1292,13893189777),(1293,1139547611231781084),(1294,8633918497494601515146),(1295,8633913992245169733770),(1296,136349642858551),(1297,32644945066125572801159182),(1298,1058472370632253645),(1299,1918659564040838266886),(1300,32340684347767820887670790),(1301,8671005660219757420744),(1303,8634085150470546735193),(1304,103367400792108542938767439),(1305,132506990731465),(1307,120960977617083),(1308,891425031574052344718489616454),(1309,13893189807),(1310,968387731888758926),(1312,16107307087),(1313,16175169641),(1314,14020088512500852293692),(1316,15680817959912600256582),(1317,1080963428250878096),(1318,13893189767),(1319,129207382008015),(1320,1139543212648317098),(1321,139104060407925),(1322,139102985822269),(1323,9335151511563212128460),(1324,1139544862318485724),(1325,1859767),(1326,85770296074299),(1327,1139531116342493384),(1328,25569525822),(1329,8264929560728911937686),(1330,986406529451376787),(1331,121510599155912),(1332,136905372827879),(1334,120409074057386),(1335,990912328639144083),(1336,3481963),(1337,32644945066126123295170586),(1338,139104060407989),(1339,103915594293390),(1340,13892698187),(1341,1053937981860438159),(1342,8486322025257252348046),(1343,8633913992245169840270),(1344,1044962122311188519),(1346,11585073225236054728730),(1348,981886983818403975),(1349,1508765255978467402),(1350,76473450461721297264427152),(1352,7584096284),(1354,15034073232),(1356,8486466158039527440518),(1357,8486466158039729242251),(1358,579425459663930110101102878920),(1359,70730646931632093518201032),(1360,129207784521837),(1361,1139531116543705242),(1362,1139544860908806301),(1363,9298240006267967611082),(1364,12618009843415447429145),(1365,792729753094414482),(1366,233104854622267),(1367,198463056855046),(1368,9335169526511544615112),(1369,128657693171867),(1370,1035945575932559499),(1371,4381495706021261461097490666356870),(1372,76473745650166570851860680),(1373,9335174027361318961352),(1374,1139547610761617589),(1375,3039579),(1376,1062978719844114637),(1377,7627077366491404415415201427030088),(1378,1139540462862213293),(1379,1139543212715376813),(1380,9335169527061367455961),(1381,76473192009122789901680778),(1382,132506990600392),(1383,132506990485703),(1385,76473450488742895968469198),(1386,130305953980587),(1387,120960977617053),(1388,132506721837225),(1390,73146911988722182323912850),(1391,8929066404872709161106),(1392,1139543212648243401),(1393,15975686546254390026262),(1394,132506990616777),(1395,1139534415615697111),(1396,1135039612953878729),(1397,73148092724462484783751307),(1398,599233709292125307270466224332),(1399,76473487400253688167121097),(1400,1139514622124392616),(1401,1139544862318362829),(1403,1085496717980852429),(1404,94909975052706117683920943),(1405,626472622208523650349258932401),(1406,1139547609687875765),(1407,4722888963654916128830),(1408,132506721919145),(1409,139104396075113),(1410,797232803033186448),(1411,15101263965),(1412,9298240006267967250602),(1414,130306826453197),(1415,120410617364555),(1416,76473745663681217957617864),(1417,1035947225669820618),(1419,16107815056),(1420,921139219441970303187357958226),(1421,1121523865061097589),(1422,569517707961641409315949715604),(1423,1139514622124327080),(1424,13651153627726985224245),(1425,8670987648569691291822),(1426,127007486197961),(1427,767558189680284468151704805398),(1429,1094495119531794579),(1431,9298280541963685626060),(1432,1139543212648243404),(1433,1135039612953886923),(1434,1094477525197996179),(1435,139104396075184),(1436,129207314800733),(1438,13355924648406880313355),(1439,13892640843),(1440,13893157009),(1441,38689869460746876731506730),(1442,13892722759),(1443,9335169527061703000269),(1444,120406858768467),(1445,113812943519879),(1446,12618090910408166268950),(1447,12618090910408166268998),(1448,73450877460084016599351430),(1450,27808651550416138681237526),(1451,9335137988668561154249),(1452,576493741612023834),(1453,1085495068377907400),(1454,70730278001255868154872008),(1455,856721304912327355511609974813),(1456,9335174030110165246157),(1457,12483739711),(1458,871584748658467005222938746972),(1459,96768768565387),(1460,120406792102030),(1461,2596455474971368998528150712025150),(1462,8486322025257252274310),(1464,896312544523829383),(1465,120960977551507),(1466,8633913992795529773222),(1467,13893157039),(1469,846820508149126327687409426454),(1470,113811198894215),(1471,8670987648019868237962),(1472,109413622153383),(1473,8597218666330316988586),(1474,103366643761299),(1475,8670951612624504545455),(1476,1040448076048335047),(1477,136355885244596),(1478,1139531116342476954),(1479,797222905616375946),(1480,35063091988392191936053318),(1481,12987084357369814777885),(1482,15975159617400802197518),(1483,1135011021960085660),(1484,6936818045460759527558),(1485,98416425255046),(1486,113811198926987),(1488,114852675792886373519163437),(1489,132506654736553),(1490,8929066404873044705419),(1491,91277699689437103546294286),(1492,8486322025257252372622),(1493,75264524664621367826137288),(1494,111829918476942290041921591),(1495,1878064824006098994),(1496,93694038682141518159069203),(1497,134705208270977),(1498,65288783458239153595138196),(1499,136905372827865),(1501,120410684416142),(1502,139102919409821),(1503,1932092624492609558),(1504,7637861870958806368400),(1505,963870386017198219),(1506,1089992620221554834),(1507,1049465171377447046),(1508,1035947225669755014),(1509,136905372827849),(1510,129207784546474),(1511,13825351777),(1512,16107962574),(1513,4665484109443757495728421985124487),(1515,1135026959375073342),(1516,2039922),(1517,1085496717980573866),(1518,76170628652458287556034715),(1519,9187514500331408580808),(1520,1035927981128999055),(1521,113811198763143),(1522,927843787484176442),(1523,103366643761291),(1524,129206509232267),(1525,846779546095444141),(1526,9335169527061367193780),(1528,13825351697),(1529,13825605745),(1530,10268581905),(1531,96217066496138),(1534,102814606057614),(1536,9335137998015349260457),(1537,8080516174183870578843),(1538,8486335539904828006570),(1539,264946977058621794967429365782),(1540,4722848400468722704410),(1541,1253472),(1542,103366039781434),(1543,16107815009),(1545,126458199138375),(1546,16308101191),(1548,13825605729),(1549,118209245298823),(1551,120409141239978),(1552,118210855911559),(1553,806229005225246854),(1554,62266099870727869073277062),(1555,981897978128900186),(1556,73146911988722732079726738),(1557,1139547611231781052),(1558,8486321992267675230262),(1560,6936818044362321772691),(1561,71032730812578761746538634),(1562,7651057735),(1563,1058470170803527855),(1564,8670811983991209574535),(1565,96218677297287),(1566,614092012926716688527107997874),(1567,1085496717980590253),(1568,1139544862318485692),(1569,12765628834750780792858),(1571,13355929156955920621615),(1572,4746653365566915461932287771361414),(1573,34760011924705551143452694),(1574,136345415245849),(1575,136349643120727),(1577,11437526291494759424041),(1578,1139513522210095258),(1582,7896134288640320413774),(1583,129754183884817),(1587,118207835955342),(1588,8634058125027780444298),(1589,747786514375139103323181146126),(1591,6936818041062713122950),(1593,76473450479738993033724076),(1594,132506721837201),(1597,13208386729564038815782),(1598,1135020365459718241),(1599,113810930253963),(1600,846779546028318867),(1601,8486430115490425069607),(1603,100616522383502),(1604,13893181575),(1605,8486484121854260568154),(1606,113811735830667),(1608,139103322177749),(1609,76473561092627450245251228),(1610,828762948696924295),(1611,100615649910926),(1613,13355924648408021327914),(1615,76171182140359338062487722),(1616,132502896590993),(1618,1058442681200550027),(1619,1914089222441812010),(1620,1058466873409659027),(1621,932345739992227975),(1622,1914123857125269602),(1624,1085466478122492072),(1625,132503232192687),(1626,113811198754843),(1627,129207314800815),(1629,1139543211708489904),(1630,921139219441970303187357696050),(1631,136905372541104),(1632,14314948153214964662301),(1633,891425031574052344718489354278),(1634,132505983983792),(1636,129206173704365),(1639,1139544861981777981),(1640,1139543212647915689),(1641,1139547611097522349),(1644,626470808782878217314353496270),(1646,42041724006837904197098694317402849483),(1647,824254950418817166),(1649,9298001285247925452954),(1650,6789090952341407989849),(1651,108202661326189092844003375),(1652,136905372278929),(1654,9150233632238566301712),(1655,9298086840444423774301),(1656,83569393999959),(1657,136905372827817),(1658,1062978719373934731),(1659,113259361722383),(1660,136345952133207),(1662,3911088088881111302171),(1663,851283145454321821),(1665,139104395698349),(1667,98967926169768),(1668,128105185681579),(1669,108203104088588605979025455),(1670,11437733490063571353655),(1675,8486186877131357364311)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568064 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c202ac2311059 0x2be1f380b300b2 0x12a058c25904f9 0x21ca025c9a70c6a) (w 0x340c0c640b38d42 0x21ec14c884082f7 0x5ea0e3c87510ee 0x71c41641e98542)) (q (w 0x88e681825e8443 0x12c55e8af10d09 0x2cdc03685a08463 0xfa43fc85bb0076) (w 0x1424286894b06be 0x26b4445853509f6 0x1b0c31f8635135e 0x17e4342403b8096))) (q (q (w 0x97c5288d030a86 0x17945bb804b160a 0x2b3c3fc85e10b06 0x14d44a58a3309f6) (w 0x1b602589ad135e 0x8d66348c8d16d9 0x1014207860910f5 0x25ac070845a84fb)) (q (w 0x21f440d83230ea2 0xd2c438851109ae 0x14d428684fb139e 0x38643789af0096) (w 0x78c41680a30469 0x49443b86bb05fe 0x193c2a9423590e2 0x101c075819d08be)))) (q (q (q (w 0x1ddc25f83a30732 0x210411a87490eae 0x206c43d81250c7a 0xdec43b887d10ea) (w 0x21bc13e8267081e 0x135c07088710a82 0xd841b1834b0a22 0x252c28684fb139e)) (q (w 0x3864d7804b0a6a 0x38442b898f0625 0xd8c340867b0076 0x13ec03685bb139e) (w 0x12c29a894b0a1a 0x31a2070c9ad135e 0x3842918205046e 0x16ec4e7838b0bce))) (q (q (w 0x14344a5806d0b8e 0x26bc4d6853509f6 0x247c102406d8096 0x38610b8523077a) (w 0x2eaa11ac04b0a1a 0x3841a185c5079e 0x8d602582350166 0x1784143c65b15e5)) (q (w 0x14d407080b30b8a 0x1b401d82350096 0x80c5ce82068533 0xabe08d84bc8407) (w 0xace1028a7b18fd 0x17142bf83bd13e1 0x1c3c2f285e70a46 0x24bc51d82b2856b))))) (q (q (q (q (w 0x103c49942b98096 0x1a84025866b10de 0x118400c8aae8587 0x23fc49e85551472) (w 0x1cac3d387a90746 0x231c45f85390be2 0x329a167c89b1152 0x17c45c887a70baa)) (q (w 0xb3c43b88750a72 0x21ec15c860b0586 0x341bd80b50c62 0xef41a58a4d13e2) (w 0x7643238523139e 0x2cc29a850d09ae 0xec0368299056a 0xa6603686330096))) (q (q (w 0xad617882ef0319 0x200c42080e716a9 0x135c025866b1266 0x2ddc51d834b072a) (w 0x21bc05986a102ea 0x200c07384608573 0xe541f181750696 0x1bb44d0896b0976)) (q (w 0x21040cc822d0dd6 0x1a4443788751266 0x2cc26b86a10cd6 0xae441682270096) (w 0x18dc318887b0586 0x1b401d85350c66 0x215a15cc0b303b2 0x19a42c082310e22)))) (q (q (q (w 0x25ac5548803056a 0xe5420784bb0ea2 0x18c4420859f10f6 0x206c43986371402) (w 0x135c289894b062e 0x7644978a590d0a 0x2892167c04b0b76 0x189417fc34914d2)) (q (w 0x2f2c4378871059e 0xbfa167c04b0b76 0xb3c03642ff9796 0xa6614c82b90076) (w 0x71c42b84c713a1 0xb5432386370c62 0xb3e2c08b008573 0x179c2e2857f153d))) (q (q (w 0xc1659b85e50e1e 0x1a120f4c1e90095 0xcfe18285df0cce 0x18dc5c080a3048d) (w 0x171c2e2825f139e 0x7a419f89350bc2 0x12c01d83050532 0x238219fc06d059e)) (q (w 0xd3631983630c6e 0x1bc411681991081 0x20b40f180c90f1a 0x63443b887504ae) (w 0x189c33e89d110ae 0x177c33486370c66 0x1a442d385c70b76 0xd4602586310492)))))) (q (q (q (q (q (w 0x12c3448a7502f5 0x29441de83cf02f7 0x27c42a185811536 0xd445e58a690bc2) (w 0x12c182833f0c62 0xcfe14c806d0076 0x1bc029805907cd 0x19a4154867b0452)) (q (w 0x14344e7894b0716 0x14e31885350a22 0x38c029863705d1 0x18c419f80b30532) (w 0x252a029c04b00da 0xa6402989cf069a 0xcfc05985350a1a 0x1682029c04b00da))) (q (q (w 0x14c2e180599402 0x14e025806d0532 0x215c5d68abf0645 0xaa430589d11082) (w 0x252c2c286690c6e 0x63443788711036 0x144426b829900a6 0x1b4318887b0586)) (q (w 0xcfc05985350096 0x236c5d340538076 0x1d5c378897d105a 0x21c442088750976) (w 0xfa403a869110f2 0x18642c383950716 0x99433486370c66 0x14c0c4818b0c4e)))) (q (q (q (w 0xec318887b0586 0x14d426b829900da 0x14e19f80b30096 0x1d2441687051225) (w 0xb0c1ca84611476 0xd8443d8c4b10ea 0xe4c31880e70696 0xbc40e881d31006)) (q (w 0xb5426b806d0d22 0x21c401d886f00a6 0x2cc29a804b1296 0x2d7c606406f867e) (w 0x1a84335863110f6 0x12c05985111036 0x66415f87030eaa 0x1a4443a8c05105a))) (q (q (w 0x14c16a829900da 0x2cc29a803b10de 0x39c3198841067e 0xa6c15082ef1006) (w 0x2104037818d04ca 0xec437805300da 0xbac0c6406f867e 0x14c036806f05ce)) (q (w 0x74631b806c80df 0x2cc0e8817505e5 0x61c0c58053067e 0xe54043405380de) (w 0x74638980b280df 0x12a114c18904c9 0x8820e8c05303a2 0x71616a8857038a))))) (q (q (q (q (w 0x19a2110c0d7089d 0x5fa132c581059e 0xa6602580530e26 0x3414c8b1d136d) (w 0xa9c198844f0842 0x243413281e9031a 0xd1431286870dd2 0x744036803b0c66)) (q (w 0x19a214cc04b00a6 0x2ed2161cbb305de 0x179c161818d059e 0xf41f0811e85cf) (w 0x30400480c705ce 0x171c2bf84d1085a 0x3e41d483491796 0x1c4c14c803b0c62))) (q (q (w 0x744025806d00a6 0xb9e42e8b4a823f 0x15fc08f8141001a 0x3e41d483b30692) (w 0x74403686310532 0x19a08fc03b00a6 0xecc3b985230136 0x9945e085e680cf)) (q (w 0x15fc5e585c70cf6 0x14c08f897500da 0x287a14cc1d10096 0xa6426483e11422) (w 0x97c177803d00ce 0x994334818d043a 0x16ec2f382e700e6 0x2f2c2bf85c70cf6)))) (q (q (q (w 0x47c4ba85030a0e 0x14c31b863303a2 0x2ca01ec04b00da 0x324a029c9ad094a) (w 0x6240068b8b0f86 0x59405184d104be 0x171c1f489c31912 0x11c4029838d0bc2)) (q (w 0x12c27d84a50712 0x19e1d98171007a 0x215c0c68a230211 0x9240258331065e) (w 0x1b432e868680db 0x1d42d389c30a0e 0xe342f085c7072a 0x5fc4d780530096))) (q (q (w 0xe241f4847110ee 0xf403389af0956 0x26bc16781e880cf 0xf8c0338b5680db) (w 0xf4025838900a6 0x10fc0148b8c80a7 0x14c01e83a90692 0xbc50f40298096)) (q (w 0x215c539800d105a 0x10fc43b8867146e 0x1a1c18b80d10b4e 0x19e08d804b088e) (w 0x19a039c2471059 0x10fc5c6802907c2 0x14c01e89750692 0xecc1d483950096))))))) (q (q (q (q (q (q (w 0x18c407c40298762 0x26b405984fb093e 0xa4025803d0076 0x10fc588842c80cf) (w 0xec4ba8a5f16e6 0xa40258053007a 0x2dcc006406780ce 0x26bc27d8a4d121a)) (q (w 0xa6025802900ce 0x1792033c40f02b1 0x17141eb8179171e 0x3464a583490962) (w 0x21ec420894900cd 0x33c31c864104ce 0x21bc401816502ce 0x34421f84490942))) (q (q (w 0xf423a8099001a 0x27c4526802910e2 0x14c02583e70076 0xec02988fb135e) (w 0xf401d8b1280cf 0x19e03389ad0c66 0x1e9c53885db0b25 0x294c2f840d18a72)) (q (w 0x21ec207853901a2 0x21e435b83d11436 0x21bc1ca804b0166 0x299c01488710076) (w 0x346029803d00ce 0x19942c082230d19 0x12c2e283050bc2 0x2a74014803d0076)))) (q (q (q (w 0x21d4014803b01a2 0x14c01e806714ce 0x2a72068c58b0456 0x34408fc9ad133e) (w 0x14c01d804b0b16 0x2ca068c0670052 0x2cc41a489ad093e 0x14c01e804b0756)) (q (w 0xb465a415980ce 0x2ddc1a58bc91346 0xe545ec840f08ea 0xa4438803b10de) (w 0x344416803d00ce 0x56408f815910ee 0xa4029803b0096 0x18cc4d740d180ce))) (q (q (w 0x26ca0e8c0d1023f 0x190448e41e9824a 0x268a111c04b0d0e 0x21bc42b840f03d2) (w 0x21ea14cc5e90446 0xd2c14c82cf8c72 0x19402f806307d2 0x5641de88710016)) (q (w 0xec1a38447088a 0xe54014803d08ea 0xa60e880d100ce 0x18e4d68a8d0095) (w 0x18c1298a750319 0xf442f285e10afa 0x26b4258841114ce 0x14c01e803b0096))))) (q (q (q (q (w 0xa40e880d100ce 0x5dc014c0d10c66 0x29cc058882c8077 0x24842668071072a) (w 0x964120403d8b4e 0x20b40208021012a 0x134408d8a73007a 0x2d1422d40218b4e)) (q (w 0x337201ec475080a 0x1e1c4b5803d0042 0x2c4c10183950b26 0x169c251849310de) (w 0xc5c57e88570b8a 0x18c443d85390662 0x18cc43a85bb10ee 0x171c0c68bb30d0e))) (q (q (w 0x2cc674804b02f6 0x8601d89af0052 0x23c057802307d1 0x113c54d8421001a) (w 0x18d41a489f1060a 0x84334857f0bbe 0x1b419882a70c66 0x17140c68bb30d0e)) (q (w 0x2cc674817b0b8e 0x12c014803b135e 0x20b415982b88043 0x1a0433d82590cd2) (w 0x172431985e7126a 0x25d427f857f1796 0x174c4d780290096 0xae4334403d8166)))) (q (q (q (w 0x16ec34085df046a 0x18cc12c882d0ba6 0xc1412d818d1766 0xa4674804b007a) (w 0x2942020c9af0166 0xf3c2a183bd0402 0x2af44f886311536 0x63431980411796)) (q (w 0xf4182825b04b2 0x2cc67480210096 0x26bc31a89af0052 0x288c6188856807b) (w 0x1d40478a7b001a 0xfa441983950992 0x21dc1c48b5707c6 0x17142dd86810692))) (q (q (w 0x634124804b0b4e 0x26bc67484450b92 0xf46628259105a 0x2edc05980290042) (w 0xec4d780b3007a 0xa61c589ce8043 0x21b201dc7551885 0x169c3a3403d8042)) (q (w 0x14e41a985271462 0x1c7c1f887ec8083 0x310c26184350a5a 0x6341478cbd05f2) (w 0x1e4412c82530e36 0x77c0f185b9105a 0x1d540e084171936 0x19ac2a787750ede)))))) (q (q (q (q (q (w 0x174c4d786470096 0x14e401e839d0166 0x105413b8a1280a7 0x79c0ef805680c7) (w 0xbf46678c4280af 0x1e2c35d875500cf 0x18c02b8c9b0f1a 0x17c2036c39d0cd6)) (q (w 0x1e1c3a689d3087a 0x15c4bf8c9b0816 0x1b4094812712b2 0x19ac029834f06ae) (w 0xf405985d30096 0x10f43d240538a72 0x1e1c4e984b71632 0x79c03340578b26))) (q (q (w 0x49c03140678252 0x130c02b84ba80c7 0x1abc3d987270816 0x741a7806700c6) (w 0x1ef43aa85510a9e 0x1e343c3878b0d76 0x19942c080530b26 0x17142f285e10ace)) (q (w 0x10443784930782 0x11d4025866b0a72 0xe744d786470166 0x26bc4388bd9007a) (w 0x25d45b08b5c803b 0x542098aae8083 0x8b422d8a3900fe 0x1bc44b587bd0dae)))) (q (q (q (w 0x78c064878d0f0e 0x174c4d786470d22 0x21ec29c82f70166 0xf443a835310ee) (w 0x14e3d8817e802b 0x2bb428384ab0166 0x12c1a283430042 0x126c4378015105a)) (q (w 0x11d41bd8249135e 0x1044e18bcb0b4e 0x12c43b801d0c62 0x21d405989af0042) (w 0x5432f8934802b 0x5605989af0096 0x7667986650461 0x26bc02585bb126a))) (q (q (w 0x742f040638166 0x2f6200ec0b3135e 0x26bc23a88710a4e 0x1b42033c86f007a) (w 0x16540dd877b03ba 0x29c42a785551472 0x29ec4c2406d91fe 0x1d1422f80dd183e)) (q (w 0xa3c029882d00da 0x2cc2e9864708ea 0xdec01e886f06a6 0x21ec29c804b0e86) (w 0x14e43b89af0c62 0x95c10280651041 0x1a04029818d13a2 0x8431b863115da))))) (q (q (q (q (w 0x124c25185c70b4e 0x26bc02580b30b8a 0x19ec5764053868a 0x14c4e1406d8c3e) (w 0x171424980670082 0x18c43b801d0b4e 0x12c43a801510ae 0x18cc05989af0042)) (q (w 0x296c61e4015935e 0x39c420401d8c12 0x252415e40419006 0x117c3a487051082) (w 0x18f443a83530082 0x1a4400e82670c72 0x128421f844708ea 0x12c1a38b31007a))) (q (q (w 0x5424f849110de 0x1594004837280a7 0x15f42f381c30446 0x165c0c6887503b2) (w 0x169c2e383290a4e 0x7a442b8ac90d0e 0x29c44d084c30236 0xd1423a87450e82)) (q (w 0x21dc01e839d088e 0x14c43d840f0a8a 0x1bec438849110de 0x11141a3843f1662) (w 0x5424f804b0042 0x2d34320804080c7 0x18c51888750942 0x11d4248886f007a)))) (q (q (q (w 0x1bec438805310f6 0x84222843f1662 0x14e1a380150096 0x18e109820f05f9) (w 0x12ea033c4fb15d9 0x169c4d08ac909ae 0x28c4293840f0e82 0x21bc0338871073a)) (q (w 0x11d402583dd10ea 0x21dc010886d002a 0x23e2868b4680e3 0x1d2438282bf1081) (w 0x63c4a48041169a 0x19c2b288710c82 0x15141c6838910de 0x1c41a483dd0822))) (q (q (w 0x12c348808f1662 0x21ec02984750042 0x5435b8067802a 0x256107879480e3) (w 0x12c038850d16c1 0x12c2033c01500ce 0x17a45ec80530c76 0x540ba838d00ce)) (q (w 0xd4c4b840718bc2 0x844368475060e 0x19c1ee886f1082 0x2f6443e40af802a) (w 0x200c31e80ae8163 0x171441680150822 0x2be033804b00e2 0x270a068c17719ed)))))))) (q (q (q (q (q (q (q (w 0x20b406880af0492 0x171402983490042 0x2be00a804b00e2 0xf7c1f683a10065) (w 0x29fc5e189928067 0x63c0198075143e 0x1ce415f88031036 0x1d243a286c90e0a)) (q (w 0x252402087e508b6 0x21d431e83531082 0xca419884050c72 0x188c2a48687003a) (w 0x31d44e18257031a 0xd24437838d015e 0x171c2e283dd0822 0x11d4348887700e2))) (q (q (w 0x84436804b00a6 0x5403385e917b2 0x1a2410f818c8067 0x24d459b82910afa) (w 0xcc570851d0b76 0x17a45ec804b00a6 0x18e4033403380ce 0x1d24571827c80a7)) (q (w 0x2524020845f16aa 0x21c4348863d1082 0xd4c4f5807190de 0xe74029854110ea) (w 0xe34438887710de 0x13ec57384a715c2 0x21b401984d71296 0x12c03385e917b2)))) (q (q (q (w 0xce00a84750042 0xcc01e81771481 0x5dc2334015802a 0x14d2019c8790166) (w 0x2c1c6214053802a 0x310c524875280cf 0x14e4019805309ae 0xc0c393405390ee)) (q (w 0x40400680450d5e 0xd5c1a7847301fa 0x105420584050696 0x19a057c015135e) (w 0x169c2c9878b0eaa 0xe7429c80af00a6 0x5431f887510ee 0x18d44d7808f0eca))) (q (q (w 0xcc25a86c30bd2 0x73a029c04b0042 0x632033c04b0b76 0x14c43740af99e6) (w 0x76456f4053881e 0xafc3808a710b32 0x345d2882d0332 0x1a4406e80fd0202)) (q (w 0x169c54540b39082 0xdd403a8acf07be 0x11cc0b5834b1842 0x19c43b85390166) (w 0x18fc361894910ea 0x7a442b81750c86 0x844d7886f02ee 0x46c2f48033002a))))) (q (q (q (q (w 0x72c14d818c80cf 0x15fc65f83110cd2 0x2ce2e3894b0d02 0x14c25c898b00cd) (w 0x822029c405081e 0x19e42089490082 0x1dd449e8c4f08bd 0xa7413e85370a9e)) (q (w 0xb140c686230d0a 0x159c2c18209105a 0x178442089490082 0x21bc43a83530c7a) (w 0x14d44a5863b1466 0x12c00a817510f6 0xcc0298bd9135e 0x76408d8ba882b3))) (q (q (w 0xf7c2cb8c4300ea 0x1c0c39c8a710eaa 0x30f413382bd0e02 0xe742d384d70cf6) (w 0x2fc2a480d6839f 0xd4c0e7853481af 0x21d442089490082 0x5d434886390c7a)) (q (w 0x16ec43b89af002a 0x73e228804b0066 0x188422780d70039 0x1ce403b40d78a12) (w 0xaf432787010fee 0x211422a894900ce 0x151c2a080710c7a 0x21dc1ce84b50d22)))) (q (q (q (w 0x26bc00a853509ae 0x1014228801d04ce 0x73c4168177060e 0xd241bd85350cf6) (w 0x5d42dd845101ae 0x544d7887b11be 0x2f6402581590b8a 0x19e019840500a6)) (q (w 0x21ec0338353060d 0x14c43d80a700a6 0x26bc389887080a7 0xcd2033c0150096) (w 0x4cc569804b14ea 0x12c01084d1146e 0x1c45e5897480e3 0x19c025887100ef))) (q (q (w 0x29e019840500a6 0x35e00580651851 0xae40b58a7d1059 0x13241dd806500be) (w 0x18dc02585030042 0x1f6c10e824682b3 0x71410381c7105a 0x5040a3814510ae)) (q (w 0x18dc16a815909aa 0x1a0433d86330cd2 0x18c405385c70b76 0x21c403889750afe) (w 0x101402980670c8e 0xcc2e980150096 0x8743ed8a1e80a7 0xae431b81c5105a)))))) (q (q (q (q (q (w 0x19ec10386330cd2 0x191c2e985c70d02 0x26bc00a857f0c62 0x1c44ba8bcb0096) (w 0x50402589af0066 0x167a053c147028a 0x135405385bb1402 0x29e02589af0066)) (q (w 0xcc03886e312e9 0x26ba0e3c04b135e 0x1de025803300ee 0x19ec31981590cd1) (w 0x29c0e380770d02 0x12c03889750afe 0x26bc01985d3002a 0xd1431a842c80e3))) (q (q (w 0xeec00589af0c62 0x8402585bb0b8a 0x63406b81c480ef 0x2a8c33482a10c6e) (w 0x1dc1a486250c66 0x174c01084cb0776 0x16ec2e285c70c8e 0x12c4d780150c62)) (q (w 0x1a1c089866880ef 0xd244ba86250152 0x12c5de89af002a 0x20b41618a62814f) (w 0x81c0e282b9031a 0x1a0400580c71302 0x18d4576842d085e 0x8431986690c6e)))) (q (q (q (w 0x18c42dd86470ba6 0xd145de89af002a 0x12c2e385c5014e 0x2a431a806c8153) (w 0x8403b80a7068a 0x16ec2e285c7135e 0x9cc41a406d8096 0x2104437885706a6)) (q (w 0x106c43d8afd0a72 0x2c440c688750c6e 0x16042bc834912ea 0x21dc03685670afe) (w 0xcc2e385c50b76 0x1c402589af00a6 0x2aec4ba828680db 0x178402589af0afe))) (q (q (w 0xca036c03300da 0x196c34140718bc2 0x1de4d780710096 0xd4c39083811471) (w 0x15c43787af0a4e 0x1d5426184bb0c6a 0x164c3c3878b0f7a 0xcc2e9866b0a72)) (q (w 0x18c443d839d0c8e 0x5ea02bc04b135e 0x167c3b283cf19e6 0x29e4d780210096) (w 0x17dc29782b713f9 0x25ac4e98b4f0aaa 0x1d441a98b5511fe 0x18d425d886f0ea6))))) (q (q (q (q (w 0xe7429c807709ae 0x191c02980a710ee 0x47c2a1887510e2 0x1b44d78bd90bd2) (w 0x15c43b40778066 0x21d403b85a70b76 0x12c0368871023e 0x26a202bc0530066)) (q (w 0x1244ac406d8afe 0x1e2c3aa810e8093 0x21d41ce85390b26 0x15c5ec86330b4e) (w 0x91a03bc01500a6 0x118404e8745195a 0x39c1a9821d06f2 0x211c44981cb04be))) (q (q (w 0x19a431b86350bce 0x8429a83490cf6 0x1b42e285c70b4e 0x229429c817700a6) (w 0x5d44048bd90c66 0x15c02580150066 0x5402b8c9100ee 0xabc05940778096)) (q (w 0x2743a08a1f1342 0x8741bc8461000e 0x72c12f80e706a6 0x18d42f3884d1132) (w 0x135c33d86690c6e 0x203c64885350692 0x229c45e817702ea 0x17142e3802100ee)))) (q (q (q (w 0x15c319806d0b76 0x12c00a803300a6 0x15c02580150e26 0x1de1ce878480db) (w 0x1efa038c06d00e1 0x1b4038865b0afe 0x1b6025803300ae 0xca4321835b10ad)) (q (w 0x160c08b818d10de 0x1a142f08d030ace 0x14e42c985f70b4e 0x1d4c538804b0066) (w 0xe7425d875113a6 0xd2c540407180a6 0x25240208461057e 0x21bc32086911082))) (q (q (w 0x1c443a857b0c7e 0x1d5c3a8870512d6 0x21dc2a2839d0976 0x8426b894b15de) (w 0x12c019817500a6 0x1b443885e900ae 0x29e271897e80e3 0x5402b80710a69)) (q (w 0x14e4583807680e3 0x151c2a1876510ee 0x23c02980150042 0x12c01980570bd2) (w 0x1c4305806d10e2 0x19ec519894a80ef 0x5403b88750a6a 0x1c4025803300ae))))))) (q (q (q (q (q (q (w 0x1c425a806680e3 0x1b6167806780da 0x135c27d8c0710e1 0x14d402b80530096) (w 0x18f4437804106a6 0x15c00a81750c76 0x1b443a806710f6 0x18f4020407190ee)) (q (w 0x153c3ba893d08c2 0x18ec29b886f06a6 0x13ec28685670eca 0x21d40388535126a) (w 0x84033887b00da 0x54019817500a6 0x336200ac0570096 0x5401e402189f6))) (q (q (w 0x21844b7883e802b 0x103c25e403398d6 0x12e3b9890a807b 0x25ea029c9750d0d) (w 0xfa45e3802d1512 0x63455e8293046e 0x144c68183bd14a2 0x1a0c3428a9b079e)) (q (w 0x160432d85df13e2 0x18d41828a010afe 0x2acc47983bc80af 0xbbc343816907ce) (w 0x62431386690542 0x24d431a83050c6e 0x15c2f085c50b8e 0x2e144a7803280cf)))) (q (q (q (w 0x19a400687d70cfa 0x27c049882d13da 0x1d44cc80a30132 0x1182019c249002a) (w 0x704064406d881e 0xc544cb882d0fa6 0x2c3b98b6d0516 0xcc1f383bd000e)) (q (w 0x171c2e280e100ce 0x15c49a85e10b4e 0x18dc3188015060a 0x99202bc6330c6a) (w 0x19e0c689830cf6 0x6341a4862504c9 0xecc033800d1696 0x19e31a87cb07ce))) (q (q (w 0x6342c080330bcd 0x18dc03380a30566 0x19e2dd80570c66 0x1c61a4897510cd) (w 0x20b437e8cf10d55 0x81c26b803316da 0x28443438b6310de 0x92416a82a105de)) (q (w 0x1c42bf85e70cd2 0x18c400a800d0282 0x15c3e587130c6e 0x189c2dd86330c6a) (w 0x27cc227403380ce 0x14c1f482a7005a 0x293404f834912ea 0x19c31380331912))))) (q (q (q (q (w 0x15c49586350f96 0x2f2c55d40338c66 0x14c2e3803280a7 0x18cc31a80570f96) (w 0x14e1298bea8067 0x29444c682190d11 0x274c3ea40578b8e 0xcc43640678be6)) (q (w 0xe9437281ea8067 0x1de49e846080e3 0x172a054ca610ce5 0x2ebc3e940b3865a) (w 0x35e23287d68193 0x245a070c32b19fd 0x29c43eb410f8ec6 0x16a434c80a88227))) (q (q (w 0x90c5f0823e8153 0xc00080ec822f 0xfa41d48b888003 0x334145400387ce) (w 0x56600a88f0823f 0x5a60c586270b99 0x1a3a0bdc4a30cd1 0x177c0bd41c585be)) (q (w 0x2bf43138abd07a6 0x15940d783e882f7 0x35e1ce80d6835f 0xa20e3c9bd04f1) (w 0xf3c54e40298686 0x27ec43a41cf93e2 0xd942cd89f083a3 0x7a63618a010a82)))) (q (q (q (w 0x7e45d2863914f9 0x18e42a2856483d7 0x80e5f1897a8403 0x91a104cb7d143d) (w 0x84e0518b6d0ac6 0xf9c10980651181 0x245a109c0a307d2 0x88e1a9821d977e)) (q (w 0x23aa116c42713c9 0xffc4bf42318c1a 0xb3418a423587f2 0x996492862a8483) (w 0x2b72089c1130b31 0x134213ec67503fe 0x17f42fd8311006e 0x1a0437f40378c62))) (q (q (w 0x540894287844a 0xa6630685f28527 0x282a14dc0150fa5 0x9cc4ae42a1802a) (w 0xae635c851e855f 0xbfa161cb310065 0x85c59b42cd8b7a 0x169210bca5118e6)) (q (w 0x2792173c3b503fa 0xbae00581490f86 0x243a178ccd1166d 0x70e0fd82430386) (w 0x8fa121c1ff17cd 0xbce13d821b1962 0x2202033c53900cd 0x223444488870f42)))))) (q (q (q (q (q (w 0x270445842f99106 0xc0e23f87dc85ff 0x25ac3558b4908b9 0xd4c03643058faa) (w 0xc8e23c886e80db 0x245a059c50d0165 0x22d219ac015003e 0x2dec441433f9022)) (q (w 0xd460fd85a0869b 0x93a1aac69f11d9 0x117a127c6d10de6 0xd6e23f835781ce) (w 0xeac1f1855f03d1 0x28aa0f4c34315ee 0xd145ee43619696 0x27a21b1cbc906ee))) (q (q (w 0x1e84438436d97d2 0x21dc43a886f10f6 0x21d4033887a86df 0x2b62033c01510ee) (w 0x95c5d143738b02 0xba60c582e886eb 0x8521bcc11902fd 0x11f4298421589f6)) (q (w 0xe1e04f816a86f7 0x5ac1c6cbfd0e65 0x27407f816a8727 0xa8c0b54399828e) (w 0xe7e0fb8bda8547 0x2d1a1d1c69b1725 0x7c424543a58a06 0xefe19e891083e3)))) (q (q (q (w 0x1821e0c69709dd 0x1a5c35440618d3e 0xf56005878287a7 0x4d2116c00b0459) (w 0x540344135803e 0xf5e34b896c80d3 0x24ea1edc0a31891 0x2c13e43ff8d2e)) (q (w 0x19e00f806684fb 0x1aaa203c01513c5 0x191c0304411802a 0x105634e8a0c80c3) (w 0x1bba09ac0150269 0x1a5c118433d867a 0x106e0a58aea8463 0x1ea203c01f080d))) (q (q (w 0xbbc0bd407b83f6 0xbbe11285ce82f7 0xbb201bc0370c11 0x11f41aa42ed81e6) (w 0x10a61968b1e86ab 0x2e82216c14b1031 0x33bc355442f863e 0x10fe2a4818c886b)) (q (w 0x16f42f28d090bc1 0xcbc09c4443979a 0x111e2e38ac68273 0x43a221c4430ec9) (w 0xd4c22d410f802a 0x134c5e284d48893 0x113e1c58364889b 0x21044a480dd1225))))) (q (q (q (q (w 0x115600f892902d6 0x118e1768b690019 0x28c1f38be313e5 0x51c051820888cb) (w 0x80e05189870406 0x54439847f0609 0x118c40180dd003e 0x28c4bd890910de)) (q (w 0x8261018963001a 0x108c6718acf0451 0x2ddc10484fb02ee 0x29bc0f78161050e) (w 0x91c50f82450546 0x3406288ab0146 0x8a6101896312f6 0x338c5bb81891701))) (q (q (w 0x29bc104816109f6 0x31448280a30546 0x80c4b1897b001a 0x22ac10940c58452) (w 0x3448280c512c6 0x32062c20312c6 0x3140518bbb08ca 0xbc00640c59256)) (q (w 0x1ca101c90f027e 0x2d6a104c18f0332 0xd2c22d4213888a 0x2d3c08584608453) (w 0x257c43e4287881e 0x23c43db887910ea 0x5435a4445802a 0x1f5c39c83de88b7)))) (q (q (q (w 0x543cb81c688c7 0x2a1452a8bac838f 0x3002232c4171286 0x29c42c9446784ae) (w 0x21c443b839d0fae 0x1ce43eb4469802a 0x36e15280da88f3 0x1aac3ef84df184d)) (q (w 0x12063f18828854b 0x23da245c0e91761 0x1172248c49f094a 0x124e39f8969164e) (w 0xf0e1e183cb0b25 0x6e60df81b90aa1 0x21820dfc3470599 0x2132166c8630a72))) (q (q (w 0x78c1df4497985a 0x126e501886c8933 0x7c24ec0150d29 0xd0c2de8acc893f) (w 0x7540e981188943 0x20b411b85e70b12 0x3544208635067a 0x3c441b800d0c86)) (q (w 0x1d400a81d900ba 0x356250834910ea 0x21b406a86c30b49 0xf8420e800c81ab) (w 0xd2441b80d500be 0x35607b886d0942 0x2b7c41681d90679 0x1d442080150fb6))))))))) (q (q (q (q (q (q (q (q (w 0x21dc1ce8b4281e3 0x20b44bd8c3310da 0x21d400f8015067a 0xfdc04a41d3896a) (w 0x1ef42c9856f0796 0x14e4308860d0382 0x19c3e987d5073a 0x30cc24d87e510ee)) (q (w 0x7c00a897b0122 0x76443a84b50bd2 0x256420807503a6 0x40f6801b1201) (w 0x1a9c36286df01da 0xaec16c82df030a 0x82c3828c530582 0x20b40cc896f0d2a))) (q (q (w 0x76418a8267012a 0x3c400580b503a6 0x18fc361887d10ea 0x114400f80150c6a) (w 0x5ac03a82f70bd2 0xbc412f40019082 0x1ef4673401b966e 0xf7c19e87d50b22)) (q (w 0x22aa04ac35308f2 0x21b44a984270282 0x54609846281db 0x74e31c80f1803e) (w 0x109c26a83950c76 0x22c042800d12c6 0x1d40e941ed80ea 0x21020e9c39501da)))) (q (q (q (w 0x169431e81d9067a 0x1f6c416863910ea 0x540e984d5084e 0xe540e641d380ea) (w 0x1d40e9853f01e2 0x21020e6c00912a6 0x20c429b8ce70c7a 0x3c43ea83950f7a)) (q (w 0x20b443780150a8e 0x16c04e8307003e 0x3b403a8963028e 0x74e29f81d280b7) (w 0x206c38f83c1052d 0x168c27e87310b4e 0x1744398933074e 0xfd41f683f1008a))) (q (q (w 0x109c26b8449001a 0x134c3e3893d080a 0xe54478891709aa 0x7340e9887501e2) (w 0x17a403a886f00b6 0x12d400f80150b16 0x18ec07681ed0fca 0x16e4938572808b)) (q (w 0x21c443b839d01e1 0x16ec560876481db 0xe5429b824c839b 0x21bc0788555012a) (w 0x23fc436863b182a 0x6642a3801f0fae 0x25600a833d03b2 0xd4c0788a150269))))) (q (q (q (q (w 0x4d62a3854308a2 0x74e2b385690871 0x7b66078737044d 0x194c23a852b04c1) (w 0x21fc118860d09ae 0x16842d381ed14a2 0x21f40e98d0b10ee 0x150c09a886f0c6a)) (q (w 0x2540ec824910f6 0x23fc436833d12de 0x7c47887b70fae 0x2560cc8547002a) (w 0x18d40b9814708a9 0x252209ac63f10ea 0x29a0e9c26302e6 0x149440d895909c2))) (q (q (w 0xaec08d813104ea 0x4d4510845510e2 0x2040e9885702e6 0x25403a807f19ee) (w 0x18ec43d863510da 0x1d5432188410332 0x21d434a8705122e 0x1fe00f80150c7e)) (q (w 0x18d40b580f708a9 0x28f4040c63f10ea 0x21ca04ac49f0e0a 0x135c23a83dd0d56) (w 0x29bc1d483e108e6 0x44388a65084a 0x27c4a98a07131e 0x7c00a80950132)))) (q (q (q (w 0xf6431d887b0c86 0x29e2b48d0a812b 0x23fc1a7856d0aa5 0x7c00a87d700fe) (w 0x21d40cc863510fa 0x21b432188410c7e 0x19c3258d0a80ff 0x4d643d887510ee)) (q (w 0x1944040896317ad 0xd2c1af855301aa 0x10144398473106e 0x21fc24a8a1702ea) (w 0x8ac361875f15ee 0x25243e9841707b2 0x98c09a82c101ba 0x23fc0cc86950e0a))) (q (q (w 0x21d400f80150fae 0x1fc04a885704e6 0x21f4321884110f6 0x20631f863b0c6a) (w 0x1f940408bf510f1 0x1c14131894903a6 0x1fc04a88570d2a 0x18d400f80150332)) (q (w 0x190c420863f10ea 0xe4203fc63b10f6 0x1b8443d408183aa 0x78c089863d0c82) (w 0x7c1ca801510ae 0x1f24416409590ee 0x2560068a4d012a 0x46c06ac0ff070d)))))) (q (q (q (q (q (w 0x1d5459f84c2826b 0x4d400f8015122e 0x21c431e887b081e 0x256006809512aa) (w 0x254006814701a9 0x29e4261409590de 0x103c4a980d50236 0xf6431e887b10e2)) (q (w 0x3419a8755012a 0x1de41f3409590de 0x74e0048094826b 0x9450741d5800e) (w 0xdc417282d2804b 0x24f422e41ed9a0e 0xb4c31e828c8417 0x93600387c88463))) (q (q (w 0x30e06380c31155 0x26e003809b120d 0x69c0f78253047d 0x15cc5cb879284c3) (w 0xa5e0c48a4a851b 0x1682172c60b06a9 0xfd42404307993e 0xe4605189aa86bf)) (q (w 0x19a21cecd171161 0x2c2442d43a78102 0x30ea1e0c1fb060e 0x11f41d143cb8356) (w 0x2cdc562801a8747 0x340c08a43dd8b76 0xe543a7401b8036 0xfc604e8c3887db)))) (q (q (q (w 0x30fa20ec2df057d 0x1ac03844398ac2 0xbf425f820d008e 0x1b344a189a102ae) (w 0x1c62418356808f 0xddc1f3806518d1 0x69c0d48060841b 0xd5e2ef85648353)) (q (w 0x267a228c5df1705 0x49440d44558686 0x9bc20685f688bb 0x1e3c3c889590e3e) (w 0x6f42ec85b90f2a 0xdfc02680170422 0x1bc463d82331002 0x105c3eb88ff0d2a))) (q (q (w 0x14e408983c70fa6 0x136190889c802f 0xa6a054c60d0151 0x136c4bf41139342) (w 0x2604226421189b2 0x120c456426f828e 0x117c230840f1012 0xf1e27d84d086ff)) (q (w 0x10362c4838b0ff1 0x2f6220bc5e90c89 0x8ac41844638bde 0x119626b846488e7) (w 0x43223cc09102d5 0x4360fd86f50386 0x21ea20dc41b0881 0x2a443c4481966a))))) (q (q (q (q (w 0x21e2054c87f10ee 0x94c0f941d183a2 0x1f8403e8c8283e7 0xa06140887a892b) (w 0x151224dc92710f5 0x17fc43d44a18bd2 0x129e303887a894b 0xa2a254c60110f5)) (q (w 0x54298428b8bd2 0x12c600a8656895f 0x194a25bc0150cb1 0x5432a44bd802a) (w 0x107e20f887a8997 0x21ea218c5e90861 0x181443d4427884e 0x133e00a8676899b))) (q (q (w 0x19ca26ac0150bb9 0x17ec43d44d9802a 0xa262f4828889b7 0x2592270c5e90a85) (w 0x544b344e3802a 0x13e600a8ac289df 0x245a27fc0150fa9 0x543eb4503802a)) (q (w 0x142e00a87c48a0f 0x2bb2286c0150ef9 0x17a407c451d8bd2 0x1486595887a81f3) (w 0x1f3a1d6c5e90759 0x17a45644527802a 0x14b600a89de8a57 0x12ca297c5e91749)))) (q (q (q (w 0x5448044b3802a 0x14ce00a8afe8a63 0x21ea08ac5e90229 0x17a45f6453f9856) (w 0xaa62f482a88a87 0x1a922a2c5e915f5 0x542c7455b802a 0x157e00a8b428abb)) (q (w 0x25ba2b1c0151001 0x542db4579802a 0x161600a8b588b07 0x2d920d6c0150359) (w 0x544a84587802a 0x163600a8b6a8b13 0x3622c7c5e9116d 0x5448140d9802a))) (q (q (w 0x166600a85b08b23 0x2222cdc5e90e85 0x17a43af4089802a 0xe962f483a48b3f) (w 0x1aca19ec0150679 0x2d4443d45b1802a 0x23e2f4808e8b67 0x1102015c0150055)) (q (w 0x17a44e844418bd2 0x7600e887a8b6b 0xaba010c5e90041 0x8b443d42af802a) (w 0x88e00a8222845b 0x9f206bc01501ad 0x541bd427d8bd2 0xc1600a830486f7))))))) (q (q (q (q (q (q (w 0xdba10ec0150439 0x17a417c436f8bd2 0x19e2f4806685f3 0x10d22dbc5e915bd) (w 0x540644435802a 0xde01b887a8193 0xba2217c015085d 0x17a422642e98bd2)) (q (w 0xa9600a82a4889b 0x21ea0e3c5e9038d 0x5460441398272 0x71600a81c48b73) (w 0x6a022c04510f5 0x16c43d401b8bd2 0x17062f488d080b7 0x5a08fc5e9023d))) (q (q (w 0x17a41324015802a 0x9962f4826e802f 0x152137c5e90835 0x21a445c405591b6) (w 0x21d40a688708837 0x29c42e2c877029b 0x243c0ec89dd0a0e 0x7c31f809d048e)) (q (w 0x172660d8147107a 0xf14234820f0f69 0x31ec0a6840b1886 0x21f413c886d0a72) (w 0x9ac43a887110ee 0x46c0ba89490576 0x17240c7863f0c6a 0x29c447f85030eaa)))) (q (q (q (w 0x7c27f893f0a0e 0x277441e86431082 0x310a0a6cc1b028e 0x21cc43682798bd6) (w 0x140c3aa811b10e2 0x51c39189dd029a 0x14922e5c01f1836 0x209444484df07de)) (q (w 0x5342e588b3114e 0x46c391800f13ba 0x20f400f85030eaa 0x30ca0a6cc1b028e) (w 0x1724017814d16ee 0x306c0a380070d86 0x149600f858e829b 0x7c272803b0a05))) (q (q (w 0x163e0a6898e8077 0x133a0a6c14d0019 0xfd41a889330b4e 0x235431f84d709c2) (w 0x1f1c00087e510e2 0x5ac048801f02b2 0x5345c2831701fa 0x25ec436858f055a)) (q (w 0x21dc0a680fd0b1e 0x17240fd88768b93 0x443845c9907a 0x20f415689e50003) (w 0x163c0a680fd12f6 0x22e4c5c90b16 0xab441e85c9084a 0x1cb42c7814d01fa))))) (q (q (q (q (w 0x265404b81ea8003 0x62c780010fe6 0x1394190855d05f9 0x7f45b640fd824a) (w 0x206a0a6c007012e 0x14e465341eb8a1a 0x221c44482fd8a0e 0x322c2ca455d803e)) (q (w 0x163e2838a7101ae 0x1726451847d1159 0x172e420827300cd 0x21d443b8d0b1081) (w 0x175613985b88b9f 0x3e22edc4ed0099 0x5d44a440d381a6 0x17764b584fe81f3))) (q (q (w 0x18fc43745df969a 0x17a667c84108bc3 0x7c439847d0821 0x21bc27d84d710fa) (w 0xb3c1b245ef907a 0x171c2f78ac68be3 0x171c5e545ef97b2 0x20b403e85788bf3)) (q (w 0x25d203ec24904a6 0x4522fdc4470bf2 0x17bc2fd85fd9a06 0x45619981148bdf) (w 0x17ee0c5832d0a85 0x23a42ffca430995 0x17e4289460189fe 0x126443a42c98592)))) (q (q (q (w 0x45616481148a27 0x1d74439837b12ad 0x1a2426b851102b2 0x7c19985c7022a) (w 0x20a208ac2c910fa 0x7bc08b42c98836 0xf641614117830e 0x173a02bc0570eca)) (q (w 0xcb4029882d1486 0x171c156805710ae 0x7c27f87bd09c2 0x17ec42b40538bde) (w 0x172a029c0530b8e 0xc5c52886850c16 0x494157858903b2 0x17bc2e382ad10e2))) (q (q (w 0x45440d805309c2 0x15e22e887080a7 0x14e0298cd30bf9 0x14c28b853f0be1) (w 0x60410f86890bde 0x21ba092c1150b8e 0x1e22199c83d0bd2 0x784035827100f2)) (q (w 0xaac25f857900fa 0x1f9428983bf02ae 0x21c440d805710ea 0x1bc436786bb1342) (w 0x4542f7849d0536 0x96c12484d7003e 0xb3c0c08253105a 0x1ae2e38ac700a6)))))) (q (q (q (q (q (w 0xcb4342860b0c01 0x171c00f806b10ae 0x1e60ba8a2080d7 0x4940298bd900d6) (w 0x1ae0298bd910fa 0x1f64368cf701d9 0x13fc47485ff10f9 0x14fc342860b003e)) (q (w 0x14c2e3806b062e 0xc5c029853f00f2 0x21ca03cc5c700d6 0x1e426b801f0666) (w 0x1ac18b853f0d12 0xaea029c0530b8e 0x32035c2bd033e 0x1a0453740798246))) (q (q (w 0xfdc1808872822b 0x1dfc27c412387e6 0x102421e8532824b 0x606207835c82af) (w 0x214c27587bb0249 0x67e0e4818c824b 0x1f720e4c29d0511 0x1834285425b87ea)) (q (w 0x22b416f86a284e3 0xa2607385df115e 0x183435182b10191 0x205c40a840f0bbe) (w 0x14ba158c7ff1012 0x317444243018286 0xc0e18187ec8667 0x212407385df1145)))) (q (q (q (w 0x21ca1aec80b10de 0xefe438840f1552 0x4fc5c2823b0545 0xc040068b1f0477) (w 0x69632081a50356 0x48e436812310f1 0x7ec5c2842904ae 0x243c1e5800d0146)) (q (w 0x1904180899103f6 0x32cc091441b834a 0x8dc5fb813f0dea 0x317a091c0a30602) (w 0x1f9443b80d70b4e 0x3206bc87110da 0x1176194831104fe 0x48c11f81d901ad))) (q (q (w 0x190400f80a30122 0x48e051886c81af 0x48c52083750319 0x279413780cd18aa) (w 0x28c048898f01ae 0x35e3208301013a 0x120c2ad85ed0451 0x252440184070402)) (q (w 0x23a44b58393033e 0xc240b584ff01ba 0x7c31983010652 0x694123841b0c82) (w 0x151412b818c8247 0x1a140168356833f 0x5ac188829f08ba 0x51c0e342018942))))) (q (q (q (q (w 0x7c10082298236 0x1c2408d81c68403 0x8042e6829f0622 0x7c1808123033e) (w 0x18cc20d80d7048a 0x21f4320886f034a 0x17741bf41238c66 0x3740628b770696)) (q (w 0x26245fe813f02d6 0x35c12381230636 0x18cc00f81a50836 0x9c206bc82d10de) (w 0x21c4401887f081e 0x21040518bfd018a 0x1304320830100f2 0x1dc281407990de))) (q (q (w 0x200c0ba87e680ef 0x21f4048837509de 0x634133886f003e 0x263c188800d04fe) (w 0x1e432086331082 0x28e04b809d01ae 0x13441ae810f01b1 0x5c40b68161100e)) (q (w 0x1bd418a8337023e 0x1904319801f131e 0x24404e80d700f2 0x302c4a4410f8146) (w 0x159c07084cb0eb2 0x18342f38ba311d2 0x21fc05484ff113a 0x18cc43e801f062e)))) (q (q (q (w 0x43c0fd82370c82 0x2272051c0d70146 0x21fc438881b09ca 0x15cc5dd844081c3) (w 0x21c40a3842d146e 0x206c44e84d709ca 0xc9c14e887f10fa 0x43e03c801f062e)) (q (w 0x5bc0c683751375 0x43e087833702e2 0x13e4091c3830979 0x8ec1e5800c833f) (w 0x6960fd890f0486 0x6ae0d5823b0019 0x1d7416081ad1091 0x99c27f8159127e))) (q (q (w 0x3740b6817502e6 0x26540a18bc3061a 0x21bc0c781ab03f2 0x99c38441ab803e) (w 0x21042c884e3115a 0x8741a585650ace 0x252440382018bbe 0x128400f886f071a)) (q (w 0x87612381f9034a 0x138c13381630621 0x21bc4a48201108a 0x128400f821d02ea) (w 0x8a40b54163834a 0x80406e81628403 0x6ac0d2801f10de 0x35c0518079021e)))))))) (q (q (q (q (q (q (w 0x20b4320863300f3 0x35e52e887e8147 0x32201ec4e50079 0x103c2c4802b0cde) (w 0x16a417e40c984e6 0x58e1dd8890821f 0x1da0d2c06910e5 0x233c46c4077803e)) (q (w 0x35e06b88568357 0x40c49584311371 0xb3c55a4103818e 0x806218842b068a) (w 0x1da081c10313d1 0x41210ec40501ba 0x11bc08180c7004a 0xd1c1d4842a8207))) (q (q (w 0x31c1da800c8453 0xef211dc10301e6 0x31c07b82290402 0x3207bc1030476) (w 0x31c07980f70766 0xd2c10e40c78206 0x31c1f1846d10de 0x127424a8b94818f)) (q (w 0x215442440f78ac6 0x40e00f82b10512 0xa844ac83191981 0x17541398121023a) (w 0x107208ec191032e 0x2b3c1b2419181ce 0x13ec26684d0832f 0x13ec57085348403)))) (q (q (q (w 0x32c3ec81b0843b 0x41c14941b1834e 0x21ba114c58b003e 0x22c0b541c7838e) (w 0x8ee2648a748117 0x104212bc5490515 0x5bc612426f891a 0x3ec096800b0012)) (q (w 0x7360e6829084e3 0x6b2144c1ff14a1 0x1243a5429d82da 0x1b9c24783df0986) (w 0xa7e1ce88968093 0x7c21a83f50605 0x13b419083fe8563 0xc360e684428607))) (q (q (w 0x56218cc01f0d79 0x7c2714159803e 0xc9e4bd882c8643 0x7c29882b708c1) (w 0xa6e00f829a856f 0xaa1a3c01f0821 0x2454257402b803e 0xd7631b81a486af)) (q (w 0xcfe45a833f06ad 0x64600f81990321 0x8ca117c01f045d 0x7c15e4233803e) (w 0xafe00f82be857b 0xb0215dc01f0575 0x7c35142c1803e 0xdd600f871886af))))) (q (q (q (q (w 0x13fa1c1c01f09dd 0x7c283438d803e 0xe7600f845a8727 0x14c21d4c01f0a4d) (w 0x7c29943b3803e 0xf7e00f855e876b 0x16321f1c01f0ac5 0x7c20a43ff803e)) (q (w 0x105600f85908823 0x16c220dc01f17ad 0x7c111441d803e 0xa4e00f82928447) (w 0x10d2182c01f0609 0x7c152442b803e 0x10b600f8444854b 0x11a221ac01f0925))) (q (q (w 0x7c0e24443803e 0x111600f848a838b 0x52008c01f0021 0x7c02a4015803e) (w 0x2a600f80a880ab 0x3da070c01f01c1 0x7c2ed40f7803e 0x43e00f810e88b7)) (q (w 0x177a026c01f0099 0x7c17e445d803e 0x118600f858e85fb 0x322035c01f00d5) (w 0x7c0ab40c9803e 0x44e00f811282af 0x9ba0e3c01f038d 0x18d4248401f803e)))) (q (q (q (w 0x1ee163807a84df 0x7ca101c2030219 0x403c41f38872 0x61e0c381b280f3) (w 0x6ce42b85891081 0x10e64958ca90019 0x82a234ca1f1059 0x71419083350bda)) (q (w 0x28120e2c2df01ce 0x2c2411f408d811a 0x8c40e5818c8417 0x5dc14b41cb848a) (w 0x1c14281cb048a 0x240d3809d121e 0xe3c1c480308463 0xc45ee816a8063))) (q (q (w 0x69c04e8343068a 0xc40218bd28063 0x1c14281cb0312 0x8c43218641011a) (w 0x69c04e890f0012 0x2d2c2ce83648063 0x5d4018404387ce 0x8c432086370086)) (q (w 0x73404e81a7048e 0xa140e582470086 0x18dc32084e1000e 0x243c00482311372) (w 0xa42018c1a7013a 0x2b941b2404389f6 0x91c29a80d30b3a 0xc432186370c82)))))) (q (q (q (q (q (w 0x8c44dc81a7013a 0x46c2c2885681a7 0x34c27e80d702d6 0x72c11880310086) (w 0x1c48782850012 0x69c04e824703b2 0xe8459e403181fe 0xbec02782aa8087)) (q (w 0x736235887681a7 0x61e1038187143d 0x33d2118c5a705f9 0x152c2f941fd83fa) (w 0xb7e070887c848f 0x17ca190c18f0581 0x10521a2cc530a76 0x35c2c443899396))) (q (q (w 0x9242f28226871f 0x11ae650882c8743 0xd5212cc2591059 0x144149446d8c1a) (w 0x94c416404f809e 0x7be0f7882c80a3 0xa7a130c2611059 0xcec416446f86a6)) (q (w 0x44629b81108677 0xb020e1c1c31059 0x118e0cc8ce708c6 0x210c42383a91095) (w 0xae615c8b4c8917 0x842086c10d1059 0x2d3c1be81810e2e 0x60619a8347127a)))) (q (q (q (w 0x139c1f7873d0831 0xe341a3896b0792 0xd3622e834c8423 0x122c1c680e712d6) (w 0xdce1b9882c86fb 0x1b7220ccc371059 0x11f41ba448b8d5a 0x45e1298116891f)) (q (w 0x1452129c47d07fd 0x11f42f043ff8b76 0x124e4ba82908923 0x108a24ac975149d) (w 0x35c522449d964a 0x135c27e84fb1266 0x49225ac529096a 0x6bc2f341238246))) (q (q (w 0x11842ae41258af6 0x12142448582835f 0x5643e384dd06ea 0x77c2d7859488c3) (w 0x8561d282148913 0x172a10ec21d1561 0xdec326886f0c86 0x5643ae8857068e)) (q (w 0x16ec2278934897f 0xc340888934889f 0x936126882c8223 0x20b2260cb3906f5) (w 0x276409a44c39956 0x16ec1d78494826b 0x182c00e43af8762 0x1144c3401d880a))))) (q (q (q (q (w 0x125608381d0808b 0x101452b8b0d0d05 0x13362f985f70c16 0xfae1f58b7116d9) (w 0x28a226ec39507bd 0x1afa135c27504d6 0x160098083000a 0x4e24c80ab0679)) (q (w 0xcd43b1837b0bc1 0x2ae29e82348107 0x4a00ac0151245 0x1834230401383c6) (w 0x9d61fa87e0846b 0x2c0a283b70899 0xc0e23e8302828b 0x3da00ac015188d))) (q (q (w 0xdd410843b78492 0xec451d8b228423 0x1396403835689c7 0x20b2273c4ed0b31) (w 0x16a427344eb9476 0x10ac3fd858689cf 0x10ac158833289db 0x101458782928563)) (q (w 0xa4e1c689d30bee 0x126468589d505f9 0x96c40244ef83c6 0x13fe2a6841484b7) (w 0x183413182470995 0x120c0e2424784e6 0x1196232802a838b 0x2f7c29a857f0e39)))) (w 0x4cb8df2 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14429937839),(1,1040451924674601102),(2,2877795668186798088202),(8,9150593969141251276858),(9,91277847448039477437915153),(10,4036922185888840249218562394648995687376961574),(11,626472622134709627167687671923),(13,76473708761182569728442483),(14,74962034856201689546768467),(15,66526963793945),(16,76473450479738445626982515),(18,13892771975),(20,1053970420540760265),(21,517964540790104090),(24,1058469619772547207),(25,1139547611097399374),(27,68312389427989571186147442),(29,4612167953620597448730),(30,104576695600647841765367834),(32,100065759387671),(33,13355924648407215857675),(34,129207314800754),(35,567608602161276519391595796364699631829009),(36,258938448241298791826545500775206501218662569782427654),(37,13892763787),(38,4612231017210392829981),(39,58830448975883),(40,132503030833198),(41,139104395567159),(42,11142617126028152455182),(43,119857236893723),(44,136905037275306),(45,71031291772857637833588850),(48,1035928528602734689),(49,1414190210337841178),(51,1053968764427460658),(52,1117019163707097185),(53,767611684168065468537604784168),(54,103367400792108542871592982),(55,12766061192959392145434),(56,12618117929805699014681),(57,93469629595694),(59,47834259308566),(60,614088081851533396103169728558),(61,8670987630975357657242),(62,70730646931632093450600495),(63,1761327),(64,128102769434758),(65,127001713975388),(67,12765664862997775466522),(68,9150666050926625734753),(69,84672462856327),(70,1085463728604979335),(71,9335169526510873321587),(74,963884131992879242),(77,8486434621845811880075),(81,8523359635189950996526),(83,886401642377635721902182293551),(84,9298240005711164497980),(85,7261384920476626684954891247730705),(87,1121528814205567148),(88,983154),(89,1139534414541709485),(91,132503029792784),(94,134700644655253),(97,1058466322848080019),(98,14698537135),(99,14161666199),(100,37783175023969513712836634),(101,1058470171944280203),(104,123708882935823),(105,1414163272303001611),(106,113811735658631),(107,138550948626493),(108,871585959134110393705593700449),(109,139102986379445),(112,9298140883638408863804),(113,131953275027600),(118,8634112174271494742030),(120,1035945567341592590),(123,69520835506133846121111594),(124,136354542829625),(126,940939013525403961419945697309),(129,5111781306087595994025131221123159),(131,128658296430691),(132,132503030800430),(134,1058448727105191982),(135,4612203994514123972650),(136,886441541578812011424101752902),(137,347),(138,76473302833720013427794067),(139,8892366574258851537069),(142,34760565182894980355907613),(143,950359589014364275),(145,34348054017427171135392283601465469089373557030966),(146,72846304045470790318604470),(151,995415378242396298),(154,76171477306278366437564558),(155,32039633624114613744893979),(156,9334894770645156020338),(157,9298280541963685667019),(158,8080516178031825715357),(162,1058466323317743731),(166,1058472368484507787),(170,8670987648569691218088),(171,517967839459205205),(172,413),(175,835670),(177,5111746643766533004980562575966346),(180,9335174029561348718773),(189,76473745654644329338511513),(192,34760380886610823061626958),(194,222104838832168),(195,4746653355894328169277149863297158),(200,93696215596118192817561625),(201,31131758528153741401669642),(203,1117025214578606279),(207,113652309244507547402813528),(209,1085463728806281351),(210,1117019166458962054),(212,824254950284402785),(213,9298276029016866521177),(214,871585959134056323021737304151),(215,579425459663894030720105799722),(216,71032730817071915745009831),(217,837769593967050778),(218,126458200178759),(219,16174129201),(220,1612345298024603689),(223,9187564045424532250829),(224,3416427),(225,1058448728111824942),(226,544998782669348889),(227,8634058128876406464538),(228,851282596369686643),(229,3772981326741708165829318463864974),(230,128655343083563),(231,70730646945145091893354696),(232,13208949747138566045766),(233,963884131992813703),(234,117661637206151),(242,1843224),(244,132506923425997),(245,940939013525543582905609707579),(246,3793263735438554786575352534868118),(247,102815948431406),(248,132502896615563),(249,1085496718316134573),(254,1062978719373975691),(256,9335065931621728469106),(257,8670866033785418399882),(260,765690008891220007),(261,76171182131347187582714022),(262,4746653365566915461945483857084550),(264,37783138157503515693015110),(265,1085495068377948360),(266,76473708761177075190784115),(267,9335137998015013798062),(269,1085468127255675049),(270,76473708761182573487202523),(272,4949452702198146668784348896100498),(273,463919145969901590),(275,131951059410991),(276,1035891143395065898),(278,8634062628074497925234),(279,1360113478899417102),(280,1067416340786896938),(281,1360112928808026126),(282,37783396492998536334155867),(284,9298244509317503254700),(285,9335115471219240378523),(286,579425459663930110096941596806),(288,842273747042099354),(289,129205234262155),(291,62481221061005004897964556338986418231),(294,8634008573885799260206),(295,4132304886632685076520),(296,16107307105),(297,37481165033591828967596119),(298,8389369947),(299,9335043393282626437235),(300,132503030603822),(301,927825095786504216),(304,8892172917275247042606),(305,11437499272096421175334),(306,8080637785668333297779),(308,11585118260682304167978),(309,284758549830683712087677796358),(311,1121525514932789455),(312,927842140230492307),(314,69519949891255685779677223),(316,856720399398518237010145697818),(318,8670811987839701573747),(320,102816485367922),(322,6862977020473640075402),(323,103367400738063147178860569),(324,9335137998015013806219),(325,819754100241612915),(326,76170997447705630625464474),(328,1139543212648267957),(329,66194370739048437453832234),(331,131953543487632),(332,13651153631026661310514),(333,416),(334,871585959134056321372469862487),(335,8486511197880870289497),(336,481918149437308975),(337,846779544618819726),(338,8043708243432174264408),(340,75264192573692292235722867),(341,1414163272303001626),(343,517946396431958042),(344,5111721881942952907784005731754071),(345,1053956123936522411),(346,136901614207129),(347,6936868843000473018281953585455155),(348,284753715345052498620337020950),(349,1396146674501828646),(350,1396146674501828630),(351,1396146674501730326),(352,1396146124410372118),(353,9335174030111171772494),(354,139104395583661),(355,1139539913509036205),(356,9150593986733705986141),(358,8634112156672665083962),(359,1892466),(367,9298276025714439249980),(369,4427475311459307946008),(370,9039449585005080797240),(371,1058470171138973835),(372,9334894774494520754291),(373,8634062628076712738963),(374,96217603448967),(375,1135037413930401981),(376,139104396075177),(377,72844680538322124993282214),(380,7505070978810781986970028349177906),(381,1414163272303001642),(382,517973337956999210),(383,8634112177563386011744),(384,842273197621600371),(385,37783396492990288721567773),(386,8080367511959618904086),(387,9298240006267967348906),(390,9335137998015014060238),(396,563003285842837578),(397,15503843463),(400,1396207697397170198),(401,12618554848791562485782),(402,6936818045462168944774),(403,113809789468718),(409,8265105228602035347534),(410,428),(412,1085484072120484009),(413,842268248410013742),(414,463901001343385614),(415,871582331471207838678326116464),(416,220457719136328),(418,4126059831970073725397927969633190445918314540),(419,6510313560),(422,846820508149536170096974290966),(424,1062978719843836079),(426,4464634536726975143992),(427,563016481593032760),(429,12618009843414642122777),(430,126458871079046),(431,1116958684795756572),(432,71032878368520252790259847),(433,5111736740548413319382673162199174),(434,1117025214578606280),(435,1558330689328922698),(436,968387731553378443),(438,1058459724167897239),(439,111834272426527470155358258),(440,842273747646120104),(441,136905372278830),(442,68725987041368),(444,554662426383214016270531952776),(445,1585333595798208599),(446,569518312129322200471960215577),(447,846825948315481241548315213846),(449,544983387359035417),(451,113809789468807),(452,1085464275340427320),(454,420),(455,76169189527141825707958298),(456,127008023109807),(457,424),(459,1187864),(460,986391135013691527),(461,986406529451376782),(462,481935743771099215),(463,1085496717980688557),(464,129752036155439),(465,12987070844371909402653),(466,9335169526510470668403),(467,75264635254997320633229446),(468,4243215057748501389391),(470,8670983144970533838963),(471,1139543212648259791),(473,517972787932479526),(474,63779392733266),(475,69520835506151994505420842),(479,103371422700243762840789017),(480,9298240006267967332527),(481,199018786078797),(482,1630361895557636173),(483,1139534415481421978),(485,127005338452103),(486,198465338834984),(489,113643639274792352479641625),(490,8634062628076712550547),(491,309521584070549423609117614102),(493,579425459663930110099156189318),(494,9335137998014611046544),(495,517972787932512298),(497,26391433527334),(498,34759827421229969580310534),(501,69520872489714885332385934),(502,12766061198457352970266),(504,1058448728514551943),(511,9335137998015349358749),(515,1116992773346967574),(518,614091105900306089425457766568),(520,544997684231733304),(522,66527433523256),(523,1117019165787865203),(524,1058470170803527726),(525,138553095626840),(526,50583642456090),(527,120410819158130),(529,123709890977992),(531,120410684416114),(532,139100906021032),(533,9298086840444423774296),(534,1117024664419205176),(535,14020088509751536082989),(536,981902380672106611),(538,1022573837773095336522956595222),(540,1058466873409659014),(543,1139531664017686696),(544,579422134970316159343226077299),(545,1053962166820683855),(546,11437373171306787553299),(547,139104395952301),(548,12618036865563303231567),(550,8080637785666051260531),(551,9335169526511544615111),(552,72846525437937515333279914),(554,1139547061341700301),(556,3099395317538511470598),(557,4612231017210728374301),(558,517963990832963606),(559,1540279456911376406),(560,37783396497502135961526363),(561,59489240974877389944358554225391034390),(562,1032518461565258786913173037082),(563,9335137998015349252265),(564,8633913987295756763182),(565,132502560841774),(566,37783396492990289057341496),(567,569520125813064405312535650375),(568,129207314800838),(569,8670987639222432776239),(572,96217603424401),(576,842266599142613106),(579,1837521980254421017),(580,13356005718149585920045),(581,162179173138438),(583,563016480385097815),(584,127001713975385),(585,9335137998014544150709),(586,108207716346633456483983430),(587,8634112154473641828406),(588,91277847448039477437923375),(589,842271545871089778),(590,8523409193480704614602),(591,432),(592,15705333875),(593,136903761952921),(594,134705409581170),(595,124808731189362),(596,15235440754),(598,1117015867454570701),(599,193520556802136),(600,1693419988130136120),(601,7626493056676983223126425174900808),(602,114856254893638867550675059),(603,1693419987324829752),(605,1558296054712647754),(606,1693419988130267224),(607,579425458482919604033629683769),(608,106394143082204136831983703),(609,932345739991900206),(611,102816753819818),(613,623997044324487281515031126223),(614,7505118023555179703296150748282930),(615,1711436585126035516),(618,1657386792527921200),(620,1711436585663037500),(621,16443400306),(622,914293953456300074),(624,15436898419),(625,1058470171944542394),(626,614085967227338115002395418680),(627,114852565058373787259985949),(629,13893189678),(630,871585959134056323022274560097),(631,7261850426733050246319304941690927),(633,467997858884264306003884032134),(634,37480131907821365445066780),(636,931039717331005828323848421448),(639,4464575984982607462439),(642,121510733349021),(646,940939013525403965817992208413),(647,120410617757883),(651,1008927827197239452),(652,1135028616763613340),(654,579422437386274564424498511987),(655,11437499272096421175318),(656,986399381619105906),(657,13892935819),(658,623996741465770981068261556284),(661,9335169523761758806131),(662,3383355),(663,6899902034917157068915),(673,9335169523759611019379),(683,1139543212648358115),(684,13892706350),(695,13208413748962376736809),(696,1008919578443644982),(697,1058448728716075162),(700,463901001410535438),(706,32989308600346),(707,106394622638973023098249308),(708,517946946456313882),(717,9335038907275722072179),(719,626472622171607639805522198643),(729,70729060313450380912541810),(730,6936818044912748806259),(731,6899902032168378056819),(732,481917599077490714),(736,1103484175300837491),(738,109416420787298211269074986),(740,9150593986729276547159),(741,8634112154473709068347),(742,9335151511563211866284),(743,108207494967663784778072111),(744,9298240006267967209642),(746,4243233054552609906714),(747,13208765035231608365154),(757,119857237205085),(779,8707921662516351344815),(788,100613434908761),(791,120410617782426),(824,114852565094406981922807837),(826,129205167079563),(851,213308745809960),(854,222652312666118),(855,224851335921670),(856,224853617901608),(859,136904298930380),(861,3547451),(869,3186971),(872,216057524879400),(873,32038452888361113923944458),(874,220455571390504),(875,11142315338119512449038),(876,216059672625224),(877,113809050968161),(888,3547439),(890,102816485294234),(892,9187514500331408662735),(893,8634067138824709456076),(898,3547447),(901,1085468127255666827),(905,139103322202328),(906,132506654679185),(910,1135039612953886941),(914,8634008574435555172495),(915,224306009833544),(925,3514703),(938,3514715),(940,138548934877277),(945,3514721),(950,96218677321870),(953,13892804747),(969,1058449279075868826),(973,1139539913509298381),(974,842273747645841542),(976,111829881547431942942285874),(977,103367622207080622914215958),(986,36573880323514957748928556),(989,9150404784419448447030),(990,3449191),(993,1053958323832209555),(997,1035948325181448397),(1011,131956429406352),(1016,1053955572166901857),(1020,74962293200719308108980422),(1027,1117015867252736089),(1033,842274297670394003),(1041,1135030266030686301),(1051,14430101639),(1052,138546586230899),(1054,1761394),(1064,129207784136843),(1068,1080987069697179706),(1109,1058466323049865370),(1124,842273747041992855),(1129,15772278923),(1131,13909362977973501091862),(1135,139103322177693),(1137,9150621011627119288416),(1140,3449209),(1145,7896026203352466571403),(1150,3099395317540793450536),(1151,3481959),(1157,113809789468811),(1159,1058448728514674830),(1164,113808983547975),(1165,13892698183),(1173,14698537099),(1177,121504357154906),(1179,1139543212648317130),(1182,3514711),(1187,1008891537675518010),(1188,136351656902713),(1189,139103322218696),(1191,3481903),(1193,9799065678),(1194,129207314800775),(1195,933974),(1196,213856219643910),(1201,14698111110),(1211,9150593984536427307062),(1214,113811266068650),(1216,986399381686542483),(1218,120409073827982),(1219,129207314800782),(1220,842269349062525062),(1221,2039894),(1223,12550627462),(1226,102816082477195),(1242,1058466323049701515),(1244,1499250),(1245,16107962512),(1247,13208413754460270542886),(1251,129206173802669),(1254,15101296729),(1257,3449203),(1259,623996742093032377855052742828),(1260,9298244509316563935374),(1261,623996742093032377854448730280),(1262,118211392954503),(1266,8634062630277010899082),(1268,12282159242),(1271,13825220625),(1272,1035945575932575944),(1277,13208413754460270772294),(1280,2040035),(1281,1035941725963935914),(1283,14429642890),(1284,13355960682153647882282),(1288,102816753819802),(1291,13651153631026661179442),(1292,13893189777),(1294,8633918497494601515146),(1299,1918659564040838266886),(1303,8634085150470546735193),(1305,132506990731465),(1307,120960977617083),(1320,1139543212648317098),(1325,1859767),(1331,121510599155912),(1334,120409074057386),(1336,3481963),(1338,139104060407989),(1339,103915594293390),(1343,8633913992245169840270),(1348,981886983818403975),(1352,7584096284),(1354,15034073232),(1356,8486466158039527440518),(1360,129207784521837),(1362,1139544860908806301),(1363,9298240006267967611082),(1364,12618009843415447429145),(1365,792729753094414482),(1366,233104854622267),(1371,4381495706021261461097490666356870),(1372,76473745650166570851860680),(1374,1139547610761617589),(1381,76473192009122789901680778),(1383,132506990485703),(1386,130305953980587),(1387,120960977617053),(1388,132506721837225),(1396,1135039612953878729),(1401,1139544862318362829),(1404,94909975052706117683920943),(1406,1139547609687875765),(1409,139104396075113),(1417,1035947225669820618),(1419,16107815056),(1421,1121523865061097589),(1424,13651153627726985224245),(1425,8670987648569691291822),(1431,9298280541963685626060),(1433,1135039612953886923),(1435,139104396075184),(1440,13893157009),(1442,13892722759),(1445,113812943519879),(1447,12618090910408166268998),(1451,9335137988668561154249),(1459,96768768565387),(1460,120406792102030),(1462,8486322025257252274310),(1465,120960977551507),(1466,8633913992795529773222),(1467,13893157039),(1471,8670987648019868237962),(1473,8597218666330316988586),(1474,103366643761299),(1475,8670951612624504545455),(1478,1139531116342476954),(1483,1135011021960085660),(1484,6936818045460759527558),(1485,98416425255046),(1494,111829918476942290041921591),(1501,120410684416142),(1505,963870386017198219),(1507,1049465171377447046),(1511,13825351777),(1512,16107962574),(1516,2039922),(1519,9187514500331408580808),(1521,113811198763143),(1522,927843787484176442),(1524,129206509232267),(1528,13825351697),(1529,13825605745),(1534,102814606057614),(1537,8080516174183870578843),(1543,16107815009),(1545,126458199138375),(1548,13825605729),(1553,806229005225246854),(1561,71032730812578761746538634),(1562,7651057735),(1568,1139544862318485692),(1569,12765628834750780792858),(1571,13355929156955920621615),(1574,136345415245849),(1577,11437526291494759424041),(1578,1139513522210095258),(1582,7896134288640320413774),(1587,118207835955342),(1588,8634058125027780444298),(1591,6936818041062713122950),(1598,1135020365459718241),(1600,846779546028318867),(1601,8486430115490425069607),(1603,100616522383502),(1610,828762948696924295),(1611,100615649910926),(1618,1058442681200550027),(1620,1058466873409659027),(1625,132503232192687),(1627,129207314800815),(1629,1139543211708489904),(1630,921139219441970303187357696050),(1631,136905372541104),(1633,891425031574052344718489354278),(1636,129206173704365),(1647,824254950418817166),(1649,9298001285247925452954),(1650,6789090952341407989849),(1654,9150233632238566301712),(1659,113259361722383),(1660,136345952133207),(1662,3911088088881111302171),(1667,98967926169768),(1670,11437733490063571353655)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568064 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20b20d0c1a11059 0x69c41641fb83f6 0x286050882c834f 0x29204ec09d1059) (w 0x8fc41640a58456 0x916122882c847f 0x97a102c22b0409 0x7e4416425f8456)) (q (w 0x25e04b882c83f3 0x20b2048c0911059 0x8ac0714237846e 0x140e53f882c81c7) (w 0x20b2283ca771059 0x8ac3e1450b8eda 0x144e5b6882c8a23 0x20b21b4c3691059))) (q (q (w 0x2ddc416451593ba 0x14be297882c8a4f 0x20b2298c22b1595 0xa1441642c5858a) (w 0x14ce555882c850b 0x20b229dcc331059 0x31bc416453d921e 0x151664a882c8a7f)) (q (w 0x20b22a4cbe31059 0x320441643db87b6 0x156e601882c8a97 0x20b22aeccdf1059) (w 0x8ac2cf455f8c2e 0x15961158b228ac7 0x20b210dc21b1059 0xc94416456797d2)))) (q (q (q (w 0x85e1158216864b 0x20b2279c22b09e5 0x32c416457b8e16 0x15fe652882c8197) (w 0x20b22c1c9951059 0x8ac50e458d9026 0x164611585b28b1f 0x20b22cacb831059)) (q (w 0x8ac1594599970e 0x167e3c9882c8567 0x20b22d7cb671059 0x1ec41645738ae6) (w 0x7c60f8882c80f7 0x20b22d8c97d1059 0xb1c416435186a2 0xb9e173882c858f))) (q (q (w 0x20b2175c22b05d5 0xe6441641a38346 0xbce179882c8733 0x20b2176c2ed1059) (w 0x314416436d86da 0x16ce659882c818b 0xf72101c2031059 0x7cc41643dd8456)) (q (w 0x6e115801a83e7 0x20b22e3ca031059 0x26c416405b80b6 0xf061e0882c8137) (w 0x20b2146c28d1059 0x114441643f187e2 0x11e623c882c88a3 0x15209cc1391059))))) (q (q (q (q (w 0x6a441640558456 0x176e4c4882c8353 0x20b21c8c3911059 0x5344164117822e) (w 0xf2e1e5882c829b 0x20b2000c0011059 0xc04416407980f2 0x17765ba882c8603)) (q (w 0x9c20d8c1b11059 0x2b64416422b8456 0x72e0e5882c84e3 0x20b20fec1fd1059) (w 0x2344164187830e 0xc6018882c811b 0x20b2105c20b1059 0x119c41645df996e))) (q (q (w 0xfae1f5882c88cf 0xd140ed831f05f5 0x1c1435d89d305b2 0x9cc24f838d06ae) (w 0xd1627084e2863f 0x2d040cc834b137d 0x100c12487e50b62 0x15a42d085a709aa)) (q (w 0x5b406e840689ab 0x1416045b1864e 0x16c40cc8403067a 0x46c094812700ae) (w 0x1ef426a81d9055e 0x127c1c687990e0a 0x21e443882730a5a 0xab442b887510e6)))) (q (q (q (w 0x21f41a283d909c2 0x8dc0b5400597a2 0x281c157811b166e 0x29440ec814d10ae) (w 0x13841568563082e 0x255a002c005024f 0x21e443a825384a6 0x14335887d10e6)) (q (w 0xd162278526800b 0x2dc59b44d5800a 0x1354439886d07ea 0x2c0c2a840b7800a) (w 0x14dc1c687bd09ab 0x2dc43a8199042e 0x2c0c20a4005800a 0x113c1f440b788fa))) (q (q (w 0xe5c3f2444f8126 0x31420d8403091a 0x154c5a287e4872f 0x23fc1cb81990806) (w 0x21e443f8aad0ad2 0x1442b887510e6 0x255a1cbc87d17a2 0x21c420d823508fa)) (q (w 0x100e43f858b018a 0x21bc23e84c10835 0x5643ae840300fe 0x1443983970ba6) (w 0x100e0b68948872f 0x21d422d82471036 0x1c140ac87b710e6 0x21fc1c689d3093e)))))) (q (q (q (q (q (w 0x116e1568857000a 0x21bc0da847d0421 0x21cc22d883d0423 0xe5c436800510fe) (w 0x764104400590fa 0x21bc41e8263055e 0x156440180570906 0x11d446f8175018a)) (q (w 0x10440bb87e517e2 0x21e407c849f0e0a 0x215c00282ad10ea 0x49c61a81108413) (w 0x21d410e834510da 0x141c687bd0412 0x49e03f886e8223 0x1c1420a82bf08ae))) (q (q (w 0x15a40cc89bf093e 0x21e407c838d0f7a 0x1352104c2ad10ea 0x85c29b88750332) (w 0x141c687bd0412 0x95402341118222 0x5dc43880570fca 0x206c2c583d9018a)) (q (w 0x21bc03881e4808f 0xcd449e883d186a 0xb6410786d28413 0x34c17d84d905ba) (w 0x824139860d048e 0x5c406b804710da 0x162c42b887510fe 0x5643e387b70536)))) (q (q (q (w 0x274c24f86bb0e0a 0x5c406b4047871a 0x44402380048413 0x5d40208956808f) (w 0x1edc1568247057e 0x274c24f870502b2 0x21fc43a8857071a 0xab443a819901f2)) (q (w 0x160888047000a 0x21f2023c54d00e1 0x44631a8005800a 0x2aa4123c16d1005) (w 0x21c4232840f00ae 0x21cc43c8bcf018a 0xcd449e829b10ae 0x1431a886f17b2))) (q (q (w 0x25643d5861c872f 0x12ec21e829501d6 0xaec16084450252 0x664232840f175a) (w 0x215c43a887104e6 0x127c382829b0cd6 0xe344e983350eaa 0x21bc4698473072a)) (q (w 0x191c27085650c6a 0xe5c5ec8129800a 0x1215dcbd1000a 0x1194438439797b2) (w 0x215c0b880c500ae 0x1431a886f0536 0x5d4020443d8576 0x115e156851f088b))))) (q (q (q (q (w 0xa1c11189331399 0x115c0ba88030082 0x21b431a886f036a 0x19ac156885710ea) (w 0x127c38282bb0a52 0x10f40028335127a 0x1f92143c00517b2 0x21bc1fb804102fa)) (q (w 0x21b40cc82c10c6a 0x1c14156887510f2 0x4a442b8273093e 0x2f6400282870576) (w 0x2a9c21c4129800a 0x2a420bec3b112aa 0x21e443f88710a1a 0x138409484e310e6))) (q (q (w 0x127c35d81590f8e 0x2f4442b83350eaa 0xaee0b787e4850f 0x7ae438817103d5) (w 0x82c0ec820905f5 0x5d402082c1031e 0x21bc382885704e6 0x138424f86bb0c6a)) (q (w 0xab40028129050e 0x18d4222886e8253 0x82643a81990582 0xa1c156885704e6) (w 0x14094849f0e0a 0x33f2094c00517b2 0xc6430980c908f6 0x103c5d6887f0836)))) (q (q (q (w 0x18d40f4886f0586 0x31443883d90b16 0x82e123881a8193 0x98c160850d0216) (w 0x66443f841b10e2 0x9cc06482170aca 0x4a442b887510e6 0x1aec38281590f8e)) (q (w 0x274c19a8755093e 0x3262708005071a 0x42e1ec879b0585 0x1792064c0c9072d) (w 0x91e2de83ab0abe 0x2c6a143c2370bcd 0x32fa1cbc4d908a2 0x5561b98bdf02aa))) (q (q (w 0xfde0128a89070d 0x14641fb863506ed 0x13840aa81710a4e 0x91c35b85350586) (w 0x4a4064800507b2 0x16220aac00517b2 0x5c406b885700ae 0x554270810b0aca)) (q (w 0x2f6400281290192 0x189c62040c9800a 0xbec0848d07062e 0x42e52881d9166e) (w 0x1b4c2d0820f072d 0x162c06982fb03b2 0x200c0b98c1882ab 0x21bc43981b506b6))))))) (q (q (q (q (q (q (w 0x1431a8335127a 0xb5c0aa40c98192 0x35c28f82d505b6 0x5d40b888030082) (w 0x1f1c06483ad0d6e 0xab4437870502b2 0x1aec085887f0222 0x138442b8273093e)) (q (w 0x21fc0f580050252 0x1f1c35d87550216 0x9cc0ac849f066a 0x324094800510ae) (w 0xab4104410b89c2 0x1424f87050192 0x2f64085885704e6 0x11f40c04005800a))) (q (q (w 0x32643e887310e2 0xf64002810b8a8e 0x141c885df10de 0x18fc002411197a2) (w 0x21bc1c181e48253 0x79643e827302ab 0x215a104c0e71029 0x446094811103ca)) (q (w 0xcc426b82e51881 0x18fc0c6886f0522 0x1020f2c05308ce 0x1f04382851f02da) (w 0x21bc306847d0962 0xab40f2863f10fe 0x79643e82ad0806 0x6ec069848b00d5)))) (q (q (q (w 0x3a413184b7062e 0x1aec4748c4101d6 0x1d8430584350e0a 0x12bc1aa87670eba) (w 0x21bc148847d09ae 0x14c233863f031a 0x21ba035c2730a8e 0x18fc43f875908da)) (q (w 0x3bc067406b80d6 0x5142d1800d098a 0x46c02b81d905da 0x72415382ab05f6) (w 0x2c0c25e40cf862e 0x23a40678c410c16 0x12bc3b387610d76 0x21bc148847d09ae))) (q (q (w 0x16ec233863f031a 0x9cc00282ad00a6 0x21fc181886e819f 0x1ac4a480cf0c7e) (w 0x21f443981e51036 0x215c0888005055a 0xa4415c893280d7 0x200c020818d0906)) (q (w 0x3e4029866b055a 0x119c31f886f02ea 0xf4a067c529055a 0x2524401804111ae) (w 0x21fc31f886f02ea 0x1406781c9855a 0x21f4088806b10ae 0xfcc26080c880d7))))) (q (q (q (q (w 0x21e4439887d17a2 0x33c094886e819f 0x142a3852d0eba 0x13f456b40cf90ae) (w 0x21f409481548223 0x33c0aac85704e6 0x21fc306831e819f 0xbc4148818c83cb)) (q (w 0xdec26b81e500a6 0x1d74094886f08fa 0x1ac2a3858b0a5a 0x1443e8857019e) (w 0x6a035c15510e6 0xb3c00240cf82ee 0x504193406b80d6 0x14319806a8253))) (q (q (w 0xfa42eb82fc800b 0x21642ac85c703b2 0x21841c687bd055a 0x144328863059a) (w 0x8341b4818680d7 0xabc08d8327005a 0x3142e381d907d2 0x55600282ad0ab2)) (q (w 0xe3a035c06b17a2 0xc820c3c11b0266 0x24ac193846901ba 0x13320f2c0050ab2) (w 0xe344e984fb020e 0x215c139806b000a 0x1c140c381e4841b 0x83442b8273093e)))) (q (q (q (w 0x7960bb8b16830f 0x215a035c06b030e 0xd3c47e415582aa 0x21f44fd856f0c22) (w 0x16b42d584370c6a 0x172c221836f0bee 0x21e44368877020e 0x9cc3de82ad10ea)) (q (w 0x1ac002838d13a6 0x289a035c15510ae 0x153c20981bb033a 0x10c2fb86150766) (w 0x41c2e581b50912 0x21d443f886d10ee 0xa6c0e087bd055a 0x5561c689d304e6))) (q (q (w 0x173c24c85d9188d 0x21d443c8877020e 0x127c3788857055a 0xa6c0e0838d0f7a) (w 0x21ba035c06b000a 0xf64062863f0192 0x101a0c3cbd10a8e 0x18fc0ba886f0082)) (q (w 0x1ac15681870377 0x1ac319885704e6 0x13d42198002830f 0xf240a880c90126) (w 0x20c43789bb0302 0x151c1ec863f0922 0x21e4439887d07fa 0xa842ea806b17a2)))))) (q (q (q (q (q (w 0x215c139800510ee 0x19ac0358633030e 0x9cc15681ba8007 0x215c03580030c66) (w 0x94450c8bce8007 0x16a42cb839510e6 0x78c43c800310fe 0x215c43b829b0382)) (q (w 0x2be40b88187000a 0x140c3849f0d76 0xe001885704e6 0x94c43e406b97b2) (w 0xc335887510e6 0x1ac00182cf10f2 0x1f1c2738a908303 0x21dc43c885702b2))) (q (q (w 0x21cc0c0887f000a 0x104424189568303 0x21d40ba88031292 0x21e4156887d059e) (w 0xe03581810006 0x5c443880fd1035 0x34320c0c0c500d7 0x9640b985dd1292)) (q (w 0xc42b8005055a 0x77c18e82fa830f 0x5b4127881b0377 0x98c4a482dd05b2) (w 0xab412485dd031e 0x21f400288770ba6 0x1c1442b82730006 0x140c193420d8d76)))) (q (q (q (w 0x3744f7820f8ab2 0x98c28f8247831e 0x1424f870510ae 0x17ac04184be849f) (w 0x21f412789ef018a 0x127c38281870fca 0x93e0018053000a 0x2524203824704c5)) (q (w 0x61c3f2824f02da 0x14c156849f0e0a 0x215c1398003000a 0x314436424790e6) (w 0x5b43f285eb07ea 0x11c15f424f82e6 0x25244018041082a 0x1c1449e8347049e))) (q (q (w 0x21d423e849f066a 0x91c41e82cf10de 0x11e43e82ad10e6 0x1d435380350159) (w 0x7640f3807312b2 0xabc621831d02a6 0x85443880570b12 0x424436818d051e)) (q (w 0x21bc40d85dd041e 0x5c400c80df031e 0x101c131838301ba 0x8343aa81870fca) (w 0x127c19a86c10e0a 0x21f443b80530a5a 0x200c156894904e6 0xc42b804702ea))))) (q (q (q (q (w 0x13fc0384019800a 0x200c02082bf0906 0x1c1449e81751292 0x21bc43a849f066a) (w 0x11c00c883d059e 0x206a00cc87d055a 0x21d4041815102da 0x127c378887d09de)) (q (w 0xa842ea838d0f7a 0x6442b800304e6 0x49a01ac00510ee 0x9cc01a88030706) (w 0xd600c887d10ae 0x1f92023c873107a 0x1342009c01302e6 0x24ac4b1800d084e))) (q (q (w 0x60c30d40838636 0x1ebc3bd857509f2 0xfbc1a086d90966 0x4c43a808310da) (w 0xf2426b85eb09d2 0x11c437847d06f6 0x19ac2e9816d1036 0xcd43b1887d10ae)) (q (w 0x127c37881590f6e 0x1400188770032 0x49a009c873006a 0x127c38288750322) (w 0x4c40182cf008f 0x6443e8873006a 0x5c408e881a8027 0xd624f870504c6)))) (q (q (q (w 0x21f443a819112ad 0xd4401849f0e0a 0x4c15681751292 0x215c00288770032) (w 0x5d44a48035059e 0x215c43b80190026 0x15da009c005055a 0x1044c54019879a)) (q (w 0x20e0b682ad0a3e 0x12e402780bb0255 0x1b540ef8229055e 0x32f43d587af0d96) (w 0x200c04182d705b6 0x191c335814f02da 0x17dc43b849f0e0a 0x274c1398005020e))) (q (q (w 0x32f2027c013071a 0x10c14789590f56 0x83c084886d031a 0x67406e80b90bba) (w 0x19ac131851f031e 0x127c382864700a6 0x1443b829b0382 0xe344e982730bee)) (q (w 0x1b52029c0130006 0x6e465e87af0376 0x13c40d8053052a 0x21dc0338875020e) (w 0x1aec323866b000a 0x274c13987bd093e 0x2f6442b8013071a 0x13e00986330026)))))))) (q (q (q (q (q (q (q (w 0x41c0f181990029 0x7043de887710ea 0x1400ac38d0536 0x2f6402788570cd6) (w 0x4e00986330026 0x147c0c780dd041d 0x2bca027c00504c6 0x19a029c3430426)) (q (w 0x9cc041c87d1072 0x2b6002801310ae 0x65405c8043144d 0x98c28f886d033a) (w 0x21dc43f8489009e 0x1ab2027c0050026 0xab40d980d30176 0xf0c24340b984e6))) (q (q (w 0x67405c866f068e 0x1b44358877b1986 0x13c0dc82e3030a 0x21fc30a84890bee) (w 0x21cc0338875020e 0x1aec38285d310ee 0xa6c0e087bd093e 0xe344e982730c8e)) (q (w 0xc00980ad10ae 0x19b4623404f800a 0x19c08380150542 0x9cc14d81c110ee) (w 0x14027801590ae 0x18d40aa886e809f 0x21fc13980830302 0x1f1c027885710ee)))) (q (q (q (w 0x1d5424f86bb02b2 0x13e0028013066a 0x5602780050029 0x3f4105404f97b2) (w 0x21fc20d8871091a 0x20f4108886c80cf 0x1f1c00a8067018a 0x1d5424f86bb02b2)) (q (w 0x1443b8857066a 0x21cc058801310fe 0x120c1114083802a 0x20f4436886f01ce) (w 0x1ac43a8015018a 0x1aec0ba880310ee 0x21fc0ac87c7093e 0x1400983350eaa))) (q (q (w 0x215c04180150162 0x6441d1820a80d7 0x1d7400a883d10de 0x127c43f870502b2) (w 0x21cc035801310ea 0x4d200ac04f10fa 0x1d400a80d1009e 0x21dc43a81e3067a)) (q (w 0x215c00280130006 0x1f2c597401580d6 0x1ae1a58526809f 0x1d6443683f50575) (w 0x21cc033837b018a 0x1aec0ac87c70eba 0x21f419a8755093e 0xb3c0e4887c80cf))))) (q (q (q (q (w 0x215c31f886f00ce 0x140098877002a 0x1e04248819e8107 0x1834629842f0d62) (w 0x151c00185d304e6 0x5643e387b7002a 0x1aec0f182690e0a 0x4c43f8857093e)) (q (w 0x2be2001c015059e 0xd4139894902f2 0x215c0028013055a 0x21f40018873059e) (w 0x21dc24f86bb002a 0x543198083000a 0x151406d81ca8007 0x1a1c00685c1034e))) (q (q (w 0x15640ad815d025a 0x2a240344005864e 0x21a009c873018a 0xf9c45183950226) (w 0x142ef8a890112 0xb9c163864310de 0xc9c08d855909c2 0x16001884106da)) (q (w 0x72a00ac0031081 0x69c2618285052e 0x15640b7812d001a 0x2242924035864e) (w 0xc9c01a80d71512 0x5f42b3801506da 0x153a002c4e1000a 0x212c24b856900d6)))) (q (q (q (w 0x1ef4001884f10a6 0x153a01ac005071a 0x22c417f88e31236 0xd41268089116a) (w 0x141c687bd0ab2 0xc4dc8840800b 0x190400a4005800a 0x52002c005006b)) (q (w 0x1600280838c6e 0x24ac4f481290019 0x21bc03783e6810f 0x21c2ac88710c86) (w 0xc9c08d80050062 0xcd43aa801506da 0x52037c0151372 0x1ac1bf40ad8c86))) (q (q (w 0xf6c3b9832701ba 0x140ba80ad10de 0xcd449e824d010e 0x26e403780150c6e) (w 0x1600a8641002a 0xe542c985a7032d 0x12035c3e707d2 0xb44039406f868a)) (q (w 0x11541de85230096 0x1bc126808707ce 0x12e2ac8015000a 0x1dcc006812d0025) (w 0x74c00a836d064e 0x541b683270ee6 0xd8a009c0150c86 0xf9c29383ab0c86)))))) (q (q (q (q (q (w 0xc9c2ef80130062 0x12c2ac801506da 0x1564002804b026a 0x5432080150c6e) (w 0x22c0b78a88800b 0xd9c64b401381fe 0xf9c207800d072a 0x21c4321886f11a6)) (q (w 0x12e00284e10aca 0x1c00486430129 0x1c9c20585f480df 0x64c357861104da) (w 0xfec20081e103b6 0x1f9405a819b045e 0x24c4a98055044e 0x21c4037804b00ea))) (q (q (w 0x215c43c887510fa 0x1d54270856507b2 0x274c24f86f1066a 0x26e40028015071a) (w 0x24640e8404b802a 0x21f408381e307be 0x12c42b887710ea 0x256002838d0f7a)) (q (w 0x24c11381cd045d 0x1bc4025809500ea 0x544dc8005093e 0x21fc2b281ea8097) (w 0x215c4dc80cf09c2 0x1d5403488730096 0x1aec0ac87c7066a 0x25600a8005093e)))) (q (q (q (w 0x70403581071371 0x26e2035c8770536 0x24c36b83a10462 0x21dc0e6806b00ea) (w 0x21d424f86f1012a 0x54025800510ae 0x1601a801500de 0x12e1ec81bf0585)) (q (w 0xaa002c0830009 0x14607406b8bd6 0x145f9409590e6 0x3204ac09502ee) (w 0x25443c40318062 0x21cc0358870812b 0x1ffc246838880d7 0xc42488531292))) (q (q (w 0x161400840ad812a 0x504186882301ae 0x340b7816b0236 0x1384002857f13d2) (w 0x2b40d3846b03b2 0x964048824502e6 0x16bc6434011812a 0x25412282c5040e)) (q (w 0x27a40f889da8163 0x69c2ae896308f2 0x24412c80b1048a 0x149205ac09508d6) (w 0x5bc06b80b500d2 0x2b40d380110162 0x2440b98259048a 0x15c2008c09508d6))))) (q (q (q (q (w 0x5aa001c0050006 0x27a4084818d0476 0x29440fe8b37046e 0xb142dd830d126e) (w 0x21ca048c095000a 0x140ac875d035a 0x2b6321816d10de 0xd7c44740b18006)) (q (w 0x3740b5809d00c2 0xac4099814f060a 0x190c437880710e6 0x2d60588003000a) (w 0x143ae80d910e5 0x2c405a81590173 0x4400184e10122 0x27410380728123))) (q (q (w 0xb140d28007034e 0x2440088003012a 0x1fc40338be48163 0xc321886f000a) (w 0x4404880b110e6 0x18a43ac83468007 0x138404a821702de 0x21cc056801190fa)) (q (w 0x542708095042e 0xb5427240678006 0x5ac01382d30c86 0x18450b80ff04ce) (w 0x13442028c7d10fa 0x13b42c3813309ae 0x274c439801100ce 0x85c19a838d0ec6)))) (q (q (q (w 0x5400284e1012a 0x9dc22c40118006 0x7c02183c509d2 0x206c43b85b907de) (w 0x215c4368803020e 0x46c002839314e2 0x3c07f816f0116 0x3e0b9887d00c2)) (q (w 0x21dc36b81b705f9 0x215c43a8cf7039a 0x127c3788005012a 0x3e00a8873001e) (w 0x3a00fc6430881 0x1a2007c0030022 0x2e2008c0150026 0x138404a8217053a))) (q (q (w 0x56400a864310de 0x4400283350ec6 0x1403e401390e6 0x190c43980110026) (w 0xd40018015001e 0x8741d286fa8007 0x18a007c095000a 0x15b43da83e50242)) (q (w 0x12f426c84f105c2 0x35c306804d06ae 0x1014204800f10fe 0x120c111844901ca) (w 0xd4321887510de 0x5d4401800510da 0x24f424f86bb0f6e 0x12d40b8881b066a))))))) (q (q (q (q (q (q (w 0x21f442b852d0f8e 0xa007c003002a 0x190c0e3400382e2 0x15c338887f061a) (w 0x1442b88711036 0x5400184e1012a 0x190400781590f8e 0x200a001c87d002a)) (q (w 0x2032002c8710f46 0x3e402880900da 0x4619a893d0699 0x544dc80830005) (w 0x7c42bd818c8007 0x5617b80028027 0x3201ac4c904ad 0xec41f585210142))) (q (q (w 0x26e400181fb0136 0xc1d8841909c2 0xc01a85b68087 0x2e140668114806b) (w 0x279201ac003006a 0x1bd418a852f023e 0x9ec001404d8006 0x18613f800280af)) (q (w 0xa031c2810005 0x7dc00140678652 0x20e0ff800280db 0xa048c1fb0005) (w 0x52c00140958936 0x2c60a48002815b 0xa05ac1470005 0xc2c00140b98286)))) (q (q (q (w 0x34609880028177 0xa069c13f0005 0xc4c00140d7861e 0x37e188800281b7) (w 0xa072c32f0005 0x7bc00140fd862a 0x4560fc80028227 0xa08ec2830005)) (q (w 0xcb4001412183ea 0x4ae19580028253 0xa096c3090005 0x1c940014131931e) (w 0x4fe28880028267 0xa0a0cafd0005 0x12040014143930a 0x5262978002828f))) (q (q (w 0x251a0a5c5310005 0x2ff40014015802a 0x54629d8002829f 0xa0a9c53d0005) (w 0x2af400141558676 0x576508800282b7 0xa0b7c4c70005 0xdc400141798a7e)) (q (w 0x6064da800282fb 0xa0c1c9810005 0x152c001418598aa 0x6462ad8002830f) (w 0xa0c9c59b0005 0x13cc0014195864a 0x66e2c18002832f 0xa0cecb990005))))) (q (q (q (q (w 0x338c001419f8b1a 0x6de2c780028367 0xa0dcc5910005 0x16d400141bb8b32) (w 0x72e2cf80028393 0xa0e6c6750005 0x28dc00141d18ae6 0x1ee03d800283a7)) (q (w 0xa0edc3d50005 0x4f400141df9192 0x7861a88002827b 0xa0e1c1c30005) (w 0x90400141e385d6 0x7ae13e800283cf 0xa0bdc17b0005 0x90c00140b38166))) (q (q (w 0x7c6287800283df 0xa0fac4290005 0xbcc00141f78732 0x7ee151800283f3) (w 0xa0fec5b70005 0xdc00141ff873e 0x81e1748002806f 0xa101c2030005)) (q (w 0x16c001420b954a 0x26e04d800280b7 0xa106c3c10005 0xa3400141ed83da) (w 0x8461308002841f 0xa10ac3f10005 0x99400142178dea 0x88e5368002843b)))) (q (q (q (w 0xa09cc1390005 0x45c00142298bb6 0x60008002822f 0xa03cc0790005) (w 0x28c00142318602 0x6c60d880028147 0xa11dc79d0005 0xa24001410d821a)) (q (w 0x554285818c8007 0x25421380368483 0x14540ea40958452 0x5e00b82d28487) (w 0xeec0848cbb09a5 0x24403383a5031a 0x96460c4247822a 0x1654138424d90e6))) (q (q (w 0x45c10b85b3031a 0x2dcc1e8851c849f 0x4242c08cbb0bc6 0x2f6431a8185031a) (w 0x13840d840df81be 0x2440e889b903f2 0x8540d382d2830b 0x7d419b816f001a)) (q (w 0x644028817d01ae 0x4f40c280ad0162 0x1102056c0910436 0x45412383bb0306) (w 0x79c11f40b1874a 0x18dc16286430162 0x68416940b1815a 0x4740ed89db13ae)))))) (q (q (q (q (q (w 0x44c08a86430882 0x4760588637015a 0x99c17f82991175 0x21f407e823f0352) (w 0xe344e980b1023a 0x26e412680ad0c6e 0x340508240815b 0x542058c147042e)) (q (w 0x5240a8411d90a2 0x1a209ec4e1023a 0x4a40c341478486 0x420b4129831a) (w 0x156410185268293 0x5be26f802a82a3 0x53402d809d0219 0x66c04e800c830b))) (q (q (w 0xc140c3c0dd0286 0x31405a822d19f2 0x2d40c2800110de 0x5420c8c8730292) (w 0x4bc34541a1829a 0x12940c685c31992 0x18e0fa80d700c6 0x114c47f85551185)) (q (w 0xdd420e839308fa 0x208c439887110fe 0x54c0e1818f00c6 0x47429b800d013a) (w 0x34406985330342 0x2440a681850236 0x6440a4800110de 0xef41e8868880c7)))) (q (q (q (w 0x31a400084eb039e 0xfb427540d78ab2 0xd1c3aa85c90356 0x21bc4118001066a) (w 0x4b406b80d10236 0x156411e802d064e 0x26c2e385270002 0x63e439819100c6)) (q (w 0x201c06e81b508bd 0x21bc04e82ed02d6 0x6860008335127a 0x21f40d4c5eb06f5) (w 0x52443781a10272 0x63c0ac875d0322 0x1d740d441398002 0x137c62141a182b2))) (q (q (w 0x232c44788290353 0x46c06881a1115a 0x21bc19a87550272 0x18c0c781910002) (w 0x11f420d406390e6 0x4031886f10fa 0x21ca031c8730322 0x2d404380ad0112)) (q (w 0x1172043c06303ee 0xc9c06e80f5100e 0x51c4518895002a 0x5600082431372) (w 0x22607f809d02d5 0x6a440f40ad80d2 0x3d644c88931102 0x4e6441816f1039))))) (q (q (q (q (w 0x9140bf810903d9 0x21e4108808d00e6 0x1d5407a813907e6 0x69c4dc8153066a) (w 0x34c00680ff013a 0x2b408d80d10172 0x8ea046c0150002 0x4340e8809d012e)) (q (w 0x153c32483b4815b 0x14e447f840f0752 0x228c45983931372 0x3d644a88b106a6) (w 0x23445c88850376 0x18c0008087002a 0x28bc504829e802b 0x21bc1c9830514e2))) (q (q (w 0x2e6c0ec8b69006e 0x24ac0008513001a 0xe5406e80430a82 0xc9c063855907ce) (w 0x2d41938549016a 0x1a041b985d080c7 0x1ec0f084d1031a 0x72c10b84e1023e)) (q (w 0x54048818503a2 0x37c3f34087816a 0x76c23c8421002a 0x58a046c0cd016a) (w 0x11d408c803f0686 0x2340d9842b0312 0x2aa412d816d056a 0x33406084791082)))) (q (q (q (w 0x8a44f281db080a 0x5402682310226 0xcd449e80b510de 0x2f6403180870002) (w 0x11bc62e403f802a 0x2364378077060a 0x27940a1840501ba 0xfc003809d05da)) (q (w 0x2d40008063010e 0x279420282b6807f 0xbfc11881d90526 0x22cc42480b5009a) (w 0x22c4437888506a6 0x2f640008335127a 0xfc0628087002a 0x149c016823c807f))) (q (q (w 0x156404d8327021a 0x4f40c2402d8002 0xe9c08c4063805a 0x31623f837c810f) (w 0x3b603a80ed10d9 0xfc016806302d6 0x8a40fe41198002 0x46406e800f01de)) (q (w 0xcd449e886f018a 0x2f6401f802d0002 0x3140074119802a 0x5ac06e8bd9001f) (w 0x46449e809d05da 0x21bc00a802d066a 0x35a08cc03f0002 0x1374275411f8172))))))))) (q (q (q (q (q (q (q (q (w 0x21bc01588a5114e 0x2f642e381d90002 0x171c096811f1046 0x46c01f801502a2) (w 0x50e08c80b901a2 0xfc00a813d17b1 0x339415241478286 0xe60b982b50072)) (q (w 0xe40a9c3f3067d 0x5a42e6818d017a 0x4b40ac875d01a2 0xac0d788a68073) (w 0x5040ad84d70b4e 0x374079800e817b 0xe40d1818c801f 0x4e40ec8113017a))) (q (q (w 0x3c04e80d10236 0x21bc19a893d0262 0x5cc0a940398002 0x2f60ac875d0fce) (w 0x142c0bf817b0319 0x81c05e846b0a66 0x4e406980150072 0x4c404e80d10236)) (q (w 0xfc08c8143028e 0x1faa01cc00110de 0xac1fa880902e6 0x4e406280391046) (w 0x34408d803f10de 0x2f6400081430232 0x4b408f4039802a 0xb404d81510b8e)))) (q (q (q (w 0x2f4411802a817b 0xe4451800110de 0xfc01680d10236 0x12205ec01517b2) (w 0x39c074838102ae 0xe7439d875501d6 0x22cc19a82ff00ee 0x212409e840f0752)) (q (w 0x22c444283531146 0xfc01c80bd17b2 0x54323800110de 0xd2200ac0150c6e) (w 0x107c26840399696 0x28401c403f89ee 0x150441e80950f96 0xfc49580430162))) (q (q (w 0x12a40654039802a 0x129c088403f8302 0x87c2d9820f041a 0xfc02d8027047e) (w 0x7440e582170402 0x9e00a8091021a 0x14d201fc2170481 0x43c45340438472)) (q (w 0x12645488a5115e 0x1c4a02dc1b50929 0x14a04ac4cb0df2 0x28635b865f0cba) (w 0xa60e780290e39 0xa429a813b1625 0x16002887c8053 0xdc20281b500ed))))) (q (q (q (q (w 0x3e40c382bd04ce 0x2104116849f0e0a 0xe4000886f002a 0x2d40a480270a82) (w 0x10b400e8076804f 0x4b406b81350082 0x149c2e3834b0176 0xb40ba80f902a2)) (q (w 0x21bc00a85590136 0x7601381490002 0x200c43e81b500e1 0x5d419a893d10de) (w 0x54420801d0002 0x9e0ba8014803b 0x2e5a01bc1e50029 0x7440e58171006a))) (q (q (w 0x1645ec806300f6 0x7400a8a010b4a 0x54408e40358122 0x5345008035016a) (w 0x5741544035803a 0x15241c58179066e 0x74c1e384230a4e 0xc9c5ec80c702aa)) (q (w 0x540b88559005a 0x2f0c0cd402d803a 0xb401b40398002 0x179c32f8042806f) (w 0x2eec21080df046e 0x2f641278441019a 0x5400e8001022e 0xd4013803913ca)))) (q (q (q (w 0x1712013c037005a 0xe60fe803783b2 0xe4c5388037007d 0x9c016800101da) (w 0x9e00e803517b2 0x124207804100ed 0x76409680d70052 0x171c5ec81750696)) (q (w 0x54000886f0a4e 0x7401a80b50172 0x46c0e34029804e 0x9c05a8029005b) (w 0x21fa013c001006a 0x21b4438881b0076 0x9c5ec402990ee 0x42419c401d803a))) (q (q (w 0xf1c03381290842 0xbbc11b85e4804f 0x1f2c1148027026a 0x65411d864301fa) (w 0x5400e82431256 0xd6321801c804f 0xd411e8bc7050d 0x1fe400e8243022a)) (q (w 0x1440be80fc806b 0xd410d840d0bce 0x136a013c01d004e 0x14d456a86830a56) (w 0x279400a84fb09a6 0x69c0064035822a 0x26e402d887c806f 0x23fc08a89e9064e)))))) (q (q (q (q (q (w 0x400e80ad0726 0x1ca01fc0fd0077 0x8ec0cd80970596 0x74044803b007e) (w 0x90c00b80288077 0x4b44f482291372 0x46c04881130176 0x34c01b80d1016a)) (q (w 0x5e00e803b0172 0xa606980b90061 0x2d4000824307b5 0x27403940318172) (w 0x34c01b80170262 0x5e00e803b0172 0x8dc4eb80350b89 0x27a4114816b033e))) (q (q (w 0x26e40ec8113022a 0x9c1c98a710112 0x3f400e80ad002e 0x15c009823a804f) (w 0x5c00e8089004e 0xa4018802c8027 0x26e400980b50002 0x7431b801d002a)) (q (w 0xc5c054887c8027 0xf4438401581b6 0x18cc009401790fe 0x9e03c82ce803b) (w 0x36a014c0130226 0x8fa016c5590a0e 0x8340e4821f0ac2 0xa400080a3040e)))) (q (q (q (w 0x28c10380150026 0xb3c00980290002 0x62c01340158026 0x3200ac013002a) (w 0x2e400981130796 0x54013802981a6 0x10416040158026 0x18cc00a40279082)) (q (w 0x7cc05140158026 0x4ac07040318002 0x13410380db062e 0x44c43e802d0062) (w 0xa400e80010146 0x5400080130146 0x4c3208013059e 0x4e25180868003))) (q (q (w 0x21f442080a710ed 0x76407e401590ea 0xd64135401d84ce 0x43c1d9856b0582) (w 0x21fc43b85cf0332 0x77400c402990ea 0x662bc833d037a 0xb60ff85bb015d)) (q (w 0x8ba018c19907c5 0x72201ac393129e 0x1d401a4037860e 0x9241a48acf07d2) (w 0x13241e7812f0896 0x4b43448685166e 0x16ec001893703b2 0xe270800114a2))))) (q (q (q (q (w 0x21f201dc0e507fd 0xf64388873091e 0x21244bb812306f5 0xfe3dd885310de) (w 0x6da021c06702d1 0x126000892b0476 0x23ca01ec03d10fd 0x308a026c173010a)) (q (w 0x812028c001014a 0x6dc0fe828b0316 0x294633800c80af 0x6da02cc1eb0002) (w 0x1f9a02dc00100a2 0x48415940638116 0x400681fd03d6 0xc141df406797a2))) (q (q (w 0x24f4020880308fe 0x1c64208873066a 0x5cc0a7807500a9 0x21d4420819900e2) (w 0x18d4437849f0de2 0x18cc000806710f2 0x96012838680ab 0x21ba02acbd100aa)) (q (w 0x34431a806780d6 0x18dc02a811b016a 0x1ce078886c80ab 0x2c0b980a5029d) (w 0x1e603f800080ef 0x5aa00ac63f0029 0x540f58a070db6 0x154000838d0f7a)))) (q (q (q (w 0x56439887917a2 0x71440181731375 0x21f400a886f1082 0x1ac093401580aa) (w 0x5408d80b501a2 0x19040d240158002 0x18a02ac01500aa 0x5402a80ff070e)) (q (w 0x340378bd080ab 0x5402a80b901a6 0x1741cd844c802b 0x1560fe800d00ca) (w 0x7ac026863300f9 0x402a8635001a 0x1dc038886e80c7 0x18e00080630c6a))) (q (q (w 0xe4032c1eb0019 0x18fc02a829b0382 0x21b41fa8cec8073 0x5ac082816d054a) (w 0x7f4006805d009a 0xe4437806300aa 0x104182403990e6 0x18c03f880710de)) (q (w 0x156000803900ee 0xd1c05b803b0591 0x21bc4a480550206 0x18c00a807f100e) (w 0xee000803900ee 0x135c2238715087d 0xd1c08181b700b6 0x21bc005803b03c6))))))) (q (q (q (q (q (q (w 0x18c00a807f100e 0x105c000803900ee 0xee000806300fe 0x22e442481c51015) (w 0x1dc03f886f0076 0xe600080630072 0xa7c23f84630ffd 0x21bc04683050666)) (q (w 0xe343de849f0e0a 0x22c1db85e48077 0x764000803b01ba 0x18d4226859d0c66) (w 0xe400481fd002a 0xb414581b28077 0x5b42f2825f0312 0x11342ce803b02e6))) (q (q (w 0x240fe806d0002 0x5450086350072 0x8cc13a8c82805b 0x3c0b5808b00ea) (w 0xcd424f893d0de2 0x18cc31a886f005a 0x240fe81d90002 0xcf443a400f8072)) (q (w 0x1d431f8841005b 0x764000810102d6 0x63201dc00903fa 0x6c12e8a330926) (w 0x540008b37082e 0x7f4226859d00da 0x201c18240558012 0x21bc045817301ba)))) (q (q (q (w 0xc141ab820880c7 0xfc0b68949100e 0x5643b187b7035a 0x21bc0318c7d066a) (w 0xfc2a38416807f 0xe42e9803b00aa 0xc3201fc00f002a 0x40a02ac0150aae)) (q (w 0xa72031c86f100e 0x18e437806302e6 0x18c186805509c1 0xfc19a876300fe) (w 0x15c00a8001001e 0xe400480070002 0xe6321800f90e6 0x8640c682f10365))) (q (q (w 0x3ec1158223032e 0x4006823b033a 0x1d43208072807f 0x3fc226816b072a) (w 0xe40a2803f0012 0x36201cc00f002a 0x1904034403f853a 0xc3202ac00f0c6e)) (q (w 0x8d4450406394b6 0x18c01f8893113e 0x22c32183350ec6 0x174c01c805501fe) (w 0x3c00a86370b16 0x19041ae403990e6 0xfc003801e807f 0x401c81e3001e))))) (q (q (q (q (w 0x15607a88b8803f 0x190c31b8069110a 0x1e843f440698c82 0x1fc41fa87ef0fd6) (w 0x1541c689d305f2 0xe344e982f90c6e 0x22c0db82670c86 0x1904034800701fe)) (q (w 0x3c01c801f0002 0x6240ae8ab6801f 0xcdc1a181bf095a 0x5840bf83af0a36) (w 0x109421080c1138e 0xec465481830126 0x7e4c388ab0186 0x6e31f844f0035))) (q (q (w 0x21bc01cc10b082d 0x40f482c30036 0x3c032801f07b2 0x8d443f401b802a) (w 0x156439887d10e2 0x7c2c585d30c6a 0x6c00a800f00ca 0x21bc077807080d3)) (q (w 0x11dc1fc813680d7 0x103c015831908f6 0x21fc20d87e504aa 0x5ac049887310e2) (w 0x6c2c583d900d6 0x3c032801f10de 0x3c0128069002a 0x2c841c280188037)))) (q (q (q (w 0x41c2e7887f0836 0x21cc420887510ee 0x661c689d30f7a 0xf0c242824b0f69) (w 0x106c3f285791642 0x21dc08385cf10fe 0x21cc420887d10ea 0x7041c689d30f7a)) (q (w 0x2e6c0a5401f8536 0x24c026816b0057 0xac000404d8002 0x2c29181fc8057) (w 0xae00d800f0056 0x105a034c4ab0065 0x5fc1f08069024a 0xf640c98b8d03e2))) (q (q (w 0x128c0bf4069802a 0x2d5c10980530416 0xf64019865f0cba 0x3409f80690072) (w 0x134015890b02d6 0x5400783d90002 0x6c03c886f0942 0x24ac5cd81b68057)) (q (w 0x276454c40398002 0xac319804d82ce 0x3c00d801500f2 0x14c1ec80c880a7) (w 0x21bc007801b0072 0x151c026403980f2 0x5403c802b0072 0x5fa01cc00f0036)))))) (q (q (q (q (q (w 0x112c28086610026 0x4e319804f1666 0x299c28282f506f1 0x2ccc574857d0102) (w 0x74c3178013082e 0x4fc03080bf03e2 0x540008057036e 0x242c01580790036)) (q (w 0x3c01c816b0126 0x191c31980188027 0xac00a85d30002 0xe40b5801300ea) (w 0xf6408540198036 0x24c0098019003e 0xac01c816b00ea 0x3c000807910de))) (q (q (w 0x2402b40138036 0x400d8013000e 0x1c06a803f000f 0xc02a4007801e) (w 0x2d42e986350c7e 0x19c2c58015000e 0x1c05a80d10236 0x21c413c88768007)) (q (w 0xcd43aa887310da 0x2d4068811b0006 0x4c40034003800e 0x19a001c003106e) (w 0x1c05a80d10236 0x1740fe40038006 0x5dc02c400780ae 0x292007c6430006)))) (q (q (q (w 0x565dd801382ee 0xd200cc1770005 0x7642ce83a119ee 0x7c400c805101fa) (w 0xc0008065002a 0x5aa00ac00f028a 0x544f480138026 0xc000800f028a)) (q (w 0x200c6268322802b 0x21bc19a893d01ba 0x3dc18682268037 0x18cc00d401f89c2) (w 0x133a00dc001003e 0x14d426b812f1542 0x18cc270801108ea 0xc0ac82df0f8e))) (q (q (w 0x76400d887f01ba 0x5ac0fd80fd062e 0x21bc00c80a500a2 0x3c000806503d6) (w 0x18c58b400f802a 0x17c0ef816a8023 0x7bc5cb82250b46 0x440068083039a)) (q (w 0x2940b5401b8032 0x6400d800b01f6 0x3e0008015001e 0x3a00ac1c510f9) (w 0x2e5a007c00302e2 0x7242d080370b7e 0x32a200dc21701fa 0x104002401f89f6))))) (q (q (q (q (w 0x7e001801f000b 0x664018801d004d 0x12c113884110ea 0x24f4382801f0c66) (w 0x5dc0008335093e 0xaa200ec86f0006 0x105c238815d178e 0x33410e849d0366)) (q (w 0xc45583b11952 0x18cc002401f80ca 0x21d2013c335127a 0x27c2015c8410062) (w 0x9241d08cbf0b3a 0xac20b8001044e 0x9c270801b03b2 0x5dc000801d003e))) (q (q (w 0x19403c886f0006 0xf5c43e401b801e 0x200c43f804110e2 0x5c400d401d9292) (w 0x89c01a401b8006 0x1d40cb81b3019e 0x325c0b880fb03b2 0x8ec0ce800d01fa)) (q (w 0x5dc00d863711a6 0x3e0018001001e 0x1e4082800702d5 0x16a003c001001e) (w 0x3c003800b0032 0x1f41ca844c8037 0x5dc67b864100e6 0xc007801b0c86)))) (q (q (q (w 0x3ec009401f8002 0x400d801f0016 0x18cc1b740138006 0x99c00dc38d13a6) (w 0x4fc1e3800b0296 0x21bc19a893d000a 0xc000813f078e 0x1603c8007001e)) (q (w 0x18cc04a802910f1 0x1ef424f87050002 0x7e4208003071a 0x7c00d8267036d) (w 0x21bc00580010082 0x3c00280070026 0x54401400580f2 0x21bc00280079082))) (q (q (w 0x246c1bf400580f2 0x34485809901ba 0x21bc19a893d0092 0x4c00286430c6e) (w 0x4cc64b400b801e 0x3c00980050016 0x1ca005c03b000b 0x33dc016400d99ee)) (q (w 0x5dc000800f9082 0x7f40ec80030c66 0x1401280050012 0x56003886e8027) (w 0x21c2005c0130016 0x345a78395089a 0x1904241893d1826 0x21b4437887d066a)))))))) (q (q (q (q (q (w 0x5dc00486431006 0x2c31b80ff070e 0x160008003000a 0x1600281750005) (w 0x76400740098262 0x18dc31984e116fe 0x1405a80b90002 0x15e40af400b8032)) (q (w 0x89c420800719ee 0x150c09685a2800f 0x16ec01083b914ea 0x2e40008007011e) (w 0x2c00c8005016a 0x1405a80110006 0x7409340078032 0x5c40d400d816a))) (q (q (w 0x3e43783350eaa 0x2c003800d0c86 0x2d4068811b0002 0x1fc0e34007800a) (w 0x400380b50236 0x1e0018175000a 0x142431281410441 0x594218813106c2)) (q (w 0x344319863504de 0xc00280b501a6 0x1fc00a400b800e 0x2c098806f001b) (w 0x2e00380050002 0xbc331865f03ad 0xfa429a818d0046 0x31a44a58ab90166)))) (q (q (q (w 0x59405c804301c6 0xc00381770262 0x400280b50016 0xc05080328017) (w 0x2e005800707b2 0x2e005800d0001 0x1c005806f0011 0x46c31a800e8017)) (q (w 0x2c00280b501a2 0xdac0ea8416800b 0x2404f831b07d2 0xc0ba8007000a) (w 0x2002cbd90007 0xb3c43e8841008e 0x26e440180050006 0xc16740058006))) (q (q (w 0x260018044800f 0x24ac0dc80f3070d 0x140018001016a 0x360b980048017) (w 0x26ea007c16d0009 0x145c1b24011801a 0x560068a948027 0x16ec00983dd0001)) (q (w 0x2f64007800d075e 0x4400a8003000e 0x21cc0d0887c8027 0x20f443780130016) (w 0x54001800f17b2 0x10ec3de80aa801f 0x11841c683750c92 0x21f443f88710332))))) (q (q (w 0x21cc43a87e50012 0x342e980011082 0x2f642c5800f002a 0x600380110006) (w 0x2c007803d12ad 0xc00a8bd90002 0xc4dc800502ea 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1862 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  intro h32 h40 h55 h59 h61 h79 h80 h95 h96 h111 h123 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u97 := (R (R Z4066 u32 32) u96 96)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have good : Claims4 f s2568064 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3924,(R u1 Z8 1),(R u1 Z8 1)⟩,(R Z1070 u81 81),(R u40 Z2030 40),(R u123 Z2952 123)⟩,⟨⟨Z319,Z4103,Z319,Z319⟩,Z1268,Z2232,Z3223⟩,⟨(R u79 Z556 79),(R Z1472 u61 61),Z2362,Z3577⟩,⟨(R u18 Z890 18),(R u40 (R u34 Z1810 34) 40),Z2691,Z3800⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3951,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1114 82),Z2097,Z2997⟩,⟨⟨Z345,Z4123,Z345,Z345⟩,(R u82 Z1325 82),Z2262,(R u63 Z3272 63)⟩,⟨Z626,Z1510,(R u63 Z2390 63),Z3635⟩,⟨Z948,Z1868,(R (R Z2748 u119 119) u125 125),Z3833⟩⟩,⟨⟨⟨(R Z191 u66 66),(R (R Z4035 u32 32) u96 96),(R Z191 u66 66),(R Z191 u66 66)⟩,(R Z1178 u119 119),(R u98 Z2148 98),(R u127 (R u123 Z3062 123) 127)⟩,⟨⟨(R u65 Z441 65),Z4155,(R u65 Z441 65),(R u65 Z441 65)⟩,(R Z1367 u59 59),(R Z2301 u61 61),Z3392⟩,⟨(R u79 Z657 79),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3718⟩,⟨(R u18 Z986 18),Z1905,Z2787,Z3864⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4059,(R u65 Z237 65),(R u65 Z237 65)⟩,(R Z1232 u96 96),(R Z2196 u59 59),(R u123 Z3106 123)⟩,⟨Z516,Z1410,Z2336,Z3519⟩,⟨(R u80 Z713 80),Z1778,(R u123 Z2635 123),Z3760⟩,⟨Z1037,Z1997,(R (R (R Z2906 u104 104) u119 119) u128 128),Z3901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3930,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1075 u81 81),Z2067,(R Z2963 u125 125)⟩,⟨⟨Z330,Z4109,Z330,Z330⟩,(R Z1283 u81 81),Z2240,(R (R Z3227 u125 125) u128 128)⟩,⟨Z569,Z1481,Z2367,Z3589⟩,⟨(R u82 Z907 82),(R u98 Z1827 98),(R Z2697 u114 114),Z3806⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3959,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1126,(R Z2111 u97 97),(R Z3013 u114 114)⟩,⟨⟨(R u40 Z357 40),Z4129,(R u40 Z357 40),(R u40 Z357 40)⟩,(R u82 Z1332 82),Z2268,Z3320⟩,⟨Z638,Z1533,Z2435,Z3642⟩,⟨Z961,Z1880,Z2755,Z3840⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4041,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1182,(R u98 Z2158 98),Z3085⟩,⟨⟨(R u65 Z449 65),Z4159,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u123 Z1377 123),Z2311,Z3439⟩,⟨Z663,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2597,Z3724⟩,⟨(R u82 Z1000 82),(R u40 (R u34 Z1916 34) 40),Z2795,Z3874⟩⟩,⟨⟨⟨Z261,Z4063,Z261,Z261⟩,Z1236,(R u123 Z2206 123),(R Z3123 u128 128)⟩,⟨Z528,Z1428,Z2342,Z3536⟩,⟨(R u79 Z761 79),Z1789,Z2652,Z3765⟩,⟨(R Z1044 u17 17),(R (R (R Z2009 u104 104) u111 111) u119 119),Z2912,Z3907⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3936,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u18 Z1089 18),Z2077,Z2969⟩,⟨⟨(R u79 Z334 79),Z4113,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u18 Z1290 18),Z2250,(R u63 Z3236 63)⟩,⟨(R Z591 u16 16),(R (R Z1496 u95 95) u125 125),Z2371,Z3595⟩,⟨Z922,(R u98 Z1841 98),Z2719,Z3813⟩⟩,⟨⟨⟨Z139,Z4023,Z139,Z139⟩,(R Z1154 u55 55),(R Z2116 u97 97),(R u127 (R u123 Z3045 123) 127)⟩,⟨⟨(R u80 Z393 80),Z4135,(R u80 Z393 80),(R u80 Z393 80)⟩,Z1344,Z2273,Z3328⟩,⟨(R u79 Z647 79),Z1545,(R Z2458 u16 16),Z3665⟩,⟨(R Z966 u81 81),Z1892,Z2767,Z3848⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4047,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1211,Z2170,Z3091⟩,⟨⟨Z460,Z4163,Z460,Z460⟩,(R u123 Z1387 123),(R (R Z2325 u111 111) u125 125),Z3488⟩,⟨Z681,Z1754,(R (R Z2616 u55 55) u59 59),Z3737⟩,⟨(R u82 Z1010 82),(R u98 Z1937 98),(R Z2805 u114 114),Z3881⟩⟩,⟨⟨⟨(R Z298 u66 66),(R (R Z4069 u32 32) u96 96),(R Z298 u66 66),(R Z298 u66 66)⟩,Z1247,(R u123 Z2216 123),(R Z3198 u61 61)⟩,⟨Z542,Z1440,Z2349,Z3543⟩,⟨(R u80 (R u79 Z807 79) 80),(R Z1793 u97 97),Z2664,Z3787⟩,⟨Z1052,(R u40 Z2018 40),(R (R Z2933 u59 59) u61 61),Z3913⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3945,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1107 82),(R Z2089 u33 33),(R Z2989 u50 50)⟩,⟨⟨(R u79 Z341 79),Z4119,(R u79 Z341 79),(R u79 Z341 79)⟩,(R u18 Z1308 18),Z2255,(R u63 Z3266 63)⟩,⟨Z615,Z1506,Z2380,Z3613⟩,⟨Z935,Z1860,(R (R Z2726 u55 55) u61 61),Z3826⟩⟩,⟨⟨⟨Z175,Z4031,Z175,Z175⟩,Z1161,(R u34 Z2126 34),(R u127 (R u123 Z3055 123) 127)⟩,⟨⟨(R u1 Z421 1),Z4139,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1358,Z2294,Z3337⟩,⟨Z652,(R u63 Z1566 63),Z2499,Z3684⟩,⟨(R u18 Z972 18),(R Z1900 u97 97),(R Z2779 u50 50),Z3859⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4053,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1218,Z2181,(R Z3096 u59 59)⟩,⟨⟨(R Z510 u66 66),Z4167,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1398,Z2330,Z3495⟩,⟨(R u80 Z699 80),Z1766,(R u123 Z2628 123),Z3745⟩,⟨Z1023,Z1958,Z2872,Z3885⟩⟩,⟨⟨⟨Z306,(R (R Z4075 u32 32) u96 96),Z306,Z306⟩,(R Z1256 u17 17),Z2227,(R Z3202 u61 61)⟩,⟨Z547,Z1464,Z2357,Z3561⟩,⟨(R u80 Z816 80),(R Z1798 u97 97),Z2678,Z3793⟩,⟨Z1063,(R u40 Z2026 40),(R u123 Z2940 123),Z3917⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z3925 u32 32) u96 96),(R u1 Z12 1),(R u1 Z12 1)⟩,(R Z1071 u81 81),(R u40 Z2031 40),(R u123 Z2953 123)⟩,⟨⟨(R Z322 u15 15),Z4104,(R Z322 u15 15),(R Z322 u15 15)⟩,Z1273,Z2233,(R (R Z3224 u125 125) u128 128)⟩,⟨(R u79 Z557 79),(R Z1473 u61 61),Z2363,Z3578⟩,⟨(R u18 Z891 18),(R u40 (R u34 Z1811 34) 40),Z2692,Z3801⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3952,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1115 82),Z2102,Z2998⟩,⟨⟨(R u79 Z346 79),Z4124,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u82 Z1328 82),Z2265,Z3317⟩,⟨Z627,Z1519,(R u63 Z2394 63),Z3637⟩,⟨Z949,Z1872,(R (R Z2750 u119 119) u125 125),Z3835⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4038,(R Z193 u66 66),(R Z193 u66 66)⟩,(R (R Z1179 u95 95) u119 119),(R u98 Z2151 98),(R u127 (R u123 Z3063 123) 127)⟩,⟨⟨(R u65 Z443 65),Z4156,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1369,(R Z2302 u61 61),Z3427⟩,⟨(R u79 Z658 79),(R u98 Z1735 98),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3719⟩,⟨(R u82 Z997 82),(R u40 (R u34 Z1906 34) 40),Z2788,Z3866⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4060,(R u65 Z238 65),(R u65 Z238 65)⟩,(R Z1233 u96 96),(R u123 Z2199 123),(R u123 Z3107 123)⟩,⟨Z520,(R Z1420 u32 32),Z2338,Z3521⟩,⟨(R u80 (R u79 Z751 79) 80),Z1779,(R u123 Z2640 123),Z3762⟩,⟨Z1038,(R (R (R Z2005 u104 104) u111 111) u119 119),(R (R Z2907 u119 119) u128 128),Z3902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3931,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z1077 18),Z2070,Z2965⟩,⟨⟨(R u79 Z331 79),Z4110,(R u79 Z331 79),(R u79 Z331 79)⟩,(R Z1285 u81 81),Z2241,(R Z3228 u125 125)⟩,⟨Z575,Z1490,Z2368,Z3591⟩,⟨(R u82 Z910 82),(R u98 Z1828 98),Z2700,Z3808⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3960,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1129,(R Z2112 u97 97),(R Z3015 u114 114)⟩,⟨⟨(R u40 Z363 40),Z4130,(R u40 Z363 40),(R u40 Z363 40)⟩,(R u82 Z1334 82),Z2269,Z3324⟩,⟨(R Z640 u15 15),Z1534,(R u40 Z2446 40),Z3644⟩,⟨Z962,Z1881,Z2756,Z3842⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4044,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1185,(R u98 Z2160 98),Z3086⟩,⟨⟨(R u65 Z450 65),Z4160,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1381,Z2320,Z3441⟩,⟨Z664,Z1746,Z2598,Z3725⟩,⟨(R u82 Z1007 82),(R u40 (R u34 Z1917 34) 40),Z2799,Z3875⟩⟩,⟨⟨⟨Z262,Z4064,Z262,Z262⟩,Z1239,(R u123 Z2210 123),Z3177⟩,⟨Z532,Z1429,Z2343,Z3538⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z1790,Z2654,Z3774⟩,⟨(R Z1046 u17 17),(R (R Z2010 u111 111) u119 119),Z2920,Z3908⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3937,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z1094 18),Z2080,Z2971⟩,⟨⟨(R u79 Z335 79),Z4114,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u18 Z1297 18),Z2252,(R u63 Z3246 63)⟩,⟨(R u80 Z597 80),(R (R Z1497 u95 95) u125 125),Z2374,Z3596⟩,⟨Z924,(R Z1850 u104 104),(R (R Z2721 u55 55) u61 61),Z3816⟩⟩,⟨⟨⟨Z146,Z4024,Z146,Z146⟩,(R Z1155 u55 55),Z2117,(R u127 (R u123 Z3049 123) 127)⟩,⟨⟨(R Z402 u104 104),Z4136,(R Z402 u104 104),(R Z402 u104 104)⟩,Z1346,Z2274,Z3331⟩,⟨(R u79 Z648 79),Z1546,(R u80 Z2474 80),Z3670⟩,⟨(R Z967 u81 81),Z1893,Z2768,Z3849⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4048,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1212,Z2172,(R Z3092 u59 59)⟩,⟨⟨Z472,Z4164,Z472,Z472⟩,(R Z1388 u95 95),(R (R Z2326 u111 111) u125 125),Z3489⟩,⟨Z691,Z1763,(R (R Z2619 u55 55) u59 59),Z3738⟩,⟨(R u82 Z1011 82),(R u98 Z1948 98),Z2859,Z3882⟩⟩,⟨⟨⟨(R Z299 u66 66),(R (R Z4070 u32 32) u96 96),(R Z299 u66 66),(R Z299 u66 66)⟩,Z1248,(R Z2218 u111 111),(R Z3199 u61 61)⟩,⟨(R u79 Z543 79),(R Z1441 u96 96),Z2351,Z3546⟩,⟨(R u80 (R u79 Z808 79) 80),(R Z1794 u97 97),Z2665,Z3789⟩,⟨Z1053,(R u40 Z2019 40),(R (R Z2934 u59 59) u61 61),Z3914⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R (R Z3946 u32 32) u96 96),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1108 82),Z2091,(R Z2990 u50 50)⟩,⟨⟨Z342,Z4120,Z342,Z342⟩,(R u82 Z1316 82),Z2257,(R u63 Z3267 63)⟩,⟨Z618,Z1507,Z2381,Z3620⟩,⟨Z936,Z1862,Z2732,Z3827⟩⟩,⟨⟨⟨Z186,Z4032,Z186,Z186⟩,Z1167,(R u34 Z2131 34),(R u127 (R u123 Z3056 123) 127)⟩,⟨⟨(R u1 Z424 1),Z4140,(R u1 Z424 1),(R u1 Z424 1)⟩,(R Z1363 u59 59),(R Z2297 u61 61),Z3339⟩,⟨Z653,(R u63 Z1568 63),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3686⟩,⟨(R u18 Z974 18),(R Z1901 u97 97),Z2781,Z3860⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4054,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1224,(R Z2191 u59 59),(R u123 Z3099 123)⟩,⟨(R Z511 u66 66),Z1402,Z2331,Z3496⟩,⟨(R u80 Z700 80),(R Z1768 u33 33),(R u123 Z2629 123),Z3756⟩,⟨Z1025,(R u40 Z1959 40),(R u40 Z2873 40),Z3886⟩⟩,⟨⟨⟨Z307,(R (R Z4076 u32 32) u96 96),Z307,Z307⟩,Z1262,Z2228,Z3220⟩,⟨(R u79 Z550 79),(R Z1469 u61 61),Z2358,Z3572⟩,⟨(R u80 Z818 80),Z1799,Z2679,Z3794⟩,⟨Z1064,(R u40 Z2027 40),(R u123 Z2941 123),Z3918⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3928,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R Z1072 u81 81),Z2064,(R u123 Z2954 123)⟩,⟨⟨(R u79 Z328 79),Z4105,(R u79 Z328 79),(R u79 Z328 79)⟩,Z1274,Z2235,(R (R Z3225 u125 125) u128 128)⟩,⟨Z562,Z1478,Z2364,Z3579⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u34 Z1813 34),Z2693,Z3803⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3956,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1120 82),Z2103,Z3003⟩,⟨⟨Z349,Z4127,Z349,Z349⟩,(R u82 Z1329 82),Z2266,Z3318⟩,⟨Z628,Z1520,(R u63 Z2396 63),Z3639⟩,⟨Z950,(R Z1875 u33 33),(R (R Z2752 u119 119) u125 125),Z3837⟩⟩,⟨⟨⟨Z194,Z4039,Z194,Z194⟩,(R (R Z1180 u95 95) u119 119),(R u98 Z2154 98),(R u123 Z3068 123)⟩,⟨⟨(R u65 Z446 65),Z4157,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u123 Z1371 123),Z2307,Z3428⟩,⟨(R u79 Z659 79),(R u98 Z1736 98),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3721⟩,⟨(R u82 Z998 82),(R u34 Z1910 34),Z2793,Z3868⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4061,(R u65 Z239 65),(R u65 Z239 65)⟩,(R Z1234 u96 96),(R u123 Z2204 123),Z3111⟩,⟨Z521,Z1423,Z2339,Z3525⟩,⟨(R u80 (R u79 Z752 79) 80),Z1780,(R Z2643 u119 119),Z3763⟩,⟨Z1039,(R (R Z2006 u104 104) u111 111),(R (R (R Z2909 u104 104) u119 119) u128 128),(R (R Z3903 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3934,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R u18 Z1082 18),Z2074,Z2966⟩,⟨⟨Z332,Z4111,Z332,Z332⟩,(R Z1286 u81 81),Z2242,(R Z3229 u128 128)⟩,⟨(R Z588 u16 16),(R Z1494 u95 95),Z2369,Z3593⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z1839 98),Z2706,Z3809⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4019 u32 32) u96 96),(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1151 u55 55),(R Z2114 u97 97),(R Z3016 u114 114)⟩,⟨⟨(R Z374 u16 16),Z4131,(R Z374 u16 16),(R Z374 u16 16)⟩,Z1341,Z2270,Z3325⟩,⟨(R u79 Z645 79),Z1535,(R u40 Z2449 40),Z3647⟩,⟨Z963,Z1886,Z2757,Z3845⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4045,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1192,(R u98 Z2163 98),Z3087⟩,⟨⟨(R u65 Z452 65),Z4161,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u123 Z1382 123),(R (R Z2323 u111 111) u125 125),Z3452⟩,⟨Z669,Z1751,Z2604,Z3733⟩,⟨(R u82 Z1008 82),(R u34 Z1922 34),(R Z2802 u114 114),Z3876⟩⟩,⟨⟨⟨(R Z294 u66 66),(R (R Z4067 u32 32) u96 96),(R Z294 u66 66),(R Z294 u66 66)⟩,Z1242,Z2211,Z3195⟩,⟨(R Z534 u15 15),Z1430,Z2345,Z3539⟩,⟨(R u80 (R u79 Z804 79) 80),Z1791,Z2655,Z3784⟩,⟨(R Z1048 u17 17),(R u40 Z2015 40),Z2922,Z3909⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3938,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1100,Z2083,Z2972⟩,⟨⟨Z336,Z4115,Z336,Z336⟩,(R u18 Z1303 18),Z2253,(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63)⟩,⟨(R u80 Z603 80),(R (R Z1499 u95 95) u125 125),Z2375,Z3606⟩,⟨Z926,Z1852,(R (R Z2722 u55 55) u61 61),Z3817⟩⟩,⟨⟨⟨Z158,Z4025,Z158,Z158⟩,Z1156,(R u34 Z2122 34),(R u127 (R u123 Z3050 123) 127)⟩,⟨⟨Z406,Z4137,Z406,Z406⟩,Z1352,Z2276,Z3333⟩,⟨Z650,(R Z1547 u96 96),(R (R (R Z2482 u104 104) u111 111) u128 128),Z3682⟩,⟨(R Z969 u81 81),Z1894,(R Z2774 u50 50),Z3854⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4049,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1214,Z2174,(R Z3093 u59 59)⟩,⟨⟨Z489,Z4165,Z489,Z489⟩,Z1394,(R (R Z2328 u111 111) u125 125),Z3491⟩,⟨(R Z693 u16 16),Z1764,(R (R Z2620 u55 55) u59 59),Z3739⟩,⟨(R u82 Z1012 82),(R u98 Z1950 98),Z2870,Z3883⟩⟩,⟨⟨⟨Z300,(R (R Z4073 u32 32) u96 96),Z300,Z300⟩,Z1251,Z2223,(R Z3200 u61 61)⟩,⟨(R u79 Z544 79),(R Z1442 u96 96),Z2354,Z3553⟩,⟨(R u80 (R u79 Z810 79) 80),(R Z1795 u97 97),(R Z2670 u50 50),Z3791⟩,⟨Z1057,(R u40 Z2020 40),(R (R Z2935 u59 59) u61 61),Z3915⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3949,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z1109 82),Z2094,(R Z2991 u50 50)⟩,⟨⟨(R u79 Z343 79),Z4121,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u82 Z1319 82),Z2258,(R u63 Z3269 63)⟩,⟨Z624,Z1508,(R u63 Z2385 63),Z3632⟩,⟨Z937,Z1866,Z2736,Z3828⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4033,(R Z188 u66 66),(R Z188 u66 66)⟩,(R Z1176 u95 95),(R u34 Z2134 34),(R u127 (R u123 Z3057 123) 127)⟩,⟨⟨(R u65 Z437 65),Z4153,(R u65 Z437 65),(R u65 Z437 65)⟩,(R Z1364 u59 59),(R Z2299 u61 61),Z3341⟩,⟨Z654,(R u63 Z1571 63),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3697⟩,⟨(R u18 Z983 18),(R Z1903 u97 97),Z2782,Z3861⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4055,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1227,(R Z2193 u59 59),(R u123 Z3100 123)⟩,⟨Z512,Z1403,Z2332,Z3505⟩,⟨(R u80 Z701 80),(R Z1769 u33 33),Z2630,Z3758⟩,⟨Z1027,Z1969,(R Z2881 u55 55),Z3895⟩⟩,⟨⟨⟨Z310,(R (R Z4077 u32 32) u96 96),Z310,Z310⟩,Z1264,Z2229,Z3221⟩,⟨(R u79 Z551 79),(R Z1470 u61 61),Z2359,Z3574⟩,⟨(R u80 Z821 80),(R u40 (R u34 Z1800 34) 40),Z2680,Z3797⟩,⟨Z1065,(R u40 Z2028 40),(R u123 Z2942 123),Z3922⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3929,(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z1074 u81 81),Z2065,Z2958⟩,⟨⟨Z329,Z4108,Z329,Z329⟩,Z1280,Z2236,(R (R Z3226 u125 125) u128 128)⟩,⟨Z565,Z1479,Z2365,Z3582⟩,⟨(R u82 Z906 82),(R u34 Z1815 34),(R Z2696 u114 114),Z3805⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3957,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1121 82),Z2109,Z3004⟩,⟨⟨Z353,Z4128,Z353,Z353⟩,(R u82 Z1331 82),Z2267,Z3319⟩,⟨Z637,Z1532,(R u63 Z2399 63),Z3641⟩,⟨Z960,(R Z1877 u33 33),Z2753,Z3839⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4040,(R u1 Z200 1),(R u1 Z200 1)⟩,(R (R Z1181 u95 95) u119 119),(R u98 Z2157 98),Z3071⟩,⟨⟨(R u65 Z447 65),Z4158,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u123 Z1376 123),Z2309,Z3432⟩,⟨(R u79 Z660 79),(R u98 Z1739 98),Z2594,Z3722⟩,⟨(R u82 Z999 82),(R u34 Z1911 34),Z2794,Z3873⟩⟩,⟨⟨⟨Z244,Z4062,Z244,Z244⟩,Z1235,Z2205,Z3112⟩,⟨Z522,Z1424,Z2341,Z3527⟩,⟨(R u80 (R u79 Z755 79) 80),Z1781,Z2647,Z3764⟩,⟨Z1043,(R (R (R Z2008 u104 104) u111 111) u119 119),(R (R (R Z2910 u104 104) u119 119) u128 128),Z3906⟩⟩⟩,⟨⟨⟨⟨Z88,Z3935,Z88,Z88⟩,(R u18 Z1083 18),Z2076,Z2968⟩,⟨⟨Z333,Z4112,Z333,Z333⟩,Z1288,Z2249,(R u63 Z3235 63)⟩,⟨(R Z590 u16 16),(R (R Z1495 u95 95) u125 125),Z2370,Z3594⟩,⟨Z917,(R u98 Z1840 98),Z2710,Z3810⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4022,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1153 u55 55),(R Z2115 u97 97),(R Z3017 u114 114)⟩,⟨⟨(R u80 Z387 80),Z4132,(R u80 Z387 80),(R u80 Z387 80)⟩,Z1342,Z2272,Z3327⟩,⟨(R u79 Z646 79),Z1536,(R u40 Z2452 40),Z3661⟩,⟨(R Z964 u81 81),Z1887,Z2762,Z3847⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4046,(R u1 Z211 1),(R u1 Z211 1)⟩,(R Z1204 u32 32),Z2166,Z3088⟩,⟨⟨Z455,Z4162,Z455,Z455⟩,(R u123 Z1383 123),(R Z2324 u111 111),Z3458⟩,⟨Z671,Z1752,(R (R Z2615 u55 55) u59 59),Z3735⟩,⟨(R u82 Z1009 82),(R u98 Z1936 98),(R Z2804 u114 114),Z3880⟩⟩,⟨⟨⟨(R Z295 u66 66),(R (R Z4068 u32 32) u96 96),(R Z295 u66 66),(R Z295 u66 66)⟩,Z1245,(R u123 Z2212 123),Z3196⟩,⟨(R u79 Z539 79),Z1436,Z2348,Z3540⟩,⟨(R u80 (R u79 Z805 79) 80),Z1792,Z2656,Z3786⟩,⟨Z1051,(R u40 Z2016 40),Z2932,Z3912⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3939,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1103 82),(R Z2086 u33 33),Z2977⟩,⟨⟨(R u79 Z340 79),Z4118,(R u79 Z340 79),(R u79 Z340 79)⟩,(R u18 Z1306 18),Z2254,(R u63 Z3265 63)⟩,⟨(R u80 Z608 80),Z1500,Z2377,Z3608⟩,⟨Z934,Z1854,(R (R Z2724 u55 55) u61 61),Z3823⟩⟩,⟨⟨⟨Z159,Z4029,Z159,Z159⟩,Z1158,(R u34 Z2125 34),(R u127 (R u123 Z3051 123) 127)⟩,⟨⟨(R u1 Z420 1),Z4138,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1355,Z2283,Z3335⟩,⟨Z651,(R Z1552 u96 96),Z2488,Z3683⟩,⟨Z970,Z1898,(R Z2776 u50 50),Z3858⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z4050 u32 32) u96 96),(R u65 Z226 65),(R u65 Z226 65)⟩,Z1215,Z2179,(R Z3094 u59 59)⟩,⟨⟨(R Z506 u66 66),Z4166,(R Z506 u66 66),(R Z506 u66 66)⟩,Z1397,Z2329,Z3493⟩,⟨(R Z695 u16 16),Z1765,(R u123 Z2622 123),Z3741⟩,⟨Z1021,(R Z1955 u104 104),(R u40 Z2871 40),Z3884⟩⟩,⟨⟨⟨Z304,(R (R Z4074 u32 32) u96 96),Z304,Z304⟩,Z1254,Z2224,(R Z3201 u61 61)⟩,⟨(R u79 Z545 79),Z1447,Z2356,Z3560⟩,⟨(R u80 (R u79 Z812 79) 80),(R Z1796 u97 97),(R Z2673 u50 50),Z3792⟩,⟨Z1058,(R u40 Z2021 40),(R (R Z2938 u59 59) u61 61),Z3916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3950,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z1113 82),Z2096,Z2992⟩,⟨⟨(R u79 Z344 79),Z4122,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u82 Z1323 82),Z2261,(R u63 Z3270 63)⟩,⟨Z625,Z1509,(R u63 Z2388 63),Z3633⟩,⟨(R Z940 u17 17),Z1867,(R (R Z2747 u119 119) u125 125),Z3830⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4034,(R Z190 u66 66),(R Z190 u66 66)⟩,(R (R Z1177 u95 95) u119 119),(R u98 Z2145 98),(R u127 (R u123 Z3061 123) 127)⟩,⟨⟨(R u65 Z440 65),Z4154,(R u65 Z440 65),(R u65 Z440 65)⟩,(R Z1366 u59 59),(R Z2300 u61 61),Z3384⟩,⟨(R u79 Z656 79),(R (R Z1574 u15 15) u32 32),Z2525,Z3716⟩,⟨(R u18 Z985 18),(R Z1904 u97 97),Z2783,Z3863⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4056,(R u65 Z233 65),(R u65 Z233 65)⟩,(R Z1229 u96 96),(R Z2195 u59 59),(R u123 Z3105 123)⟩,⟨Z515,Z1404,Z2333,Z3517⟩,⟨(R u80 Z710 80),Z1777,(R u123 Z2634 123),Z3759⟩,⟨Z1032,(R Z1984 u55 55),Z2898,Z3896⟩⟩,⟨⟨⟨Z316,(R (R Z4078 u32 32) u96 96),Z316,Z316⟩,Z1267,Z2230,Z3222⟩,⟨(R u79 Z555 79),(R Z1471 u61 61),Z2361,Z3575⟩,⟨(R (R u80 Z829 80) u96 96),(R u34 Z1802 34),Z2690,Z3799⟩,⟨Z1069,(R u40 Z2029 40),Z2947,Z3923⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
