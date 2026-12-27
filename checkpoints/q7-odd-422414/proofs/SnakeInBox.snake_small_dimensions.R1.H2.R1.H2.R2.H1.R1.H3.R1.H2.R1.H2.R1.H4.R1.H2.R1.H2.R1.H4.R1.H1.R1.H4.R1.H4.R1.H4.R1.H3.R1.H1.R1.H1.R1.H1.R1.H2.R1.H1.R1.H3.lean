import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2568064 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 138552827412566) (lf 141838208024582) (lf 141838208024582)) (lf 132503030849681) (lf 119311441748119) (lf 2072817)) (node (lf 5570256915) (lf 1116994424494424216) (lf 123709890978005) (lf 3227973)) (node (lf 981871590655615114) (lf 1035941177416278150) (lf 127008761233574) (lf 3359091)) (node (lf 7046766631) (lf 53331750412361) (lf 1990771) (lf 136349911810076))) (node (node (node (lf 40133852274697) (lf 138553901154406) (lf 40133852274697) (lf 40133852274697)) (lf 133053390684339) (lf 66526426865689) (lf 3514795)) (node (lf 47832447049751) (lf 103366643761306) (lf 9298167940976811344028) (lf 3342675)) (node (lf 1288081174635470874) (lf 1663051) (lf 1117024664621220008) (lf 3375485)) (node (lf 58827831894059) (lf 114912858284177) (lf 66528306159701) (lf 1425454))) (node (node (lf 13624500363) (lf 9002857885867424759956) (lf 1794139) (lf 3490079)) (node (lf 48932092846103) (lf 4228341815) (lf 12986944728738600517712) (lf 3375457)) (node (lf 123155772539024) (lf 129206509461643) (lf 1941613) (lf 1179664)) (node (lf 1053944578930204810) (lf 12470404365078758055954) (lf 1135041812513849524) (lf 123157785346106))) (node (node (lf 11745353863) (lf 101167352037526) (lf 120410617757850) (lf 3277107)) (node (lf 50029859659795) (lf 47834057990151) (lf 194621209395299) (lf 3309929)) (node (lf 100617059377319) (lf 15906513101) (lf 139104396091565) (lf 123155503644696)) (node (lf 11142112670088899674150) (lf 7852499029) (lf 68727329366109) (lf 2064508)))) (node (node (node (node (lf 2617319431) (lf 131956025983066) (lf 2617319431) (lf 2617319431)) (lf 1466419) (lf 972895731106496662) (lf 1974497)) (node (lf 1237015) (lf 32439015923739) (lf 139103053766869) (lf 3211591)) (node (lf 51131384569883) (lf 7047028807) (lf 62129454243881) (lf 3506547)) (node (lf 11879653543) (lf 53331750412305) (lf 1666395641519816754) (lf 1294366))) (node (node (node (lf 900812294115631238) (lf 136355548954736) (lf 900812294115631238) (lf 900812294115631238)) (lf 4094107701) (lf 103972048106303450790821912) (lf 3326221)) (node (lf 100615582834823) (lf 33539064504349) (lf 6510338139) (lf 3473751)) (node (lf 10671595673) (lf 50033081278475) (lf 1630362445917470794) (lf 3359103)) (node (lf 10994736881380184383498) (lf 8265082710607389065360) (lf 68727597867093) (lf 113261912113206))) (node (node (lf 918828891648401546) (lf 30239992635415) (lf 12765570287955625001034) (lf 3227941)) (node (lf 14564139161) (lf 4228309023) (lf 1585320401457315920) (lf 3490145)) (node (lf 1482925) (lf 1053962173263995018) (lf 68726792478797) (lf 128652524994576)) (node (lf 7315234859) (lf 133605092925651) (lf 1693419988130267224) (lf 133053390143546))) (node (node (lf 783713206245867654) (lf 66524279136297) (lf 68725987057755) (lf 3424567)) (node (lf 85231410240267290920763402) (lf 12027736546106405347334) (lf 16242262243) (lf 3457387)) (node (lf 127005875314855) (lf 1695823) (lf 1135039063399170220) (lf 136349643374616)) (node (lf 11745452199) (lf 14832836821) (lf 1711436585662906428) (lf 126457662455886)))) (node (node (node (node (lf 1122439) (lf 128657893703776) (lf 1122439) (lf 1122439)) (lf 63225878470707) (lf 53332287348821) (lf 3195139)) (node (lf 30238650343447) (lf 11584834533905444192282) (lf 139103053766813) (lf 3359055)) (node (lf 121508719730843) (lf 5973286921) (lf 13282160193960348811304) (lf 3309941)) (node (lf 12416589993) (lf 62128917192777) (lf 134706483716275) (lf 123155906297886))) (node (node (lf 5033385995) (lf 12685058227) (lf 123709622509769) (lf 3522833)) (node (lf 118208171532423) (lf 68723570860061) (lf 6376087639) (lf 3359067)) (node (lf 15100797081) (lf 120410416455883) (lf 130307900137643) (lf 3473791)) (node (lf 102815948431499) (lf 1728595) (lf 13724936103172250435636) (lf 126456051843126))) (node (node (lf 10671497351) (lf 11437260579116744491030) (lf 121510733439179) (lf 3211559)) (node (lf 17044376608779) (lf 1679561) (lf 15101305041) (lf 3260771)) (node (lf 56628003282983) (lf 6241755211) (lf 13429734148749316948012) (lf 85772107743256)) (node (lf 12684992683) (lf 133055269994707) (lf 16712114393) (lf 1753174))) (node (node (lf 927837191354318982) (lf 11511025036863824265240) (lf 68725718605853) (lf 3359035)) (node (lf 102814874558603) (lf 127008023060679) (lf 1612345848116297798) (lf 3285391)) (node (lf 127005338427527) (lf 1504253957957607494) (lf 1657386792527921200) (lf 113260167282716)) (node (lf 62125695688749) (lf 1761367) (lf 16980484317) (lf 136353267253326)))) (node (node (node (node (lf 11208417415) (lf 128658296356966) (lf 11208417415) (lf 11208417415)) (lf 133603213615283) (lf 53332287348761) (lf 3326211)) (node (lf 30238650327059) (lf 102816351084699) (lf 139103053717661) (lf 3490127)) (node (lf 1302559) (lf 14564335817) (lf 136904835915945) (lf 3424633)) (node (lf 32438747504683) (lf 132505178595533) (lf 134156727763122) (lf 133051511095326))) (node (node (lf 1400971) (lf 12416622741) (lf 119311441666201) (lf 3359007)) (node (lf 963857191877664902) (lf 103916399599773) (lf 6376054815) (lf 3490139)) (node (lf 15100780689) (lf 120410282221707) (lf 1062978719843958954) (lf 85771570872336)) (node (lf 129204361715851) (lf 63228026216531) (lf 139104664576213) (lf 138550679928886))) (node (node (lf 13892968593) (lf 828762948696850582) (lf 990912328639266970) (lf 3309867)) (node (lf 50029725442067) (lf 1630279) (lf 1859683) (lf 3424615)) (node (lf 56628003266567) (lf 7315496973) (lf 132507057873069) (lf 1245208)) (node (lf 15906250925) (lf 6241820755) (lf 16711884985) (lf 1917034))) (node (node (lf 1812127763) (lf 136901614297257) (lf 53332555702301) (lf 3350935)) (node (lf 120407194820747) (lf 118211393151111) (lf 128108608643271) (lf 3457393)) (node (lf 1035927981128999046) (lf 1712209) (lf 16175177937) (lf 126454307012636)) (node (lf 97318524526737) (lf 12617996333166656897094) (lf 1139544861982818492) (lf 126458199326806))))) (node (node (node (node (node (lf 1138823) (lf 123159932829786) (lf 1138823) (lf 1138823)) (lf 1080961229026328720) (lf 118211661586583) (lf 2072801)) (node (lf 5570453523) (lf 1531963) (lf 123709890977997) (lf 3293509)) (node (lf 981886983952621706) (lf 1646665) (lf 1908841) (lf 3391859)) (node (lf 3825606697) (lf 62127843434569) (lf 64329148424243) (lf 138548935098396))) (node (node (node (lf 9740205152083657170950) (lf 131957099724906) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 3825639475) (lf 66526963769417) (lf 3547567)) (node (lf 84023517546404981246148614) (lf 846779546229620890) (lf 9298167940976811278492) (lf 3359063)) (node (lf 1288081174635470870) (lf 50033081294923) (lf 1925227) (lf 3391869)) (node (lf 58827026554891) (lf 132505178595473) (lf 66528306159669) (lf 123156980039726))) (node (node (lf 9887797121271134789642) (lf 1499191) (lf 51133398278171) (lf 3522847)) (node (lf 48932092846089) (lf 4228341807) (lf 12986944728738600517712) (lf 3408225)) (node (lf 160532187676712) (lf 129207314768011) (lf 68727060930667) (lf 113259361976336)) (node (lf 1417261) (lf 12470512451469814947858) (lf 1135043461982617780) (lf 126456320278586))) (node (node (lf 13892837511) (lf 100617260679318) (lf 1810525) (lf 3309875)) (node (lf 32437673615371) (lf 56630151012359) (lf 133606435250403) (lf 3342697)) (node (lf 96218610196615) (lf 14027432077) (lf 132507057627309) (lf 126454038577176)) (node (lf 1360121175547961386) (lf 14564368595) (lf 68727329366077) (lf 117661569302606)))) (node (node (node (node (lf 2617434119) (lf 136354072559706) (lf 2617434119) (lf 2617434119)) (lf 32439284441139) (lf 118761685827734) (lf 138555110064352)) (node (lf 17044108140563) (lf 11584834534455804051498) (lf 121510733455517) (lf 3342663)) (node (lf 12684861595) (lf 5973352521) (lf 66527500755017) (lf 3539315)) (node (lf 12416524455) (lf 62127843434513) (lf 1666395641519685682) (lf 113260301500446))) (node (node (node (lf 1138699) (lf 138554572243056) (lf 1138699) (lf 1138699)) (lf 7852204085) (lf 123709622509781) (lf 3375377)) (node (lf 118207768879239) (lf 68723570860085) (lf 6510338135) (lf 3490135)) (node (lf 10671595665) (lf 58829174300683) (lf 1630362445917470762) (lf 3383707)) (node (lf 102816082665643) (lf 8855446076609906966672) (lf 68727597867061) (lf 117659958689846))) (node (node (lf 10671497355) (lf 11437260579666835947558) (lf 12765570287955625000986) (lf 3260709)) (node (lf 7969822186296669536392) (lf 4228243487) (lf 1585320401323098192) (lf 3514795)) (node (lf 12081004712) (lf 1053962173398212746) (lf 68726792478765) (lf 131951059927056)) (node (lf 7315267629) (lf 133605361361107) (lf 1693419988130267192) (lf 136351925076026))) (node (node (lf 927828394321723526) (lf 66524279136281) (lf 53332555816989) (lf 3473719)) (node (lf 85232590957988797898440714) (lf 12027736550504451858438) (lf 1892455) (lf 3506539)) (node (lf 127004935774343) (lf 44535523139655) (lf 1974385) (lf 138548666662936)) (node (lf 96768768688294) (lf 16443449557) (lf 1711436585126035516) (lf 128656685744206)))) (node (node (node (node (lf 1237127) (lf 131956428636256) (lf 1237127) (lf 1237127)) (lf 11289668611578937106450) (lf 66526426882133) (lf 3227907)) (node (lf 47830836387863) (lf 103916399648939) (lf 123709890928797) (lf 3408207)) (node (lf 14832607389) (lf 14027399367) (lf 132506789404873) (lf 3252619)) (node (lf 15637815465) (lf 53331750363153) (lf 133605898215603) (lf 126454441230366))) (node (node (lf 5033517067) (lf 12148170901) (lf 136904298930391) (lf 3326231)) (node (lf 118209782210711) (lf 68723570810909) (lf 6376087631) (lf 3391835)) (node (lf 15100797073) (lf 129206509478091) (lf 129207851638955) (lf 3506559)) (node (lf 129205167038635) (lf 50033618231379) (lf 139104933028083) (lf 128655075131446))) (node (node (lf 11745239175) (lf 101717107957927) (lf 121510733439131) (lf 3309863)) (node (lf 32437673631771) (lf 1745097) (lf 1843421) (lf 3309923)) (node (lf 56628540153895) (lf 6241787981) (lf 13429788191944845393964) (lf 86871619387416)) (node (lf 11611234445) (lf 133055538430163) (lf 16712114361) (lf 1785946))) (node (node (lf 1187857) (lf 101717107974297) (lf 68725987057749) (lf 3391803)) (node (lf 120407060603019) (lf 118210990497927) (lf 1612345848116297766) (lf 3375473)) (node (lf 127005875298439) (lf 1504253957890457670) (lf 1657386792527724592) (lf 117658213859356)) (node (lf 26941189333009) (lf 48934106587159) (lf 16980484285) (lf 138552290541646)))) (node (node (node (node (lf 13355901063) (lf 131956831289446) (lf 13355901063) (lf 13355901063)) (lf 133603213631667) (lf 66526426882121) (lf 3350935)) (node (lf 47830836371475) (lf 846779546229620890) (lf 139103053652125) (lf 3539279)) (node (lf 34636696870935) (lf 15638077641) (lf 132506789159081) (lf 3449251)) (node (lf 58827026571307) (lf 114912858316945) (lf 133605831098546) (lf 136350046027806))) (node (node (lf 1663115) (lf 16443187381) (lf 136903762043033) (lf 3408159)) (node (lf 1253401) (lf 139100906021037) (lf 6375989279) (lf 3539291)) (node (lf 15100747921) (lf 129206375243915) (lf 129758144315562) (lf 86871082516496)) (node (lf 129205167022219) (lf 50033618214931) (lf 139104664576181) (lf 1523770))) (node (node (lf 11745353867) (lf 101167352135846) (lf 120960977617050) (lf 3457327)) (node (lf 32437539397643) (lf 47834058006599) (lf 63229100089443) (lf 3457383)) (node (lf 56628540137479) (lf 14832738507) (lf 139104127639757) (lf 113259898847256)) (node (lf 15906349229) (lf 7852433491) (lf 136904835801273) (lf 1966192))) (node (node (lf 3422740499) (lf 136901614297241) (lf 68725987057693) (lf 3547567)) (node (lf 120409073901723) (lf 127007486173319) (lf 127558852821190) (lf 3482023)) (node (lf 3288670247) (lf 53331750412365) (lf 16175177905) (lf 128653330300956)) (node (lf 132503030849709) (lf 12617996333166656897046) (lf 778303) (lf 128657222615126))))) (node (node (node (node (node (lf 1130630) (lf 126458467762266) (lf 1130630) (lf 1130630)) (lf 1080961229026295952) (lf 118761685926086) (lf 2040049)) (node (lf 116560313385109) (lf 33539064487963) (lf 139103322218715) (lf 3342661)) (node (lf 1286173) (lf 5436416071) (lf 66528037642343) (lf 3424627)) (node (lf 7046832169) (lf 44535523123217) (lf 63228563054643) (lf 100066161770526))) (node (node (node (lf 84122371432583) (lf 136355146301546) (lf 84122371432583) (lf 84122371432583)) (lf 4094074931) (lf 66526963769369) (lf 3383707)) (node (lf 100615985504407) (lf 102816283967642) (lf 9298154428528259072156) (lf 3408215)) (node (lf 1302683) (lf 58829174317131) (lf 59930564976683) (lf 3416479)) (node (lf 58827831861259) (lf 132505178579089) (lf 68727329415253) (lf 138550143057966))) (node (node (lf 112711552835723) (lf 31339772796951) (lf 51133398212635) (lf 3178789)) (node (lf 12416393367) (lf 4228341791) (lf 1585320401457348696) (lf 3440993)) (node (lf 1417385) (lf 981897982156300426) (lf 62129722712141) (lf 119856431841296)) (node (lf 3288703019) (lf 12470512453668838203410) (lf 2039929) (lf 128655343566906))) (node (node (lf 13892968583) (lf 1515577) (lf 53332555817045) (lf 3359031)) (node (lf 50029859659787) (lf 56630687883271) (lf 15705358563) (lf 3359083)) (node (lf 127005338443943) (lf 15906611405) (lf 1135039063399415980) (lf 128653061865496)) (node (lf 1360121175547961382) (lf 14832804051) (lf 1711436585663037532) (lf 119860592590926)))) (node (node (node (node (lf 4764917767) (lf 138553095848026) (lf 4764917767) (lf 4764917767)) (lf 63225610018867) (lf 118211594469526) (lf 3162371)) (node (lf 47830433718291) (lf 11584834534455804051482) (lf 139103053766861) (lf 3244363)) (node (lf 14832345243) (lf 7047094345) (lf 66527500754985) (lf 3178869)) (node (lf 11342766217) (lf 62128917192781) (lf 1666395090623021106) (lf 117658348077086))) (node (node (node (lf 1812045835) (lf 138554706460786) (lf 1812045835) (lf 1812045835)) (lf 7852236853) (lf 136903762043093) (lf 3408145)) (node (lf 118209782161559) (lf 33539064438813) (lf 6510338127) (lf 3539287)) (node (lf 15100797085) (lf 58829979607051) (lf 1630362445917274154) (lf 3408255)) (node (lf 96218878664843) (lf 8855446076609906933904) (lf 13724918087124272185396) (lf 119858981978166))) (node (node (lf 11745239179) (lf 11437260579666835947542) (lf 12765570287955624935450) (lf 3309861)) (node (lf 1269787) (lf 630857) (lf 15101305049) (lf 3539297)) (node (lf 1368103) (lf 1679437) (lf 68727060930637) (lf 136349106503696)) (node (lf 7315365933) (lf 133605361377491) (lf 1693419988130136120) (lf 138550948364346))) (node (node (lf 927837190414745734) (lf 66524279119897) (lf 68725718605909) (lf 3522871)) (node (lf 102815008792731) (lf 118211393167559) (lf 57731273482279) (lf 3244397)) (node (lf 100617059360903) (lf 12322848423588720623686) (lf 62129722695729) (lf 86871887822876)) (node (lf 1450033) (lf 16443482325) (lf 16980549869) (lf 131955220676686)))) (node (node (node (node (lf 1368199) (lf 136354475212896) (lf 1368199) (lf 1368199)) (lf 102816619602099) (lf 53332287348809) (lf 3260675)) (node (lf 47830433718279) (lf 103916399648923) (lf 123709890863261) (lf 3440975)) (node (lf 121508719730837) (lf 14564270279) (lf 132506789404841) (lf 3375481)) (node (lf 15637881001) (lf 62128917192721) (lf 134156727894226) (lf 128653464518686))) (node (node (lf 1155211) (lf 16443154611) (lf 123709622509721) (lf 3244315)) (node (lf 118209782145159) (lf 103916399665309) (lf 6376087583) (lf 3440987)) (node (lf 10537345169) (lf 113813212455051) (lf 129758144512202) (lf 3539327)) (node (lf 102816082649227) (lf 63227757764691) (lf 136905641320661) (lf 131953610063926))) (node (node (lf 13892722823) (lf 101717107957911) (lf 120410684874907) (lf 3326247)) (node (lf 50029859676187) (lf 1745101) (lf 15101272273) (lf 3342691)) (node (lf 30239724199943) (lf 7315529805) (lf 139104396091627) (lf 100065759117336)) (node (lf 15906218155) (lf 1744981) (lf 16712016089) (lf 1835104))) (node (node (lf 1225023082331250700) (lf 136901614297269) (lf 53332555767837) (lf 3506491)) (node (lf 120409073885339) (lf 127007083520135) (lf 1612345848116068390) (lf 3408241)) (node (lf 819750800968704134) (lf 13893198023) (lf 1657386792259289136) (lf 119857237147676)) (node (lf 62125695688745) (lf 48934106488855) (lf 16980353213) (lf 119861129461846)))) (node (node (node (node (lf 13356032135) (lf 133056342933606) (lf 13356032135) (lf 13356032135)) (lf 102266796671155) (lf 66526426882073) (lf 3449251)) (node (lf 30238650327047) (lf 103366643826858) (lf 9298167940976811344076) (lf 3162451)) (node (lf 1288081172555055126) (lf 15638143177) (lf 136904835670185) (lf 3187075)) (node (lf 58827831877675) (lf 123709085573321) (lf 2007157) (lf 138549069316126))) (node (node (lf 11476885643) (lf 12685058197) (lf 9150593986187843240136) (lf 3440927)) (node (lf 31337759301641) (lf 139100906021021) (lf 1843297) (lf 3244381)) (node (lf 123155906789520) (lf 129207314800843) (lf 1062978719843958954) (lf 100065222246416)) (node (lf 837765199746654346) (lf 63227757748243) (lf 134706483601589) (lf 113262180548666))) (node (node (lf 13892837515) (lf 101167352135830) (lf 120960977551514) (lf 3506479)) (node (lf 50031738724379) (lf 56630687899719) (lf 194620672491619) (lf 3539303)) (node (lf 10847144907794660253702) (lf 15906480331) (lf 139104127639725) (lf 117657945423896)) (node (lf 8707709976289488486540) (lf 6241853525) (lf 1121530463204868280) (lf 1982578))) (node (node (lf 5570224147) (lf 136901614182553) (lf 68725718556701) (lf 3178821)) (node (lf 120409073868939) (lf 127008023044231) (lf 127558852821158) (lf 3506545)) (node (lf 3825541159) (lf 62127843434573) (lf 16174948529) (lf 131951865233436)) (node (lf 97318524493969) (lf 12617996333166656798742) (lf 25636356158) (lf 131955757547606))))) (node (node (node (node (node (lf 1105927) (lf 128657491050586) (lf 1105927) (lf 1105927)) (lf 1080961228892078224) (lf 118761685926038) (lf 2040033)) (node (lf 116560313417877) (lf 33539064422427) (lf 123709890977949) (lf 3162439)) (node (lf 51129237069837) (lf 5973286983) (lf 62129454243913) (lf 3473779)) (node (lf 7046897705) (lf 62128917192783) (lf 1666395641519816786) (lf 102265185058846))) (node (node (node (lf 92919001391241) (lf 138554169589866) (lf 92919001391241) (lf 92919001391241)) (lf 7852171315) (lf 66526426767385) (lf 3211529)) (node (lf 118208171548823) (lf 1548349) (lf 9298167940976408625308) (lf 3424599)) (node (lf 1302679) (lf 58829979639883) (lf 58830516477995) (lf 3441021)) (node (lf 10994520702001000833034) (lf 132505178546321) (lf 68727329415221) (lf 1490998))) (node (node (lf 918820095555379338) (lf 31339772698647) (lf 50033349713947) (lf 3195173)) (node (lf 14563877015) (lf 4228309039) (lf 1585320401457348688) (lf 3473761)) (node (lf 1482921) (lf 1053955576194228362) (lf 62129722712109) (lf 123154966773776)) (node (lf 4094009387) (lf 120410953392339) (lf 66528306077785) (lf 131953878499386))) (node (node (lf 13892968607) (lf 66524279136309) (lf 53332555817037) (lf 3408183)) (node (lf 50031738740763) (lf 12027664488512367419398) (lf 16242229475) (lf 3391851)) (node (lf 100616656707719) (lf 8707854109071898132620) (lf 1135037413930401964) (lf 131951596797976)) (node (lf 1360121175480811558) (lf 16443416787) (lf 1711436585663037500) (lf 123159127523406)))) (node (node (node (node (lf 4765048839) (lf 126458870415456) (lf 4765048839) (lf 4765048839)) (lf 63225878454323) (lf 1777753) (lf 3187075)) (node (lf 17044108140551) (lf 11584834534455803985946) (lf 121510733389981) (lf 3342667)) (node (lf 121506572230805) (lf 7047159881) (lf 66528037642281) (lf 3277173)) (node (lf 15637749927) (lf 53331750395921) (lf 134706483716307) (lf 119857371365406))) (node (node (node (lf 2885902347) (lf 138555109113976) (lf 2885902347) (lf 2885902347)) (lf 12416622771) (lf 119311441764505) (lf 3490065)) (node (lf 100615985488007) (lf 68723570860077) (lf 6510338079) (lf 3211609)) (node (lf 10671562897) (lf 12175328519691929477130) (lf 1630361895557480490) (lf 3441023)) (node (lf 129204361732267) (lf 8855446076609772716176) (lf 13724936101522781667380) (lf 123157516910646))) (node (node (lf 13892722827) (lf 11437260579666835849238) (lf 12765570287405265141786) (lf 3326245)) (node (lf 17044376608787) (lf 178126521466952) (lf 15101305049) (lf 3162467)) (node (lf 30239724216359) (lf 5436448843) (lf 68727060930605) (lf 138548129792016)) (node (lf 11879686315) (lf 119861130461395) (lf 1693419987324829752) (lf 1687630))) (node (node (lf 927837191354318986) (lf 66524279021593) (lf 68725718605901) (lf 3211577)) (node (lf 120407194837147) (lf 127007486189767) (lf 57731273252903) (lf 3309933)) (node (lf 127005875364007) (lf 1504253957957607498) (lf 1657386792527921232) (lf 1277980)) (node (lf 26941189365777) (lf 14832803989) (lf 16980549853) (lf 133054732320846)))) (node (node (node (node (lf 1630343) (lf 138553498501216) (lf 1630343) (lf 1630343)) (lf 133602945179827) (lf 66526963769431) (lf 3293443)) (node (lf 47832447000599) (lf 103916399583387) (lf 139103322218653) (lf 3457359)) (node (lf 8117414155484147122316) (lf 15638012103) (lf 136904835915977) (lf 3408249)) (node (lf 1400875) (lf 123709085573325) (lf 134156727894194) (lf 131951999451166))) (node (node (lf 1269899) (lf 12685090997) (lf 136903762043081) (lf 3326235)) (node (lf 819742003801809030) (lf 139100906021045) (lf 6376054863) (lf 3473755)) (node (lf 15100780697) (lf 129207314784459) (lf 129758144512170) (lf 83572547584016)) (node (lf 129205167055019) (lf 63228026200147) (lf 136905641320629) (lf 136351656640566))) (node (node (lf 13892837521) (lf 100617327796375) (lf 120960977617098) (lf 3162411)) (node (lf 32437539397651) (lf 14228750536) (lf 1843417) (lf 3359079)) (node (lf 56628540203047) (lf 7315628109) (lf 132507057873101) (lf 102264782405656)) (node (lf 12685025453) (lf 5973385299) (lf 16712016057) (lf 1884262))) (node (node (lf 1225023082331250696) (lf 101717107875993) (lf 68725987057741) (lf 3522875)) (node (lf 102815008776331) (lf 127008023109831) (lf 1612345298024710182) (lf 3441009)) (node (lf 1035923583082487942) (lf 114363102478534) (lf 132507057856689) (lf 123155772080156)) (node (lf 62125695688721) (lf 47834326425623) (lf 139104664395965) (lf 123159664394326)))) (node (node (node (node (lf 13745036271623) (lf 136354877866086) (lf 13745036271623) (lf 13745036271623)) (lf 133053122248883) (lf 66526963769429) (lf 3482023)) (node (lf 47830836371463) (lf 103366643826842) (lf 8265136760400524181660) (lf 3277139)) (node (lf 10551960982613777399830) (lf 8560262142083443769480) (lf 1117020816129196200) (lf 3219847)) (node (lf 32438747488267) (lf 132505178595529) (lf 68727597867123) (lf 100067235512366))) (node (node (lf 13624369291) (lf 16443220149) (lf 9150593986187708924056) (lf 3473695)) (node (lf 48929945346057) (lf 1135011022027194524) (lf 53332555800657) (lf 3318163)) (node (lf 123155906756752) (lf 120410416439435) (lf 129207784521898) (lf 102264245534736)) (node (lf 1053937981860438154) (lf 63228026183699) (lf 1117027414004367540) (lf 119859250413626))) (node (node (lf 13892968587) (lf 828762948696850582) (lf 990912328639266970) (lf 3522863)) (node (lf 32437673615379) (lf 56630687948871) (lf 194621209362531) (lf 3178857)) (node (lf 10847144912192706764806) (lf 14832771277) (lf 130307900154029) (lf 119856968712216)) (node (lf 1433647) (lf 7852466261) (lf 2072701) (lf 2031736))) (node (node (lf 3422773267) (lf 1116994424628740264) (lf 105181121517887267174711324) (lf 3195205)) (node (lf 837756402579759242) (lf 963883583378350214) (lf 127558852591782) (lf 3539313)) (node (lf 2751782921) (lf 44535523155985) (lf 1085497268139327664) (lf 133051376877596)) (node (lf 132503030849705) (lf 12617996332616565440534) (lf 2072825) (lf 136353804124246))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1e8a418c3cd0809 0x1e823d1c74703ee 0x20d63a0883383ee 0x1b5a41bc31905ad) (w 0x1cac31c48398e56 0x20ee21287628c73 0x20a440984250ecd 0x20fe01c8068907b)) (q (w 0x20ee40f883b101d 0x1c62420c0cd053d 0xc6421f48438e36 0x211e27184fa908b) (w 0xb5a424c0390a75 0x1c6c362484b8872 0x1324427c719109b 0x214e25784c890a3))) (q (q (w 0x1b0242ac5050b91 0x214c09188578c72 0x216e39985fc90b3 0x217e320885d8c42) (w 0x1ca42fe48618246 0x219638a88638c4a 0x1b02433c72b0e29 0x215c42948698e56)) (q (w 0x21ae395872890a7 0x1324436c5fd0d82 0x19c6395867090df 0x1cee3cb83950e75) (w 0x50c34186bf0c99 0x21942e64871859e 0x1b6e30f86da90e7 0x62c12e487589ee)))) (q (q (q (w 0x214e429811e90ef 0x2152435c86b0e29 0x219c332487990ca 0x219e19e84568ccb) (w 0x115a43dc18f0a41 0x1cac379487d879a 0x15d4440c72910ff 0xb5a441c5050bfa)) (q (w 0xb5a1d0c39b0742 0x188c3214335866a 0x1cd407381210c87 0x1c4c37648858bfa) (w 0x154e16785530d02 0x1bf4317c6cb0c5d 0x22260ab81e0910f 0xa72445c21b04b9))) (q (q (w 0x1bec31f488d8436 0xe54264488f8cb6 0x224e16187a09123 0x1e9c44ac2c90f11) (w 0x101c05680a7112f 0x105c21287d10eb2 0x2ac2054899881e 0x10943e887591137)) (q (w 0x1fd244ec40f082e 0x48244fc4a90956 0x6840f148a181ce 0x11ac09487729147) (w 0x105c21287f50eba 0x13fa452c4c9098e 0x8ec2e148a782e2 0x16ac15585e68477))))) (q (q (q (q (w 0x7d428785708b57 0xc4c18c840a9153 0x1b5e43f86d69157 0x1564456c03b0a75) (w 0x223c09048af835e 0x21061538840911f 0x22c616480910245 0x1f52459c22f0439)) (q (w 0x12143f048b5826e 0x79245bc7d30faa 0x48c31f861f0cb6 0x22d645a87589173) (w 0x1eea45dc16f09f9 0xa7a45ec7e1057a 0x1b2c36448bf857a 0x230e37d86969183))) (q (q (w 0x197434cc6cb0d31 0x19a630e8668918b 0x12463c857098d 0x1cac35848c981e6) (w 0x188433a48cb8d82 0x233639286728ceb 0x19d435c48cf8c76 0x234607880048ceb)) (q (w 0xdda469c39d05ad 0x120c46948d585ee 0x1cbe39785fc91a7 0x117246bc33f0f9d) (w 0x212a46cc48d0662 0x187c32d484b885e 0x237602e800491b7 0x1f4246fc39705ad)))) (q (q (q (w 0x12470c7890972 0x1c6c35348e381f2 0xff4473c63d11cb 0x1a8e39586a291d3) (w 0x188c37f48eb8e2a 0xb143c448ed8aea 0x196c37d873091df 0x23c60f2865b8bfa)) (q (w 0x1a52479c6230cbd 0x5bc13148f591ca 0x23e624682d691ef 0x1ebc3d584170f6d) (w 0x23ee35186c08f57 0x190247ec7250e45 0x9ec12e48ff8c42 0x188436484c69203))) (q (q (w 0x240e33e82ce8c43 0x186e0a1861b0c9d 0xa84327c0370009 0x1a441b849058356) (w 0x242619f845c920f 0x242e14f803d0539 0xa92486c86d098d 0x6d4002490f8072)) (q (w 0x244e46e87ce9223 0x7aa48ac0f70009 0xb1c3d04917836e 0x241e31289069233) (w 0x1b0248dc1b70a75 0x16cc2cb491d920e 0x247e30181408b67 0x1a42490c4e30a6d)))))) (q (q (q (q (q (w 0x249636089238e56 0x18fa493c7250d65 0x145427f49299186 0x454043492b82ca) (w 0x115a08ac23d07de 0x5bc27f423d867e 0x1f7c28287da87df 0x1e82496c6070c12)) (q (w 0x13d2497c7890596 0x136c40849318a0a 0x21e11980869267 0x15fa119c2cb1171) (w 0x1cca45cc3990ac6 0x190632087338d96 0x15d430fc61f0df1 0x205c2388802926b))) (q (q (w 0x144c18f49378eee 0x24ee0ed853a9273 0x1cac372493d83a2 0xac40d0828e8dcb) (w 0x1c1638d8704927f 0x12380c72b0e01 0x44c15f494180c6 0x1eb40ab88049287)) (q (w 0x251e3728720928b 0x1c9a4a4c7150b9d 0x187638c85e90c3a 0xa7a38cc0b10009) (w 0x6fa393c22f046e 0x252e14f82a503a2 0x19144a6c71d0c19 0x68c4a7c1430002)))) (q (q (q (w 0x16842e649518336 0x255621285cc92a7 0x79a381c7250e05 0x53427b49578342) (w 0x183c306800092b3 0x183e05780048c1b 0x162a37ac8fd0de9 0x44c253495b8b3e)) (q (w 0x257e07d845a92bb 0x124b0c39f05ad 0x188c33b49638026 0x19de2cf85e88c47) (w 0x1c824aac26b12a9 0x11ec2f246718ce2 0xf401f853e92cb 0x65c2a0853692cf))) (q (q (w 0xe401d853e92d3 0x25b6089829e92d7 0x132e265884f0b9d 0x213e1ca81f70ae9) (w 0x1a424b7c5550a6d 0x21fe2ba869190fe 0x1ba2244c48911f1 0x1c9437346e98df6)) (q (w 0x23e61e584568dcf 0x1a724b8c6230515 0x25ce33e869d8e3a 0x132e1ca85050995) (w 0x234a4bac59f0fe5 0xcf423048d38902 0x25e603387a092ef 0x11724bdc5430bd5))))) (q (q (q (q (w 0x9ac3ef497d89a6 0x260618a830092ff 0x124c1c40d080e 0xcfc00249858076) (w 0xbb420549878f9e 0x262e1e684609313 0x1b624c6c5430ae5 0x21dc0bb46d98e36)) (q (w 0x21de241845c8e37 0xb5a4c7c03708c1 0x120c22b49918906 0x2656158876e9327) (w 0x265e00c801d0819 0xdda4ccc3e905ad 0x18c489499b85da 0x7420549138f9e))) (q (q (w 0x267e4898788933b 0x1f4c4d0c4b3096a 0x269630187e09347 0x12b44d3c4af133d) (w 0xc5420349a98faa 0x26b61ad845a9357 0x1f424d7c149040d 0x10c416b49b1881a)) (q (w 0xbe4206442b8856 0x116a4dac0051367 0x98a4dbc2d707d2 0x244c47049b98412) (w 0x135c20549bb86d2 0x26ee1ba89bb137b 0xda44dd89a70fa9 0x26ee0a28280934f)))) (q (q (q (w 0x1f4425689bd0fa9 0x269e4d387cf096e 0x269c4dfc0170009 0x12dc48949a78076) (w 0x26f4470c7d111c2 0xf9416b49bd9352 0x26f400b864e9383 0x270e2408990937b)) (q (w 0x167c4e2c6070fbd 0x1f4c4de897c938f 0x1eea4d0c9a1134e 0x10742e649a7853e) (w 0x8140a28202937b 0x8164d089a88407 0x12bc3c4805d0e31 0x8143ea84ad0f9e))) (q (q (w 0x26a626d87d89343 0x134c4d049c98fae 0xdc01d845c9343 0x268c10289631342) (w 0x268630387d4840b 0x23824d1c6e90a59 0xe7446f4205840a 0x197e476865e873b)) (q (w 0x17aa46fc71b04c5 0x19f2312c6250e42 0x23861678001129a 0x98a476c23f0b85) (w 0x86c152494d8436 0x273618a82fe9397 0x128625082d50945 0x52a251c6cb0df9))))))) (q (q (q (q (q (q (w 0xf3420349cf8316 0x123419b845c93a3 0x2756425889a93a7 0x116c4ebc3ed0b29) (w 0xcf41bb49d98796 0x26ae4d5840c93b7 0x13124eec0b50009 0x11824efc11f10ae)) (q (w 0x86c2cd49ad935a 0x18ee392863a93c3 0x13124f1c59f10e5 0x249c39649e590da) (w 0x27a62fe844913cf 0x23824f5c4a908d2 0x1652191c3230652 0xfc1a349ed89c6))) (q (q (w 0x159a4f7c45b08ae 0xa242c649f186ca 0x189435849f38a5e 0x150c29446258892) (w 0xff447d84c88d63 0x39c162811e93eb 0x18ee31d86b293ef 0x1ace1dd83b311c1)) (q (w 0x27e619380d50899 0x6b600281ad0295 0xa724fdc17102ca 0x13224fec235047e) (w 0x27fe1c4812110ae 0x280616280d3023d 0x141421288510b9d 0xb5c1e3834490a3)))) (q (q (q (w 0x281617b840c9407 0x1312503c603057d 0x282e2258a099196 0x19062fe86410241) (w 0x165a251c4a30d91 0xe442b746c98436 0x217c08f4a0d8a0e 0x1a9c42684c490bf)) (q (w 0xfec47381228d4f 0x283e1c3856e909b 0xb2405088e9023d 0x28460dd89ca91d3) (w 0x1312509c3810991 0x118c4f24a15884a 0x286627084f0942f 0x1aaa50dc0e710bd))) (q (q (w 0x1312399c5fd0e66 0x287639187250d86 0x279250fc72d0bf9 0x9dc1304a2188f6) (w 0x11a44f24a2382ce 0x1c8c392872c944b 0x1cb62f287238bfa 0x1ae2342c685059d)) (q (w 0x1cc42fe485d90ba 0x131a513c6fb0e63 0x1cae394872b0d82 0x1ca639488690981) (w 0x1cd2355c6cb0d55 0x21a62fe82910c46 0x19b2514c3410009 0x93439a866d8cf6))))) (q (q (q (q (w 0x25c1358a2b8bfa 0x101400d8406945b 0x28be1bc83768037 0x5c1bb4a3185b2) (w 0x28d600989b29467 0x101251bc2b10519 0x131a51cc01b0602 0x640bb4a3b870e)) (q (w 0x28fe12d825d147b 0x96c12e81471479 0x290646584c6947b 0x1be437d86c7098d) (w 0x16be11585ae8d8f 0x17f237cc0a1023d 0x1c7433e46fb9102 0x13c233ec2cf0d9e))) (q (q (w 0x290e26c88818a0a 0xfea522c19104c1 0x13f2523c6c511ca 0x85c2cb4a4982d2) (w 0x1a041674a4b8b6e 0x282650484488d03 0x293627e801d05fd 0x1402527c2fb0a01)) (q (w 0x287a43dc4fb10f6 0xa3c339c6730e4a 0x294611f829e8e4b 0x2182512c4a91449) (w 0x39c1484a53896a 0x264e19b89928523 0xb3a52ac0e70899 0xcdc22b46838d06)))) (q (q (q (w 0x296625a85fc94af 0x9ac52c886b0b9d 0x13642ca486b8592 0x166c11a85c294b7) (w 0x72c2a94a5d8b2a 0x154e39485fc8397 0x1ca61b78925098d 0xecc1914a5f8712)) (q (w 0x25cc16743b38776 0x247648e84c88777 0x118235cc6cb0d71 0x289c34b46cb81fa) (w 0x25ce050824c8d2f 0xd12339c6730519 0x289e29b85350082 0x1cae234872b14b1))) (q (q (w 0x112a52cc4631219 0xdc24f3c5fd13ce 0x12bc4584a6185b2 0x27de25a89f69163) (w 0x1be2511c0a91445 0x227c45246f98592 0x229625589f4913f 0x214a4fac4bb13fd)) (q (w 0x12a45054853895e 0x1cae257872a93ff 0x230bc6170001 0x184400046198c32) (w 0x184e30980008c23 0x50a000c6150001 0x191c0a146158c8a 0x191e32481428c8b)))))) (q (q (q (q (q (w 0x50a324c64b0285 0x19fc16741438c9a 0x17f639a85fc859f 0x1b3a318c67b0c61) (w 0x1c74343464b8e3a 0x195e38e86568c9b 0x1912308c71f0c21 0x1c7c16746458e3e)) (q (w 0x184e3898612859f 0x1a02323c7130c8d 0x1bc4368467b8e26 0x637880008cff) (w 0x185a324c6f10c91 0x1afc34146178d7e 0x18a633c86288d03 0x18da319c6790c65))) (q (q (w 0x19e432a46378cf2 0x186633c86188cab 0x24fa33cc4b90df1 0x230c1b946838586) (w 0x1a4a35fc7310d0f 0x37451b46cf924e 0x1bc612a88b28da3 0x27a237cc01504c5)) (q (w 0x14344384713864e 0x2104225471d8a16 0x1bec2b9471f8bd2 0x210606a86788e6b) (w 0x166a459c3e513ad 0x48249fc59707ce 0x18624ebc3731252 0x27a6091809f0136)))) (q (q (q (w 0x282e17082db11c1 0x296a51bc47113f1 0x187c2b94a5b8762 0x299642e89f894c7) (w 0x6fa34bc69706dd 0xec42cc4a678072 0x1cd62a1873494d3 0x1034535c2fd0009)) (q (w 0x29be1d8845a94db 0xbf42064a71819a 0x29d6367844894e7 0x29de38486b90895) (w 0x17a436885830895 0x29e60ea85688b07 0x29f629a8a7b8a7e 0xfea53fc0890815))) (q (q (w 0x540024a81812e 0x187630e85cc9507 0x213620e80931099 0x1bba542c7030b0d) (w 0x1bbe0e685510d02 0x12543c0fb08b9 0x2a2622a80371466 0x2a2e2a7854d10e1)) (q (w 0x15ba546c2090b11 0x33422e4a8f8a86 0x29f619e8a7c9523 0x160a549c3b1080d) (w 0x112a2c1c47101ba 0x1ad254ac0d508e2 0x5c2064a978e0a 0x2a6e096892e9533))))) (q (q (q (q (w 0x154a1e1c3bb0785 0x61c2884553870e 0x2a7e0538406953b 0x2a8624c849b05ad) (w 0x1122551c4d90b19 0x60c2e54aa58762 0x1792287c50f0aea 0xf4c2024aa78a86)) (q (w 0x154637685509553 0x1bb6178851309f5 0x2432555c2f109f5 0x138c3764aad870e) (w 0x2abe053840a8ddb 0x297244dc2fd1135 0x138c29a4ab189c6 0x16be2d785ce9567))) (q (q (w 0x16e62dc83c90b29 0x102a2d7c5af0b91 0xbc427f4ab5815a 0x2ae62dd8596956f) (w 0x2aee1a9835106d9 0xfe41fe807d0789 0x172454e85cc878b 0x2af61228212953b)) (q (w 0x11fe33d86bd08fd 0x137235ec38710dd 0xcdc29a4abf8da6 0xe1c2644ac18aae) (w 0x29ce05a8a729587 0x15bc2ba83570395 0xb6420541cb8a0a 0xd5c1a88528958b)))) (q (q (q (w 0x2b261788404958f 0x2a9a565ca1d0bd1 0xd0c22e4aa78b3e 0x16fa567c0fd159b) (w 0x21c0654ad1846a 0x140418b84fc810f 0x291e52384c495a7 0x28f62e1823b1479)) (q (w 0x289a56ac47b0989 0x2b5e2718ab306b6 0x87a56cc2fd0815 0x2b6e15282a10462) (w 0x932463c8c7023d 0x8642cb4add8412 0x3c41504adf8b76 0x12571c1bb15c3))) (q (q (w 0xc845524ae58156 0x2b9e16f83f8954b 0x2aa2574c54d0add 0x2a4a554c2d305e2) (w 0xec42c54aeb8112 0xc8422e4aed8412 0x2bc61a3845c95df 0x52a579c21b04b5)) (q (w 0x122c16b4af58576 0xd9453c4af7891e 0x2b6253cc5350a7e 0x2c42054af98162) (w 0x2bf6179840a95f7 0x13f427d801d02e9 0x984117822095ff 0x2bc0b98b0184c6)))))))) (q (q (q (q (q (q (q (w 0x2986530840a9607 0xb5a582c5570a69 0x2aaa216c437085a 0x2d456c4aab8a2e) (w 0xfa41af8836960f 0x1dc05f8122906f 0x2c2610f829c817f 0xdc2452c0931149)) (q (w 0x195c0d34b0b85be 0x1c142c34b0d8c2a 0x140c27d4b0f8e5e 0x1314465844c9623) (w 0x2b9e1dc8ae69197 0x6cc14e47338e66 0xd7422b4b138436 0x2242064b1586ca))) (q (q (w 0x2c661af82d6962f 0x2a3a58dc21b053d 0x8642cc4a8f870e 0x3ec1504b1d8b6e) (w 0x2c8649e82a0963f 0x28fa591c3cf0b29 0x138c5554a3f8436 0x160e15885829557)) (q (w 0x219a592c2f709f5 0xccc16b4b2787c6 0x2cae0ea81bc9653 0xbe4596c0130815) (w 0x163411385b0965f 0xf9c43345b18b0e 0x10645404b3187da 0x235459789849503)))) (q (q (q (w 0x2cce2518572965f 0xba259acaf708b9 0xba61fd83f9001a 0xd0459bc0390a7d) (w 0x2c9e1f48b269673 0x2c1259dc2ef06ed 0x2a2422e4b058666 0x1a22544c33d10ce)) (q (w 0xb4c24f4b3d859e 0x14340a984f2967f 0x2d06050812282a7 0x2d0e34087110b59) (w 0x13fa5a2c35b1331 0x1ae42264b478a06 0xf7c5a14b4990b6 0x3f45084b4b845a))) (q (q (w 0x16d62da8594969b 0x2d2e2f58b4b0bc9 0x25825a7c33306ed 0xe7c4cd49618732) (w 0xb4416a843c9337 0x27061ad89c0887b 0x1c42109c6610425 0x105c26446618d02)) (q (w 0x6960d2852e8e23 0x72a5a8c3e307a5 0xc7443d4b538846 0x128c2ba4b5589f6) (w 0xfea5abc3951122 0x212c5574b598772 0x2d6e1dc83f8955f 0x173a5aec675051d))))) (q (q (q (q (w 0x2a14352486590ca 0xe545998890950b 0x2d8623d8aca96bf 0x21ea5b1c0dd0895) (w 0x5242b44b6589c6 0x122f6c5ed0b86 0x11ec33b4b678032 0x2dae17c840a96d3)) (q (w 0x15042a1853b0f65 0x2dbe21a840a96db 0x24725b8c1b70f65 0x101c206840f05b2) (w 0x6dc1524b73895a 0x2dde271853e96eb 0x2db25bcc2b10bd5 0x1e7e3cf854316e2))) (q (q (w 0x27925b6c1bb0549 0x38c30c4b71884a 0x39430b4b7b81be 0x124c16b4b7d81c2) (w 0x8c41524b7f892a 0x167c2c34b818542 0x2e1607a82a09707 0x16525c3c46b13fd)) (q (w 0xa821f5c3eb07c6 0x138c1f54b89857a 0x26461f489909717 0x25225c6c16509f9) (w 0xd741a249498d46 0xdba5c7c53f0a6e 0x19842d74b91924a 0x19860c781788b5f)))) (q (q (q (w 0x29ee55984e314f5 0x16de10c85b70b2d 0x7aa52dca5b0d61 0x12d40904b9382ca) (w 0xbbc16b4b9581aa 0x122422d4b9791b2 0x20dc01b84589733 0x125cdc33f06ee)) (q (w 0x17725cec05f00ca 0x2d9c2054b9f8b3a 0x2e8e47981e29743 0x26da32fc65f03c9) (w 0x101c18a89b7935a 0x8c415f4ba5881a 0x102a5d4c1d7174f 0xf9458c4bab96a2))) (q (q (w 0x87258cc46108ba 0x2eb62cd8595046a 0x179a5d7c27b0281 0xf342cd4bb18a96) (w 0x165411a859a9767 0x8742cd4bb5879a 0x2b6a10ec3cd176a 0x1bd44bd4bb7836a)) (q (w 0x2ee60b782608deb 0x13ec280818f02e9 0x24d649a870682eb 0xbe44d983e30815) (w 0x2ef61b285689777 0x2cae29f8b2b0a69 0x14ba5dfc2f70a01 0xbc416b4bc18dd2)))))) (q (q (q (q (q (w 0x2f1617b81749787 0x9725e3c3b10b19 0x5dc0a3818b0442 0x5444a74bc99602) (w 0x150429d415182b2 0xb9a5e6c3211797 0x1c0c2c54b3d967a 0x78647981e0979f)) (q (w 0x102a5e8c2110495 0x26025e9c31d062e 0x26062068407002e 0x2c025eac1db0ad1) (w 0x2b125ebcbc9002a 0x5c2804ac5881e 0x8244ad4bd9802a 0x101c17889b697b7))) (q (q (w 0x65c5e549b7881a 0xf441f2845c9797 0x1bd44c64bdd8d96 0x2f7e30782608deb) (w 0x203a5f0c3e507a1 0x109430e4be382ae 0xaac145461d8b3e 0x26e25f2c2c10416)) (q (w 0x19440af49b9829a 0xd7429f46518c22 0xe2c2ba435d8a6e 0x196e32d81e697cf) (w 0x23c248cc9190f4d 0x28943e948f182ae 0x2f8e5f187ae97d3 0xe1c5c8cb910991)))) (q (q (q (w 0x2fb605083fa97d7 0x14da43bc33710ed 0xe1c1b74bef8ab2 0x2fce1c387ce97e3) (w 0xd7429b8bd50541 0x25c64b885fc97ab 0x1132483c2df120d 0x29062fd846b1482)) (q (w 0x69c5fac6170cb1 0x2fe6460870897ef 0x2a0e0f580371505 0xa825fdc0f70541) (w 0xf941e94bfd9506 0xaec482445388a6 0x30060d5814a97ff 0x7642c485371351))) (q (q (w 0x1c543808a8309ce 0xa8427585050b96 0x86c3ee814b0412 0x24d24d4cc01053a) (w 0x13fc1c585890a06 0x5c3a087cf09b2 0x7b40fc806517b2 0x1f5c5418bff126b)) (q (w 0x9ec3ef82651352 0x52c12982090542 0x300414e821b0fba 0x1eec497827304ee) (w 0x2faa601c89711de 0x246c3ea83211132 0x1f3c274860308a6 0x7640328bd90bf2))))) (q (q (q (q (w 0x24bc2fd8a8317fe 0x1eec14e821b0542 0x132a5ffc89711de 0x118c22987d51132) (w 0x7e42fc87410c06 0x1f5c0f5892f03b2 0x52c601859d17fe 0xa74150821b04a6)) (q (w 0x300413d87df04ca 0x24bc44b827304ee 0x2a0a229c8ef0f76 0xa843ed889983f6) (w 0x1eec60082bb08a6 0x9dc0a5892f11de 0x2412229c89704e6 0x26a43eb8a83126a))) (q (q (w 0x1f742cf88990fb6 0xa84104821b04a6 0x9ec3ef8265053a 0x24bc47787bb1802) (w 0x225c13982770296 0x98a229c4530fc2 0x8ea44cc16d0152 0x1f7411dc597127e)) (q (w 0x94c54182a4926b 0x52c22981d703d6 0x9cc13b87bb1802 0x114e477892f112e) (w 0x1f52477c0610009 0x1c04098872116d2 0xa9c13182090b12 0x23ba4d4c59f014a)))) (q (q (q (w 0x2ffe48c8b6980b6 0x2902477c1b511dd 0x114a520c3270712 0x18243ea4c0397fe) (w 0x301e0528262980b 0x1f5423d8389098d 0x4bc098876f0e82 0x1c2446089130252)) (q (w 0x1f742cf84db0b12 0x1e8416187bb129a 0x302605285fb16d2 0x1dbc2c5847114ed) (w 0x3ec07687dd0fa6 0x29de06685fb129a 0x1f7c60382091811 0x1f5c2298c0304f6))) (q (q (w 0x30260b687a0980f 0x2d84605c4170fa1 0x545b48176981b 0x301e603818b08a6) (w 0xb041178237134d 0xa7a13fc7a704fe 0xb0c3dd82a503a2 0x94c0b7814b0f42)) (q (w 0x9fe0c5827f04e6 0x1e8448a82c30f75 0x1eea4d3c16f02e6 0x1e9c0b882c1122a) (w 0x1ca24d3c9a71232 0x1ca62fd8389064e 0x269c601827b04fd 0x1eea13fcc0708a6))))))) (q (q (q (q (q (q (w 0x25341e848939126 0x2da448c806d160e 0x114c230845d07ca 0x30465b487a0981f) (w 0x29841e84c138586 0xf9415289190436 0x118422e803900b6 0xc8460987bb181e)) (q (w 0x494394836f0fa6 0xe2426386c11246 0x1f5423d891306d2 0x314064876f0e82) (w 0x17ec094812f0262 0x31613f8c0708a6 0xa9213fcad305fd 0xbfe1298015122a))) (q (q (w 0x5c1d883b91361 0x3ec48a8a770fa6 0x98c104894d0fba 0x1f542058c0c8e53) (w 0x17ec00b81310192 0xa8415c876f054e 0x25343ee859f0e52 0x114c17f827b0fbe)) (q (w 0x52c06287d90366 0x1eec48c827704e6 0x26a24d8c7a10586 0x1401d853d09b2) (w 0xae40ed876f1362 0x1f742cf87290542 0x1f7c0d982ff129a 0x9ec13b87bb0296)))) (q (q (q (w 0x1e8448c82c304e6 0x31606287d908a6 0x1f4217fc4e30a01 0x114a29ec7d705be) (w 0x316062872996d2 0x2ffa4d4c4e309f9 0x31622980c5014a 0x1f6a4d8c2370539)) (q (w 0x62c0f54a778c02 0x30360a58c078322 0xec41dc8a730fa1 0x113435a87050b1a) (w 0x1364273832108d6 0x180c29b853b0faa 0x86c3e9876f0fba 0x245407d80ed0412))) (q (q (w 0xaec150829d019a 0x1eec0a581b30aba 0x2464161827304ee 0x114c2fd87290f42) (w 0x17e2607c0c50fc2 0xd2416a835b0b7e 0x1f3c1b18a328693 0x80c0ee8a41008e)) (q (w 0x1dbc1a4812f0e82 0x3dc07d80ed0fa6 0x1f6415080cd122a 0x180c3ea86010576) (w 0x1b0448387d0808f 0x22743eb84c90816 0x5c5ec80c9070e 0x11c0d880051226))))) (q (q (q (q (w 0x1f7c22980a50bf6 0x9cc13b814b04f6 0x18043ed86030faa 0x86c27480c50fc2) (w 0x11e2298b69181e 0x22743a0846b0995 0x7409787d30ede 0x245407d80ed0fae)) (q (w 0x11c131829f134e 0x180c30087d50fb6 0x1f7c22980a504ca 0x3143f082bb04f6) (w 0x11e13982770296 0xe542b9846b0d8d 0x180c3a088350faa 0x2a0c3e9876f025e))) (q (q (w 0x1f6c15080fb01da 0x15042b081d503b2 0x1f842fd82bb008e 0x9dc0a58453018a) (w 0x20e4279404784e6 0x77620587d0818b 0x1eec16187290f41 0x14da023cc03008e)) (q (w 0xe2448e42038aba 0xd8e11789b08693 0x114e1c483950fd9 0x132e234846b0f05) (w 0xa022b0ca731301 0x26922dfc1410866 0x10943a846c788e2 0x10943af47298f02)))) (q (q (q (w 0x17ec1a448399016 0x22762ff87e08693 0x224c48ec05b0009 0x26c403088929363) (w 0x1eec16087a69363 0x186c36a84de8583 0x300e193836c9483 0xd1e23089ad068d)) (q (w 0x112416c86870d6d 0x303e0b682628d0f 0x1dba609c1250541 0x30563e987d5170e) (w 0xec4205840f0866 0x3b40028997003a 0xa0406680f701f6 0x62c1298363054a))) (q (q (w 0x246405980471362 0x181c0a0418b96d2 0x11c13c814b0572 0x11a430e49979232) (w 0x1f5445e87dd0fbe 0x9940a087590fa6 0x18761538283008e 0x51430e8a9b140d)) (q (w 0x1402589970502 0xf4c1f1840b002e 0x98c4d8822f129a 0x2da448c80b3008e) (w 0xa040a28a06932f 0x98c1178a9b0c0e 0x1254dc919008e 0x2e4260bc04b00a2)))))) (q (q (q (q (q (w 0x1d043ea89130712 0x2fe42c54b918bf6 0x102c2078b909833 0xc8401d8005002e) (w 0x2a6c0a0811308ba 0x98c14a8c17132e 0x24644d880470166 0x9e40a5429596d2)) (q (w 0x50430e82b9132f 0x1b2c26b8919008e 0x103400b80050076 0x253460b8295080e) (w 0x2cc131822f1362 0x304c14acb691232 0x26fa0c5c9b10316 0x2cc206861d8072))) (q (q (w 0x74c57b8116937f 0xa040a585bf086e 0x167c60c4437808e 0x1f743f087df098a) (w 0x118c24885fb0faa 0x10fc1688049022e 0x10aa024c40f025a 0x6fc024814110ee)) (q (w 0x21421b814504f2 0xa541e98209045e 0x541f1894d04c6 0x305c30e80050816) (w 0x26fc1d880b30072 0x26c45b489190316 0x135c60a4049808e 0x98c00e840b081e)))) (q (q (q (w 0x3ec0768299000a 0xec402480cd01ee 0x2464059818b137e 0xdca024cb691362) (w 0x20320c5c5fb14ea 0xa56265877508f6 0x1ea221bc9750fdd 0x1a9c5ac44cb85be)) (q (w 0x187626d87b089af 0x15d2353c03b1315 0x248c37e83710612 0x8403b862b0c5e) (w 0xa72010c38b0bf6 0x6dc5c74309856e 0x1bf62ce8a688c57 0x24da4bac5990fb9))) (q (q (w 0x150c3ca4937852a 0x26fe2128b5e9363 0x29a6203801b016d 0x52a53ac1d50295) (w 0x2e3e0ff8a9b83f6 0x2e461a180f308b9 0x2618880090045 0x8e1d582d10759)) (q (w 0x7021d5c2d50751 0x14142b843ad8072 0xfe447a836c9827 0x23d615e8b8486db) (w 0x88e111807b1579 0x1a5e25983270d2d 0xb5a55ec3270899 0x3d422d43a7874e))))) (q (q (q (q (w 0x65418e8520970b 0x68429545db8bb6 0x3066234878e982b 0x306e18e8315108d) (w 0x15fa60ec51909f9 0x1260fc14b0a2a 0x23140f24c218686 0x30962eb82609847)) (q (w 0x309e2ab851305ad 0x30a626d88750e61 0xb0e16180dd1691 0x1d8218dc31b0a41) (w 0x20525a4c417083a 0x30ae5a487690832 0x1ffc3fb84250eb9 0xc9c413475d9856))) (q (q (w 0x101418b8a389857 0x30be01c81ea985b 0x1e22618c22104b5 0xa0c44982c516d2) (w 0x30d620b878c9867 0xa82456c1b91159 0x10c44c84c379222 0x260bf80088863)) (q (w 0x2fb20bfc4b514a9 0x12c45ac49918972 0x2d6605a8c0e94ab 0x2a524fcc4b313f1) (w 0x12ec0904a95896a 0x28de2598a3697db 0x2b9a450c4b51141 0x12e45a04ae78966)))) (q (q (q (w 0x229620c88a49683 0x1582399c4b30e65 0x12e442645618026 0xdb625b836c909b) (w 0x27a22dfc0c90b7d 0x12ec35f49e98972 0x2b0e2568ac2981f 0x1c261cc4bb1615)) (q (w 0x225a037c06f0006 0x12ac540407197fe 0xb1616288a09503 0x2d02258c4b116b5) (w 0x12b45f848a18592 0x28ee2568a3a9683 0x154a5adc4ad17d5 0x12cc3894553895a))) (q (q (w 0x241e25b89068e27 0x12ac16f838906e1 0x24fc2e1859697d7 0x2a660098a9897e3) (w 0x3fa5ffc16d1601 0xee45c340ff8006 0x30ee231845a970f 0x293642384e31499)) (q (w 0x1d3a61ec4db09e5 0x1dc261fc7f30712 0x70239cc7390712 0x7560f58c2f03aa) (w 0x102a620c23104b9 0x4c1304c438602 0x2d862fd8b60988b 0x6b2623c12d0edd))))))))) (q (q (q (q (q (q (q (q (w 0x150c29541ad842e 0x6bc0a54c498fc2 0x313601e8a829897 0x313e27e8ad30a41) (w 0x314628182d907dd 0xff2629c38706e1 0x17ec16f85051292 0x191433782709293)) (q (w 0x19162c984e684e3 0x2f7c337c16d0009 0x232e23588ca98ab 0x315e3a3838b0fcd) (w 0x15a262cc2b10ced 0x140262dc53706ba 0x181c5d7427f84fe 0x13a42c98460975f))) (q (q (w 0x317e193844e98bb 0x1f84630c6030fa9 0x3196193852e98c7 0x9722fdc5fb1195) (w 0x18043f048cb8092 0x31a623487e098cf 0x972137c26f10e1 0x86c11d4871815a)) (q (w 0x31ae24a842a8477 0x52a443c88700ed 0xf9c2e04c6d842a 0x31be2cf87b68b83) (w 0x2ff2638c5050b95 0xf342ca4c73836e 0x31de1e6801a98eb 0x31e606880cf0c31)))) (q (q (q (w 0x117263dc08f0c31 0xdc1524c7d81ea 0x32061a186ca98ff 0xa9463682b90541) (w 0x2bcc00c825c9907 0x31b412e4c858436 0x2662643c01902ce 0x2666203840d062a)) (q (w 0x2952644c38b1319 0xbf427f4c8b883a 0x3112647c4e5191b 0xadc57a4c45802a) (w 0x324610a82be95eb 0x14da649c38b0de9 0x325e62d8c9583b2 0x96a64cc32108c1))) (q (q (w 0xec461d4c9b82de 0x9840b48c6c9877 0x1c8c33b4c9d84ba 0x112c37e85e88e47) (w 0x216c43186b90e42 0x327e05a82608dfb 0x932650c2df0f15 0xd8c6064ca38422)) (q (w 0x265e13a8996981b 0x1b22652c2b7053d 0x55c3d44a5194a2 0xc9c4014ca78fd2) (w 0x2a5c2c64ca98fce 0x32b604484069957 0x8143e08b710ead 0x2f466198bd096e3))))) (q (q (q (q (w 0x32be06e80e70ed9 0xdba658c4250981 0x17f2462c1e3118a 0xf345d241e183c2) (w 0xc5c18e8830974b 0x1419f8c2c862f 0x22cc63b883109f2 0x262c18b82d7168a)) (q (w 0xc5e1e6845b135a 0x1cc24ebc4bb13ad 0x30cc3394b459866 0x14fc32282a48ce7) (w 0x191636580fd0376 0x1b22101c1b30405 0x2a62365c23b0ba6 0x8ac0a14c2d879a))) (q (q (w 0xb2c3c44cb382fa 0x32de41a87da996b 0x166265cc5431829 0x5244dd4cbb8436) (w 0x32f61c587349377 0x1a025aecb5d0899 0xe34574468188e6 0x11dc239868495d3)) (q (w 0x33061a1853e997f 0x2fc45b381bb13f9 0x1b2410d888b15e6 0x108c50949fd8476) (w 0x1a0623b86809427 0x572661c30d0b91 0x66430d415d8016 0x9a4133861a998b)))) (q (q (q (w 0x2432664c54f198f 0x1ba42954ccb88d6 0x333e23484c6999b 0x2cf2668c68b05d5) (w 0x1912669c41f0846 0xcfc5b346458686 0x335e19e8a3299ab 0x218a66cc0e30c19)) (q (w 0x59460e4cdb9866 0x15463238550983b 0x191e2a18ccd1689 0x155c66ec3330a75) (w 0x155c19b853a99bf 0x166c49f83ce99c3 0x33961c4890c99c7 0x339e2f585250899))) (q (q (w 0x1832667c395199d 0x11a44634ce9813a 0x12be2578c3301ce 0x1982463c63b13f1) (w 0x11ac5b14661802a 0x33ae108867293f3 0x1852676cc3313c9 0x30cc66542ad855a)) (q (w 0x9a40a7824a9997 0x336606f8cd899df 0x5540a78cf18c2a 0xa2c5f281e7055e) (w 0x17f431188f310d2 0x2646744cf39866 0x33d627084f299d3 0x17a2260c4230981)))))) (q (q (q (q (q (w 0x6844b84cf788d2 0x192c26e49719866 0x168c2c44cf98c2a 0x33ee369814309ba) (w 0xb3e16786af0851 0x10a60e781d90a75 0xa2a1d2c3a5074d 0x30bc4b143a78342)) (q (w 0x1632357c16f1772 0x5bc2724cfd89b6 0x29260ca8a4899ff 0x14ba680c2171571) (w 0x340e26d8a1f0dce 0x8c6118823704b5 0x982682c1611861 0xec2144d078112))) (q (q (w 0x2fa65f487e09a13 0x52a685ca250f59 0x2b82686c2b50572 0xe243f84ae1836a) (w 0x343e26284c7082e 0x14ea688cba30bf9 0x1e222afc1b30abe 0x105c3a64d1390c2)) (q (w 0x1c42687cd0f098a 0x1c4268ac7810e72 0x345423d882f187e 0xe1c3a547119a1e) (w 0x277a229c4530e86 0x146427f474381aa 0xa840ed8ba68e97 0x343e086829e93bf)))) (q (q (q (w 0xe243f24d158226 0x345e26284c908d2 0x1ee24bfc97f0eb1 0x6cc5f74d0b9a16) (w 0x33762ad8cdc9a33 0x346e35c83f30895 0x2e52594cb290a69 0x347e2fe8d1d8c86)) (q (w 0x1dea062c0c50d81 0x346c42f4d219a3e 0x1d0a68dc9e510b6 0x110c1fd474388d6) (w 0x216c4f2885f0d56 0x298e531863e9a47 0x34963a784690e89 0x1caa60ccc190f39))) (q (q (w 0x33943a04d278712 0x34a62a08a6299cb 0x1a12463c8c71729 0x346a23cc47908ea) (w 0x308c5854d1b81ce 0x248c5f54c2382ae 0x34b610486729a57 0x2382618c1691861)) (q (w 0x23fc5ca4d2f81c2 0x17a41aa86ee9a63 0xc08046ef8bca 0x52c6368ca49a67) (w 0x34d611a814a994b 0x21c267ac64b19e9 0x3a269bc273042e 0x12074c6130c6a))))) (q (q (q (q (w 0x130231ac4e502e6 0xad40a544c18702 0x1fac2a187ec9a73 0x119c23286849a77) (w 0x209c23488069a7b 0xb645888a0e9a7f 0xb5c2ad8b289623 0x117e1d8845e9653)) (q (w 0x1dba148c1a10521 0xcb42274d4188d6 0x73c0a5432d81ca 0x350e0ab8c3c839f) (w 0x1aea223c4470b19 0x34c34146bb9a3a 0x1f2c41787810f36 0x1aee35d8a368d07))) (q (q (w 0x21e056808710e1 0x24c691478185a6 0x10943f84d1d8832 0x10943e54d238eb6) (w 0x1d3421287369a8b 0x13142638d230712 0x190c31880be8e6f 0x351e0448d12817f)) (q (w 0x20ba6a4c12b0e81 0x1d5a6a5c76b084a 0x11a461f4d459a8a 0x352a6a6c4c9098a) (w 0x20026a7c73708d2 0x35326a8c76b0832 0xe1c41e4d4f9a9e 0x12f426284c71a46)))) (q (q (q (w 0x354e69d87f2907b 0x34ee3f98d3b0bd5 0x16ba6aac33d1655 0xe441a9884307c2) (w 0x2794397850510f2 0x138c4fe45af90de 0x355e009894c93fb 0x984206801d1305)) (q (w 0xfae1f58a5c9307 0x349440688391a2d 0x1ca239bc7371a9e 0x102a394cd451402) (w 0xd7c24e4d1796aa 0x353e16a843e9a4b 0x1162341c6831049 0xbdc68b445981e6))) (q (q (w 0x2aa466a88d49a2f 0x2c945aa887b0636 0x30c218dcc4f05ee 0xe1c42c487b828e) (w 0x2aa617b840a90b3 0x1b02618c50510c9 0x241e1c384c9120e 0x33560fb86fb17cd)) (q (w 0x2d5a427c505109d 0x27dc3ba4d5983ee 0x150c39647759402 0x5a40c984fc9ab7) (w 0x357e23d8aa69abb 0x78a3c0c7810601 0x34ac360488f911e 0x1bee37d884e9a57))))))) (q (q (q (q (q (q (w 0x1ce661f847b0e71 0x1ff63b384190ff9 0x1dce3a884190ee5 0x3586002817317bd) (w 0x2e923e5cb710f95 0x2cc4654b7181f2 0x32de0ef8cb69197 0xa3a146cc330519)) (q (w 0x30cc145428f9866 0x1b4661986d08517 0x2c2a451cc331145 0x12cc60144b7896e) (w 0x27e625489f89617 0x2942196c4b50659 0x12b450944b5842a 0x29462548cce9427))) (q (q (w 0x2d72601c2371881 0x12e44744b5d9866 0x23a616388f08973 0x1d0a434cc3310d1) (w 0x12ec43047438952 0x1c96619872491e3 0x160a26bc4a909ad 0x12cc35f45839866)) (q (w 0x12ee25d86408d7f 0x347a255c4ab0e21 0x30cc65144a98952 0x1c461638cee8c83) (w 0x25ca256c4ad0981 0x12cc55e44c18592 0xe9e61983a692e7 0x23c2148cc330521)))) (q (q (q (w 0xb1c61148f18596 0x12ce2598884957b 0x2f72611c38906dd 0xb4c1d54c418076) (w 0xf9416a8af08757 0x2eaa1e8c34707a2 0x3562578ca99002e 0x150c4084bab8a0a)) (q (w 0x2a1654283f89947 0x12da650cca10f25 0xec45c24ccf9186 0x22a42d58a4099df) (w 0x12da454c5431972 0x76c62d4a418716 0x245e0b0891698b7 0x84a68fc16f189d))) (q (q (w 0x105c40042138002 0x3c59e4d63902e 0x30c2e44d6589e6 0x18c442180770b96) (w 0xe2c5f386ff0dee 0x12402d8c548187 0x29fe16c8a7e8def 0x179262ac4db104d)) (q (w 0x28e223ec5a908fa 0x16a61e689930856 0xc6a682c1471a09 0x2c945df8d17031e) (w 0xac4069828c8637 0x2b2656482d69acf 0x3162549c40f1525 0x1141b34c5988e2))))) (q (q (q (q (w 0x35a62828cd4808b 0x24c21d6c3ad03d5 0x13da6b5c2d9029a 0xec416c858d1372) (w 0x25ca4dcc4070816 0x136c4dc4d6d81ba 0x35c60b08c2e9adf 0x1d026b9c387096d)) (q (w 0x1e843eb87db1756 0x6360c681769757 0x13946bac4b517e1 0x25326bbc21b1422) (w 0x117238dc21b0e36 0x2bb446f4d79942e 0x1f442cf80ad080e 0x105c20787e10fba))) (q (q (w 0x35be0568d6e95db 0x28762348a1d19ed 0x182a6bdc0f31669 0x4ac6a04d7d897a) (w 0x22405987d109ae 0x360602580049aff 0x1e025d5cbab125e 0x984094805d031a)) (q (w 0x2b42058049000a 0x105c21287d10eb2 0x6364978bab081e 0x1b2467185f708b9) (w 0xa7c15284e50082 0xaec65245f79422 0x11ac26b47818542 0x360e02f87ce9757)))) (q (q (q (w 0xaf46c2cae10009 0x3626026813c9b0f 0x361c25e891d000a 0x1d6402388709b17) (w 0x363620b84250fa2 0x1eec6be8d8b0319 0x1af43e7418d9866 0x1f4c5ee833f1b17)) (q (w 0x363e3e887dd1756 0x35e22fbc21b0bed 0x2244304d798082 0x1dbc3a187d29b23) (w 0x1f3a3a1c0f101fa 0x1d0435e8d93809e 0x10943eb85051ab2 0x365600287a10eb2))) (q (q (w 0x3f43b784a90fa5 0x29844894d9781e2 0x103c20b89230fa2 0xe544278d590de6) (w 0x1414052812f0e82 0x4d43b74d998fae 0x1d0c2fb8d8f1b37 0x1d0e04480ad000a)) (q (w 0x1d043e889071b25 0x363e3eb85051ab2 0x32a6c9c4a91b35 0x236422e884b022a) (w 0x14ec3ec40cb867e 0x9c0658d8a822b 0x35e4150878104ee 0x146c78d930fa6)))))) (q (q (q (q (q (w 0x14146ac87410e86 0x1e846cc87890fae 0x32c6cb80048197 0x32e3d08d990f12) (w 0x1bee3d086fb0e81 0x32923a1cd930fa5 0x21a3c0c7810362 0x1e0413b8027026a)) (q (w 0x365c37d8743078e 0x1f440568407000a 0x1e24065840f082e 0x36543eb87a11b32) (w 0x1d7a013c18d1afa 0x32e3a987510952 0x1e4c3bc84a91009 0xe45c481408953))) (q (q (w 0x236416b46fb8096 0x9c3ed474385da 0x1d046bf85ae804f 0x1e843eb85051ab2) (w 0x1f3c23189089713 0x1f4c48389e51213 0x177c3eb8b89120f 0x2cc3ae80b30fa2)) (q (w 0x2e260c68d7d097a 0x1d0402788590f9d 0x1e2428284251ab2 0x2e2404487d70eb2) (w 0x241a42cc18d0f42 0x1f5c3dd87891436 0x118c5234907882e 0x291e230845d0762)))) (q (q (q (w 0x29405689070fa1 0x9c0c6808910b2 0x244c6b4874090b3 0x241e02587a10fae) (w 0x1eec3c488850fa5 0x9e013818d120e 0x22164f286bd1211 0x216c3e7869918a5)) (q (w 0x102c1e382d90e86 0x103c20b87d1080e 0x35f442c8027110a 0x1f42013c005031a) (w 0x21662078417080e 0x9e3ed864f004d 0x29bc2c6490780b6 0x118c23587030fa6))) (q (q (w 0xe1c26d890d143e 0x17c4b587cf0fb2 0x8243eb876f0fba 0x6d4152821b09ce) (w 0x24260da82a1057a 0x216c47f82c50f75 0x102c6b58b009713 0x1f443ac80ad174a)) (q (w 0x22142078417084a 0x1cbc36c8b890fa6 0x1d4a442c7d70f12 0x1ca604480ad0e52) (w 0x1d4c6a289f71071 0x22125c4c089015a 0x6e466048859212 0x35f448388849213))))) (q (q (q (q (w 0x1401b8027031a 0x6366a087d2804f 0x1f3a442c49108b5 0x241e3ec87d318be) (w 0x9e3ef80270fb5 0x1ae44f28a930895 0x17dc6bb4c5390b6 0x217c0448c528bef)) (q (w 0x32962078cac98bf 0x248c3a08beb1225 0x11ac26286c10096 0xdb2656c7d30fae) (w 0x1f3c29e8389064e 0x1d043e883b900ba 0x11a43124cc18256 0x150415388bd0642))) (q (q (w 0x6ec29b8ae30a7e 0x33043ec46258506 0x105c656876f0c4a 0x1f743e987d10772) (w 0x180414a462589ce 0x1e242fb8624852b 0xb4c1f18c428c4b 0x1c6c621c98107a6)) (q (w 0x1e2402d80b300ba 0x2fbc64846258c4a 0x6ec4b782a50542 0x105c06a8b8692df) (w 0x17dc3ee87d10ede 0x186416e8d3c9923 0x27c04d84b1098a 0x1f743e8841714aa)))) (q (q (q (w 0x32b646086ab0fae 0x27c04d82dd11c1 0x20b216eca550962 0x289435582dd0c02) (w 0x2304262846708ca 0xc14470482d90b6 0x2954258809f0136 0x21bc355882d103a)) (q (w 0x2304262846708ca 0x1804400482d90b6 0x24bc6058a25105a 0x2e0a416c1190056) (w 0xee426d87e10e12 0x1f443ec8d87195a 0x9c41687d70fba 0x32444b585f70056))) (q (q (w 0x1f4c2fb84e70c4a 0x32c6b7877e8bef 0x317c207842501aa 0x1b64382829513ca) (w 0x24bc39784a91a42 0xc9c6c140cb8232 0x26e40568758852b 0x103c21286db0e0a)) (q (w 0x11342fd86b70d6a 0x136c23580d5052a 0x1f5c3ee876f0fb2 0x1dea14ac4e712de) (w 0x1d443bc877f1ade 0x317c207842501aa 0x1b643828d4113ca 0x139c4b782950e5e)))))))) (q (q (q (q (q (q (q (w 0x1894013896f0196 0x319a065c4e70bee 0x4644978295944a 0x1d642ef8aec8953) (w 0x1c14254842518ce 0x464013892f0e5e 0x2a3414d44a98c4a 0x287436082a70e02)) (q (w 0x21d214dc469098a 0x98438382d9029a 0x11c05685890816 0x10946c687590412) (w 0x1f842cf829b081e 0x1f743ec8d8709b6 0x17c180429b8fae 0x101c20583d305a6))) (q (q (w 0xa6c14a840f1b22 0x6d42fb8625004e 0x25aa065c0cb0952 0x32e065829b89ce) (w 0x9c06586011aed 0xee467e40cb8fa6 0x32e06580048953 0x6dc27286011ae9)) (q (w 0x1eea2fbc21b054a 0x4a43ad45fb9866 0x1e2a312c7710f16 0x1e2235acae705ba) (w 0x2e2235bc7bb1436 0x10945e487518166 0xb9418286b28eff 0x295440e83fd07f6)))) (q (q (q (w 0xb940448bc885cb 0x279443786ab08ce 0x1f4420b802b10b6 0x2cc50d879c85cb) (w 0x18045e487cd0112 0x216c47f877f144a 0x32c2fd82e5004e 0x1e6402f86b485cb)) (q (w 0xb143e446b38056 0x216c35588ff05ba 0x1acc4f2846708ca 0x119442d86ab0056) (w 0x1f0a16ec9e508ce 0x16c16e8793058a 0xb7620b885b11fe 0x1ace3ca81290ec9))) (q (q (w 0x1ada16ec2dd0fa1 0x17c62146b58112 0x17ec16e805b0d6a 0x353216ec2e50196) (w 0x10943ac42e590da 0x105c44982948d6b 0xa443ce46b78fa2 0xa540134291904e)) (q (w 0xa4214ac0cb1126 0x267a148cd4b0252 0x1acc3bd477f8e26 0x314c073877f0d67) (w 0x1dfe42d86b913f2 0x1dfc2348291126d 0xa462fe8623097a 0x39c31287130d65))))) (q (q (q (q (w 0x216c35c89f918a6 0x1eec30082908c4b 0x216446f83b10412 0x9c35b84250ea2) (w 0x224c3d0885b11fe 0x2892148c2950196 0x1ace3f082959866 0x17c31246b7882e)) (q (w 0x23fc3a888590762 0x11a42128c3310b6 0x1adc3e886b30fc2 0x9c14886010f76) (w 0x164c4b542918196 0x23fc3a8885911be 0x105c3e8842510b6 0xb744498291144a))) (q (q (w 0x9c30087e10196 0xb9661982e48c4b 0x317a359c1ff1ae1 0x1d4c6a580e708d2) (w 0x10943e8805b1a6e 0x1eec61982e5082e 0x18040a5805f009a 0xa4431286b3115e)) (q (w 0x14065802705ba 0xa461908a2e8197 0xb760ff816103d5 0x1f4a172c1350e89) (w 0x1045ee40cb8196 0x235a312cb1f000a 0xec4542800505be 0x1dbc2318b8508ba)))) (q (q (q (w 0x18941538b611596 0x1f743ec84db125e 0x65c5e046258fa2 0xc842c382dd0e0e) (w 0xad422e83b10296 0x1dbc2318b850572 0x30dc1538b611596 0x1f743ec84db0c4a)) (q (w 0x1dbc2318cee8c4b 0x1ade51089e5161e 0xe2438484630c41 0xec3a0858908ba) (w 0x232c4cf804b0412 0x188649780050232 0xad40a586b30009 0xa9c5b0876f0572))) (q (q (w 0x1adc3128621186e 0x1f5c01387d909b6 0xd0c5ee46218fba 0x188432280048c4b) (w 0x18863ee859f0196 0x11c36d895904c1 0x136c2c38b0f0e0e 0x191435bc7d70fb2)) (q (w 0x101c16c83b1000a 0x1f443ac80ad0816 0x18842078417084a 0x32c3ee87e10b3e) (w 0x1f62310c0270c02 0xec458784db1842 0x2794231845b08ba 0x308423047078b3e)))))) (q (q (q (q (q (w 0x30cc38387d68e13 0x1ada383c7e10f76 0x102c1d882d912d6 0x1d6400280ad10b2) (w 0x103c20b84250fa2 0x1f743f0859f0e0e 0x1804065862109ce 0x35dc0024621804e)) (q (w 0xfe429e89868d6f 0x1f3a383c85b0d56 0x17ec38347518a7a 0x1f4420b86b70fa2) (w 0x116c22e83b1079a 0x2972383c0cb0c42 0x2cc39484e50916 0x1f441e684070e12))) (q (q (w 0x103c20b842511fe 0x188435b89e510b6 0x32e38384630196 0x188406586b70bf5) (w 0xdda065c0270c02 0xdc065462192c2 0x11ec3b740cb800a 0x36243d047078fc2)) (q (w 0x1f3c26d8c648e13 0x1d4e459849c8e53 0x2c7a3bfc0cb0fbd 0x2c644ed47998072) (w 0x8dc12c47c9867a 0x20b60b98a4e903b 0x88211dc23b1909 0x51c0a2825f193a)))) (q (q (q (w 0x26ca12fc5210bb6 0x25f21e9cbbb07a6 0x6d4152486d867e 0x235e07e8bdc90eb) (w 0x11724acc33908ad 0x27ba4b7c33f006e 0x3dc487495992b2 0xd0c22b490f8436)) (q (w 0x292443d498793de 0x26e6198842a90f7 0x2eea46bc33f11ad 0x270453c4a1b8026) (w 0xa924e0c8b314ba 0x3e45664a1d91de 0x20c65e18830945f 0x256a17cc2f915f5))) (q (q (w 0xd8429a4a4f94de 0x29be4bf87a686c3 0x2cb253cc85d12e5 0x1c4c3ca4a85802e) (w 0x112a546c78f0f16 0x18ec565c20501ce 0xeac69249f793ee 0x131e10284c6959b)) (q (w 0x2022573c0e718bd 0xac45ae4aad955a 0x2bb6193820501ba 0x14b44b9828712f5) (w 0x218c37486b90e42 0x150c6198b4510b6 0x8146764afb840a 0x30cc69686fc965b))))) (q (q (q (q (w 0x22cc25246fd840a 0x129656b84e306ca 0x12725aec0dd0df9 0x297a5b0c2d105a6) (w 0xec43894a5f840a 0x2eee09487589713 0x29c3ac4bc1884a 0x2f761028cb114c2)) (q (w 0x23045ee83891a91 0x18143ef885b0d32 0x30cc23187cf0faa 0x302e10286090942) (w 0x2e263f98b891471 0x1f5242ec85d1595 0x314e10287cf19ca 0x196e10281570cb5))) (q (q (w 0x1e243ec80e714f1 0xd943a94a798f9e 0x29e23a9cad709c6 0x29e61028c3308c6) (w 0x28e41d8885d0f11 0x30cc2318a790ea6 0x8143048c0b16c2 0xc9c57d485d8fa6)) (q (w 0x118c3e787db0fb2 0x2bee3e98a7990ba 0x2a325aec2b116b9 0x21743ed4c0b9596) (w 0x118c5ae876e98bf 0x2ac45528a7a9923 0x4b46484aa5840a 0x297416c8a42995b)))) (q (q (q (w 0x2b2c3eb83b1080a 0x12546568789154a 0x118c62f8c910926 0x1b6450f892715f6) (w 0x814619885d0e5e 0xe1c5ee44938fbe 0x1f6c3e787d50f12 0x230434c86fd01ce)) (q (w 0x12561028c3310b6 0x107c54585e30a1d 0xe1c2a984ad141e 0x1f6c3eb87d50a0a) (w 0x1c5424a82ab0f9e 0x216c43188c10de6 0x1d4c3ef82051866 0x2bec42e84630926))) (q (q (w 0x2dfc3a944938fa6 0x124c53c8aab094a 0x12965288740892b 0x230409587db0faa) (w 0x12841028c3310b6 0x12b642e84930c0e 0x118c1d88acb0f11 0x181c5b084ad1472)) (q (w 0x30cc24a8a1f124e 0x28ea24ac2050926 0x26c43cb44ad9182 0x178e1028a588a1f) (w 0x2432249c6070925 0xe1c23182051866 0x20243f284931006 0x2432249c85d092a))))))) (q (q (q (q (q (q (w 0x124c3f04495840a 0x1f5237ec4cf0927 0x328c409485d965a 0x103c14a87d49363) (w 0x290e4f28802852b 0x103c6198463052a 0xa5610286fd0926 0x217252cc20513c9)) (q (w 0x285a42ec40f08c6 0xc9c3584a179866 0x205c2078a1694f3 0x81437e82950926) (w 0x1c4c5b1877a852b 0x2eb2249c2051866 0x124a37ec4070166 0x8146198a1f124e))) (q (q (w 0x101c04487748927 0x124c4b983b10f2a 0x23fc50f8927195e 0x1dd61028c3310b6) (w 0xa52179c2f313a9 0x81466d49d58c06 0x29bc51587a6942f 0x28543b24a8b840a)) (q (w 0x1c4c4608811104a 0x27923b2c20510b6 0x285610288031072 0x2792552c6010529) (w 0x118c3b24aab9a46 0x2b2e0948463142a 0x20f44088d6d0eed 0x287c42d89271182)))) (q (q (q (w 0x124a3bbc2051866 0x1f3c3bb8a9f0762 0x1dde55688028927 0x8143e78c330926) (w 0x124e55289d508c6 0x2a841788aaf1555 0x81424d84630fce 0x204451d88229557)) (q (w 0x118c42d87131182 0x126456483b1040a 0x2aae6198aab0936 0x2a841788aaf1429) (w 0x275461984631556 0xa54249849b154a 0x2aae094883c942b 0x1f9c42d88c1040a))) (q (q (w 0x2b2c1028c3308c6 0x124c55289d51866 0x285427286fd0762 0x1dd43e744938506) (w 0x1dd63bb87e48dfb 0x30cc2318aa50dfa 0x1bf6102849313aa 0x2044654817f0f21)) (q (w 0x1dde6198c0a82ff 0x243441c838905c9 0x814619846313ca 0x2b42728bac85cb) (w 0x1ddc1d884071592 0x249c460817f107a 0xa0c6198a1f10b6 0x126424d8463040a))))) (q (q (q (q (w 0x1bf424989d5052a 0x27545528775154a 0x5fe1028c3308c6 0x127a249c9d50fa9) (w 0x2b5c27183650b72 0x28ec300877c8b73 0x249c46087cf16c6 0x28e41d88a1f10b6)) (q (w 0x1bf61028c3308c6 0x1f4a3bac2d1167d 0x5fc2dc87750dfa 0x5fe24984bd052a) (w 0x216c46086011555 0x29da37ec20508c6 0x1bf23bbc7cf070e 0xa540bf84931866))) (q (q (w 0x8146198ae68dfb 0x1e2c1c387969073 0x2434300883913ab 0x1f9241cc2051866) (w 0xa54231883905ca 0x5fe249817f0dfa 0x5fa172c0b515f9 0x5d20bfc2950bfe)) (q (w 0xbc4569840b0032 0x29643ea429589c6 0x5fc266885c8927 0x133610284c482ff) (w 0x28f237ec8930e25 0x1e2241cc6c90436 0x1f3c3ec876f14ca 0x134c250485d840a)))) (q (q (q (w 0x1b9c2ce8a5a8943 0xc9c50f8d5b0e26 0x25344ce871a9127 0x224e10288928e37) (w 0x23124cecb89104d 0x1f6c3a083270716 0x23161028cb70fb2 0x32d43eb865b0f4d)) (q (w 0x28f61938a5e942b 0x1ef43e2873f0f82 0x299601c800494b7 0x2be452d8aa58542) (w 0xfa4302843e9557 0x2aac3e94aad96c2 0x118c094812b155a 0x1824086811302fe))) (q (q (w 0x349c3e04aab8942 0x1cfe3de87870e7e 0x1f2a3c3c2191801 0x2b6400247cb8bf6) (w 0x2b5e5708acb95ca 0x4fc56b85fb0e7d 0x2b5e0098ad88bf7 0x4d456b8d850f95)) (q (w 0x44c0bf84630bf6 0x17ee55584a10c12 0x86417e892b0295 0xa8414f8d850356) (w 0x5fc2fd87bf0f97 0x1284302810d0226 0x1e840f68d108bf7 0x27c460f47bf840a)))))) (q (q (q (q (q (w 0x8643df8acb0362 0x296c150829f032e 0x5fc2318acd027e 0x1284304810d0226) (w 0x1d923dfcaab125e 0x86c53487cf0762 0x1efc09a87bb053e 0x434089817f08c6)) (q (w 0x24bc25086090c0a 0x17ee3e985fb1556 0x44c0bf87cb0e7d 0x2ee444b8135021a) (w 0x182455680c70192 0x290c55585fb0942 0x2aac2318bb9112e 0x2ab406480c7081e))) (q (q (w 0x1cfe10285fb0c12 0x1cfc497846318a5 0x18242fd8aad026a 0x23c22fdcaab0942) (w 0x4d43b5873f8122 0x1f2c3d28a5f0e9e 0x205c58d83270f72 0x20343e688270f3a)) (q (w 0x182455585fb0fe6 0x5fc2318113021a 0x225c62945fb8942 0xa843c3829e8e9f) (w 0x1f6451e87408f0f 0xec434347a58f9e 0x1a1e10284070816 0x1efe0b980b51299)))) (q (q (q (w 0x223458d803d0009 0x1f2e0308d84807b 0x4d43b249f18226 0x1eec4f887cf0e9e) (w 0xec40bf86090942 0x17ec27288b314ba 0x8ec468474f88c6 0x225c3a745f78bee)) (q (w 0x12843dd89f10bee 0x17de2fd84e502fe 0x1bf63de86fd0f89 0x246409487650f9d) (w 0x1f623a7c4e51072 0x29741d887cf0e26 0xec43a7892f09ca 0x1bf430484e514ba))) (q (q (w 0x118c52e83b10bee 0x139445984a102fe 0x1c4c40845f78bf6 0x1f4c30285f68bf7) (w 0x17dc269860a8bef 0x1c4c1c388228dfb 0x12b4375474f921a 0x1bae0898d84895b)) (q (w 0x204c53c894712f5 0x1baa3b2c8171022 0x9040a546eb8036 0x43c0d585d70a32) (w 0xa7c14e82fd114e 0x43e2c785931b0a 0x27ec28c8c8f0009 0xae4152814b036a))))) (q (q (q (q (w 0x164c0878111056a 0x4463dd86eb021f 0x2dca120c2fd114d 0x2e4c05b81fd08a6) (w 0xa4c02d814b0eca 0x361400282a70572 0x17542cc87cf0482 0x1364088843b0ba2)) (q (w 0x181c3dd810f163a 0x174c579411188c6 0x43c0888cbb02de 0x5943a5410f8f76) (w 0xbf40b885008223 0xae460e814a8483 0x43c2db82411b0a 0x1bf42fb817f0f76))) (q (q (w 0x12b453c410f8942 0x1f143e687c70f82 0x234415044ad8f7a 0x29a409588c48b1f) (w 0x242c2c885dd04fa 0x1e8458e814b037e 0x1213ec1971232 0xf42c7827d0362)) (q (w 0x101427c87cf0036 0x181c08784d9095a 0x118c0bf85f70942 0x31943ec427d8dfa) (w 0x1f5426286c10dca 0x1407882a1032e 0x1f3c102840f09b2 0x1e5a078c60708c6)))) (q (q (q (w 0x48c3ce879514f2 0x1b3436086430dca 0x2c43e787d5098a 0x1efc20689190112) (w 0x9f420780f105fa 0x181c08784d9095a 0x5fc2fb84a10dfa 0x205a078c20508c6)) (q (w 0x164c687427d9362 0x181c26c84ad01e2 0x5fc2fb84a10dfa 0x3c6250811308c6) (w 0x12b63dd88d11549 0xc17e8ba10a01 0x124a256c113095a 0xf420784939232))) (q (q (w 0x163c3df84928b1f 0x44c207860708c6 0x43c07887bb095a 0x1f4c250817f0dfa) (w 0x43e30386fc81e3 0x224c46084c51025 0x103c44b820510b6 0x12b652c88108927)) (q (w 0x124c4158553102d 0x124e44b840f095a 0x1caa256c8970e25 0x2a342568823070e) (w 0x28e44ce83b10bf6 0x2d844f888970926 0x5fc3dd810f0f9e 0x118c25085f701e2)))))))))) (q (q (q (q (q (q (w 0xec4102874e8927 0x1652262ca39095b 0x139426285d1095a 0x1f3c24989190faa) (w 0x43c5b086fd08c6 0x3452078c5f701e2 0x12843dd80f10436 0x1eea078c7d302fe)) (q (w 0xfa451c410f82fe 0x164c31543e987ca 0x3614570829d0036 0xd6c48d4493836e) (w 0xfa424e44ad86ca 0x134c5b08753095a 0xa52262c10f01e2 0x163e27189c118d6))) (q (q (w 0xca45be807f01d1 0x224224844b04a2 0x101420586d30762 0x13cc16c82e309c2) (w 0x1e9c28281571262 0x1f3c3ed87d70fbe 0x1cbc49386690db2 0x4142c08463143e)) (q (w 0x1e841028c6b0a46 0x18242c7817f1232 0x138625080f1098a 0x2dfc17288d10d6d) (w 0x128427089fd18d6 0x25b2270c10f01e2 0xec42c9844b019a 0x287c49384631472)))) (q (q (q (w 0x4a450a458f840a 0x65c1f4858f087e 0xd941ad853b0a6a 0x43c25083e9093a) (w 0x131448c87a116c2 0x131607884e10ea6 0x13861f283ed1975 0x131410d8d150941)) (q (w 0x131630384a1821e 0x1b043028a3b0f8d 0x1ef43e082c110c6 0x1314250817f08c6) (w 0x23f438f417f840a 0x1f52160c205124e 0x246423187db0aa6 0x2a14002458f881e))) (q (q (w 0x1f3a2e9c1bb0ba3 0x181429d85d30b1e 0xd94250817f095a 0x1d4c1f4849d06b6) (w 0x5fe2628b6101e2 0x6ec4cb89dd1115 0xd6c29d810f0abe 0x12841f4849d06ca)) (q (w 0x3c4262875316c2 0x180c078c7d302fe 0x12761f4849e82ff 0x1cba14acc1b0529) (w 0x231c3ec44a1840a 0x22456e44c58ede 0x17f44cc859b0cda 0x81423187130762))))) (q (q (q (q (w 0x174e30080f08b1f 0x10942fbca9f0eb1 0x1c4c1d88553081e 0x1f643ef87d50fb6) (w 0x5fc3e784630fa6 0x21743e945d38ba6 0x174e03884630ba6 0x17ee07886030b71)) (q (w 0x1d0465b838b0cbd 0x23cc0f3465f8fb6 0x55c28284f30dba 0x1f5c3ef87a70fb6) (w 0x14d43d0819709b2 0x127c1ad84ad0a76 0x3c430085f107d2 0x1dd42e985fb021e))) (q (q (w 0x12b424e435b82fe 0x5fc3ba835b1232 0xd6e08785d30bf6 0xec44f2840f1591) (w 0x8143e787d90e26 0x306c249829487d3 0x266214ac7d307d2 0x25fc1d881291a8e)) (q (w 0x13943ec858f0e26 0xfa610287cf08c6 0x2b842f883451235 0x3121a2c2bd0936) (w 0x289c51d850509b2 0x55c30085f10fb6 0x1f5c1f483450f42 0x126424d8463052a)))) (q (q (q (w 0x1f3c3e9810f057a 0x125c3ea87a70fbe 0x316078835b1542 0x31448c87cb112d) (w 0x43c078835b057a 0xa561028862818b 0x8144f343458d82 0x3c42ff80c486b7)) (q (w 0x13943df8004818b 0x17d42f7890b0d92 0x314078810f0436 0x2d401387d487d3) (w 0x124e102843f0e36 0x52a24bc2bb1625 0x124c69b887104ee 0x1dd42dc849f095a))) (q (q (w 0x125c270821b02fe 0x43c1f480f10c02 0x43458d417f818a 0x314087817f057a) (w 0x31607885ff01e2 0x1b42078c4370fe1 0x12086cc590ce2 0x81408f410f96b2)) (q (w 0x48e1028122823f 0x13220bfc20507f1 0x81409043e9840a 0x476102811c8243) (w 0x11321fcc2051121 0x8142254437840a 0x112610284488897 0xff2226c2050985)))))) (q (w 0x8141ff43fd840a 0xfee10283fa87ff 0xdba227c205089d 0x8141b8436f840a) (w 0xdce102837286e3 0x8ca249c20510c1 0x8144f14233840a 0x126e1028a008933))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(4,1188999232510689289),(13,118761685926023),(16,34155069318474330930356241),(17,1080987069898670224),(19,74962256289190918019096670),(30,1094478076094898310),(34,71334740861516989502693515),(35,12416393279),(36,118209916428351),(55,113261375897744),(56,1491007),(67,534855084556336815274632355976),(95,8782516118010110189787700764286993),(97,299616552525263429225190465553),(98,1094496220117393614),(101,74961887142613322434355294),(116,17530531315172179787726854),(120,9298276038911934242894),(127,837756402579759239),(134,37783396492986988307562525),(135,968374537145409674),(136,1121523314097250473),(138,129755929460842),(142,157232243359766),(143,1288063580369010710),(144,157234323775514),(145,157234323775510),(161,222104838832168),(168,31131758528153741401669642),(169,13208413748962376736809),(174,10847144907794660253719),(186,8523413684433464967302),(191,1540279456911474758),(197,27808651527896491276943423),(198,119857237205085),(210,13355924648406880313355),(214,73448995856160252103032966),(229,61147003124512628533347499552801423432),(231,98967926169768),(234,8744810635517526139046),(238,118760544583766),(240,3468267135425726201894),(257,1139539913509134509),(258,95),(265,17531416866987303042629638),(270,8966135553749580988598),(273,1378133375638200343),(280,103916131229862),(281,216198623187427350),(285,76171477315281164759916679),(286,990912328639307915),(288,1040455773166362759),(303,41210976806738123073608851340905463958),(311,299606879753503323454850826265),(312,2103172047373022330904),(318,9298240005718076661856),(319,8523413693231168536710),(325,1414163272303001642),(326,1414163272303001626),(327,1414163272302936090),(328,113812741693515),(330,3383358),(333,133056679428235),(342,14314948153214964662301),(352,1032498516613678037151657975890),(353,28413151371721600143843357),(354,157236270161951),(359,36271058496239748084465688),(366,1085468127255675049),(370,972895730502393991),(372,6937391252185562137352696987500616),(377,968386083560824967),(380,972895730904850567),(383,1094503917571063974),(388,1139513522210095274),(395,1094502817254269082),(397,74962330121229603585056975),(401,27506161805062804009533446),(406,12765628834200420605963),(410,954876934080757899),(418,2891838),(419,8634062630277010899082),(420,3579064710502269050897),(429,414381199000584218),(430,129207784546474),(432,1058470171273437386),(433,102816753819818),(438,26599578134329822517215302),(439,183623811194954),(440,183623811194950),(441,183623744045126),(462,123709286916303),(464,116562259992721),(466,132505379938449),(467,11585037196439035723823),(469,1008923428546789520),(470,8633913992795529773222),(473,27506272503543844001349638),(477,186372858675272),(481,34457559077345613054541842),(482,6937420966373282454330931436748870),(488,73148646149317541103878282),(489,8929206034605582499975),(500,193520556769360),(501,9298276039463033053394),(503,1044962120432017583),(508,1585329197751664657),(509,1540279456911474710),(510,1540279456911376406),(511,1540278906820018198),(532,129206173704365),(533,123709622509772),(534,136903762043084),(536,1013431426891849943),(539,1558296054712582170),(542,1117015867454570701),(547,111829881506892948152139803),(548,1558296054712647754),(549,1558296054712647706),(550,1585320401323098192),(551,1558295504352788506),(553,1080977169931051089),(556,8117553796212875042955),(559,990912328102002771),(572,1837521980522823709),(574,14020088512500382474269),(575,37480131907821365445066780),(580,139103053766856),(585,4161003542),(586,53332488618046),(587,9335147005211651268781),(588,4612231017210124419128),(589,1288061931101593622),(592,3440702),(593,3023201),(594,12987156414964926521435),(596,111829881547431942942285874),(597,871585959134056323021737304151),(599,37782510941179011878084630),(600,12618090910408166268998),(601,409871000961245215),(602,8966135536155247419546),(603,1504258906229702735),(604,3247018808627060531226),(605,43434870300698),(608,11437373169657520209951),(610,70727916245988002899673119),(611,193520556802128),(613,7600878270131204579382),(614,193520556802136),(619,34760196396652087829258262),(647,8855491084563197567006),(670,126458199138375),(680,33853944816841031007174696),(681,4169401060405654708286),(687,1058458625931436205),(688,968389382431498375),(705,7708172398800109287982643586490397),(724,601709891971112877298493800648),(725,14020088512500382261301),(727,2515318406800869481697668827381822),(728,921139219441970303187357958226),(729,1139547611231699122),(730,1121529913046376658),(731,1121529913046163637),(735,65592158647310226220613776),(736,1135041812513841332),(744,14497276042),(749,131957033476281),(753,121502545084478),(758,9150688574425945243852),(763,972895731106177048),(766,28991799358),(774,213856219643910),(775,100615985488010),(776,216055242899462),(777,218254266155014),(778,213308745809960),(779,222652312666118),(780,224851335921670),(781,224853617901608),(782,8486321992267675230262),(783,3481969),(784,1085484072322023622),(785,3547451),(786,73148683042805687247913099),(788,3350797),(789,71032730812578761746538634),(791,3514641),(792,3547409),(793,3350807),(794,1053967119656738954),(795,3350811),(796,3383583),(797,2842911),(800,11437499272096421175318),(801,3547423),(802,1058472370967634059),(803,37783101309056862575353898),(804,220455571390504),(805,3187043),(806,3187015),(807,1269894),(808,30829600828698431366184966),(810,3350823),(811,3186987),(813,463904850170994730),(815,72540862307588774950199334),(816,128108541165735),(818,3088695),(820,3449143),(822,3547447),(823,100617059360906),(825,423371354281492506),(826,2842939),(827,14020088512500852293692),(828,1288077325875011610),(829,218258695880776),(830,195168951697480),(831,3285347),(832,1824026575072108616),(833,6369300612288459074867893543829551),(834,224306009833544),(835,65289927034732198289334346),(840,3023183),(843,481935193277063230),(844,3514703),(846,3187027),(849,3383639),(851,1094495120403939467),(853,3514711),(855,1040432681274704047),(856,13356005721448725102666),(857,1085468127255666827),(858,83571004678233),(860,3514715),(861,37782879876059936514629661),(862,4169401061505166336062),(863,409871001766641726),(867,123701299994653),(868,1099011914909311159),(869,9298253512116429856951),(871,2842959),(872,11585118278274758623261),(875,3023207),(876,3449191),(877,3481959),(883,3416427),(884,3481963),(886,8966203116541158547657),(887,7707625169460437423097580949741640),(888,102266997989527),(890,37783101309053563100954672),(891,968374536943951935),(892,100617260548231),(893,76472823074230869007990923),(896,3383667),(897,3416435),(898,3449203),(899,138548934877277),(900,1008893188419706926),(904,11437526291494759424041),(905,3948017612972844769342),(908,118208171532426),(910,36573880323514957748928556),(913,37783396492988639789695036),(914,423371354281426970),(915,102816753819802),(916,109415387251655096578826282),(918,4612208495364099768382),(920,28454928446),(921,34760417753075723381891134),(922,37783101309054662612598832),(923,7140032177226632345236223594078302),(924,76169927396920719559073873),(925,8855148803293056737310),(927,355814610286403609),(929,76472638732920062094139546),(936,126458200178759),(942,1117015867252736089),(953,7895909108658951888924),(955,139102046134353),(959,9150620989088540139614),(960,9334894775043940892811),(963,8965964399368870363290),(972,986391685037809803),(975,500184299868538469886584078382),(977,8264925050529462878257),(978,8634004047190655991899),(981,9150593984536427307062),(996,8670956116774760267930),(1022,8855401009271242760281),(1038,6973693518111768363158),(1046,1040455772629557383),(1048,73450766923757856256327884),(1049,95665095319569),(1050,95667176218673),(1051,14832836817),(1053,9150621011629736509529),(1054,871584749913088801011032375388),(1055,783720354011021446),(1056,10551947485560401289245),(1057,3449209),(1058,9150593986187708997784),(1059,1094503917638443206),(1060,129758144315531),(1061,119311441690777),(1062,4464503924089430466585),(1063,111225640025575111036100625),(1064,299615645461932319830211756057),(1065,29319698112933787498397718),(1066,13872496542763753201752),(1067,2892063),(1068,945838393240854617),(1069,28723363902),(1071,423372451913875478),(1074,4464580491881910616120),(1075,1058466873409683663),(1076,423370803921633306),(1077,36573843375985812415176729),(1078,1013430326574399627),(1079,436900846807679038),(1081,4464634535077439062072),(1082,842270998598467723),(1083,1058469622188712090),(1084,36574286196931022201487422),(1085,8929264587446643253417),(1086,1094495670428688586),(1087,1508768004556062768),(1088,13208413754460270772294),(1089,36574175471425634928410672),(1090,1139531116342124698),(1091,1661872246186188808),(1092,91277699689437103546294314),(1094,1094478076094898346),(1095,28412044373407549045858330),(1098,10603716663),(1099,12215107647),(1100,824256600088977543),(1101,1040450275608043655),(1102,2039932),(1103,106393515870361244291309648),(1104,157236001693727),(1105,1360145915297792047),(1106,3579060207452397232153),(1108,4237642543515028428393852329292736487647207468),(1109,118211527385238),(1110,129758144094347),(1111,1085496714558021771),(1112,1288082823433150489),(1113,133605831188693),(1114,10536878104),(1115,121504357154906),(1116,8892375592454766067885),(1117,1044962122311065775),(1118,103914385932346),(1119,1139513522008596634),(1120,3514721),(1121,3481935),(1124,120407060603014),(1125,968374537145278527),(1126,3416379),(1127,2580767),(1129,1013431426891784399),(1130,1040449725382910154),(1131,8929210537655454359691),(1132,1139531116141191322),(1133,3481903),(1134,13892837510),(1135,8486326530506415587462),(1136,3099395317538511470598),(1137,120407194820742),(1138,3449175),(1139,2810143),(1140,463922442357047343),(1141,3088727),(1142,1135043461982617789),(1143,102816082649247),(1144,43433863667734),(1145,3547439),(1146,1139531114798727325),(1147,1040432131183337622),(1148,1094495670428672202),(1149,2892119),(1150,3416445),(1151,3514655),(1152,1121496924475826326),(1153,213310893555784),(1154,846779546028318854),(1155,104580717454789894455574554),(1156,1058470171944280203),(1159,1094477526070452363),(1160,102816082649222),(1161,1302606),(1162,102815008776326),(1163,8670811988390934077609),(1164,12215238719),(1165,1062978718233223343),(1166,11745353862),(1167,139098691141776),(1168,1094504467595583658),(1169,3383631),(1170,2892111),(1171,3416411),(1172,2744607),(1173,1085494517078286505),(1174,15100354663),(1175,11678236735),(1176,13208413754460270542886),(1177,8634085096041432768608),(1178,9298276030114432434290),(1179,1135030266030686301),(1180,72846304000435343800713352),(1181,1058456975791464618),(1182,129206173802669),(1183,133605831123122),(1184,13892837514),(1185,1135028614817284268),(1186,8486484158686758821927),(1188,2454451367623817491130021256298518),(1189,8633918497494601515146),(1190,1094477526070509718),(1191,1918659564040838266886),(1192,32340684347767820887670790),(1193,13872496542212319518776),(1194,13872496542762679066649),(1195,11142315339769518088230),(1196,8634067138824709456011),(1197,13651153631026661179442),(1198,9298167940976408625341),(1199,990912328639144095),(1200,132505379938511),(1201,1237130),(1202,14020088509751603503133),(1203,129207784136843),(1204,129207783759915),(1205,15772434571),(1207,120960977592459),(1208,3948026603128125538351),(1209,12765628834750780792858),(1210,134154512908402),(1211,1058466323049865370),(1212,13892837422),(1213,14020088508102268911676),(1214,123709756620954),(1216,1035946125889749142),(1217,69521167673662056447795350),(1218,1663110),(1219,8117553796213143863435),(1220,972895730905194646),(1221,1094495120404332698),(1222,13577366650333239574576),(1223,120410617757835),(1224,12617969311018801094687),(1225,1058469622188753101),(1226,85770296074299),(1228,995413729243398294),(1229,1085485721589465289),(1231,639006),(1232,2039904),(1233,1914089222441615402),(1234,1843324),(1235,1040423333815083071),(1236,1094503917638443174),(1237,118211594494102),(1238,120410617782426),(1239,1080963428250878096),(1241,968389382498336903),(1242,968389382498336906),(1243,8523382168583801094294),(1244,8302021240799134081227),(1245,136351858401432),(1246,13872496542762007986201),(1247,299615645646399760565159534609),(1249,123709890977992),(1250,1843320),(1251,123703447691379),(1252,128658296430691),(1253,1094477526070542490),(1254,977398780709625990),(1255,101716906573991),(1256,1094495120471548054),(1257,1139539913039519898),(1258,8855364983771751915550),(1259,2914918868505602547738),(1260,1094498968963555482),(1261,1058466322915647686),(1262,118209782145162),(1263,76171071234684124352708762),(1264,1094498968359362743),(1268,15090724729620757995530),(1269,4612122917624525439038),(1270,1099011915513651410),(1271,8634067138824709456076),(1273,7505387856700126030729720984199195),(1274,29319698108430187871027217),(1275,3394610782212584628246),(1276,12765583798204147130397),(1279,3579082731499056414746),(1281,64987548258139110620332170),(1282,1040449725517127830),(1283,1013413832088191132),(1284,29319919527921814285729866),(1285,26297235985448724523532298),(1286,13577312604388663763017),(1287,13577312604388730871887),(1288,8966176068551893532811),(1289,1585333595798102089),(1291,3383355),(1292,108211921663782136115421254),(1293,118211795869831),(1294,842270998598508698),(1295,27918057534),(1296,4612122919274195435549),(1297,100616656593031),(1298,563003285842886718),(1299,8707921672962785788108),(1300,129206509461638),(1301,3468267139824309649430),(1302,36573474423075646063656985),(1303,1058466873409265803),(1304,113813010128967),(1305,114363102478471),(1306,118211594543239),(1307,104576695564619044209549341),(1309,1585329197751697487),(1311,73450729886136926427529384),(1312,12322934004626561294353),(1314,824256049930616982),(1315,542278793642921174728488706070),(1316,1040455771153162409),(1317,1121529913046130869),(1318,73450914556265487358607560),(1319,916142128071627735384957280306),(1320,12987070839973862924305),(1321,50031940067350),(1322,12618090910408166268950),(1323,1058466873409683661),(1324,53332488683582),(1326,9298276039463033012434),(1327,436899746692022289),(1328,100953275899617768179892303),(1329,1292595222710714416),(1330,1400966),(1331,128654538801323),(1333,127008023044234),(1334,1040449725516660874),(1335,136351656902713),(1336,120960976576539),(1337,1040449725516931207),(1338,130304208887976),(1339,2072688),(1340,109412398870107956041179215),(1341,76171292834334579537576138),(1342,76171182131347190535807180),(1343,118761684787223),(1344,12618009843415447429145),(1345,96768768688283),(1346,14497276039),(1347,990912328102273183),(1348,1058466873409667279),(1349,9150404799259163901974),(1351,111225787599529900205940815),(1352,120960977551387),(1353,118207567044691),(1354,12765709898993713274909),(1355,3039579),(1356,14430126215),(1357,1085466478122492072),(1358,931039717331005828323848421448),(1361,1666456664415027250),(1363,114852565094406983399596124),(1364,1040450275608486038),(1367,968386083359547545),(1368,76171477315286115515269330),(1369,1094504467595583690),(1370,972895730301067417),(1371,1044962121573015718),(1372,1139544311555596466),(1373,12322848430735546228806),(1374,255044061059643080644877484079),(1375,222108463186019),(1376,1085496717980950733),(1377,1585329197751664719),(1378,118207567044679),(1379,1630361895557636173),(1381,1040450275608043658),(1383,1058466873409495179),(1384,1117027414004367539),(1385,127008761258150),(1386,12987070831177568550941),(1388,1040450275608019079),(1389,1089973926376063130),(1391,1139544311555645621),(1393,1058449279075721355),(1394,118207768879242),(1396,13577366650333038387277),(1397,118761684885527),(1398,309517351981630540618521722909),(1399,120960977158219),(1400,1089990971020722311),(1401,1094477526137757862),(1402,139100906021032),(1403,121510733349021),(1404,1040450275608092807),(1407,8560329705972183711912),(1408,1089973376687325334),(1409,8929264565456209174663),(1410,1085496717980852429),(1411,1040450275608289415),(1412,8929070911221921120426),(1413,12322906976431257542726),(1414,17531343052985563827470346),(1415,4280162592940142247998),(1416,911193692718559914615343013959),(1417,8966176069101918019757),(1418,130306826453197),(1419,118211594469399),(1420,986403230916870298),(1421,1094478076094898330),(1422,1121529911972421813),(1423,986391685037899935),(1424,8670879544584166523034),(1425,9003105606939157643476),(1426,1044962122311327951),(1427,1058466323519676623),(1428,9335110971468507898056),(1429,8670987639222433071242),(1431,1040450275608494287),(1432,1103511116020621519),(1433,1589832798117167152),(1434,986399382491603098),(1435,129207784521867),(1436,129207784562827),(1437,1040445877025063113),(1438,25995004526041467670028294),(1440,1504264404458922058),(1441,36272091640008665385730100),(1442,28454928443),(1443,127006881923177),(1444,1008889887535603799),(1445,7707625170669437038695704552898632),(1446,8966176086144348250251),(1447,1058460275534569670),(1448,133055538471123),(1449,500916249596007452945182734355896176640080),(1450,9150666051479267909830),(1451,34155991763781452579602449),(1452,968374537145409671),(1453,508960090113040458),(1454,8965680620359905665053),(1455,34156139337734042256015377),(1457,104575551798932480008347677),(1458,74962367014719950362837190),(1459,11208417418),(1460,1433759),(1461,972895730904776839),(1462,1058448728715903115),(1463,1013428126947156118),(1464,8966104026349407748235),(1465,7933045790086737297487),(1466,1058448728716075162),(1467,1094503917571096746),(1468,14020088505352482938909),(1469,1842004685268148230),(1470,1824007878944710662),(1472,102816485294234),(1473,13651153631026661310546),(1474,990912328639144093),(1475,34760196392146838866862106),(1477,1094503917571219669),(1478,1044962122311000233),(1479,132503232192687),(1480,1058466873409249419),(1481,1040428282691272873),(1482,1288079525368029213),(1483,76473081472792229632860314),(1484,1139531116342476954),(1485,8080651300866537078923),(1486,1695919),(1487,1121523865061097589),(1488,972895730300936330),(1489,1950092726733496362),(1490,1094495120403939478),(1491,1135011021960085660),(1492,1135011021960126620),(1493,34760196392146838866862102),(1494,1094498968359354550),(1495,1121498024323022992),(1496,14020088509751536091181),(1497,1094498968963571890),(1498,1094498968963571893),(1499,8929066404873044705419),(1500,1040432681274695830),(1501,10671595544),(1502,1135039063399309484),(1503,1040455773166624934),(1504,716158660535656537),(1505,1040449725651321031),(1506,69823804979453883109982342),(1507,1666447868322136114),(1508,73148498426729119146492038),(1509,129206173147179),(1510,129204025663563),(1511,1878064824006098994),(1512,11437499272096421175334),(1513,128107534688406),(1514,76171182131347188388020378),(1515,8929260061856581927062),(1516,15503999111),(1517,13651396827605965365330),(1519,828762947891486858),(1520,133055739773139),(1521,8486511180284925698087),(1522,11585118260682304167978),(1523,13577312602188029493265),(1524,1135026959375073342),(1525,12322888965331752706065),(1526,1288072928298262554),(1527,1085496717980573866),(1528,9298276039463032750258),(1529,113257281757265),(1530,164378196393990),(1531,17531121683048928624328710),(1532,3039585),(1533,846779545692659851),(1534,846779546095444138),(1535,8929061901823173116039),(1537,103916131229846),(1538,1974368),(1539,101716571013289),(1540,100616522227758),(1542,842274846889312426),(1543,355825057190625311),(1544,1302574),(1545,13577348635934797389872),(1546,13355929156955920621615),(1547,1302673),(1548,9298140884736309698590),(1549,1094503917571219657),(1550,1121523315976298665),(1552,129207314768006),(1553,12322861942084184129553),(1554,1121524412602171542),(1555,8892398125847945208020),(1556,34760565381074805980643366),(1557,9298212923638247186507),(1558,133605361377415),(1559,96768768655499),(1560,36574175471425635465281592),(1561,516155),(1562,7895918098815776399390),(1563,846779546028163206),(1564,12322888959833724805151),(1565,120406858768467),(1566,13208386729564038815782),(1567,9298086833846011830353),(1568,8929210537654111912075),(1569,73148498570861901555875974),(1570,12349530247),(1571,15100796956),(1572,13356577678601401155626),(1573,1058444880224018600),(1574,96768768565387),(1575,9150666051479267508390),(1576,1040432130981437511),(1578,9298212923639857995875),(1579,8265069165717538734161),(1581,76171182140359338062487722),(1582,8634098664021563957402),(1584,2072672),(1585,1015904),(1586,13355924648408021327914),(1587,1974396),(1588,138544975421531),(1590,842273747646120104),(1591,9150404784419448447030),(1592,13872496542763753201720),(1593,1058449279075877039),(1594,1099011914909573335),(1595,1094495120471548039),(1596,1841989291971141638),(1597,15089576277628300705802),(1598,990912328102273181),(1599,102816283967627),(1600,1058466323049701515),(1601,6899906535768945041562),(1602,1094477526137757831),(1603,6899911046515666509959),(1604,111225787599529898527817745),(1605,103367622207080622914215958),(1606,1044962121572728967),(1609,309519165923766788373264859153),(1610,1058470169125691562),(1611,9298240006267967250602),(1612,120410617364555),(1613,1040432681274720431),(1614,8523238036351483216022),(1615,968375087236694151),(1616,8486430102296889712670),(1618,118211593576471),(1619,8486430115490425069607),(1620,8265123242997524987979),(1621,1562812299193499698),(1625,1819518574713471015),(1626,10603716655),(1627,131951059410991),(1628,109412398870107956040917039),(1629,1099011913835569335),(1630,309519165923775795572653817873),(1631,1837537373954220104),(1633,13872496542762075299913),(1634,15089702393262884872232),(1635,1842038771873669164),(1636,123617277286611945135743031),(1637,3579091738697774096413),(1638,1914089222441812010),(1639,1914086472320417871),(1640,15053002578592818323462),(1641,299610809242095478857383075846),(1642,34155991750262405615443985),(1643,1058466322915647623),(1644,1751932692720738310),(1646,1139539912234213546),(1647,1085496716705767594),(1648,1085496717511073962),(1649,1094498968896454834),(1651,63145347823023719496319548222385512474),(1652,1751930493697449994),(1653,4243174508307478405146),(1656,17833574498879822037737478),(1657,309513421755069538678564274207),(1658,117581244339748101895807014),(1659,14020088509750865256508),(1660,3911169165217732329512),(1661,8195009592078595304595239553302568),(1662,13651108587333000773682),(1663,1053967119656804519),(1664,1139544311555612853),(1665,34760565381074806249078826),(1666,8929061902373466005673),(1667,101167352037399),(1668,129204495949963),(1669,76170370235846239772459062),(1670,103916399558813),(1673,86867727335446),(1675,74962256293718162583183510),(1676,1085496717980688557),(1677,240188780772735502077600948255),(1678,29319919523416013889855513),(1679,74962256293718160435437736),(1684,1292663392767180848),(1685,13023865240132715667473),(1687,225330477396380492665574211590),(1688,1932094272082010141),(1689,981871590655615111),(1690,134702188298408),(1692,851283145454321821),(1693,940910601039015841510602686524),(1695,9298212975316300472413),(1697,108203104088588605979025455),(1700,10671595536),(1703,9150593986187239162008),(1704,9298122867041077305433),(1705,9298240005716868702286),(1706,71032730817082911062605962),(1707,1094477526070509703),(1709,37783212016547850399481918),(1710,1040455771018895529),(1711,940872213253382008009491488797),(1712,1040432681274564746),(1713,9298167937122211668057),(1714,59485062437019035034756677438475403335),(1715,11585118260681968443421),(1721,12322934004627232448591),(1725,986399382491603083),(1728,10671497350),(1731,1139513521807270022),(1741,10268844060)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568064,get4 s2568064 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568064 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x28aa24ec20510a1 0x814516449f840a 0x130e1028872895b 0x287a264c2050bf9) (w 0x81442d44e1840a 0x16e610287308b1f 0xf122e9c20510d1 0x81442f43c5840a)) (q (w 0x160e10285828bdf 0x29822f8c2051575 0x8145af45fb840a 0xba610282e88bfb) (w 0xb0a338c20510dd 0x8145b142c3840a 0x1b761028c288d6f 0x26fa372c205161d))) (q (q (w 0x81443c46eb840a 0x1c6e102872c8dfb 0x2d5a38fc2050e45 0x8143394723840a) (w 0x1cae1028cbc8ce7 0x191a396c2051689 0x8146734647840a 0x1cc610289708e5f)) (q (w 0x33ca39ac2050e69 0x814665474b840a 0x1d4e1028d028e9f 0x346a0f0c20503c1) (w 0x8144744765840a 0x1ef61028abc8eeb 0x1c923dfc2051a25 0x81441e4725840a)))) (q (q (q (w 0x2fe10280be8f8b 0x33aa3e3c2051a39 0x8142d747cb840a 0x20ae102888e8b5f) (w 0x356a41cc2051861 0x81466a483d840a 0x216e1028c2290a3 0x1cda42ec20515a9)) (q (w 0x8144324737840a 0x21861028a2090bf 0x241a065c2050195 0x8140134863840a) (w 0x1af610286bc804f 0x291a432c2051105 0x8145044869840a 0x816102877e90df))) (q (q (w 0x163a3bfcd310b1d 0x1aac1fe48718d72 0x1eec15883a690e7 0xe9e3f087d90ede) (w 0xffa43cc8e707fd 0x540bc488385be 0x19d633a86b682f3 0x2352330c66103d5)) (q (w 0x190c09146b78662 0x223e0098af09117 0x131a448ca7f06e1 0xb641b8489390ae) (w 0x292448b84e8914f 0x98c4dd8c6d0322 0x2daa462c16f1772 0x158c02248c7816a))))) (q (q (q (q (w 0xdec23384c6808b 0x101c11a85c08ac7 0x25ea11ac5ff04ba 0x34c09045c188c6) (w 0x23a607a8c8291a3 0x2e2483c1911a09 0x1b041f440b98006 0xe1c486c6391217)) (q (w 0x20447049478246 0x2494263496d87b2 0x1bee07b86fa92e3 0x113211ac2350bb9) (w 0x113620b858f1182 0x2db24bfc6430991 0x23f4270499781ee 0x17e42ff8ad0933b))) (q (q (w 0x26fe0d085d29363 0xe1c1f4892506e1 0xc6418a89da9383 0x32d40fb81e2862b) (w 0x4c43ac49e38232 0x1dbc23587d493cb 0xdca4f3c12b0266 0xda408d88630d9e)) (q (w 0x1b3e46183728237 0x46c1ff86a98d52 0x1e243638c468237 0x1f7a363c4410236) (w 0xdb420b88638bfe 0x1f5423483890fc2 0xb7c29183270d8e 0xdb44f3874086db)))) (q (q (q (w 0x148c193811b0f12 0xc9c0c582df0882 0x26843ef411b85be 0xdb620e818b8832) (w 0x10643ac80471889 0x14429e87410692 0x1b1e1f880051226 0x1f7237cc6f911bd)) (q (w 0x10645c349e79976 0x29543e949f18eb2 0x27f630487da93f7 0x24ba500c2050fa9) (w 0x14f2504c8970cde 0x1d0250ac2d907de 0xb740fe87db0716 0xc9c3ec81b7122e))) (q (q (w 0x30cc3dd837306e2 0xffa50fc897125e 0x287c34a88e51a0e 0x58457987dd0772) (w 0x30cc3dd8897125e 0x28540c986ae943f 0x24bc3e88a1f0a7a 0x2e744974a15912e)) (q (w 0x310250aca150f9e 0x4c0028a1f81fa 0x28543e9816115e6 0x24bc44b8c330f76) (w 0x225c497816104c2 0x15cc3488370942b 0xfbc2a0838b05b2 0x64c273891b0e82)))))) (q (q (q (q (q (w 0x25ac01d804d03da 0x1f6c02f87cf122e 0x30cc3dd81b505ba 0x238248dc897125e) (w 0xd6400f808107b6 0x1dc2c685890ae6 0x1c0c379811d00ea 0x1a4c49186430c62)) (q (w 0x1bd43f0401f8d36 0x30dc23185f5054e 0xdbc19387d308ba 0xe2c26d8021003e) (w 0xdc01d87410fae 0x7ac0f681fd1aba 0x1f3c01581610f12 0x6d416e87db00be))) (q (q (w 0x225c4978c330f76 0x1d6448d87d909d2 0x22405a80ad000a 0x285412d82610412) (w 0x1eec0b08af30fba 0x7e44b892f1866 0x30dc12b8ba903d5 0x225c15287811906)) (q (w 0x30cc3dd81b50006 0x30ba010c037125e 0x7c01040ad9752 0x31b468481ea8043) (w 0x1f4208ec1b504ae 0xd661d883b91306 0xd642c68a97089d 0x14fc3ec84db064e)))) (q (q (q (w 0x33407e803f0fa6 0x2ee427387d706d2 0x1f74010825d0412 0x24bc61987bb036a) (w 0x32ac51b46f5912e 0x136c1b4878906b2 0x225c4978bb90fae 0x246e30287de86b3)) (q (w 0x118c4bd86770fb6 0x1f6415387e108ba 0x30dc63681db115a 0x1e043ee825d0006) (w 0x30cc3dd801f112e 0x1c04390803b125e 0xec44c18c40942b 0xd643e98a150b1a))) (q (q (w 0x76c45687d909b6 0x320c61b87e10ede 0xc1b486f50f02 0x31b41048bb90fae) (w 0x6d43ee802104ba 0x1eec00f8897125e 0x86c63f401f9866 0x30cc3dd81b5003e)) (q (w 0x46a00fc897125e 0x7c50440218772 0x7e00f89628237 0x9821acc0210fa1) (w 0x7e44b801f0236 0x24bc00f80650f9d 0x17140658c048237 0xa9c2e046f59236))))) (q (q (q (q (w 0x17c08d80048b83 0x7e00f87cf125e 0x98a08dc0270fa9 0x19be44b892f0cde) (w 0x2314612801707dd 0x1f541c588a49413 0x1e2430286070fb6 0x229600f80470eb2)) (q (w 0x167c1fe88eb1379 0x99445287df083a 0x1eec44b821b0fba 0x11c3ac80931866) (w 0x29da452c789003e 0x24c132841d1292 0x7c02387890eb2 0x1d0445287e110c6))) (q (q (w 0x19402987cf0ea2 0x86c4978a090fae 0x225c337800504a6 0x11c1f88c330f76) (w 0x319c3ed48a5803e 0x173c2e685050b3e 0x1f82475c01f04ca 0x176400f49498b3e)) (q (w 0x1c0467e87d88bb3 0x23ac0c88715122e 0xec42ec87df0502 0x1f445428a99081e) (w 0x1f7450487d7114a 0x86c10a8253000a 0x30cc3dd866f0412 0x7c0238897125e)))) (q (q (q (w 0x121424382be8bb3 0x19be22e8727186e 0x19bc3e98c4306b1 0x23143eb80cb0faa) (w 0xc44b8c330f76 0x17c3e7803b006e 0x26ec3ef85d9125e 0xd663ee801f008e)) (q (w 0xd64462829b0fb1 0x7c49785d9008e 0xa6e61987bb112e 0x30dc64182530159) (w 0x9e43c08003054a 0x24bc0da89cb0536 0x176401b8897003e 0x52a056cc330f76))) (q (q (w 0x75c0a5429b86c6 0x1eec32782a486b3 0x225c05682551866 0x7e0568013003e) (w 0x7c0da89630159 0x7e4978c330f76 0x11a43ea8471188d 0x956093801e815b)) (q (w 0xe2c4c6869106dd 0x1f6c3e78741196e 0x300c0e8814a8bb3 0x25344e58b1b02d2) (w 0x1400b84fe8cdf 0x52c0b481951882 0x19bc1f88c9d0e4e 0x1eec12a801f01f6))))))) (q (q (q (q (q (q (w 0x175c27f48979866 0x311400b80471376 0x310400248a5802a 0x19bc44b88a511d7) (w 0x30cc3dd80fb07e2 0x23aa44bc01f04aa 0x181c4dd48a581f6 0x1b1c3ea813104c2)) (q (w 0xfc44528003002a 0x7c61987bb04aa 0x4b450348a5912e 0xa9410a86c70faa) (w 0x3ec00188a5112e 0x245e00f8c330f76 0x5448b829304c5 0x245e61987bb04aa))) (q (q (w 0x23944ad818b02fd 0xdcc34986950e06 0x2a1c4af83210762 0x62e00f8c330f76) (w 0x32dc3ef859f0185 0x140c28d851d0fb6 0x133c26889c3063e 0x1d6430187e10316)) (q (w 0x31b436387d50262 0x1e8448b829f0412 0x4448987510e82 0x18c0288061002e) (w 0x1eec07d83f10006 0x1f7444b801f1866 0x3ec1f888eb114a 0x30e00f8c330f76)))) (q (q (q (w 0x25344e581e90df1 0x3ec44b80c30436 0x7c12a8c330f76 0x318a061c7d300e2) (w 0x1b04224889f015a 0xdbc3498923124e 0xee422083f1003e 0x30143ed418b8186)) (q (w 0x62c224c38b0712 0x256c10482c08317 0x180c3f080ad0b3e 0x1eec06183b9003e) (w 0x1d62160c7031866 0x1dbc1918129011a 0x7c061846b08ca 0x198c111858a89a3))) (q (q (w 0xc8c30b89530b42 0x112a111c3291866 0x2954111807909a2 0xb6c17086a31086) (w 0x227c1a486c10d8a 0x7c16087d5082e 0x30c1dc844107e2 0x1c0c493818b0892)) (q (w 0x1d6404b8c8a8317 0x1e9c44f87d50262 0x30c22083f1003e 0x1dc05e89bc8583) (w 0x1f6c64588350b3e 0x18243ac88c50fc2 0x227c3ea81310c06 0xfc400f8c330f76))))) (q (q (q (q (w 0x1604061844104aa 0x1d4416080730b8a 0x18b434986a506e2 0x11240c587170d86) (w 0x1402039c36907e2 0xb6c11140bd82de 0x1a8c38088430962 0x21bc26686c10d8a)) (q (w 0x2e1c23580d9012a 0x1d645a4876f1756 0x4cc097812b0faa 0x25606183b9003e) (w 0x1ce04a80730e81 0x1cc04ac913003d 0x2561b4809480e7 0x35843b7804713e1))) (q (q (w 0x1eec06680f701da 0x366061801f1866 0x23604680e913fd 0xdbc52a832909a2) (w 0x1b0416d89230d46 0x106408283e90692 0x1d043ac81410712 0x1c6228051008e)) (q (w 0xee400f81191866 0x135a074c7d50186 0xd2423482e1011a 0xac37d84190fc2) (w 0x4a43a0806d0eb2 0x30cc3dd81050256 0x1f3c06183b90232 0x502046c01f0faa)))) (q (q (q (w 0x2c82082c01f1b02 0x1b43d281b30076 0x414023812f193a 0x3a4046876f08d6) (w 0x1eec04a87cf01b2 0x30c12a801f1866 0x1f62023c9190faa 0x1f3c363802112d6)) (q (w 0x1f54061801f012a 0x11c27387d71232 0x2da400f40218b02 0x14ea010c021008f) (w 0xec01c812d13be 0x30cc3dd8915000a 0x181c010408d803e 0x19ba010c0730fbe))) (q (q (w 0x86c00f86f9134e 0x30cc3dd8919129a 0x843ee804704aa 0x11e193836e8043) (w 0x273a039c125003d 0x2c6c12e81d1046e 0x25610d894d1396 0x112061cc330f76)) (q (w 0x1a1c267842b09aa 0xec3d083270bb2 0x1e043f080ad193a 0x9840618c4302d2) (w 0x1bdc622806d0166 0x464024899f06d2 0x1f443e980730266 0x7c61987bb0042)))))) (q (q (q (q (q (w 0x11404687d8808b 0x232c62181690f02 0x1b405980c304c2 0x267c1b486f7188a) (w 0x1cc09981190092 0x30cc3dd80210fa2 0x1b401d897d003e 0x1bdc4cf8369188a)) (q (w 0x1cc09980490232 0x1c400f80210fa2 0x1e9449e8c9c808b 0x1f543e98c4308d2) (w 0xda460b8c45008a 0x30cc3dd8049133e 0x7c08c80210fa2 0x256c21d87de80e7))) (q (q (w 0x5140148701010e 0x5045d382d10d82 0x118c08984a7098e 0xec4039845d078e) (w 0x1f841048b730542 0x1b401d80390fba 0xe2437b8369188a 0x4944cf8c170e82)) (q (w 0x1eec024821b04aa 0x46401087d11866 0x1143ea8071003e 0x81421d82348053) (w 0x1bec3c08169031e 0x311460b836900da 0x86c1308125133e 0x1f4402481190dee)))) (q (q (q (w 0x30cc3dd801f0042 0xa412a80450faa 0x287448c402980e2 0x843e880291196) (w 0x49461987bb003e 0x21e408f401f803e 0xa609c87408043 0x113a022c4db1049)) (q (w 0x7943d040498c76 0x1a6c321812080db 0x1ce15d82a080e3 0x1e9a043c8e707f5) (w 0x1d62046c759012e 0x1c41b740c38276 0x39c02482c480e3 0x3661dc844a8093))) (q (q (w 0xffa074c8cf051d 0x1c1425041058772 0x131a0c5c589024b 0x187c2dc422388c6) (w 0x107404983fa846b 0x956355858e846f 0xffa160c47116b9 0x26742f3432984aa)) (q (w 0x163c47f81208693 0x11265e784e087ff 0x11b4227832d1a5d 0xb8416d892708de) (w 0xc9c60784e10e26 0xb6427f42db8772 0x112e46185b885c3 0x216a235c9a30b71))))) (q (q (q (q (w 0x1ba42dc446d864e 0xd262a1834888df 0x2e4c0c988a709fd 0x5e40f5416582ca) (w 0x133e1ca84c682f3 0x11aa268c585089d 0x27463c446b864e 0x125226ac1210246)) (q (w 0x22043eb451b88d2 0x2de45e5828e8a3b 0x105434245858562 0xdf434244118822) (w 0x11ec24a437d8706 0x17660cb87248707 0x18b616f88730b1d 0x240a31dc59f0e35))) (q (q (w 0x81a1c9c38f0726 0x1382331cc2f009a 0x11bc297466f803e 0x14be05087a688df) (w 0x174a349c59f0b11 0x7fc5c946958422 0xc6618c83ae8d47 0x14fa1d7c97f0589)) (q (w 0x482352c3410372 0x17ea361c39514c6 0x124463e46c58d32 0x26c41f385f88d8f) (w 0xf9e15e8491170a 0x127237bc1bb17f5 0x21e4450449d870e 0x2243df46fb8142)))) (q (q (q (w 0x16c38bc01f0e03 0xb7454d81ea8e4b 0x136c0c547a5842a 0x1cd61c387348317) (w 0x1fac3f484a90fc5 0x203a3f7c7e50fde 0x30ec1fd48439266 0x216e25088e514b2)) (q (w 0x1f42082c2df0209 0x15d2439c7dd13f6 0x7c2c74879846a 0x1ff63fe8812912f) (w 0x225c355836d10e5 0x22410d87590fa2 0x1af2439c0a50166 0x1d643e787d506da))) (q (q (w 0x18b43f6436d803e 0x9fc1b6881b0ffa 0x22400f86070fa2 0xc27480a504ae) (w 0x21cc312860511ae 0x258c07b80b30436 0xcee19d853a81ef 0x1f3a1b6cc190f21)) (q (w 0x17ba312c78911e2 0x18b63c4801f0112 0x204a3dfc01f0f7d 0x25ea229c45318ae) (w 0x3dc38b47ed933a 0x6ec4b38bd481ef 0x21ce04484928ffb 0x1e7244fc1b70a6d)))))))) (q (q (q (q (q (q (q (w 0x1e0e3e6878311a2 0x124a3e6c97f11a1 0x11a44fb48a58126 0x11a43b248a78772) (w 0x23161c583708ecb 0x225608c88950bdd 0xeb2465c09707f9 0x1e421d6c14b02c2)) (q (w 0x8ce40987a30466 0x1a20bbc01502ed 0x3dc13047a397b2 0x86c01c8c7e81ef) (w 0x546ab48cf800a 0x1e22467c8cf11cf 0x12a43e948eb8242 0x1f643eb87d10fba))) (q (q (w 0x1f5c0c587dc8953 0xa5c541418b8fb2 0x245e20b84cc852f 0x96a48cc41707d1) (w 0xf1c5cc40f781ee 0x9dc12c425b85a6 0xb92497c0a902ce 0x3da172c2d7085a)) (q (w 0x48a499c16704f2 0xb1c44449538596 0x234661988d09113 0x261a4acc23d12b1) (w 0x11c4576423d847a 0xbce16882f292f7 0x1352415c2cb1055 0x7c0c542c98592)))) (q (q (q (w 0x135600f865e8317 0x1b0a262c01f0989 0x1714065465f83ee 0xb1e163865a8197) (w 0x2a2a32dc2cb128d 0xc7412f46c3803e 0xc7621d8c7684bf 0x21d24a3c2df0df5)) (q (w 0x284441487581fa 0xf345b88a6c9107 0x2be417e8b5492ff 0x267601c85d0930f) (w 0x3a24cfc2af1761 0x1dca074c8d101a6 0x1dce3388d510706 0x16e24d1c44b1481))) (q (q (w 0x1ce452c49a7999e 0x23fc44b47398ce2 0x1f3c0c684c49363 0x1eb2262c7d30faa) (w 0x2e4a4dec75f0122 0x5e24e7cb8d0326 0x62452241af835e 0x40e01b810293bf)) (q (w 0x17ba4f8cc2b1019 0xe2424a49f78122 0x1d6424e87da93f7 0x1f543e787d70fbe) (w 0x281e35e8828893b 0x1eea486c90d0241 0x12ce3e987cf0966 0x1fca504c01f0f12))))) (q (q (q (q (w 0x40c08b4a1588d2 0x28543f24103806a 0x52c4578cfe942b 0x2a640028c2f0d66) (w 0x165410b860b171e 0x18042c886090b32 0x22be16f817e8b33 0x287622e8be108c1)) (q (w 0x73411483550aa1 0x173467b85e5030e 0x167c38a87210b92 0x234c47c41cd88d2) (w 0x15464ed833d073a 0x20cc0918d290a75 0x1e243a0805f0072 0x244c1bc83a1000a))) (q (q (w 0x1f6c00f8377150a 0x102c04484050792 0x1b6427b43a18f9e 0x14fa27bc4d90942) (w 0x9ba419c53514ea 0x9b6210842704da 0x1f72137c33f1af5 0x11a463344218b36)) (q (w 0x1ec40508792884f 0x1ec404b87628b37 0x1f6a3b1c8af07f6 0x23ec0bf48f997e6) (w 0xf3400d8c2091f7 0x132c2cd4a2190fa 0x32841fd817f1322 0x1b5c440417f82fe)))) (q (q (q (w 0xe0465f44cb9826 0x266a2cdc4cd07d2 0x84408646d78076 0x1ef60fb87bc821b) (w 0x16e2438c87112e5 0x136c44046cf8d9e 0x20e43eb488185be 0xb1440249918fb6)) (q (w 0x163c4d188ff0f86 0x28ae6b284f08f87 0x1f6c3a08cb71911 0x1fc45038814945b) (w 0x3164c580c4940f 0x14a251bc19f058d 0x13ca1aac34f06aa 0x15d20c3c18702fa))) (q (q (w 0xc461878311110e 0x2304267810700e9 0x101a443c3950c5e 0x2b4a217c3c9085e) (w 0x138c1788c1b1742 0x187630e87b29473 0x18fa51ec4170ce1 0x290e0918389199e)) (q (w 0xb5a444c1a11111 0x22c2522cb27062a 0x1e9c00f84c90c86 0x7c26448b18eb2) (w 0x292600f8be8948f 0x2b6a52dc69906e5 0x223c5324a618b02 0x1afa531c4410b02)))))) (q (q (q (q (q (w 0x1a1c5a8840d05b2 0x7c3e98327015a 0x32dc64940ad8fb2 0x1c7c3ef86050fb6) (w 0x2a1c3cc8463054e 0x5143c087e1015a 0x1f6405980950fba 0x244c00a80050076)) (q (w 0x1d0400f8b690f42 0x17d45d34a65982e 0x2a1c3cc82a50226 0x1e043f045f58076) (w 0x17d462180ad02d2 0x14489805d14ca 0x1e060598095002a 0x18043ed838b0d2d))) (q (q (w 0x2cc3e980ad0fc2 0x1d04489801f0fb2 0x9dc48f40ad982e 0x1f8445e82bb18da) (w 0x10943ea46978506 0x1f7c3ac812d0932 0x51413c8277174e 0x22f62ef8265003e)) (q (w 0x118c38f8baf0fbd 0x2a14002803b150e 0x1a5c45e88e90b7e 0x8540568b1f054e) (w 0x1e041318261182e 0x2cc04a87dd003e 0x14ec5428984815b 0xa8447481db0b7e)))) (q (q (q (w 0x1a5e10a8c6d0366 0x1bdc24c840f0ba1 0x7c1328263117a 0x2cc13082790fbe) (w 0x5042a083e68f03 0x32dc63184bd0dd6 0x1e043f08c670fb6 0x9e413b87df0eb2)) (q (w 0x98c04a87dd0d2e 0x1d045b487a104c2 0x1f820a0c0b3182e 0x24f42f98c6d117a) (w 0x14150803b0a76 0x5043e9888f14c6 0x2543ee826304c2 0x76c64e41418166))) (q (q (w 0xda401d8c430a76 0xa841298913000a 0x1f743e98a63054a 0x50400a80b3012a) (w 0x17d449d86f684a7 0x1412980390076 0x45a0a0c141002a 0x26ec04282e5091e)) (q (w 0x311406485bf07c6 0x305c002899d1532 0x854149814503a6 0x1f4c477894b14ce) (w 0x504056803914c6 0x21605980950fba 0x1b3a056c7191749 0x1d0208bc01f0a7a))))) (q (q (q (q (w 0x244c3ea8c1714be 0x2ac20a0c32108c6 0x120448981170c0e 0x11441908141090a) (w 0x74e16387a68283 0x14fc595819711ce 0x14043eb8b690f42 0x5040028015002e)) (q (w 0x5c28081168283 0x11741908005002a 0x1f520a0c9130282 0x1b645f584f1125a) (w 0x14f42c784a10d32 0x50426c84e30fae 0x1d0400f89130006 0x3012129c7d100a2))) (q (q (w 0x163c3ed869917d6 0xb9600f87d11346 0x5c17282ff0fad 0x305c3a088e3002a) (w 0x25ac0a043e79226 0x11f45a5414189c6 0x1a342a0876f0cf6 0x22dc197853b090e)) (q (w 0xe1401580390faa 0x22bc002838906fe 0x1aac1d8846306e2 0x118422e87210d32) (w 0x45c19082950b1e 0x94c0a087d70a7a 0x148c2c087d107ce 0x305c3a08441003e)))) (q (q (q (w 0x1a9c05641419226 0x5041e68a9911c6 0xc844f58c04815b 0x1f520a0c7d3003e) (w 0x14ec2ab842b17d2 0x32dc30087e10282 0x1f5c1638775032e 0x7c3d0801505fe)) (q (w 0x103c056805100c2 0xec400b80130816 0x50459542539532 0x1f5423485528283) (w 0x1f6c4c887df0866 0x103c00f87d30282 0x319c4c888628283 0x164c13281410fc2))) (q (q (w 0x1e9c4a686f917be 0x2a6420783b104a6 0x4c001801f0816 0x2b400a801705fe) (w 0x1d04172891300c2 0xbfc3eb80511226 0xca2030c015002e 0x5061b983850766)) (q (w 0x39c129c6590351 0x22540e280e516fa 0x1eea172c2c70eea 0x47c3d380e7129a) (w 0x7c264864305ca 0x25341d787ba8653 0xca4050837f8f4e 0x1c00f85230f42))))))) (q (q (q (q (q (q (w 0x1f4c03087890026 0x5c17f87d70fa2 0x239c2974329802a 0x1d0400f84b31486) (w 0x1f0c4fe43858f9e 0x12da1d9c01f129a 0x1e9c050844b0282 0x1d441c287d50766)) (q (w 0x14c03287410f9e 0x1c00f87d10652 0x5c17f87d70026 0x1f4c0308789002a) (w 0x1e9c496886a8283 0x7c03284b311ce 0x1f4c03087890fae 0x1f7c5b78759081e))) (q (q (w 0x504009840b0866 0xca600a801705fe 0x1d643e9809105c9 0x148c19487a106fe) (w 0x1e243eb8007003e 0x4c5b787d300c2 0x5400b82ff0282 0x18ac2c98b7485cb)) (q (w 0x27d406680e70f76 0x14c03287410f9e 0x1843c48003003e 0x102c2078a990fa6) (w 0xb943ea81410026 0x180424e4329802e 0x2fa42ff813514de 0x1f4c3c480d50ede)))) (q (q (q (w 0x1f54009840b081e 0x184037801f05ca 0xbfc47381410652 0x2432037c015002e) (w 0x1843c48be90eee 0x1f54009840b081e 0x7c00b814105ca 0x109c47c406f80de)) (q (w 0x1eec073890d13fe 0x1f4c030878900de 0xec4009840b081e 0xb943ea81411532) (w 0x2432037c01f002e 0x12607380490522 0x6a2148c39514ed 0x23cc0f381e5038a))) (q (q (w 0x3945be86cd0cb2 0x2fa4148890d07d2 0x1eec47387a702ae 0x1bc02a87410092) (w 0xb943ea83290f42 0x102c54c840f0762 0x7c29187d30282 0x1e243eb8013000e)) (q (w 0x5400b82ff00c2 0xcf42f1845c8093 0x15443ea89db06f2 0x3341ff406f803e) (w 0x1843c4801f00de 0xffa0a0c049002e 0xb963c48291803e 0x1aa4457432980c2))))) (q (q (q (q (w 0xdfe3478411065e 0x38c1bf837b134d 0x1e9c4a687bb16f6 0x13321bfc01f0df6) (w 0x190c360812307e6 0x118c1b9869b1246 0xec4230845b0642 0x148c19480cd06fe)) (q (w 0x1e240098007003e 0x1f5c3e8844100c2 0x12461687510f9e 0x50400a801705fe) (w 0xdfe19081168653 0x22ba1c2cc2d08c2 0x3fa1d9c01f04aa 0x1e9c22b894d090e))) (q (q (w 0x3344eb84b90642 0x7c1d983b1070a 0x1e243eb80150026 0xece3ea8c2d0fa2) (w 0x240c281864b1431 0xd3c18589c3063e 0xc8425b845706f2 0x18fc4eb86d91186)) (q (w 0xe1409180cd0c7a 0x16041d883f307ae 0x1e24008801f0a46 0x103c3ea87d70fa2) (w 0x30b43a883290766 0x18402481410f9e 0x4600a801705fe 0x11743ac813701fd)))) (q (q (q (w 0x275c01083210126 0x117207fc789003e 0x1f4407f80cd06fe 0x121c3e6876e81ff) (w 0x1e9c4a687bb01fe 0xca43ea80110df6 0x7c0a087cf0ea2 0x1f4403087890026)) (q (w 0x5c17f8049185a 0x9cc0a54011802a 0x3fe08b87ce80c3 0x2324230832112ee) (w 0x27a420841178022 0x1aac25b88af06f6 0x13242c786430d32 0xac3c4801f0f9e))) (q (q (w 0xe3c5a541418faa 0xa5424a8a590e42 0xb6437d87a70196 0x1d0429d854100de) (w 0x1f543f08141009e 0x118c24384910606 0xe401d8b91166a 0x232408b83b1000a)) (q (w 0x1e24008801f0b02 0x45e27583f1015a 0x1e9c46787cd0f75 0x7c03782d90df6) (w 0x45c3b780ad0f12 0x1be01d84610762 0xcbc461834f096d 0x34c46889d70c7e)))))) (q (q (q (q (q (w 0x26c04f86190d1e 0x110400f80d30042 0x1e9a010c76f0f12 0x1eec4e581418df6) (w 0x1bc3e787510042 0xe401d84610762 0x2b43c485230056 0x1408b84eb07e2)) (q (w 0x7c3e640218022 0x1dbc3c487bb00df 0x443278020822f 0xc7e4b580048043) (w 0x4401087d709c6 0x7c4398ba48043 0x843e880ad0f12 0x124a010c0110c9e))) (q (q (w 0x4400240ad803e 0x1f5c00f84f68653 0x1e9c194815712d6 0x224529437f8fae) (w 0x14fc3c485931302 0x1e845b4805f16ea 0x843e9801f06fe 0xca6194803b0072)) (q (w 0x260420280c7016d 0xca45ba82d90b26 0x16c01b80111422 0x16c504805f12d6) (w 0x44002802100be 0x32dc11a8c12818f 0x10cc3ef86090fb6 0xdfe2a087d7003e)))) (q (q (q (w 0xe8416c84cb1389 0x1f5c30487db196e 0x1e841bf854106d2 0xb64194437f818e) (w 0x103c3dd83a1119e 0x32dc32f85fd01ce 0x1e8401087d30fb6 0xca63a0801f018e)) (q (w 0x124c3d38ce90725 0x11a43028205092a 0x266c16b87e107aa 0x1f541948cdf0aaa) (w 0x14ec26c854106fe 0xac01d803712d6 0x443a08069107e 0x7c06380210fa6))) (q (q (w 0x12034c3690f12 0x1a60088069009e 0x319401782e311c1 0xd5418283bf076e) (w 0x1c4c26d897306e6 0x1ba44618327008e 0x31e2c786b90b72 0x2d52194c5051a85)) (q (w 0xb5a1bfc4fb0baa 0x12521c2cb8b1836 0x11a4226438f803e 0xe8600f86708727) (w 0xde43ef83b3882e 0xefe30286090faa 0xf56029804d0009 0xc4c4558aaf0e01))))) (q (q (q (q (w 0x146a189c01f0752 0x1f541bc83a9803e 0xf9e30087e10c12 0x1d6422e83390625) (w 0x19c424a842508c6 0x7c62683e70fa6 0x1f7c3ea857d06f2 0xf541df87d10c0a)) (q (w 0x2b942fd43138c12 0x1a6420784250eb2 0x1f3c00f858f0ce2 0xc4c1bc87d50fbe) (w 0xefc3e886050c12 0x258450d80048627 0x17c1df87d10626 0xf1c3e943138626))) (q (q (w 0x12542078469080e 0xde419cc01f0ce2 0x18043f086090faa 0x1d642128be887ab) (w 0xf5438c80a704de 0x180400f82d30756 0x18143ef86090faa 0x1d6421286708757)) (q (w 0xf9e3ef801f014e 0x19c444b840f0d89 0x25843e783e7084f 0x18243ea83790756) (w 0x1f421d5c01f0c0a 0xde41d584518766 0x18143ef86090faa 0x23c404484268757)))) (q (q (q (w 0x1f3c213c3b30fa2 0x1f7c30487d506f2 0x7c18987a10c0a 0x1f4443983d488fb) (w 0x7c23e8961077e 0xf5600f8382877f 0x1dbc30487d506f2 0x1f841df87890756)) (q (w 0xf9c19c43ab8c02 0xce63f087df08a2 0x1f3c19c84270f11 0x1e841d583a3074a) (w 0x18043ea87df0626 0xde400f86090c0a 0xce61c486708627 0x1dba09ac1350319))) (q (q (w 0x15400243a38272 0x1f6c65b898c874b 0x278c03187888757 0x68400f85b911b6) (w 0xaac67843bf8fb2 0x8243f08731137e 0x21cc0f782630c02 0x18c3c488a303e6)) (q (w 0x236c00383bf0fb6 0x1f6400f87bb0b72 0x5cc0b3817683df 0x5de3a081df03de) (w 0x5dc0f7c0650f41 0x445804177800a 0x140bb8013002a 0x278c4b48c1282ef))))))))) (q (q (q (q (q (q (q (q (w 0x7ce3a087db196e 0x1f841c984170399 0x15ac09b86010faa 0x148c426875903e6) (w 0x1bcc1dc801f0f42 0x1d643e387d4839b 0x1f7c07b827b0c0e 0x236c5ca876f039a)) (q (w 0xa542c785b911fe 0x233c3ee87d709ce 0x16320e6c015003e 0x98c26c8209024a) (w 0x543c481cd0f46 0xee400289130026 0x5dc00f88cf0fba 0x1f4c3e883a506d2))) (q (q (w 0x3ec1ff8788824b 0xcf44678a1d019a 0x1400f8065024a 0x23aa092c3a502ee) (w 0x22da0e6c0cd01f6 0x1b7426681510b4e 0x1b0424983f707e6 0x1e2423183bd052a)) (q (w 0x116c0318441003e 0x1d4c1d8819b0346 0x824190858d0316 0x23fc0e6894b143a) (w 0x136c2708703112e 0x14274882d0fae 0x7c3d088cf0fba 0x1f643e883a502ee)))) (q (q (q (w 0x26c08f4151824a 0xcb4109807f023f 0x1b9411380630f12 0x54425487d30772) (w 0x1c0c41687d709b6 0x225c27088ff0d72 0x7c46787dd09d2 0xa0c00280070486)) (q (w 0x1f643e883a502ee 0x1960028065024a 0x19203fc5d701ed 0x1aac1fd41258006) (w 0x1d041ca867082a3 0x1f54463840f00aa 0x181c00180650fb6 0x1f6a02ac605003e))) (q (q (w 0x5de3ea874107f2 0x338a0e6c0b51365 0xd0442441f38436 0xd7c1b2857e844f) (w 0x6ac0fd81ea8557 0x51c4d7432d82da 0x17cc01f82a086cb 0x1f421c9c92116ee)) (q (w 0xb6437d43a58036 0xf9e1f5801a877f 0xfae27e8195189d 0xe9620784170749) (w 0x14da1f9c0a917fd 0xb1c26f43f798b6 0x7c40fa86150c96 0xfee0d08cb91146))))) (q (q (q (q (w 0xffe0ba84031759 0x238a213c06311b9 0xf344bf89ad0162 0x11f610b8ce288a3) (w 0x31ca249c69117cd 0x12a60db83f7192e 0x189a259c41710b9 0x25ac6aa44cb8c22)) (q (w 0x17bc03e844e89c3 0x113e2c786b901c2 0x13de16f841707f9 0xc84231897106dd) (w 0x115a27dc46108b6 0x18e419086c10446 0x13ec066812100e2 0x88e135824e80e3))) (q (q (w 0x232a1c1c3870705 0xfd41b844fb883a 0x13f635e838707eb 0x146e0b6816f0195) (w 0x6260c9818909fd 0x30321cbc397169d 0x2454042453d83ae 0x7ec14d8c9a810b)) (q (w 0x5bc0f587a50d46 0x326c29e829c8537 0x21fa29ec16f03d6 0xe2c27f836f0a06) (w 0x24141908741002e 0x31b40eb842903f2 0x1f3c0f581ed0322 0xa6c3ed816f173a)))) (q (q (q (w 0x24a40b2453f836e 0x4743a0838b0246 0x31140448005009a 0x1f3c3c4853f1772) (w 0x1f6c00f8b9d16d2 0x6dc29e81b70536 0x10a42bd8206823b 0x301c0b781eb0a76)) (q (w 0x1401d804d1936 0x5940dc800482cb 0x217a0b2c8f70026 0x258c580429b803e) (w 0x2c0405c811d02de 0x2ec08e816f0232 0x14f622588c48177 0x2ec3c48b031239))) (q (q (w 0x222c38540bb823a 0x136429fc59f0b12 0x180413f87df0fc2 0x198c5ce87890c0a) (w 0x140a48089014a 0x7c48382211602 0x1f740b2820902de 0x47405d875907e6)) (q (w 0x9dc62540a58f42 0x29435781eb045e 0x5940b780bb0eb2 0x6540d640a58f42) (w 0x5bc35781eb17b2 0x52c0ec89208177 0x85c05d8193039e 0x5940b789a909c6)))))) (q (q (q (q (q (w 0xec2bb85388327 0x90464a80050cc6 0x64c483816f1176 0x14fc3f041d9823a) (w 0x198c30286010fbe 0x31143c48089000a 0x52c1178b691602 0x594104816f003e)) (q (w 0x9fe08e81930fba 0xfce27c85db0811 0x136413f81490441 0x64c483816503b2) (w 0x277458041d9823a 0x4740b781d90372 0x1bc458041b98326 0x64c05281b90d5e))) (q (q (w 0x1e840b7811d02ca 0x4765ec8004814b 0x59605284e90072 0x2f6400287250f41) (w 0x23120c9c0a509d2 0x22943e841b98926 0x1f3c0338bbf0f12 0x1d0413d87590372)) (q (w 0x2e3c0fc87db07d6 0x2ee447b822f0296 0x7ac4e781ed0326 0x2f428182d902ca) (w 0x5bc00f84e91176 0x1e82033c0a50f42 0x31441fe40bd973a 0x40c35d876e82cb)))) (q (q (q (w 0xc5c06287e10fa6 0x8e413980b90c02 0x7ec4e5814b0462 0x1ac61780390076) (w 0x193c3e7801f0f12 0xc9434241938026 0x11bc5bd841b0826 0x16643e885d310be)) (q (w 0x6b426c8593000e 0x2e3c0f580bb032e 0x23dc3dd8209045e 0x140c0ca8193129a) (w 0x1f3c05287d9003e 0x19c5b48789017a 0x9943ef87a102de 0x40c30484c48177))) (q (q (w 0x23dc05c80c51316 0x85c118823904e6 0xdc0fd89cb0296 0x1acc61780390076) (w 0x2ec1f7801700d6 0x19c5b48789014a 0x1ae05e87a102de 0x326c3578217171d)) (q (w 0x2e4302806a8173 0x1f52035c0670f42 0x118c3ef8603089a 0x191c3f085f90bfe) (w 0x164c1f981d10fa2 0x1eec0ea83ad0b22 0x239c47b84d907de 0x140098bd9002e))))) (q (q (q (q (w 0x7c0f58c2f032e 0x2943ec87a102de 0x2f9a05cc7db00ce 0x1f6c00f8503046a) (w 0xb6429e40bb8e82 0x7c0f680bb07de 0x1f3c03587db0f42 0x70205dc741017a)) (q (w 0x2e4002814911ce 0x29405d81eb185e 0xe2c3d0816f00ce 0x2f43e7806b0fb6) (w 0x21cc5dc406b8e82 0x7c5b4878900d6 0x644030406b8f42 0x23dc02689dc8173))) (q (q (w 0x7f40a58067042e 0x2ee03587a103f2 0x163c42f86ab02c9 0x1f7c05d87d1083a) (w 0x99405c82750eb2 0x85c47b8c9b0112 0x7c0fc81fd0296 0x2e603580670f42)) (q (w 0x2e461780530009 0x1ae3d0816f00d6 0x1dba05cc49b0edd 0x32dc45140bb81ba) (w 0x59619089f28207 0x65c22e85c10541 0x150c358852b0642 0x646158871e82df)))) (q (q (q (w 0x2c2a0c9c59f0691 0x136c53c41958896 0x7064488122835b 0x11220e8c2b10ce5) (w 0x84438f87cb0886 0xbfc3ee41d58b3e 0x1194233890283b3 0x8860d0874a83f3)) (q (w 0x1ba4108820b07f5 0x13242dc822111e6 0x8c65d987dc845f 0x1ed211ac3851441) (w 0x8ca11cc767012e 0x8ce3d78be30142 0x15fa13fc0910eb1 0x121422d42ff8ace))) (q (q (w 0x5461d88150864b 0x1f721d6cbf10fb9 0xe2c3de43eb8b2e 0x1f640c987da87df) (w 0x167c37241938fc2 0x38408f43f38772 0x47e28e87da81c3 0xfee55885bd13d9)) (q (w 0xff619f8af708b1 0x1f72204c4d312dd 0xf343ee44439242 0x85e10b87dc879b) (w 0x1f7210cc2190fb9 0x16543ee444d8b76 0x119627187dc88b3 0x1f72233c58109d1))))))) (q (q (q (q (q (q (w 0x164c3ee44938b22 0x87e2c0821e8937 0x1f721e4c3c90fb9 0x86c3ee43cb8796) (w 0x134e4c587dc8437 0x1f72271c58109cd 0x27643ee44e793c2 0x13e652e87dc89d3)) (q (w 0x1f7228ec94d0fb9 0x1bb43ee45399562 0x14fe42387dc8a7b 0x1f722a8c8b30fb9) (w 0x2acc3ee4553927e 0x159e59187dc8aab 0x1f722bbca3f0fb9 0x8743ee457d96ca))) (q (q (w 0x16462c08bc8843b 0x1f722c9cbb50fb9 0x16dc3ee459594f6 0x16662c08bb68b2f) (w 0x1f722d3c58117ad 0x29343ee45b38b66 0x16ee63b87dc8b6f 0x1f722decc750fb9)) (q (w 0x1b243ee45bf990a 0x175e44687dc8b83 0x1f722edcaf30fb9 0x2c743ee45e39572) (w 0x17d65d687dc8be7 0x1f722fccc2d0fb9 0x2c4c3ee44b5896a 0x17f64e887dc8bf7)))) (q (q (q (w 0x1f7218bc3170fb9 0x2b7c3ee4627974a 0x192e36587dc8c7b 0x1f7232fca4b0fb9) (w 0x338c3ee46639a02 0x19ee5bb87dc8ce7 0xc6a347c5811611 0x27b43ee431b8b02)) (q (w 0x16a62d487dc8d23 0x223a34bc581143d 0x16041e9469b8b02 0x97e2c0825e87a7) (w 0x21ea11dc23b0fb9 0x243c3ee46a78b02 0x1abe2c088d68d53 0x1f72359c87d0fb9))) (q (q (w 0x125c3ee46bb8f0e 0x1b1641887dc892f 0x3c2160c2c10fb9 0x272c3ee40f18b02) (w 0xf462c083d08d93 0x1f72365c9a90fb9 0x233c3ee46cf9636 0x1bb62c087ee8dd7)) (q (w 0x1f720c5c5810315 0xf43ee4095812a 0x1bc62c08b50807b 0x1f7218ec31d0fb9) (w 0x239c3ee46f792fe 0x16d62da87dc8e03 0x1f72385c5811439 0x3143ee47259442))))) (q (q (q (q (w 0xe4e1c987dc818b 0x1f723a5ca390fb9 0xe143ee447d88fa 0x8601087dc870b) (w 0x1f72024c0490fb9 0x16045ff43ff87fe 0x1d9e5a687dc8ea7 0x1f72217c42f0fb9)) (q (w 0x11443ee43e787ce 0x7ce0f987dc88a3 0x1f72034c0690fb9 0x160403340118022) (w 0x8d611a87dc80cf 0x1b21fdc3fb0fb9 0x1ca43e9406d906a 0x6344b945818fae))) (q (q (w 0x7c23888708e53 0x1e061e683468eef 0x11c4158872f051d 0x19d436840dd81ba) (w 0xac64fd87ce851f 0x333233ac46b0f51 0x1fac397c5b909b6 0x1dba3c3c01f0fd2)) (q (w 0x1e8e3ec87cf12f6 0x30f233ac6750f65 0x8440c547bd8a0a 0x350c3d347c38f4e) (w 0x26fa3e3c7d70fb2 0xb446a747cd8422 0x1fbe35e87b48fbb 0x29ba418c47b0321)))) (q (q (q (w 0x95452a48358262 0x211e104897484ab 0x18e631c89230381 0x2bfa426c48715dd) (w 0x1194254485d8952 0x17862f0849490bf 0x5e60a281ab02f1 0x92a05dc0bb0fa5)) (q (w 0x1f5a0aec24d02ba 0x1b446284ef09fe 0x21e447986990a06 0x32dc00f84c90b1e) (w 0x1d041c587a10ad6 0x2da400a8017049b 0x452431c91300a2 0x15cc1b785410a4a))) (q (q (w 0x23cc379869903c6 0x7c26482950b1e 0xe2c3d0856b196e 0xec01c804b0e82) (w 0x244c5b48863000a 0x21e04381228097 0x2a7208ac59d108d 0xee417448478dc2)) (q (w 0x1a04637884685d3 0xb6446248638f6e 0x1ea43f787ae90d7 0x202c13584988fdf) (w 0x21c604b8255101a 0x167c24c82450891 0x1dac3b483b904aa 0x1122122c7550ebe)))))) (q (q (q (q (q (w 0x64c3ef42558772 0x1d564ca87e08327 0x6a23afc5430e5d 0x2d43a9476b8392) (w 0xf4e05a83d290e7 0x188243ccb6f04fd 0x1219ac6d7066a 0x2a442f7487b8152)) (q (w 0x358c417487d803e 0x1f5451e87de90ff 0x1d563aa87ba9117 0x1e22446c5ed07d5) (w 0x128c528488f9162 0x7dc44444a3931a 0x1d1c40787c11026 0x125447987af1022))) (q (q (w 0x49c38b44958992 0x128e1ca84a2824f 0x1eba264cba30991 0x7c12288711a16) (w 0x183415482ac848b 0x84406d80d70e62 0x35e0a781550f9a 0x1f4206dc0970445)) (q (w 0x18143cd4223879a 0x9d464380f68553 0x41c02142758292 0x18bc47f80750242) (w 0x151434286290b1e 0xc441ee85730a8e 0x132c004404383ee 0x48403b800b00f2)))) (q (q (q (w 0x18c405f81e50246 0x10c37f88f30c86 0xd140fb83f9098e 0x197431780748013) (w 0x68c41589e3005a 0xb2c004402d83ee 0x2aa2016c02d0013 0x1d62168043824e)) (q (w 0x8d203bcb270c41 0x2b042de82d707da 0x1da05fc4650a7a 0x1de19e804305ee) (w 0x12a2083c4330085 0x273c0a542358bfe 0x217c0db863d0406 0xe5c215420388ca))) (q (q (w 0x10c41b88d4855b 0x5b448480048597 0x9d4499814a8623 0xb4c1e7853884eb) (w 0xdfc2be8ba1072f 0x76423286090c0e 0x2e821f6c6030006 0x764304837f12d6)) (q (w 0x7a429b43f988ca 0xb4416985670bda 0x63c30486070a42 0x11940ba81d90a7e) (w 0x14e20f4c3f907da 0x1574303857d05a6 0x11642108d3517de 0x76429f818f08ca))))) (q (q (q (q (w 0x2fbc2be43f98886 0xf2423e814b0c0e 0x14fc0c7846505a6 0x11660f483f903b2) (w 0x102c28b82571119 0x11641e782d7184e 0x110c1ae838507f2 0x7a429f81d908ca)) (q (w 0x1484168859487f3 0x197c3318553184e 0x1042aa8833042e 0x14fc0c7846507f2) (w 0x120f4c1e903b2 0x14e20f4c1e907da 0xbc41e786030c0e 0x7a4232835d05ae))) (q (q (w 0x141a085b685e3 0x5146278521003a 0x182400ec4650ad2 0xd7433d84430792) (w 0x119417882d303d2 0x21742fa43418c0e 0x101c627852104ae 0x18242b4801d028a)) (q (w 0xd741c2867b0886 0xbc42a982d303d2 0x180c1a0860708ca 0x14e453583ce803b) (w 0x10430181e90c0e 0x289a020c01d0aaa 0x155402082d506ea 0x1652020c1e908ca)))) (q (q (q (w 0x14c430182d50c12 0xc7a00ec01d0082 0x181c29c83cf05fa 0x7430181e908ca) (w 0x10625389ee803b 0x31ea0f4c0e50241 0x34e435d42d58116 0x7c4e4846e85e3)) (q (w 0x63463043418a46 0xc9c220876f0586 0x148c0d087a30fc2 0x27dc3c842c386d2) (w 0x42c2eb435d8ec2 0xdd60ef806a8217 0x13fa1e4c81d0539 0x2b645b38a030a26))) (q (q (w 0x335a1e7c01b05fa 0xd8653e833d06c2 0x6ec0d98c870009 0xfe61e382d687db) (w 0x11661b789231215 0x266223ec33d09a5 0x5140d743f987f2 0x1c944c9842a835f)) (q (w 0x31a443744a7879a 0x155419087d50fa6 0x180400e857d0aae 0xec41e685d50afa) (w 0x103c1c2853f081a 0xc56c82fd0e96 0x145e232831f0997 0xbf41bf849b0819)))))))) (q (q (q (q (q (q (q (w 0x4ec537437f95b2 0x13c418385c88a43 0x1134348450b8a16 0x4a425543fb87f6) (w 0x112e00f844a889b 0x106c20983230d7d 0x7c1a24323803e 0xa5600f8294868b)) (q (w 0xe24209c41907d1 0x7a467481f88837 0x19c452c88ff0702 0x652298c01f0b1e) (w 0x7c25f81f9060e 0x52c6368308897f 0x14e65e98ab68613 0xc6229ec2fd03b1))) (q (q (w 0xddc202804f0856 0x132c00c853c8633 0x10c21d831a8033 0x10ae2258370880b) (w 0x19ec232803f17a9 0xd1448b403f8376 0x127e00f849e8897 0x944659815b0c2d)) (q (w 0x56e00f80a10982 0x29621dfc3bf13b5 0xec455144cb803e 0x16cc2f182808a7b) (w 0x7c0ab80da8a8f 0x157600f85ee8aab 0x78a0f2c01f03c9 0x7c0f341e3803e)))) (q (q (q (w 0x48e00f812283cf 0x93a090c01f0241 0x7c125424f803e 0x94600f82508497) (w 0x289224cc01f0931 0x7c2564567803e 0x15f600f8852895b 0x1282261c01f0985)) (q (w 0x7c2dc44a1803e 0x165600f87128b1f 0x2fb22d9c01f13d1 0x7c39945b9803e) (w 0x178e00f8b948bab 0x1b922f6c01f0db9 0x7c37e45ef803e 0x18be00f871a8c53))) (q (q (w 0x1caa318c01f0e3d 0x7c35f463d803e 0x12ee00f84ba8cbb 0x16ba0f0c01f03c1) (w 0x7c41c45af803e 0x198e00f883c8cbf 0x2182338c01f10a1 0x7c35e46bf803e)) (q (w 0x1b7600f88648d7b 0x18ea1adc01f06b5 0x7c16d463b803e 0x1b9600f877e85b7) (w 0x11ba1a4c01f0691 0x7c235446f803e 0x1bf600f885a88d7 0x1e0a37fc01f0ec9))))) (q (q (q (q (w 0x7c3b94713803e 0x1c6e00f87388e2f 0x2432224c01f0891 0x7c503471f803e) (w 0xebe00f83ae8e57 0xce2063c01f018d 0x7c0384339803e 0x113e00f844e80e3)) (q (w 0x8ba1c1c01f0705 0x7c39a422f803e 0x75600f81d48e67 0xfca0cac01f0329) (w 0x7c03643f3803e 0x13f600f84fc80db 0x3820e0c01f0381 0x7c44540e1803e))) (q (q (w 0x132600f84c88e6b 0xac239cc01f1061 0x7c31c42b1803e 0x1d1e00f875e8c73) (w 0x12520c8c01f0321 0x7c3f64495803e 0x1cbe00f872e8e97 0x19d23afc01f12ad)) (q (w 0x7c0c94675803e 0x57600f815c8327 0x17823b2c01f0fdd 0x7c04345e1803e) (w 0x36e00f80da810f 0xd720f4c01f03d1 0x7c12a435d803e 0x42e08586c8803f)))) (q (q (q (w 0x4562618115093d 0xe4a12ac1cd0ac1 0x243ea43938376 0x263a087d90f12) (w 0x1eec3b781a101d1 0x9bc3aa87d90f12 0x1bac33d8b9705de 0xf2c310803900ba)) (q (w 0xcfc02f87a108c2 0x1eec037876e85df 0xc17786f480df 0xe342d9841085df) (w 0x225c1c784cb11fe 0x1f4422e84630056 0x1743c4833f09a6 0x10463ea82ef0fb6))) (q (q (w 0x188c39085850fb1 0x34c52382950e96 0x121445b876f0eaa 0x118c22084bd090e) (w 0x1743c4833f08ba 0xbbc3ed86eb0f76 0x1c2a177c0370822 0xdc3af814d177e)) (q (w 0x291c47987a105de 0x119c3ec833f00be 0x2e6a208c7bb05de 0xbdc021833507c6) (w 0xcd43578410866b 0x2242d3441185de 0x225c47f87890246 0x1044177805d00be)))))) (q (q (q (q (q (w 0x161628f88b88ac3 0xa945d38ba9028a 0x2bdc01c83f90542 0x181422e899b024e) (w 0x10442b086af01fa 0x1c2a1fcc2ef067e 0x25ac2718335006e 0xcd6177833f07f2)) (q (w 0x1c2a08bc05d022d 0x49c2c843f9867e 0xc62208c2ef0006 0xcfc1fe82d105da) (w 0x3cc1fc82ee8633 0x101409f40f3822e 0xf8c5c8839d08ce 0x235418c804f00ba))) (q (q (w 0x104407980430596 0xbbc19f811700be 0xe543ea40f3866a 0x1f6c3d087410012) (w 0xac204804f0013 0xb2c322833500ba 0xcfc22e82ef0d5e 0x3ce02f80f301fa)) (q (w 0x1b5c205842d0235 0xb5c3a182cb090a 0x236412d845d024e 0xcfc00186af01fa) (w 0x1042079c0f305de 0xcfc385845d0596 0x17c01b80f305de 0x1ebc267873c81e7)))) (q (q (q (w 0x8cc3c841178f6a 0x298424a411b8f42 0x13c310837706f2 0x138c4b583c70072) (w 0x134c22e84630596 0x17c3d0886d067e 0xac004413f81e6 0x25ac436805d009e)) (q (w 0xcfc269805f09c6 0x1a0c3aa86308013 0x23fc23187130c0a 0x29845238623112e) (w 0x1d0c176826f0012 0xb2c271896b027e 0x17c3d080f308ba 0xcfc269805d0072))) (q (q (w 0x2619f8461078e 0x1ed43d983950059 0x284056402d8e7a 0x132a016c02d027f) (w 0xb6430286fb0f56 0x21b4027802d0c42 0x118c1d880090fa2 0xcfc230845d07ca)) (q (w 0xb602f87a101e6 0x21b4016813f0f5d 0xb607980090fa2 0xe3c20b82a90e75) (w 0x13c01687910996 0x243e8886d00ba 0xb619f845d08c6 0x1edc3d588fb122d))))) (q (q (q (q (w 0x18841df82d90c0a 0xb43c487d112c2 0xec422e846307ca 0x174436800908c2) (w 0x224a119c33f01e6 0x96e1df88a106f2 0x45c1ca81f71665 0x8cc12d873d0f6a)) (q (w 0x1e242a087d10f42 0x118c01680390a76 0x2423083b108ba 0x17c027805d10da) (w 0xefa08bc33f01e6 0x45c3d7811b12c2 0xf94016867b0f12 0x118422e870b0762))) (q (q (w 0x17443680090fa2 0x3cc19f804f0072 0xf543ce400980be 0x22016c7910eda) (w 0xde0028009806e 0x116a027cc3f07d1 0x2b141b8405d879a 0x14a40e48bf681e7)) (q (w 0x161208bc32718ca 0x6f430281450852 0x155c66f88d5044e 0x46e19982d10732) (w 0x225a01ec5bf0079 0x13b42b841bd8d56 0x72614a81e10de6 0x1f5c3ed8a410e81)))) (q (q (q (w 0x24c09b875883c3 0x440098752844f 0x1e941e4814a8023 0x5b60b6832d05ba) (w 0x180c254837509c5 0x6dc009816d0e02 0xcac0d240118022 0x6962a1846a82db)) (q (w 0x1c2119c0cd0d29 0x224128425b870e 0xaa6066812084df 0xbb616f8a5b112d) (w 0xbbe02187dd1489 0xe3a18cc4ed0b11 0x1a641bd836f06a2 0x22c30b432b912e))) (q (q (w 0xcb617183728117 0xcd63e980e70f75 0x240a19fc44506dd 0x7a46748531083e) (w 0x14021a8c89711fe 0x253a1bac17305fa 0x1dba0cfc199033e 0x119457f410d821a)) (q (w 0xe7630886888733 0xefe24c8ca50c81 0x16221e4c089049d 0x17f21f1c71119f2) (w 0x2c5442543e59096 0x1f621fcc5fd079a 0x1f543a0804908da 0x1bc420640498fa6))))))) (q (q (q (q (q (w 0x1d543e543fd8816 0x10262078042880b 0x1dbc3ef81910fc1 0x1643d041918f76) (w 0x10462cf85c8881b 0x1af2100c2010f41 0x1f543e788f901e6 0xd6a079c8970d32)) (q (w 0xcba1adc55d15d6 0x1572197c6130d1a 0x33437e442986a2 0xbc018846e888b) (w 0x11b6108825088c3 0x1e8224ac1fb0f41 0x4443d041ab8356 0x133e44787d48223))) (q (q (w 0x45644b81510229 0x54617882b90d75 0x1e82178c8570999 0xf2c2da42038406) (w 0xba432681f889a7 0xe8435584b1060a 0x1e3a174c8970996 0x1e343c9878b0baa)) (q (w 0xe041dd83c48963 0x239446185f108e6 0x12842c784cb0742 0xf16066871e8777) (w 0x2f42280c6a71a3d 0x14c628185cf0cca 0x30e2236c0a108d9 0xd142554557870e)))) (q (q (q (w 0x159a1a2c12f0252 0x118c22f4561882e 0x5e60fd817888bf 0x7ee3f486bd1035) (w 0x9321c8c3910741 0x1a643ed874110d6 0x32dc0f2814d112e 0x93652388f30f42)) (q (w 0x1d922b8c6430245 0x105c2d745858f56 0x169e22983a08b23 0xd42016c9d50059) (w 0x33a425f45b59426 0x173e19a8290897f 0x1d64308c1370edd 0x28428b87d08c27))) (q (q (w 0x10243e846218112 0x4ec04987588813 0x199623186308c9b 0x2c94207814d0a61) (w 0x1852298c043177e 0x10c3e8467b99d2 0xab2341c40f082e 0x1f4a156c04305ee)) (q (w 0x11dc26343af875e 0x1a04423468986f6 0x1b2c4b383168d1b 0x641188257000a) (w 0xf1212bc4650a2e 0x103c21c87c906f2 0xc5e02182f711aa 0x1bba177c33d05de))))) (q (q (w 0xe3c3f0841f0b3e 0x284c23184910996 0x334360872108ba 0x148c148806f142e) (w 0xf163e787df0f76 0x173a21cc13f0fa1 0xf162b587d5078a 0xbac2d083b50bdd)) (q (w 0x1b54345868509ba 0x284c1b9800d16f6 0x285c44b86c10d32 0x1f3c14888f10656) (w 0x76b 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,220453289410566),(4,14698537099),(8,1058469619772547207),(12,1058472920454586482),(13,118761685926023),(14,1058472921126355058),(15,522480784801194034),(16,15772377202),(17,1080987069898670224),(19,9150666050926625734753),(20,15100780560),(22,623994323614077709716646797342),(27,14698537094),(30,846779546632380530),(31,76171182131349937166835826),(32,5111746643766533032005462230925468),(33,127008090284239),(34,9150638968851158327395),(35,1504261105521393743),(36,100953571061030450631688271),(37,1302641),(39,106394770212921213385973848),(42,136903090692231),(46,990912328974418034),(48,833266547921584281),(50,117661637206154),(51,127005874872366),(52,8671005660769177288818),(53,15503646766),(54,1360182754642108454),(55,12483526687),(56,8080619713538214715423),(57,1139513521673158810),(58,1121523315238363340),(59,8892389116448727556303),(63,1121524412870746278),(66,968376736504078470),(67,396364601467592726),(69,14942002325038624227334),(70,100065759387671),(74,842273745968218226),(82,129208119910446),(86,253974),(92,1288115259294605334),(93,119857236893723),(94,1695790),(95,8892389116448727556210),(97,15100682264),(98,8154429267762761384050),(99,4243233078744349106255),(101,1035928528602734689),(107,34760565182894980355907613),(108,12765664863547799822362),(109,11437526309087280939033),(110,940939013525403961419945697309),(112,1288079527045750803),(116,270248416054075421),(120,9298276019114752237646),(121,8855446079908441407601),(123,1121499123901980838),(127,126458200178762),(129,11142914363603156426799),(130,103367400792108542871592982),(131,1121523315909517519),(133,842273747042017394),(134,47152719195987748139262007),(135,968374537145409674),(136,1121523314097201198),(138,36574212297355938035589142),(139,60149737269758787654810196241998233606),(141,72846451569883784362279086),(142,15503999114),(143,13208949747138566045766),(144,19193389082),(145,19193389078),(146,117661637206151),(147,151),(154,981868841137872989),(159,5838921759),(160,819702966440738847),(161,222104838832168),(168,6899870505871676227698),(169,13208413748962376736809),(173,51509958133631061579194132508788801546),(174,767611684168065468537604784168),(178,7505387883296789250697935456788507),(182,13355924648407215857675),(183,7708211984171665776226566818062434),(186,8523413684433464967302),(187,1585399025263312984),(188,8892366574258851537069),(191,846820507706706249576388157522),(195,1612345298024603689),(196,127006882013353),(197,1053968764427460658),(198,119857237205085),(200,9298276008122253205596),(201,9298276037814301646908),(202,481935193277063238),(207,17833574512392270791196678),(210,4612194984015260409898),(213,102815948431406),(214,896306371617738378730550288463),(215,8671005642625155195053),(220,4169432578455012507665),(222,343),(224,100955858448327420332859423),(228,34156139364758386114945066),(229,61147003124512628533347499552801423432),(230,968389382498607239),(231,98967926169768),(232,562982392370012186),(233,100062470725674),(234,37783396492986988374745143),(236,1058472919313989746),(238,118760544583766),(240,12323506031602050981967),(241,166029477404714),(242,166029477404710),(243,166029410254886),(244,157236269932555),(247,13892640814),(249,8338910223695779127410),(252,1747449987975569480),(253,8855473096551423549528),(256,132503030603822),(257,8855495628299160141870),(258,1117019163707097185),(265,17531416866987303042629638),(267,100617462112370),(268,102816485367922),(269,102816619585650),(270,8338914727845095194738),(271,100067639189619),(272,37782879731931553494065183),(273,120410684145750),(275,1013396233659867159),(279,37783101309035419481268255),(280,1017933926738837618),(281,698121168120897578),(282,9187559541825710022831),(283,12618117929806504124441),(284,8855256894083166822423),(285,76171477238698530349047922),(286,990912328639283339),(288,1040455773166362759),(290,5111781306087595994025131221123159),(293,1396146674501828646),(294,131953073455183),(295,1396146674501730326),(296,1396146124410372118),(297,14905446625006609326090),(298,118211594346631),(299,8671010166568364990578),(301,8080619722335448588319),(303,5030631863352923613366808732680307),(310,4464512927989814886425),(311,1396198901304148006),(312,2103172047373022330904),(314,1121499123834781831),(318,9298240005718076661856),(319,83566574952471),(325,1414163272303001642),(326,1414163272303001626),(327,37782326473739374294351901),(328,253978),(330,413),(331,851283145722814619),(333,66527433523256),(340,19194404895),(341,1085495068377850032),(342,1058472921126330575),(344,113256207974417),(352,563012631691485213),(353,5755866086190589894703),(354,157236270161951),(355,56628540203050),(356,1842129481448546333),(357,1040453024387555530),(359,36271058496239748084465688),(362,1841989291702673418),(365,37783175096029308653264927),(366,1085468127255675049),(368,127558852329543),(370,1294362),(372,34760380886610823061626958),(374,56630687948874),(375,5030619483347809604364507412176927),(376,157786428899416),(377,118210990121095),(380,972895730904850567),(383,623994626214584615929455706284),(388,9334894775044209459368),(392,8670987648568080588967),(393,1974481),(394,1058466323519627465),(395,4766938251352914051523433678512159),(396,111829918476949987696984103),(397,74962256293718162583183475),(398,9187464955233519591538),(399,15772434566),(401,299608995853370561062601113606),(402,1139534415481421978),(404,886401642377635721902182293551),(405,6510207053),(406,1504258905692782599),(407,32039854976035745423245318),(410,119859249930267),(412,53332220174353),(413,1062978718434410635),(415,12322843926036474355739),(416,1035891143395065898),(418,76171477148611142625271895),(419,8634062630277010899082),(420,563013732679901244),(424,2454411749915450809180565459427351),(426,1630361895557537869),(428,103915929870504),(429,7969961764346052993050),(430,8264852997332330274842),(432,76171182131347190535807111),(433,102816753819818),(434,131953543487632),(438,9298167939323516395550),(439,183623811194954),(440,183623811194950),(441,183623744045126),(442,1040455773166428295),(446,1837530776011939919),(447,72544072541012140537995378),(449,563012082338488349),(450,1058472920589369458),(455,6510313552),(456,62128917250121),(457,9335110974215608688754),(459,623996741871657931576532607090),(460,71032952232041246404968562),(462,179771359182854),(464,6510280784),(465,15100682268),(466,945830146903646297),(467,94909975052706117683920943),(468,68725987041360),(469,111230030490288337657135151),(470,9298276030114096889970),(471,14630215711),(473,66526963753040),(474,34230075347781874912824261206046269471),(477,309519467786277808306727280710),(479,6288079354822128305727094372368439),(481,34457559077345613054541842),(482,5030634339837206789988491985838111),(484,1396198901371297830),(485,120410819158130),(486,120410953375858),(487,4888632708068129704853648545235079),(488,70730241085243671794761843),(489,8043748803868984664179),(490,68725986951197),(497,4126059831970073725397927969633190445918314540),(498,8080642290365123182706),(499,76171477238713925323776114),(500,193520556769360),(501,134155586650226),(502,8670811988941159620775),(503,34155954825249060334985233),(505,4612231017210795745367),(506,12322825909438941618199),(507,9298240006267967348906),(508,8744743097464490475634),(509,9150643533480057020530),(510,981902929555538035),(511,4685796232327918672648607372460146),(514,76169189527141825707958298),(516,127007485272150),(518,13892722734),(520,13872514559911175979096),(521,1585320400987488281),(525,12986944724889436889105),(528,124258908258418),(531,1695903),(532,2454411749915450809180565459427354),(533,5369356358),(534,136903762043084),(535,968391028141899890),(536,1013431426891849943),(539,1558296054712582170),(540,14361747487),(542,1117015867454570701),(545,1062978720179241074),(546,8080110801832988860438),(547,111829881506892948152139803),(548,63779392602162),(549,66526963794007),(550,7140032177226189411709821834240087),(551,50032745373715),(552,8523382168583465590898),(553,1080987069696835665),(556,436897547735916618),(559,986399379404070995),(560,58830448975883),(562,129208120270962),(563,15705333875),(565,486447589735653418),(566,93695994163116321102151711),(567,58830449360938),(572,1837521980522823709),(574,8670956121173276180594),(575,37480131907821365445066780),(580,139103053766856),(585,134705409581170),(586,132503030833198),(587,9335110950026084720754),(588,563016481593032760),(589,124808731189362),(590,74962256289213462839754808),(591,30790016974870),(592,420),(593,37783101309056312618123281),(594,12987156414964926521435),(595,8670983145520625279090),(596,9298240006267967332527),(597,871585959134056323021737304151),(598,544983387359035417),(599,37782510941179011878084630),(600,569518312424578215683681878046),(601,12987070844371909402653),(602,8338770595064497520754),(603,1504258906229702735),(604,3247018808627060531226),(605,5301854234),(607,17780392067639157665472765989098807306),(608,11437373169657520209951),(609,66528238829624),(610,8634085152673194278943),(611,193520556802128),(612,3221610538),(613,6510313560),(614,193520556802136),(615,123157517418648),(616,104576326593708772664172570),(617,1121520566727778418),(618,8855085730906832756774),(619,34760196396652087829258262),(624,8670987648569691291822),(625,15436898419),(627,1017928977057505394),(628,1017933926604423282),(635,103367622153040725921095702),(636,9298276030116244635762),(637,12618117929805699014681),(638,12322934001328026411031),(640,614090803558139171936910303347),(645,113652235457531251960594505),(647,8855491084563197567006),(651,1058472920454709362),(653,824254950284402785),(654,842273746773524594),(656,1117016414861008953),(663,100061396852759),(664,4685796232328693161147684136353847),(668,1040449724912812182),(670,1666456670857748530),(671,1058473471284658290),(675,76472896852210410891444338),(680,124259646742642),(681,124259109585010),(682,93696215596118192817561625),(683,100949475365906288218857503),(686,2080587798),(687,1058458625931436205),(688,563016480385097815),(689,1585320401255915597),(691,68725987041368),(696,29058392086),(699,69520134538887693346340978),(702,3579064711049407315990),(704,109416273159295822887477290),(705,940939013525403965817992208413),(706,74962256262186367517638710),(711,424),(712,37481165033591828967596119),(713,1017933926738862194),(714,481935743771099215),(715,1121520564580032626),(716,6899902034917157068915),(717,15054128499941815550031),(723,8855446074956477898840),(724,581901340000777810079152406642),(725,14020088512500382261301),(727,37481165033591828967596120),(728,921139219441970303187357958226),(729,1842129483596029962),(730,7139707791294703840158286361124887),(731,71032952232058840738758770),(732,157235464626202),(733,986407080079450226),(734,1099002568590942322),(735,842274297670066290),(736,1099002566443196530),(743,14631256095),(744,14497276042),(745,32438948806682),(746,4243215057748501389391),(747,846779546565165170),(748,94012271190042),(749,842274297670320242),(752,563014282167197776),(753,157236269932573),(758,517972787932479526),(759,63779392733266),(760,1504253408134668358),(761,1121511768487010418),(762,1017928976990388338),(763,972895731106177048),(764,120410952753266),(765,8670816494190054449266),(766,986407080079573106),(774,213856219643910),(775,100615985488010),(776,15100747804),(777,15099723800),(778,213308745809960),(779,222652312666118),(780,224851335921670),(781,224853617901608),(782,8634112154473641828406),(783,3481969),(784,8671010108833265868823),(785,3547451),(786,113260301246486),(787,986406526230118514),(788,544999334170386520),(789,71032730812578761746538634),(790,10604437530),(791,68727262249052),(792,563016481593065532),(793,3350807),(794,1053967119656738954),(795,3350811),(796,15237983500606471004191),(797,563016481593196636),(798,4612194984014454849553),(800,11437499272096421175318),(801,3547423),(802,1058472370967634059),(803,4612194984015730008106),(804,220455571390504),(805,9298176929482153582706),(806,1013389636590100503),(807,1269894),(808,30829600828698431366184966),(810,3350823),(811,3186987),(813,34155733468823774910734358),(814,50033081270342),(815,544997684231733304),(816,8597218666330316988586),(817,563013732679901276),(818,995364245246730300),(820,3449143),(822,3547447),(823,416),(824,508963937799495697),(825,1017933376915914866),(826,70729761325728686972256298),(827,14020088512500852293692),(828,1288077325875011610),(829,16624648679265192862998538),(830,195168951697480),(831,3285347),(832,1824026575072108616),(833,1040445321497026649),(834,224306009833544),(835,65289927034732198289334346),(836,1585335794821357645),(838,62476251402708054973642869016728633416),(839,6936818044912748806259),(840,1099007517198532722),(841,13651153631026661310514),(843,986405978688807027),(844,3514703),(845,119861196939379),(846,3187027),(849,1085494515534741673),(850,1058470171138973835),(852,842273746303672434),(853,3514711),(856,13356005721448725102666),(857,990912328974811250),(858,83571004678233),(859,8523382168583667310797),(860,3514715),(862,62128917250127),(863,68725987016733),(865,1116992773346967574),(866,69823546729544850863652978),(867,1139531115805499549),(868,842273747041992818),(869,1058473471284396146),(871,846779546565034098),(872,11585118278274758623261),(876,3449191),(877,3481959),(878,544997684231667760),(882,6107160605),(883,3416427),(884,3481963),(885,12550856818),(886,7505070978810781986970028349177906),(887,7707625169460437423097580949741640),(890,132506587684998),(891,8523382168580378509426),(892,1035928531555958934),(894,8080367511959618904086),(895,4612122917624860860447),(896,102816619225202),(897,3416435),(898,3449203),(899,138548934877277),(900,1008893188419706926),(901,986405979695562867),(904,11437526291494759424041),(907,9298122869241979609168),(908,118208171532426),(909,9298086840444423774296),(910,36573880323514957748928556),(911,436897547735523354),(913,4169432588351825117201),(914,8670960626972531286130),(915,102816753819802),(916,856720399398518237010145697818),(917,9150666047629634240600),(918,3473467),(919,517973337956999210),(920,481918149437308975),(921,4612194984015663063088),(922,136354474942544),(923,871585959134110393705593700449),(924,4612231017210728374301),(927,355814610286403609),(931,4612203994514123972650),(933,563012083009683516),(935,436899197003194397),(936,126458200178759),(938,138550948626493),(942,1117015867252736089),(943,1360145915297783846),(945,846820506821127387566534443087),(947,8670956105778502656114),(949,10994750418568285085706),(954,56628540211247),(955,4612167953620597448730),(960,70730241089747271422132338),(963,70730646877534465519370282),(972,986391685037809803),(975,500184299868538469886584078382),(978,72844680538322124993282214),(981,9150593984536427307062),(990,108203325485551235583762470),(991,1294358),(993,8634112154473709068347),(994,106394622792125097779667036),(995,108207494967663784778072111),(1006,1117015867454496920),(1022,9298240006267967332491),(1045,216198623455862810),(1046,1040455772629557383),(1050,1117016414861123641),(1051,14832836817),(1053,9150621011629736509529),(1055,783720354011021446),(1056,10551947485560401289245),(1057,8634112177563386011744),(1058,9150593986187708997784),(1060,129758144315531),(1061,119311441690777),(1062,1013430323218956363),(1063,111225640025575111036100625),(1066,13872496542763753201752),(1068,945838393240854617),(1073,4192877687674215211631825992392432482469347382),(1075,1058466873409683663),(1076,66196141802114400809312278),(1081,7932937721842857205875),(1082,986391134678147211),(1083,1058469622188712090),(1084,68010010345069779467100183),(1085,100615582834826),(1086,990912328100995094),(1087,9298276029016866521177),(1088,886401642377635721902182555727),(1089,103366957998188231465033759),(1090,1139531116342124698),(1091,129661463554705191426285585),(1092,91277847448039477437923375),(1099,428),(1100,824256600088977543),(1101,1040450275608043655),(1102,2039932),(1103,1062978719843836079),(1104,157236001693727),(1105,1360145915297792047),(1107,309519770017737215012013072406),(1108,4237642543515028428393852329292736487647207468),(1110,129758144094347),(1111,12618036865563303231567),(1114,10536878104),(1115,121504357154906),(1119,1139513522008596634),(1120,3514721),(1121,3481935),(1122,1504264403250888721),(1123,972895730905047175),(1126,3416379),(1128,157234122448925),(1129,1013431426891784399),(1130,1040449725382910154),(1133,3481903),(1134,13892837510),(1135,8486326530506415587462),(1136,3099395317538511470598),(1137,120407194820742),(1140,8080516178031825715357),(1142,1135043461982617789),(1144,43433863667734),(1145,3547439),(1146,1139531114798727325),(1148,131955220553809),(1150,3416445),(1151,3514655),(1152,1121496924475826326),(1153,213310893555784),(1156,1058470171944280203),(1160,102816082649222),(1162,102815008776326),(1163,1585333595798208599),(1164,1585333595798167632),(1165,1974392),(1169,3383631),(1170,2892111),(1171,3416411),(1173,1085494517078286505),(1175,824256599686324359),(1176,13208413754460270542886),(1178,9298276030114432434290),(1179,1135030266030686301),(1180,72846304000435343800713352),(1182,129206173802669),(1184,13892837514),(1185,1135028614817284268),(1186,8486484158686758821927),(1187,3800421137437027655711),(1188,138546586230899),(1189,8633918497494601515146),(1192,32340684347767820887670790),(1193,157233317142550),(1194,13872496542762679066649),(1196,1053963273782313099),(1197,13651153631026661179442),(1198,9298167940976408625341),(1199,990912328639144095),(1200,132505379938511),(1202,14020088509751603503133),(1203,129207784136843),(1205,15772434571),(1206,28110587807869520008265734),(1209,12765628834750780792858),(1210,134154512908402),(1211,1058466323049865370),(1212,13892837422),(1214,123709756620954),(1216,1035946125889749142),(1217,69521167673662056447795350),(1219,74962256293718162582790279),(1220,972895730905194646),(1223,120410617757835),(1225,1058469622188753101),(1227,1058448728715944075),(1231,14020088509751536082989),(1232,2039904),(1234,1843324),(1237,118211594494102),(1238,120410617782426),(1240,287),(1242,968389382498336906),(1243,8523382168583801094294),(1244,8302021240799134081227),(1245,136351858401432),(1246,8043600154838469697559),(1248,508960090113040454),(1249,123709890977992),(1251,123703447691379),(1252,128658296430691),(1254,977398780709625990),(1255,1040455770481967273),(1257,1139539913039519898),(1258,8855364983771751915550),(1261,1058466322915647686),(1262,118209782145162),(1263,100617193595030),(1265,11142342353119804121105),(1266,15100796952),(1267,1098993770350174322),(1271,8634067138824709456076),(1272,9298212975317508284491),(1276,12765583798204147130397),(1280,1117019166458962054),(1282,1040449725517127830),(1285,26297235985448724523532298),(1286,13577312604388663763017),(1287,13577312604388730871887),(1289,1585333595798102089),(1290,9298140911124588765262),(1291,3383355),(1297,100616656593031),(1300,129206509461638),(1301,7261360160768925175141195976376392),(1302,111230030490288337657126959),(1303,1058466873409265803),(1304,113813010128967),(1305,114363102478471),(1306,118211594543239),(1307,463903200903553035),(1309,1585329197751697487),(1314,1058466323519627468),(1315,432),(1316,138553095626840),(1319,916142128071627735384957280306),(1320,12987070839973862924305),(1323,1058466873409683661),(1328,842273197286178931),(1335,136351656902713),(1336,120960976576539),(1337,1040449725516931207),(1339,2072688),(1340,109412398870107956041179215),(1344,12618009843415447429145),(1345,96768768688283),(1346,14497276039),(1348,1058466873409667279),(1351,111225787599529900205940815),(1353,118207567044691),(1354,12765709898993713274909),(1356,14430126215),(1358,931039717331005828323848421448),(1363,114852565094406983399596124),(1370,972895730301067417),(1375,222108463186019),(1376,1085496717980950733),(1377,1585329197751664719),(1378,118207567044679),(1379,1630361895557636173),(1381,1040450275608043658),(1383,1058466873409495179),(1385,127008761258150),(1393,1058449279075721355),(1394,118207768879242),(1396,13577366650333038387277),(1402,139100906021032),(1403,121510733349021),(1404,1040450275608092807),(1410,1085496717980852429),(1411,1040450275608289415),(1414,17531343052985563827470346),(1416,911193692718559914615343013959),(1419,118211594469399),(1420,986403230916870298),(1426,1044962122311327951),(1428,9335110971468507898056),(1431,1040450275608494287),(1432,1103511116020621519),(1434,986399382491603098),(1435,129207784521867),(1436,129207784562827),(1437,1040445877025063113),(1438,25995004526041467670028294),(1440,1504264404458922058),(1441,36272091640008665385730100),(1443,127006881923177),(1445,7707625170669437038695704552898632),(1447,1058460275534569670),(1449,500916249596007452945182734355896176640080),(1452,968374537145409671),(1453,508960090113040458),(1466,1058448728716075162),(1468,14020088505352482938909),(1469,1842004685268148230),(1470,1824007878944710662),(1472,102816485294234),(1473,13651153631026661310546),(1479,132503232192687),(1480,1058466873409249419),(1481,1040428282691272873),(1487,1121523865061097589),(1492,1135011021960126620),(1501,10671595544),(1502,1135039063399309484),(1504,716158660535656537),(1505,1040449725651321031),(1506,69823804979453883109982342),(1507,1666447868322136114),(1510,129204025663563),(1512,11437499272096421175334),(1513,128107534688406),(1516,15503999111),(1517,13651396827605965365330),(1522,11585118260682304167978),(1523,13577312602188029493265),(1525,12322888965331752706065),(1527,1085496717980573866),(1530,164378196393990),(1531,17531121683048928624328710),(1532,3039585),(1534,846779546095444138),(1538,1974368),(1539,101716571013289),(1540,100616522227758),(1542,842274846889312426),(1544,1302574),(1545,13577348635934797389872),(1546,13355929156955920621615),(1547,1302673),(1550,1121523315976298665),(1552,129207314768006),(1562,7895918098815776399390),(1563,846779546028163206),(1567,9298086833846011830353),(1570,12349530247),(1572,13356577678601401155626),(1578,9298212923639857995875),(1582,8634098664021563957402),(1587,1974396),(1590,842273747646120104),(1591,9150404784419448447030),(1592,13872496542763753201720),(1596,1841989291971141638),(1598,990912328102273181),(1600,1058466323049701515),(1601,6899906535768945041562),(1603,6899911046515666509959),(1606,1044962121572728967),(1612,120410617364555),(1614,8523238036351483216022),(1615,968375087236694151),(1619,8486430115490425069607),(1620,8265123242997524987979),(1627,131951059410991),(1631,1837537373954220104),(1633,13872496542762075299913),(1634,15089702393262884872232),(1635,1842038771873669164),(1636,123617277286611945135743031),(1640,15053002578592818323462),(1641,299610809242095478857383075846),(1644,1751932692720738310),(1646,1139539912234213546),(1648,1085496717511073962),(1652,1751930493697449994),(1658,117581244339748101895807014),(1661,8195009592078595304595239553302568),(1670,103916399558813),(1675,74962256293718162583183510),(1676,1085496717980688557),(1685,13023865240132715667473),(1689,981871590655615111),(1693,940910601039015841510602686524),(1695,9298212975316300472413),(1700,10671595536),(1705,9298240005716868702286),(1711,940872213253382008009491488797),(1715,11585118260681968443421),(1721,12322934004627232448591),(1731,1139513521807270022),(1741,10268844060)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568064 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10e442583cf0009 0xed403387a7099e 0xf1419083370686 0x148c2e784eb0232) (w 0xed63ea87df0f76 0x38c06f84731415 0xa4419584cb0776 0x14bc05643c58f9e)) (q (w 0x1f4420b83c4879f 0xed430080bf0fc2 0x1f7c3dd85cf0882 0x2e4456540bf8faa) (w 0x1f443ac88d10ede 0x103c212846311fe 0x1af41c788970e6a 0x23e43ef87bb0b9e))) (q (q (w 0x1f3c05f87db0faa 0x1f541778064817f 0xbbe2e780bf0012 0x12e218bc33d062d) (w 0x21a4066857d1462 0xc5c3e884170142 0x46417787a7099e 0x2fc19e87d50fbe)) (q (w 0x234c59d40bf8b9e 0x89c17542ef9386 0xc140068b7b0d16 0x1174190836f06e6) (w 0x225c06684870d32 0x13ac478829100de 0x1f3c3dd80bf0b9e 0x22dc3aa867680df)))) (q (q (q (w 0x11042318487090a 0x9040024227897a 0xec426c8993047a 0x1f842cf895b0b12) (w 0x1c8438282270c06 0x173c05f8a170942 0x1eec3d382110fbe 0x1e8403387a70872)) (q (w 0x34c309406f80de 0x1eec47882910126 0x2fc12b87d100d6 0x8f603787cf0b9e) (w 0x8f43d386210f7d 0x21f2037c11900de 0x1f4403287a70142 0xcf400482ad05de))) (q (q (w 0x1be2e780bf00de 0x194205fc2f51271 0x17c211ec17b0016 0x1d7a12bc3571622) (w 0x38c06f88a3047a 0x90c033829111e2 0x291c47987cf09d6 0x1a1420f859a80cf)) (q (w 0x57211ec6891426 0x331c2e58bd10302 0x267c110823d0caa 0x319c0aec2110b3e) (w 0x128433480670f4e 0xa5436087150e42 0x1eec3ef87d90f9e 0x11fa0c0c4eb00de))))) (q (q (q (q (w 0x107c12b822191a2 0x6043ed86bd1476 0x284c03387a702ba 0x119c2e7844109d6) (w 0x1f543ec87df0f76 0x1c5437986c10f9e 0x1a6447f82950e42 0x1bc2508669112e)) (q (w 0x57e329815e82bb 0x120c0ccc310c5 0x95e0048467105a 0xe8442583790d6d) (w 0x10c298840f14de 0xbbe45087d085d7 0x173c523864305d6 0x1eec0ae806f08ce))) (q (q (w 0x95c3d387d50fbe 0x57603785cf02ba 0x241e689dd1409 0x118c066805c84af) (w 0x281404484cb0aba 0xbae02183cd081e 0x27c1c0847511c1 0x132c19580cf01a2)) (q (w 0x33e14888f10766 0x254a068c9590009 0x1b14044840f05e2 0x2bdc245848f1356) (w 0xf3453980d108c6 0xbd631387d085e3 0x167429584d907d5 0xc160ce899f0a96)))) (q (q (q (w 0x105c1b7c4450ab9 0x1dba222c0a1076b 0x1804178875501d2 0x6843ea85cf02ba) (w 0x1ac03787d90f76 0x1b7c1f08a9c81d3 0x27c38a8cd908fe 0xa441c083c50996)) (q (w 0x33c05682950656 0x3a43e88735082e 0x173c22084eb0ad6 0x1f543ef87bb02ba) (w 0x1c2067c06b0f9e 0x33c47c87350446 0x1f3c3ea85cf02ba 0x2412b806480e3))) (q (q (w 0x173c0ae8071019f 0x27404c861880e3 0x2b1c11040e9815a 0x1f6c35e8a3b083e) (w 0x3a411e87e10c02 0x110410e84d902da 0x23fc3d387d90f76 0x284c33786e7112e)) (q (w 0x10e414a86c10f9e 0x1f7c2e7815d0f4e 0x5b603887d500de 0xbac110c4450fa1) (w 0x1e9c3ea87df02ba 0x1c62e7816d00e2 0x180c038415d8c12 0x1eec03387d882db)))))) (q (q (q (q (q (w 0x10c4362406780de 0x344111c4810906 0x57a12bc3cd14e6 0x1d7c0f1861702f6) (w 0x23cc07180df013e 0x1f44523829111e2 0x1ac3e781a104ae 0x13ac03387bb0fb2)) (q (w 0x90c038806f0b9e 0x1d544f1802880cf 0x1eec3ec81930342 0x1f6c3d08a4711e6) (w 0x1c40b6815d0a02 0x19a014c06f08ce 0xa62e78029019e 0x16e2033c27f0d85))) (q (q (w 0x9fc05640cf81a6 0x1c4067876f026e 0x23fc3d387cf0f76 0x1e9a067c029112e) (w 0x26e4359406780ce 0x2e20afc0430446 0x19c05088ff026e 0x57418d87d1112e)) (q (w 0x1bc23380cf00e2 0xa43d387bb0422 0x19c0af843880cf 0x1c42e780cf0f4e) (w 0xec40b240298052 0x1bcc20f8b5280cf 0x284c20f81ca80e3 0x2e61c386bd1476)))) (q (q (q (w 0x159c20f84230ddd 0xa5439084690752 0x5765068cbe819f 0x57e1aa85450add) (w 0x71c2ae867b04e1 0x14a43978033050e 0x8a425086d9030e 0x33422e833482cb)) (q (w 0x50c047808a82db 0xcc14381c70aba 0x61c294872f02ca 0xce11484a10db2) (w 0x334a045c9db075d 0xe3c1d0856f06ae 0x3c04583790e6a 0x141408f84f305b2))) (q (q (w 0x1bcc3eb87df0fb6 0x1f5425086d9052a 0x164270400f8f9e 0x13442e94059866a) (w 0xcf40cb87d3066a 0x1eec29a85370642 0x482045c8970d72 0x15bc1ca874100b2)) (q (w 0x1f3c007808b0a82 0x1eec27187d50172 0x1f5c3ef87db0a0a 0x23fc14a86f30d82) (w 0x148c0148c67112e 0x19c0b6400f934a 0x34c3b78491110a 0x1c143dd80cd066a))))) (q (q (q (q (w 0x48433786e70942 0x23fc3f089c90fb2 0x3e014800f112e 0xec4142866508b5) (w 0x1c142cf85ef0b12 0x293a02cc0cd0942 0x18ec2f38463050a 0x1e9a033c0cd0b3e)) (q (w 0x18640748007040a 0x150404587cf047a 0x38c06f805900ce 0x3c3ef87bb09c6) (w 0x1c1414a87210d82 0x2ad202cc0290942 0x5f43d384f505b2 0x32fc3ac8143198e))) (q (q (w 0x108c21287d10d02 0x172c2e4840f082e 0x11dc23982af0e3a 0x1eec31d85e70b56) (w 0xa5439087150b3e 0x482045c4a10db2 0x167c06787d300b2 0x225c47f87df001e)) (q (w 0x166602856b0a46 0x32c0038cd90521 0x240c3428cc70f4e 0x2ba420f84230a9e) (w 0x141437987bb0116 0x18a414a871518e2 0x167c01487d70fb6 0x22d2047c7df001e)))) (q (q (q (w 0x19c2a6854f04da 0x1eec19a80d30ede 0x128438282950e42 0x18a4638808f0242) (w 0x167c3eb80590fb6 0xa5438a87df001e 0x166014889711fe 0x38c142896d0c61)) (q (w 0x1724239871c80cf 0x15740448859099a 0x32c2a4800700ce 0x1c5436087d70116) (w 0xa54390859f133e 0x30141d887bb041e 0x1c5428587d90f86 0x17bc3eb84a10db2))) (q (q (w 0x167c02c818b1392 0x1eec3ef800f052a 0x150c01940678052 0x19c3ed819318e2) (w 0x1b9c02c89c90fb2 0x1eec14a866f0e2a 0x167c2ef80290fae 0x28ea007c7df001e)) (q (w 0xbd2019c387067e 0x197a02cc0890142 0x17f44c1840f04ca 0x7340024067879a) (w 0x1c92045c009079a 0x2b0c51d840f08c6 0x13dc561881a811f 0xde45444165882e))))))) (q (q (q (q (q (q (w 0x245c48c846302db 0x8f4003861882f7 0x14c3d0417d8196 0x159c207835a80a7) (w 0xc4197418788d2 0x27c25b8373069e 0x129c23185e883c7 0x8c44ba84e50b3a)) (q (w 0x233447e828d0412 0x262416b4205879a 0x5840a5420f9096 0x85e12e8261042e) (w 0x81623e80cd0409 0x8f40be80e90f4d 0x3c010417d8fc2 0x1c41c742298b9e))) (q (q (w 0x16a2038c2950d7a 0x22ba12bc3cd1356 0x1741d887d1082e 0x1dbc0be8491110a) (w 0x33406980e301be 0xa5436087d70f76 0x1f7c09088970d56 0x225c47f800f0b9e)) (q (w 0x22c10e417d8052 0x9b603287a68117 0x1f4420b836f0142 0x5f43e780090116) (w 0x139400785cf0fbe 0x1dba0bec2290052 0x334069845b090e 0x182403387da84e3)))) (q (q (q (w 0x874138855d0112 0x19e3eb87bb079a 0x34c176884d0edd 0x19c3e885b9019a) (w 0x23fc3eb87bb0f9e 0x8dc45a4067912e 0x34c138876f0762 0x19e413640d38faa)) (q (w 0x2404587d101a6 0x1aac0be87d500ce 0x8a4272889711fe 0x3c3dd87df0b9e) (w 0x27c191400f8052 0x175416f80e1020a 0x19e44b86ab11fe 0x22e21b8bcd0bd5))) (q (q (w 0x34e16683530395 0x3a070c605001d 0x190c0e041058bfe 0x5f636089230d9a) (w 0x2b20e5c1731919 0x8a644b869909fa 0x103c23185bb01a1 0xf3435e8a3b011e)) (q (w 0xb3c16a80ac81a3 0x102c1e38bc284db 0xb143ab4271880e 0x1f44021843b137a) (w 0xa6a13fc0a10122 0x25da142c14d168e 0x212c138428d8762 0xa6e21e838484e3))))) (q (q (q (q (w 0x15c2162c67d09b9 0xfa407386cd137a 0x67c11942cd8e3e 0xec41de822b12ee) (w 0x16342c48155029e 0x127c334870508da 0x55605082110942 0xb820cfc471051d)) (q (w 0x2f9c462814d0a06 0xf6c1e0428f83ca 0x2d2a167c58d0b12 0x118c1c782d5871a) (w 0x1c84296832108ba 0x150c33786e7052a 0x6740ad834885c3 0x19a41708289050e))) (q (q (w 0xed406f80e30942 0x33405086fd082a 0x20140c3882082b7 0xa1e20f8a2a833b) (w 0xe3a144c09d0159 0x942069c38d01a6 0xe42170c8f1194e 0xf6426542ed8846)) (q (w 0x8ac22483c107ae 0x2f440cc81830286 0x13740ab82c70eea 0x185c36a86a1059e) (w 0x39c108809d16f6 0x1c1433480df01c6 0x13844a240df8942 0x38e3d082e104a2)))) (q (q (q (w 0x19a407180a101bd 0x1e8429180e70942 0xb9a06fc21109c6 0x28404e8099073a) (w 0x71430b825281c7 0x2741638775005e 0x1bcc06940e78132 0xc45a040d3852a)) (q (w 0x49c10740318242 0x60e67083e4824f 0x230426589170811 0x684163420f912e) (w 0x33e2cf80ce8457 0x1adc198835f0d65 0x7de0fb84a284a7 0x8ca170c4170d79))) (q (q (w 0xd0c3854233832e 0xdb41c740f981f2 0x331c1df42e793aa 0xec43e884dd0daa) (w 0x256c00f8589055e 0x844275859f03aa 0x12843828a470cda 0x23cc06b875e803f)) (q (w 0x35cc3e840d7948e 0x34c48141d5811e 0x34e17685af083e 0x1af4229812f0471) (w 0x1aac20b83b302ca 0x15520b2c8971182 0x1f1211cc6ad0cda 0x114405389ef08c6)))))) (q (q (q (q (q (w 0x8741e684e50dee 0x1b4c26f846e85e3 0xeec340836b05be 0x284c1d98417122e) (w 0xeea17ac8971182 0x11ec5bc43238ace 0xe541ea432f8a86 0x104c10e87d08663)) (q (w 0x118c0b689368693 0x225c46084cd0742 0xec464c846e82db 0xd3e25087050b1a) (w 0xd4e54087630eb5 0x167c5e883190b95 0xacc5a143198422 0x5860b087a08567))) (q (q (w 0x1e820dbc1b70f41 0x58c3d0417182e2 0xd560ef883e82c7 0x1e820f5c1eb0f41) (w 0x77c0df41ff83fe 0x6d60da87a0837f 0x1e8202dc05b0f41 0x1343d0405f80be)) (q (w 0x7f60fe87a0809b 0x1e821adc1df0aed 0x77c46f435f9256 0xdb62cc87a086d7) (w 0x2f120bac1df02e9 0x2e4c3d0436f83be 0xe165fe87a08703 0x1e821c8cb8f0f41)))) (q (q (q (w 0x301c3d0439d9506 0xef631587a08777 0x1e821dfc8990f41 0x22b43d043c596b2) (w 0xf6e60687a087b3 0x1e821f0c1df09c1 0x30dc3d042dd85ba 0x102648487a087cb)) (q (w 0x252a21bcc1d0f41 0x9043d0443d83be 0x43e08787a08483 0x1be2222c6610f41) (w 0x2dd43d0445183be 0x11d644f87a088db 0x1e8223dc6a50f41 0x21d43d0447f8d46))) (q (q (w 0xa5e14b87a08907 0x1e82242c7a50f41 0x77c1ff4487939e 0x122e25487a087ff) (w 0x1b2247cd870f41 0x146c3d0406d83be 0x128e48887a08923 0x1e820bcc1790f41)) (q (w 0xc443d04235846a 0x5460a887a08623 0x46a0d7c1af0f41 0x77c126411b83be) (w 0xe660ef8398849b 0x37a008c0110f41 0x85c3d040df83be 0x85e43987a083bf))))) (q (q (q (q (w 0x129e1f0853d10cd 0xf8c0cc82af0515 0x19b4311870504ce 0x84452384a10932) (w 0xc1410487308517 0xb6414242af855e 0x11e1c58046850b 0x1f42182c00f0f11)) (q (w 0x15c3a043e382f6 0x15042b783950953 0x25e225bc5050a6e 0x1bcc25b8197058e) (w 0x1f5c3ea87db142e 0x1f7c27183050f76 0x23e403887ce896f 0x148c3eb87d50fb6))) (q (q (w 0x1f7c25b80718bbe 0xbe400244b78c02 0x16442d787d1081e 0x33d217cc7d700b6) (w 0x141425080d30db2 0x55c2ef852301a7 0x1f7c3ea87db05f2 0xc1425b85df0fae)) (q (w 0x1c630087df00e2 0x187c4bc884f0951 0x1f5c3ea87db0e5a 0xc6217cc3050f76) (w 0x32fc2b7808f1992 0x1b0438a866d0e0a 0xbb41c7861f0fa2 0x59414a8a470942)))) (q (q (q (w 0x14141d4872d0fa6 0x1f6c47c87e10f9e 0x90c3dd87d70faa 0x1f7c17c8071060a) (w 0x49e2178126811f 0x29240b680ef08f9 0x2240938759084a 0x1f5418c824f0236)) (q (w 0x291c33682950e2a 0x1eec3f084a10e0a 0xf843e9416582ae 0x5b629184e3019e) (w 0x29bc053811b024d 0x292208dc24302ca 0x46c3e8841702f6 0xa54360897902da))) (q (q (w 0x1f5c047856b060a 0x23e03887e10faa 0x1f443a884170645 0x59660883048237) (w 0x13d4163850d1989 0x1ec105861905c6 0x291c336824b049e 0x28dc0ab84a10db2)) (q (w 0x331c0cc82c682db 0x1b0411e816502da 0x1f8404787cf052a 0x1c43dd87d70faa) (w 0x23e30180718fbe 0x2ec23885d90115 0x1ae414a87210fa6 0x17f2045c76f112e)))))))) (q (q (q (q (q (q (q (w 0x1d6420e87d10e32 0x4b43aa808b0262 0x1c5432f8319081e 0x1c14523866d052a) (w 0x20d43f087bb0942 0xc1402d80710fae 0x182404787db0486 0x81412b40bb80e2)) (q (w 0x22c098808d0fa2 0x93c044812d0eaa 0x1c5433782430632 0x1c14523866d052a) (w 0x1f843eb87bb0942 0x90c3eb8157106a 0x23c05d830500e2 0x22e2ff80718fbe))) (q (q (w 0x702047c8a10f11 0x140c5cf40bb8716 0xb641d884f50892 0x944044840b080e) (w 0x128436c8a470cda 0x138c0f7831e82db 0x23e42f08a0e8333 0x163427681990f9e)) (q (w 0x10ec20383b10892 0x1f4404480910eb2 0x8442608bd10c82 0x291c33682950de6) (w 0x1f5c03884a10e0a 0x70604587e10fb6 0x2440b6843b0eb1 0x23c3e880ad048e)))) (q (q (q (w 0x1c452386430422 0x70413287890fae 0x7063dd87d50f12 0x1dba102c361006d) (w 0x160c105ca511a92 0x93e3ed87e10fa6 0xa420e0cc110381 0x1f54121878901be)) (q (w 0x93a06fc1c10f76 0x1eec271808b07c2 0x188c14a87210d82 0x93e44b86b9148e) (w 0x35cc132816d0fa1 0x55c35e8bd1081e 0x8443eb87db0f9e 0x225c34c8a470cda))) (q (q (w 0x1f543dd80df049e 0x1d0206fc0710382 0x2ee21981390176 0x37e038860701bd) (w 0x1f4c19a81870fa1 0x1e243ea8021011e 0x22c3f08a470c86 0xb9c3c8408f81be)) (q (w 0x1c4303808e8273 0x37e06f8020811f 0x1f843e98a510951 0x5b614a86c10fb6) (w 0x1f8447c83a90fa5 0x1f5406f816d0383 0x1c4303808f0116 0x1f4c19a81868117))))) (q (q (q (q (w 0x37e5dd876e811f 0x1c6045860500e1 0x1f4a045c1ef0009 0x1e2405087d5114e) (w 0x23420c84d6849f 0x95e3b781290eb2 0x1e2209fc13f0f11 0xac43a042f9875e)) (q (w 0x1e2218fc7070633 0x105c174436192f2 0xba63ef87d50fa6 0xe2e038806f0f11) (w 0x1af43a7842501bd 0x1f6c47c87cf0fa6 0xe2a1d7c7df0faa 0xb843e7438b9822))) (q (q (w 0xb863ef87d50fb6 0x10ce3e884ad13c9 0x3ca04bc0970ed1 0x1a0c2128759014e) (w 0x1f6c3ea812b02ee 0x1af40bd82e888e3 0x1f543ef841705c2 0x129c079417b8fb6)) (q (w 0x1f6c25087050912 0x83c47c447d8a72 0x1dbc3e9818d0e9e 0x23e421283a0841f) (w 0x2240a6847c8913 0x19b4108849f17a2 0x1dbc39c87e1148e 0x285c3608471041e)))) (q (q (q (w 0x14ea23ec0710faa 0x156c4e983370466 0x11f453780a704e2 0x1dbc39c87e1041e) (w 0x1b040bd87d108e2 0x90c3ef87d5142e 0x1bc1c5878909d6 0x1e22119c7bb00e2)) (q (w 0x8cc038806f025a 0x118c53887d288fb 0x644086895b03a2 0x8cc10886030fc2) (w 0x1eec25087050fbe 0xa2a086c47d0ede 0x17da0e8c7e10b3e 0xa2c4aa83b1081e))) (q (q (w 0x18043f0859f12b6 0x84403884eb0a46 0x1c143dd8a170e2a 0x18040e842338942) (w 0x148c11987d1082e 0x1eec086838b09d6 0x1c403787890fbe 0x2be400241d18faa)) (q (w 0x103c1138a2f0467 0x167c00f828b0fa6 0x13ac29186010fc2 0x1eec50b872100e2) (w 0x1f7c086838b0866 0x844038806f0f12 0x2cd200fc1d10f76 0x16c002406f81de)))))) (q (q (q (q (q (w 0x641ff851680b7 0x119408e410d88ca 0x1c400f846512d6 0x1f820e8c5ff003f) (w 0x7043ea4227849e 0x10ec1bc82cc849f 0x10c46a87d5081e 0xa2e00f80710486)) (q (w 0x2b2166c1d1049d 0x1c4121878904fe 0xe2e00f8a470c86 0x1f6c3e986d10415) (w 0x291c36086230fc2 0xe2c3dd8211052a 0x22a105c1d10faa 0xa2c3c4438b8012))) (q (q (w 0x1c403a8c110666 0x1d63dd838b003e 0x89c1dc819f04ad 0x84423480750fa2) (w 0x1eec3ea87e10fa6 0x1d61c581d10486 0xde42538bf907d1 0x10c46a82cb081e)) (q (w 0x238c146419f867a 0x1c143c4858d00c6 0xf8426c84a102aa 0x8440cf87d10422) (w 0x1d410587d50f76 0x1d600f860500e2 0x556342830706e1 0x291c321803101d1)))) (q (q (q (w 0xb120cfc8970d32 0xec43e8858d082a 0x1e24077845b0466 0x11dc5c88155033e) (w 0xf7434c870508c6 0x12841c7876f081e 0x23e41c186bd112e 0x1f543f087db0f9e)) (q (w 0x1eec10884eb0a46 0xb3403a81d100e2 0x181c00f860500ea 0x10343a04075803e) (w 0x1f6c3e984af072a 0x2b20aac7d50fc2 0x1c403a87890c42 0x1dbc1ca8d4883a3))) (q (q (w 0x1f6c3e982c10752 0x1eec23282050fc2 0x1c400f85ff0faa 0x742105c1d100ea) (w 0x104c06f42279822 0x1f6c3e788f90706 0x1f5414a86c10fc2 0x82c113810d0fa2)) (q (w 0x7c03a85ff03a2 0x7c303824300e2 0xc1200fc01f0c0a 0x57451d40718bfe) (w 0x1e243ec8543033e 0x1f543f087db0f9e 0xa5437986c10fae 0x7c1c5807100eb))))) (q (q (q (q (w 0x57617c87ba821b 0xe943ef410d821a 0xec422d88e30bfe 0xe841c7858d08c6) (w 0x1c143ea88f91392 0x2e440c41d18942 0x204441188250fd6 0x2e614a86f30d82)) (q (w 0x1eec108897903a1 0xeba0e8c01f021a 0x4344bc81d10bfe 0x3bc20241d18f76) (w 0xc8422f420b819a 0x27243588a3b0b1a 0x1f843ed87cf0fb2 0x1c1414a86c10faa))) (q (q (w 0x89e33786e70942 0x43400f820b12f2 0x82e0e887bb0422 0x82c12789790219) (w 0x746301810d83a2 0x7443f089c70f85 0x1eec086801f0486 0x1f4c0d687d8821b)) (q (w 0x1f5c3f087db0f9e 0x22242b68c1483a3 0x1f6c3ec89c90f8e 0x23cc3dd82430fae) (w 0x1b9c25086d9148e 0x436086801f0cde 0xb843e8898700b5 0xa4301878906c2)))) (q (q (q (w 0xa600f810d08ce 0x10c207840d02ed 0xa62ff802880b7 0xc4074830f197d) (w 0x1f3c5078ac31476 0x1bcc36087d500b6 0x1a645238643052a 0x1f3a02dc7db112e)) (q (w 0x1f4402d81070176 0x3c6b388a10ede 0x1f6c3ec87890a86 0x190c014810d0fc2) (w 0x225c34c8a470c46 0x304400f87bb0422 0x8bc44e800e8053 0x1eec3ed87d90f12))) (q (q (w 0x5da02dc01f0052 0x1b04341805780ae 0x3a63ea87df052a 0x35c3e884710edd) (w 0x4343ef80e905c2 0x1f6402d82950d82 0x17fc01487bb003e 0xe541d540d78c06)) (q (w 0x1f5409587db0e82 0xe9c02d82950de6 0x1f841088a470c46 0x7c3dd87d901ae) (w 0x188c1d3812d0052 0x16c00f8029148e 0xa606b87bb0422 0x198c26583df0b59))))))) (q (q (q (q (q (q (w 0x4a44fc876e80b7 0x17d43ac87d30762 0x16bc3e88425043a 0x1f5c3ea87df0b22) (w 0x1eec12187890bbe 0x225c35c84e50052 0x35e3ed801f001e 0x90c1b082f1075d)) (q (w 0x1b043ea80290f76 0x3a6007801f052a 0x3a43e8897905c1 0x2438c40e9860a) (w 0x11c410782f10dee 0x35c3dd80290486 0x7c44b88c1060a 0xb8206bc7df0faa))) (q (q (w 0x35c3e8841700ae 0x230418287d50fbe 0x10a02bc5ff112e 0xb1c3eb40d78876) (w 0x1eec00f87d90342 0xabc454410d81d2 0x43427587e10fbe 0x1c8437387db0fb2)) (q (w 0x3a414a866f0de6 0x7c02b87bb0052 0x23e10e808e81d3 0x28433c815b02a9) (w 0x46403a808f0fa2 0x1f6c01487bb0486 0x13943ea87e10fb2 0x15c52386430fae)))) (q (q (q (w 0x23e41a44075803e 0x4a43ac8361049e 0xcbc3b780750f12 0x139414a86c10e42) (w 0x1f6c3dd80290486 0x15c3f0801f0fb2 0x9fc0aa40758faa 0x3a402b87bb0486)) (q (w 0xbac177408f80ea 0x1d43ea8029011e 0x1a1203aca470c86 0x1a240cf8473061e) (w 0x1f3c35e8a3b151e 0x1f843ec87db00ea 0xa5437986c10faa 0x1e2203ac01f00ae))) (q (q (w 0x16a03ac0751822 0x50c32486810e1e 0x28345f281f503e2 0x191c37986230392) (w 0xa43eb8295148e 0x150c3ea80e90b8a 0x6843ed80570fc2 0x7c3ec87bb00ea)) (q (w 0x1f4c181806e811f 0x1c3c02d84690d02 0x1b4c33f876f0642 0x137c1978be50a5a) (w 0x1c8431186e70f12 0x291c337822f0c8e 0x13ac0d08543052a 0x17143dd8029011e))))) (q (q (q (q (w 0x7c3ec87db01d2 0x1d43ea80570fc2 0x15e14284fa8053 0xa402dc60702c9) (w 0xc14303802880eb 0xa40998102811f 0x1eec52388f3011e 0xa600f80750fb2)) (q (w 0xa203ac1331459 0x4bc3a0408f8c02 0x40e031803681d3 0x62a086c6090051) (w 0x84408cc7df1292 0x181400f808f0f76 0x3843c4412d8052 0xb7c19140e18052))) (q (q (w 0x109406e80de82ab 0x3763f08a490fa6 0x25e410e811b0f9d 0x4b4272824301ba) (w 0x291c31182950e42 0x3843dd88970d72 0x23c3f0801f0fb2 0x43401487d51236)) (q (w 0x37e302802881bb 0x1f6406e822b0f75 0x2a7206ec7d7003e 0x1a0c1d085c9061a) (w 0x186c371823d0f9e 0x8442cf8711133e 0x37427580290ad6 0xa5439087150d82)))) (q (q (q (w 0x188c0d08be50cda 0x23c3f087bb148e 0x1a0c0818a4881c3 0xf22086c0dd011e) (w 0x186c66386f7029e 0x110417a82af0fa2 0x19bc373866d0e42 0x291c31181a117ca)) (q (w 0x46e14a86c1047a 0x16541e1808112e5 0x2924234841f082e 0x1a24509811b0fa6) (w 0x374070810d0f9e 0x225c35c82950d82 0x301404787e10f76 0x1f6400787890fbe))) (q (q (w 0x7e0b2801f0052 0x19b4135805701b5 0xa644b86ab148e 0x1e9c00fc0df003d) (w 0x61c37f87d080af 0x1eec3f087d3066a 0x272435840818faa 0x1f6c047c7d90fc2)) (q (w 0x37650682d481b7 0xc1206fc6070609 0x180452440e1884e 0x46e02a8036821b) (w 0x109c0ae80e100ae 0xdc2078a4881c3 0x85c002412d8086 0x225c34c85570fa2)))))) (q (q (q (q (q (w 0x138c3eb80810812 0x1f6c3c487cf0faa 0x15c03880e1014a 0x230c36081d482b7) (w 0x1f6c3dd872d052a 0x1f5c3ea80e10f9e 0x7040ad8057014a 0x1c603880e10faa)) (q (w 0x22420782d903b9 0x189435e842b0452 0x29607087cf0f12 0x1c43ed87d511f2) (w 0x9b465f407181c2 0x1f842a18a0d0aae 0x2b1c1ee8031020a 0xe3c47f86990dce))) (q (q (w 0x225c1d086f30cde 0x1ac3eb89c9142e 0x23e43ec87cf0fb6 0x1e2400785c501c2) (w 0x1f6c3ea88f9014a 0x38403887bb00ae 0x1f441fa80ac80e3 0x20434c88c101a2)) (q (w 0x1f3c3ed88970d7a 0x1c407087d511f2 0x3e3c4800f0bfe 0x3c05980e101e5) (w 0x4a4383407180ae 0xe3c20c87590bfe 0x1f3c47c86bd05c2 0x1c43e8800f01c2)))) (q (q (q (w 0xb0a007c7d50fb6 0x17f43ac87d30252 0x145c3ec840f084a 0x29cc47140718166) (w 0x20605983cd0c4e 0x3a02dc05b001d 0x37c00740a58c0e 0xf34059898081bf)) (q (w 0x231200fc01f0f4e 0x37a036c06d09de 0x19c206fc00f0266 0x1f3c3eb874100da) (w 0x230c06f80e10fb6 0x1b602d858f11b6 0x4cc65b828f0e81 0x1f3c0368305001e))) (q (q (w 0x236c30f88970d32 0x1f6c070805b0b1e 0x14c065400f814a 0x1b6302800e80b7) (w 0x180400740a5860a 0x3ce25587d481bf 0x38436087370fa9 0x56e1c483b2820b)) (q (w 0x57641287eb0e92 0x62e3ea87070321 0x3c05286010256 0x4a435a83a08323) (w 0x1f7c3a0818b0712 0x3c30080e10f9e 0x62e3ea8191014a 0x62e0c58609001d))))) (q (q (q (q (w 0x1f543ac841b0e81 0x62a0c8c0e10f9e 0x1afc3f9418b80da 0x189a0cfc7e70ee2) (w 0x4ac0c841a18166 0x1f4414a86c10252 0x3bc0c581a10323 0x292077c0a500ae)) (q (w 0x7e0c580e1003e 0x1f7c3ea84b30fc1 0x7c3e881a18ede 0x3bc06f82950d82) (w 0xe845e0818c803f 0x1443a083890562 0x1f3c3ef87d50196 0x3840528057003e))) (q (q (w 0xa540948104803f 0x3be09580a481bf 0x7e0078609003d 0x7c0c580810321) (w 0x112a082c0a500ae 0x6463ef87d50e0e 0x180404087d1020a 0x15c007801f0316)) (q (w 0x3bc06f4081814a 0x294040800f0c02 0x64403887d081bf 0x1f3c3ef87d51492) (w 0x62c30080e10f76 0x29402b800f003e 0x18240b280df0102 0xa0c007c06d001e)))) (q (q (q (w 0x1f6c60987de803f 0x6dc530839d03da 0x3c27184750a82 0x8414a86f30fae) (w 0x1d44207863880af 0x15d40dc87230de6 0x1f3c47c874103da 0x12440f7805303d6)) (q (w 0x1f543eb8505004e 0x15c3ed87890fbe 0x8d202bc00f036e 0x84007805709c6) (w 0x1cd414383a080af 0xb640af837706f2 0x47c17685050642 0x1f543eb89c90682))) (q (q (w 0x1bcc3ec87df0fb6 0x163c37486db052a 0x65c02b806d86d2 0x28ec164847880e3) (w 0x1f543e7876f1426 0x1f7c3d387db0f12 0x291c32182950d82 0x20419086c68103)) (q (w 0x3c2ef80b90682 0x1c60cb805700e2 0x7b409088870e81 0x1ef40a681eb081a) (w 0x1f6c3c487d50fae 0x225c3ef876f0fb2 0x291c321858f0db6 0x15c03888f50102))))))))) (q (q (q (q (q (q (q (q (w 0x1d1c4174071801e 0x2964148081903e 0x37e407827d0e5d 0x1dba038c0710c15) (w 0xe0c3bc40e18706 0x1c32077c7470fd2 0xec42ae85b119d2 0xc8422e8457019a)) (q (w 0x136c23183dd08de 0x208435e8a3b0062 0xa5436087b90fe6 0x163c4618a470c86) (w 0x3bc082c4a10e0a 0x47e530800e81df 0x1e720afc5ff00e1 0x20820b2c7930e8e))) (q (q (w 0x7bc251418b89b6 0x5943cb4191801e 0x37e06f881082cb 0x3a0dcc215001d) (w 0xadc00741c98432 0x77615a800e83ab 0x3a0d9c1b3001d 0x6dc00741bb8376)) (q (w 0x3f607e800e836f 0x3a07ac0f5001d 0xa6400740fb81f6 0x3b6076800e8417) (w 0x3a107c29d001d 0xa8c00742118542 0x85e14f800e842b 0x3a10cc2bd001d)))) (q (q (q (w 0x7c0d4421d854a 0x69e00f81a68353 0x3a075c01f01d5 0x6ac007421b8436) (w 0x6d60da800e8357 0x3a115c293001d 0xaec00741b18362 0x8ce15c800e845f)) (q (w 0x3a11ac915001d 0x139c00742578e4e 0x9b628e800e84d7 0x3a13ecacf001d) (w 0xd6c007427f95c6 0xa162cb800e8507 0x2fda143c36d001d 0xe14007428b803e))) (q (q (w 0xa3e1de800e851b 0x3a149c363001d 0x320c007429998da 0xa7e640800e853b) (w 0x3a150c79f001d 0x170400742a3990e 0xabe00f8b0c854b 0x3a158c5d7001d)) (q (w 0x279c00742b58bb6 0xae62f9800e856f 0x3a15dc645001d 0x12d400742bd993a) (w 0xb0e2fd800e8583 0x3a162c64b001d 0x157c00742c987b6 0xb3657a800e8597))))) (q (q (q (q (w 0x3a16acd0d001d 0x8ec00742ef8d2e 0xbc61f2800e8477 0x3a17ac43d001d) (w 0x1b2400742f998fa 0xc1e347800e860b 0x3a186c997001d 0x257c007432388da)) (q (w 0xcce474800e865f 0x3a19ac475001d 0x1bac00743418d9e 0xd6e241800e8693) (w 0x3a14bc297001d 0x121400740f781ee 0x25604a800e86c3 0x3a1b1cd19001d))) (q (q (w 0xe4c007436d8e02 0xdde3b3800e86e3 0x3a109c01f0425 0x1fc00743858916) (w 0x7ce0f9800e80ff 0x3a1c9c6a9001d 0x5bc0074085810a 0xe965c0800e82df)) (q (w 0x3a1d3c497001d 0x123c00743ab8f32 0xef62df800e875f 0x1daa1e1c4a3001d) (w 0x5e400743c9803e 0x80e101800e82f3 0x3a13ac275001d 0x42c007415182a2)))) (q (q (q (w 0xf6e1f6800e8217 0x3a1eec6c7001d 0xc24007407380e6 0xfe01f800e8613) (w 0x45a1f0c7fd001d 0xf40074117803e 0x3e45f800e807b 0x1f6200fc01f01cd)) (q (w 0x118c17c40e780ae 0x1e1c2968a3b0642 0x1b0407781050a86 0x1f6c2c786e9052a) (w 0x39c0af80df02ca 0x65c03885c500ae 0x18742c640df8322 0x39e04c807b00fa))) (q (q (w 0x209c3bd83830fd5 0x416066829081df 0xb43c8415f823e 0xe2c08f80f502be) (w 0xb603880df0bfe 0x1c6118820b0f01 0x37e3e8813f0b09 0x4fe3e8813f0f4d)) (q (w 0x64427281b500e2 0x120afc02d00ae 0x1f520b2c3cd07ce 0xa5436087cf01a2) (w 0x17fc06f40d18fb6 0x3461c5802d01a2 0x5942e1855112b1 0x37e2c985bd079a)))))) (q (q (q (q (q (w 0x1744d681130081 0x67a020c3cd0422 0x103c1ae81138d7a 0x3f400285bb063a) (w 0x134c02080cd01ea 0x13943ed87a701be 0xe2c0af802d00ae 0xb843e8402d81a2)) (q (w 0xb6016813e8083 0x1b60cb806d0691 0x9dc26d883b03f5 0x98410482990b1a) (w 0xd1c1e280b50762 0x30240da81ab07a2 0x3462508705004e 0x334105862d04c5))) (q (q (w 0x30242ef80b901a2 0x2f6c412415f804e 0x3441e283b10172 0x9c0da83d1068e) (w 0x202068c4a10e0a 0x44c077887f1abe 0x82c07a83c50ede 0xa54390815f01a2)) (q (w 0xd2401381970fb6 0x824105834e8103 0x210c44087f7021e 0x204440781b5032e) (w 0x1d82068c58f0db6 0xefc1d887f7046e 0x86c135800500e2 0x1f9c44b86ab01a2)))) (q (q (q (w 0x1b40408791102a 0xb43ed805709ca 0x1d742d3406d836a 0x9c1e2892f00a6) (w 0x34611783088103 0x83c15380810326 0xec44e4858c8103 0x3be2508705068e)) (q (w 0x3bc087c0cd05c9 0x9c00180810412 0x1b41c583490faa 0x3da036c057005a) (w 0xf0a040c27902c2 0xb403681ab04ea 0x14c229871681df 0x141e283bf01a2))) (q (q (w 0xccc107835b0102 0x1b4077811b0102 0x1cc11340d1805a 0x20414c82090236) (w 0x3440778057021e 0x12ea068c02d00da 0x57e10e8113819a 0x44c039816f102d)) (q (w 0x1c84374815f0532 0x204442182950b1e 0x1f6c06887910fce 0x3bc08d808100ae) (w 0x1202bc02d00da 0x15c10d835b06da 0x220c3f8402d805a 0x1eac20b879b103e))))) (q (q (q (q (w 0x2e0a02bc7d102fe 0x103c1d08c3f1392 0xec402987df150a 0xd1c00284a10e0a) (w 0x1b630081b5036e 0x161a039c201063d 0x20630e87b918de 0x225c355806d00ad)) (q (w 0x1f540c883470762 0x1b60db81b5005a 0xb2068c6790f11 0x43c03640ef8c02) (w 0x7bc0de805680db 0x10841d887d5000a 0x13940368231036a 0x82408c4113836e))) (q (q (w 0xd3a0afc6010237 0x207a0b0c8111086 0x31544104045808a 0x1f9a022c0450b3e) (w 0x1ebc3c8880f128e 0xec43e881bd00ae 0x140f7834700e2 0x1394089820b00da)) (q (w 0x1f5202bc1b7036a 0x15ec1ce406d80e6 0xb42718335023e 0x3443d3407180ae) (w 0x1b3407940d18c86 0x142fc87d101a2 0xa5c10081ff059a 0x8741ad80cd01ea)))) (q (q (q (w 0xaec00240f3841e 0x52c0f581630227 0x1c407981c90722 0x15c0168179017a) (w 0x47c07e808a80e3 0x7540a540f380ae 0x5e43ea80f300e6 0x47c1ce81ff01ea)) (q (w 0x83a039c02d00ae 0x15c016807302be 0x344523407380e2 0x8c406680d18fa2) (w 0x2572079c4e5043a 0x11741e586010556 0x58c002803b131e 0x7ac1ce828d088a))) (q (q (w 0x3cc0e483910296 0x5e402b807100e6 0x18140164057805a 0x138c188405780ae) (w 0x6dc191830506c2 0x4c604825880e3 0xb3415f8293000a 0xe7424a8299041e)) (q (w 0xb74199807101fa 0x7bc5004071836e 0x15c016860500e7 0x256c207804e81e7) (w 0x8243ef8a8502c2 0x1b041e183c500a6 0x18142508705052a 0xd1c1d881970c02))))))) (q (q (q (q (q (q (w 0x6d41e88071036a 0x1a4c40b404f80e2 0x7ac24882091086 0x180402787df043a) (w 0x1c430284a10e0a 0x86c16083ac809f 0x1b20afc6050c02 0x85c0e7860103ba)) (q (w 0x12540ff8299043a 0x1c4272815f009e 0x13e02b802d01e6 0xf0c604801304c5) (w 0x15c027839d0416 0x15c077806c80af 0x13c07e808b01ea 0x1ba40e8402d805a))) (q (q (w 0x178c3b7404f8b1e 0x291c32187d30f12 0x7bc17840578432 0x28ea036c02d00ae) (w 0x158c2144071831a 0x1f3c3e987890066 0x1a6414a86c10f4e 0xb43ed82ed112e)) (q (w 0x12fc2ae408b80da 0x202c01880331476 0x1e6c3db872b0fe2 0x1b0434c808b1052) (w 0xa5444b80b90c86 0x1b42ef802d148e 0x15a036c7d5036e 0x182c0368211005a)))) (q (q (q (w 0x1b64b3828e80af 0xca02bc10f00ad 0x225c34c82950d82 0x15e2ff80568117) (w 0x69a05cc44f022d 0x28340e289030cae 0x1d1c2a1873308e6 0x201c3448a3b0062)) (q (w 0x190c3f28809100a 0xa5437986c1148e 0x1e1a018c8970d32 0x142451540ef9aa6) (w 0x71c11685a5055e 0x1fac69d862f09b6 0x22c1c687e91aa6 0xa5439084e3070a))) (q (q (w 0x11a41d4858f0db6 0x2f412740f381ca 0x48a02bc02d00ae 0x108c321837b06a2) (w 0x29243e78a470752 0x1f843e987df0c02 0x2f43c487a70c02 0x18143ea802d00ae)) (q (w 0x136c05c405780ae 0x1ba4410882713e2 0x291c32181e90b1e 0x48e23d80048173) (w 0x138c0cc896b051d 0x57e02b8349005a 0x2d02039c07300ad 0x34fc51d4161864e))))) (q (q (q (q (w 0x5743fd41638fd6 0x1d140ad87f482bb 0xedc2ca415b8fca 0x1864306868503f2) (w 0x158c0f48a13089e 0x5740ad87cf064e 0xa543608a470c86 0x56c61a84b082b7)) (q (w 0x32c02d80070d36 0x57c02b802d0fbe 0xb8c32e405b80e6 0x1f9c22781e9022e) (w 0x200c40888431952 0x1ba402d8791101e 0x1cc523858f0c86 0x15c1a4802d02be))) (q (q (w 0x17fc302838480b7 0x1b0425287e080e7 0x32e2ff840d052a 0x65c15380cd0429) (w 0x1f6c06587d282b7 0x1f54016805b0c0a 0x1fac6b987fa8197 0x57e44b86991032)) (q (w 0x3ca018c0311019 0x354c0778187141a 0xa5437983f10fe6 0x65417180b881e7) (w 0x136c079838714f2 0x58c018858f0dd2 0x67205cc2950d82 0xc405c87e90116)))) (q (q (q (w 0x56c06c408b85ce 0x285407782091a76 0x1c140b087e30dda 0xc439086990d72) (w 0x225c250808b02be 0x1f6c2ff82e7052a 0x138c03980cb005a 0xcb408b403180b6)) (q (w 0xc2045c32709b6 0x22a018c05b0c0a 0x23fc34c86e903d2 0x1f9c44b844f0b1e) (w 0x203c40188111952 0x1cc06580310f22 0xd2402d802d09c6 0xb82016cc1100ae))) (q (q (w 0x1d7426540318c02 0x16e49b812f00af 0x175427885c70bdd 0x7cc26d86db0772) (w 0x200c27288110b1e 0x1ce3fb880f05be 0x22e0f783c3023d 0x8241a7895b0315)) (q (w 0x2940c982a7042e 0x182425087050fb2 0x6dc1a383b10c06 0xa1c045811f032e) (w 0xf2c22d408b805a 0xa7c00240a58902 0x6c27c84e50173 0xf3402e83250862)))))) (q (q (q (q (q (w 0x782052c02d014a 0x23b41f540cb9186 0x22c052813e81b3 0x180c30483848117) (w 0x180c01640ef89c6 0x45e2c087d881e7 0x3bc10b82a70325 0xb407780f30236)) (q (w 0xb2077c02d0c12 0xa8433a415b8c12 0x5861e787d082bf 0x225c34c81e10f9d) (w 0x57c3dc41638fa2 0x8ac06c415f8f5a 0x2b400b887881b3 0x1f6c0af802d0026))) (q (q (w 0xf0c0da834b032e 0x22c0db80f30322 0x58c29084c082cb 0x19b427286730412) (w 0x57c3e881b7148e 0x3bc01681650fb6 0x6441a580f3032e 0x57e0da81b70116)) (q (w 0x1e2c3c7850f08d5 0x57c0b1c7950f3a 0x65c04580f30322 0x57e0168609036e) (w 0x1e240568b1702c1 0xf642b482d10602 0x7ac00a800500be 0x180c1c2849b035e)))) (q (q (q (w 0x3bc016815f043a 0x260409b80b682cb 0x32c3e740b79532 0x1f443c488a10c7e) (w 0x2f43d381fd016e 0x5940eb8ba90296 0xb430183850936 0x57c108821d074a)) (q (w 0x71414540b781de 0xc9c2358c13089e 0x1f3c0f482890a86 0x1f4c3eb87e10fb2) (w 0x225c47f82950de6 0x1e2405e87a70fb6 0x22c01680b70c06 0x41401686090fbe))) (q (q (w 0x6dc1ce408b8f12 0x32e02983c2816f 0x22e01686070115 0x1d643ef875109f5) (w 0x22e608808a81df 0x1f4c3b787770fc1 0x48a0afc7d90f9e 0xb4008834909c6)) (q (w 0x138c4b541238116 0xb40088305000a 0x120b2c1b70116 0xb4008817981fa) (w 0x77a008c1650116 0x2dc0eb82c90c5a 0x4403684e30562 0x33409181b70116))))) (q (q (q (q (w 0x180c0c9401182ca 0xb4178806d854e 0x44045834903de 0x2de0ad802d0c0e) (w 0x8242c680450891 0x180c1a383c50762 0x1c1401681b50786 0x11604580a50942)) (q (w 0x87410486030231 0x11601680a5008a 0x3cc1e183d10475 0x114272808b036a) (w 0x842022c011016e 0xb4022830500da 0x45a022c08b0022 0x4405b858f0dd2))) (q (q (w 0x362036c197008a 0x1b410d83410aa6 0x3cc00884e50116 0x3cc027830480db) (w 0x4405b804500da 0x182401686070116 0x7bc3274011805a 0x460878010805b)) (q (w 0x42022c63d0e81 0x21043e940119822 0x13e3b787890f4e 0x1ba4036cc490fb1) (w 0x3c027408b8b1e 0x1f440c9889711fe 0x9040da819107a2 0x119c1e18217054e)))) (q (q (q (w 0x1f4a007c0110646 0x1f643e787e1034a 0x32c02487ce809f 0x10434c87810786) (w 0x64419181b5112e 0x1364045400f801e 0x65c1e187db17b2 0x3c00886030646)) (q (w 0x2f641e1400f843a 0x1260db84670022 0x58a009c01306fd 0x4c020860302c2) (w 0x7bc5ec849b068e 0x6dc0da8049000a 0x4e0078011032e 0x47a045c0d50fa5))) (q (q (w 0x25f430540a58026 0x274145804e816f 0x2b43d387db0132 0x70c10180b70f12) (w 0x17c01d802b045e 0x440f58171000a 0x294009821103ae 0xebc2628788809f)) (q (w 0xec62e80bd0c06 0xe040c48017000a 0x13c0a584870406 0x44052800f0392) (w 0x1143f040b78026 0x1163ec87db0f9e 0x2f40f681fd016e 0x80c027814b0702)))))))) (q (q (q (q (q (q (w 0x4c052800f0392 0x22c0af400f8022 0x1f3a009c7890ede 0x1e243ec87d305b6) (w 0x22e024811e809f 0x4f2027c04f0fc1 0x296029860902a2 0xf0c052801706bd)) (q (w 0x296045800f0022 0x7ac0b887090009 0xe940a583910466 0x1824052847f0422) (w 0x1ac0878011001e 0xb4045400f8022 0x181c0828138805b 0x22c01681790bfe))) (q (q (w 0x75c183402d801e 0x5c088820706ca 0xb40b881eb00a6 0xb6008800f0092) (w 0x4441e182fd027d 0x4400781ab0296 0x10b406283668093 0xeec24985dd139a)) (q (w 0x159421b81110a32 0x8442ff823305aa 0x13401180350076 0x874002805f0c0e) (w 0x14026813d0022 0x124101800f0c0e 0xd62011c02d0022 0x5c400b81eb0222)))) (q (q (q (w 0x3c02482110046 0x1f6a011c10f0022 0x80c2c786e900da 0x442ff83a5032e) (w 0x3c011828509b2 0x3d41274035805a 0x193c0f785ff0c0e 0x34201dc00f006a)) (q (w 0xc01d8101079a 0xae401a80cd0c9e 0x1814016800f0046 0x3044008806b001e) (w 0x1d440a08788801f 0x74c3eb40118fa2 0x2b400f81208047 0x148c3eb87a7005b))) (q (q (w 0xd644b88ff0f12 0xca43ec403b801e 0x1b6c3eb87df0f4e 0x3c01d87db0b1e) (w 0x1a8416740498bfe 0x254430c81ad041a 0x39c04e80a101c6 0x141c28481a3015a)) (q (w 0x27240ab87470bda 0x1f5c3f087d90f8e 0x1b9c3d3858f0db6 0xd43c4866f0e06) (w 0xd600780490fb6 0x23fc01640498c02 0x99c125402d912e 0x54c0a1404d841a))))) (q (q (q (q (w 0x68c0cd84db0c2e 0xb1c01680e7013a 0x1c142c786db015a 0x12843348157009a) (w 0x1a745be83c080a7 0xc3c28886df0dc2 0x12642e5844907ae 0x1c540a782470492)) (q (w 0x17e04e859f052a 0x254413481850b95 0x17c02681e503ce 0x1f5c02987de809b) (w 0x25b2029c789001e 0x89431885e706ae 0x17b2035c0830426 0x11840358159001a))) (q (q (w 0x225c47f80ad0242 0x128438285890e42 0x1c542c786db0a16 0x31bc3d9806b852a) (w 0x2043dc861d0f6e 0x1c1402987b10f0a 0x124007803b0942 0x1261d885ee8077)) (q (w 0xd601a86050075 0xbe0178bf50351 0x19ea016c02d0fad 0x2b40cd81a3029e) (w 0x163c46d84c903ca 0x14e5ec836e8077 0x149c167406d801e 0x25445a08033041a)))) (q (q (q (w 0x1f6c09d81f50faa 0x1a6414a86c10eb2 0x2442508705112e 0x32dc32181210142) (w 0x2640d180010d3e 0x2b404e800f148e 0x23cc0f381e50f9e 0x1732000c00f148e)) (q (w 0x1f7c2d1858b1526 0xa5438a803b0bfe 0x1c1405087d10112 0x1f4a01dc0ad0942) (w 0xcc190846308ba 0x4ec3ea8b411476 0x1d643ed803b196e 0x1a6414a86c10f9e))) (q (q (w 0x3340078091112e 0x91c52386430242 0x1b405680010492 0x119c05680a10fa2) (w 0x1e2401a86010fb2 0xd0c42440018f4e 0xee4e982708067 0x7c467d820d0c29)) (q (w 0xedc1be408183ea 0xf2412485730b1a 0x137404084c903ca 0x33a430c86d30cb2) (w 0xec3e981e916fa 0x27438280cd0eb2 0x23cc32180890132 0x1284148873f0de6)))))) (q (q (q (w 0x3c14a8a47015a 0x1f3c3c4852309d6 0x43ef86010fb6 0x17fc3c48439006a) (w 0x2d3c1cd83548103 0x212c18b869b19ba 0x1e2400784cf0faa 0x10c17b8001055a)) (q (w 0x1e2421c8081006a 0x206478800e8003 0xcea000c0010f4d 0x1422e8bbd0376) (w 0x226c13883370596 0xa443ac80cd0876 0x10e405680890122 0x1b9405d876e8107))) (q (q (w 0x1f3c3ed87d3049e 0x190c34c80a10fa2 0x20c5238897015a 0x2cd407087d48107) (w 0x9c4168833710ee 0x1f843e787db0eb2 0x2240488121019a 0x10e452380ad0c86)) (q (w 0x122045c0350002 0x10d4369840709ba 0x1f4c127859f16fa 0x1f443f087df0eb2) (w 0x244050809d0242 0x291c05686430112 0x20c29184eb0116 0x1263c480350002)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,139100436021363),(4,14698537099),(7,46),(8,8486466157488563798098),(9,9298212975323011858588),(12,1058472920454586482),(13,118761685926023),(14,1058472921126355058),(15,32040334496790677406572567),(16,15772377202),(17,126456051392554),(19,9150666050926625734753),(20,8522940745993075220505),(22,1035886192102858783),(23,3910907925651341328390),(24,1139547060200652887),(25,129758144454795),(26,126456052301939),(27,14698537094),(29,626468692793686947143013834902),(30,103366442541170),(31,9298240006268302483570),(32,1117024664017354958),(33,127008090284239),(34,9298240005716868988976),(35,12322934006825852985361),(36,72544220074433983372222519),(37,1302641),(38,1267245035125516594835816994298077087404912052329336529804382328471558),(39,76170960693846113145217111),(41,8523413693780991590447),(42,136903090692231),(43,9150593984534414106716),(44,8080367521303252688919),(45,5111781306087596138144170339606625),(46,990912328974418034),(47,11419330893280690195757754565616086985802227310610),(48,833266547921584281),(50,117661637206154),(51,36574249258400280969076767),(52,8671005660769177288818),(53,170161290386949751159460525807690223837215),(54,1040455773166624950),(55,986399382491619485),(56,12987489698379782168655),(57,4746653367380451796836415238307919),(58,911196412764967734312945967151),(59,8892389116448727556303),(63,136904835522726),(64,5301854230),(66,118209782210694),(67,396364601467592726),(70,100065759387671),(71,109417084888105854285258826),(74,100615649935474),(75,9150269673679834505239),(86,253974),(92,129207314825350),(95,72846304000435343800205447),(97,15100682264),(99,4243233078744349106255),(103,37783396492998536334155867),(105,307045703955184264552217583654),(107,1121523315238363289),(109,109417084915129658790273098),(110,4237642504136547623886238370229647202535022673),(111,76171477274748770261327986),(116,10671562768),(117,10404368996933625331722),(118,10671595675),(119,846825948758482372526382702647),(120,9298276019114752237646),(122,14698127515),(123,136901547188390),(124,8670956120620299018355),(125,14698143899),(126,14698111115),(127,126458200178762),(129,14698537119),(131,1121523315909517519),(133,100616723734642),(134,132505781674072),(137,129208053096582),(138,36574212297355938035589142),(141,9298276034515498852467),(142,15503999114),(143,100066967896179),(144,19193389082),(146,117661637206151),(147,7933032308978427805810),(150,9298199462874929217633),(154,981868841137872989),(170,37783138184530061326737487),(174,74962034856217084521431137),(176,14362787871),(182,9298239996920843198561),(183,940943845723931660218104897634),(186,8523413684433464639535),(187,1585399025263312984),(188,14698111110),(189,871584749913219444983852744791),(190,13024374211761324810271),(192,281379258510763385941133587263205122780148179197894710),(193,596758131408097923638817374322),(195,7932662954980949614618),(198,119857237205085),(201,9298276037814301646908),(208,12987642871352097210455),(216,11611234443),(217,15772000427),(220,12282405043),(221,15771984011),(223,1053936882281431087),(224,1135039062124118113),(228,12148170866),(229,1044962121572868231),(230,968389382498607239),(236,1058472919313989746),(241,454634856566628982002629350539288587198482),(242,166029477404710),(243,166029410254886),(244,157236269932555),(249,1017933376915955826),(251,37783101309056312618115089),(258,9298240006267967594703),(261,12013887643),(264,12617859226),(268,16980091037),(269,12282388594),(270,11946770586),(271,100067639189619),(272,8080637741132004384799),(273,8523409193480704680050),(276,508960090045931551),(280,1017933926738837618),(282,10671579270),(283,12618117929806504124441),(284,103669853607938883508887577),(286,15054128499943426236495),(290,5111781306087595994025131221123159),(294,131951059656751),(295,1135039062526869710),(296,1396146124410372118),(297,8523382168583600185458),(298,118211594346631),(299,12416622746),(301,8080619722335448588319),(303,5030631863352923613366808732680307),(310,100616455241842),(311,1396198901304148006),(318,129207382007947),(319,129205234016395),(321,8486331036854419079215),(328,253978),(330,413),(333,74962071826276326110314610),(334,824252201572737178),(335,129207314825355),(337,828762948294205575),(338,134155586691186),(340,19194404895),(345,2535598341431173753980246311804957),(346,101167352037490),(347,134154512949362),(349,129208053096587),(350,1040432681274671254),(353,1058449278807416946),(354,1135031363327942770),(368,1117024664017289303),(372,74961665939299978242089038),(373,69823546725036846612226079),(374,66528037576777),(375,120410885677171),(377,118210990121095),(378,1053940179675463727),(383,623994626214584615929455706284),(386,100616723710066),(390,129204562944139),(393,1974481),(394,1058466323519627465),(396,113259362132060),(397,74962256293718162583183475),(398,9187464955233519591538),(402,1139534415481421978),(405,6510207053),(407,120960977617055),(408,563012082338078737),(409,986388935117963421),(412,53332220174353),(415,12322843926036474355739),(418,76171477148611142625271895),(419,8634062630277010899082),(420,1499250),(425,56829162284100301369451494536578220087),(433,132506923581613),(437,8486326530504804843567),(440,1139539913844285554),(441,183623744045126),(442,1040455773166428295),(443,1058466321237368946),(455,6510313552),(457,100615985389682),(459,623996741871657931576532607090),(460,71032952232041246001872943),(464,6510280784),(465,15100682268),(467,1139539910623338610),(468,68725987041360),(469,120409141010571),(473,66526963753040),(474,8080218893171848110102),(478,101167351783538),(485,120410819158130),(486,120410953375858),(487,12214525983),(488,70730241085243671794761843),(489,8043748803868984664179),(490,68725986951197),(493,1058447079784145063),(494,139102919409821),(496,1135039063265132683),(497,106394143082207990894239841),(503,34155954825249060334985233),(505,4612231017210795745367),(507,9298240006267967348906),(508,8744743097464490475634),(509,9150643533480057020530),(510,981902929555538035),(520,13872514559911175979096),(528,124258908258418),(531,1695903),(533,5369356358),(535,968391028141899890),(540,14361747487),(545,1062978720179241074),(547,111829881506892948152139803),(548,63779392602162),(550,7140032177226189411709821834240087),(552,1035928531555762223),(556,436897547735916618),(562,129208120270962),(563,15705333875),(580,1080977168387547161),(588,563016481593032760),(590,74962256289213462839754808),(592,420),(597,871585959134056323021737304151),(609,66528238829624),(611,193520556802128),(613,6510313560),(618,8855085730906832756774),(625,15436898419),(628,1017933926604423282),(636,9298276030116244635762),(651,1058472920454709362),(668,1040449724912812182),(671,1058473471284658290),(675,76472896852210410891444338),(688,563016480385097815),(714,481935743771099215),(727,37481165033591828967596120),(729,1842129483596029962),(730,7139707791294703840158286361124887),(731,71032952232058840738758770),(744,14497276042),(759,63779392733266),(766,986407080079573106),(775,100615985488010),(776,15100747804),(777,15099723800),(780,224851335921670),(786,113260301246486),(787,986406526230118514),(793,3350807),(794,1053967119656738954),(795,3350811),(806,1013389636590100503),(813,34155733468823774910734358),(815,544997684231733304),(817,563013732679901276),(820,3449143),(822,3547447),(823,416),(825,1017933376915914866),(835,65289927034732198289334346),(838,62476251402708054973642869016728633416),(840,1099007517198532722),(844,3514703),(853,3514711),(860,3514715),(862,62128917250127),(863,68725987016733),(869,1058473471284396146),(876,3449191),(878,544997684231667760),(882,6107160605),(883,3416427),(890,132506587684998),(891,8523382168580378509426),(894,8080367511959618904086),(898,3449203),(899,138548934877277),(901,986405979695562867),(908,118208171532426),(909,9298086840444423774296),(911,436897547735523354),(916,856720399398518237010145697818),(923,871585959134110393705593700449),(933,563012083009683516),(936,126458200178759),(942,1117015867252736089),(981,9150593984536427307062),(990,108203325485551235583762470),(1006,1117015867454496920),(1045,216198623455862810),(1046,1040455772629557383),(1051,14832836817),(1058,9150593986187708997784),(1061,119311441690777),(1066,13872496542763753201752),(1068,945838393240854617),(1085,100615582834826),(1087,9298276029016866521177),(1099,428),(1101,1040450275608043655),(1104,157236001693727),(1120,3514721),(1121,3481935),(1123,972895730905047175),(1133,3481903),(1134,13892837510),(1142,1135043461982617789),(1144,43433863667734),(1145,3547439),(1148,131955220553809),(1150,3416445),(1151,3514655),(1152,1121496924475826326),(1153,213310893555784),(1163,1585333595798208599),(1164,1585333595798167632),(1170,2892111),(1171,3416411),(1176,13208413754460270542886),(1178,9298276030114432434290),(1179,1135030266030686301),(1182,129206173802669),(1184,13892837514),(1185,1135028614817284268),(1193,157233317142550),(1197,13651153631026661179442),(1200,132505379938511),(1202,14020088509751603503133),(1210,134154512908402),(1232,2039904),(1240,287),(1242,968389382498336906),(1243,8523382168583801094294),(1245,136351858401432),(1248,508960090113040454),(1252,128658296430691),(1263,100617193595030),(1280,1117019166458962054),(1282,1040449725517127830),(1289,1585333595798102089),(1290,9298140911124588765262),(1297,100616656593031),(1300,129206509461638),(1302,111230030490288337657126959),(1303,1058466873409265803),(1305,114363102478471),(1306,118211594543239),(1309,1585329197751697487),(1314,1058466323519627468),(1315,432),(1316,138553095626840),(1323,1058466873409683661),(1335,136351656902713),(1339,2072688),(1346,14497276039),(1354,12765709898993713274909),(1363,114852565094406983399596124),(1375,222108463186019),(1376,1085496717980950733),(1378,118207567044679),(1385,127008761258150),(1394,118207768879242),(1404,1040450275608092807),(1410,1085496717980852429),(1411,1040450275608289415),(1420,986403230916870298),(1426,1044962122311327951),(1428,9335110971468507898056),(1431,1040450275608494287),(1432,1103511116020621519),(1435,129207784521867),(1436,129207784562827),(1438,25995004526041467670028294),(1453,508960090113040458),(1470,1824007878944710662),(1502,1135039063399309484),(1504,716158660535656537),(1507,1666447868322136114),(1513,128107534688406),(1516,15503999111),(1525,12322888965331752706065),(1527,1085496717980573866),(1547,1302673),(1552,129207314768006),(1567,9298086833846011830353),(1570,12349530247),(1587,1974396),(1591,9150404784419448447030),(1592,13872496542763753201720),(1596,1841989291971141638),(1615,968375087236694151),(1627,131951059410991),(1640,15053002578592818323462),(1652,1751930493697449994),(1675,74962256293718162583183510),(1685,13023865240132715667473),(1689,981871590655615111),(1741,10268844060)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568064 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x7940f381c5005d 0x27402f88f3005f 0x189452380790142 0x3c3ef87e10522) (w 0x18142b5852309d6 0x1e2401a80010092 0x10ac1c389a08093 0x1d6421d840b05b2)) (q (w 0x23fc45087d10fb6 0x2b40448091112e 0x4246cd405f8f9e 0x1d645168193154e) (w 0x1f843ef87d90fb6 0x24414a87210de6 0x225c47f8121015a 0x402f87cf001e))) (q (q (w 0x167c026405f8092 0x1c5433687df0fb2 0x26452388f3052a 0x103c343404d813a) (w 0x13ac02687e08107 0x3c09086050ad6 0x225c47f88a1015a 0x124000803500be)) (q (w 0x92401740018f12 0x281426c83b10b1a 0x27409087d100da 0x1c1404480990142) (w 0x128405688ff11e6 0x148c0078897148e 0x119c0368438805f 0x601a8001005e)))) (q (q (q (w 0x1f4c3ea85610fbd 0x1f7c1da87d4805f 0x1e2201ac7d10142 0x245a000c7a70002) (w 0x1ebc3d583b30302 0x12663787b70fa2 0x1451d846304f9 0x1361c38b0702fa)) (q (w 0x10fc63c830319a1 0x3341ee803b0ede 0x2d6c38f800d0642 0x103c200865b1382) (w 0xe1c12d83c7009a 0x1f442ff84eb001e 0x2c1c12f81ca8077 0x1360028173016a))) (q (q (w 0x1f6c3e7803b0fa9 0xee00085ff05c2 0xe3c34c833f0fa5 0x1f3c1c388970522) (w 0x13202fc03b0faa 0x1b943be821904fe 0x42ff805f1012 0xee2ff80410076)) (q (w 0x1af421580891589 0x2ef2020c38711e2 0x6ec019821103b6 0x72a019c27d01fa) (w 0x17e002817300fe 0x1f6c3ea82290f9d 0xcc02f806d8fa2 0x17e000803b0c16))))) (q (q (q (q (w 0x1fe13c816901ed 0xee01d805f049d 0x180c01986070099 0x23c4326824c8067) (w 0x17e3e8800f0f9e 0xce01d80010066 0x95c0b481b30295 0x22e12e8263043a)) (q (w 0x1342c484d907c1 0x334382808b0412 0xa442cf84a10112 0x3c3f087df0c4a) (w 0x401d86070c06 0x13742d986d4809b 0x1f7c3e983f303d2 0x1f4444b88ff0fc2))) (q (q (w 0x180c3038033009a 0x1e2427585230076 0x1f3c02087d48067 0x180c01dc00f0fb6) (w 0x31c406080c2809b 0x18942cf824d10aa 0x1f6c3f087cf0fbe 0x13414a87150fae)) (q (w 0xcc007803b0c0e 0x98201dc06d0067 0xcc02f404d8546 0x26c0f140338076) (w 0x18943a8829100ce 0x1f5c3e787df0fa2 0x1e2201dc8970d32 0x10403640338066)))) (q (q (q (w 0x1f6c00787cf0faa 0x17a033c60700bf 0x4241d1406d8c06 0x1b43f08193154e) (w 0xa4412682950e42 0x3c3e787d90fbe 0xce033805f0066 0x1f6a02fc06b0bdd)) (q (w 0x1814019c7890066 0x256c1d889b680cf 0x245a035c08b0412 0x1ac3e884170d1a) (w 0x22406687d31426 0x33c46087150e0a 0xa5425088f10522 0x1f7c3f0859f112e))) (q (q (w 0x15ac29184eb0faa 0x20a035c00f0c02 0x1f4c524832708d2 0x14940f3406d8fc2) (w 0x34005896506e6 0x14015861901d6 0x1a641ba806d0882 0x22414a8721112e)) (q (w 0x23cc478829100f2 0x18dc3f087d9148e 0x16cc01583d08017 0x167c00587d1009e) (w 0x1f543ef87e1047a 0x225c46088ff08ce 0x19c0358291019a 0x3c00080330c02)))))) (q (q (q (q (q (w 0x1122005c0330c12 0x1f3a006c07b00fa 0x1094051400b8016 0x8f413286330986) (w 0x1bd43ea8007009a 0xd8c01d83f10c12 0x3427182430a46 0x23c404487df0b3e)) (q (w 0x1e44b88c10f9e 0x1c3ec89c900bd 0x1f5c3ef8c670b3e 0x3c01980010486) (w 0x1e3c480670016 0x28a41ed893d0421 0x1d6413d80f7057a 0x33409687d10126))) (q (q (w 0x15405681210112 0x1f5444b88ff0bfe 0xf84002400b8c0e 0x17fc302800b09c6) (w 0x2e000800700aa 0x36083812d0fa9 0xa743e986e50edd 0xaf400281b10012)) (q (w 0x1f44049875904f6 0x48404480cd001a 0x225c47f8055015a 0x111c3e9400d80fe) (w 0x3341b5816f0412 0x23fc05681210112 0x1c1414a8721112e 0xae33786e70942)))) (q (q (q (w 0x1f6c00680db1392 0x19bc3738055001e 0x2c30287d90fc2 0x2e2ff8001000e) (w 0x281426c8209178d 0x5ea006cd170116 0x2afa019c8971182 0x1f843e983f316fa)) (q (w 0xdc01986030fbe 0x3409287d1013e 0x1c140448121019a 0x225c25080ad11fe) (w 0x429184eb0016 0x1b94309400d800e 0x1f443e982e90126 0xc6c01b80ad06d2))) (q (q (w 0x13ac0068467105a 0x360058001000e 0xce2718b390009 0xf1c18a8b290409) (w 0x4940e688c707a6 0x23a019c4e30066 0x1f5430187e10056 0x1b9c3ec87db1392)) (q (w 0xcc00780270cde 0x4003800b001a 0x5341328c9e804f 0x1f5c3ed87bd0cbe) (w 0x231c20787df0fb2 0x1b640198027024a 0x4003800d0942 0x1dc1f1400d8016))))) (q (q (q (q (w 0x1f843ea80cf0fa6 0x2304291856b0fbe 0x9e3048601112e 0x140c3ef84110fc1) (w 0x18040218b25081e 0xa5438a802708ce 0x2a5411b86128057 0xdc17487d30772)) (q (w 0xda43ef87e10fa2 0x119c416860109d6 0x225c35c86ab004e 0x3400580010056) (w 0x29141e94027800e 0x138c59c8005118e 0xac59c80648057 0x9c271800d160a))) (q (q (w 0x1142015c001000e 0x180400280b50236 0x182450040338012 0x34007803307a6) (w 0x4003800b004e 0x494500402b8056 0x34013802b0c12 0x600580070002)) (q (w 0x1e22003c02f0fc1 0x1c43ea40018002 0x6fa005c7db0f9e 0xbd408f821f0292) (w 0x9e02587da801b 0xe408f402b8002 0x2f0435e402f800a 0x1f6c3ea800b0fbe)))) (q (q (q (w 0x1814015400b8f9e 0xd4c1d8832e8067 0x225c26586ab08c6 0xde30082450f4e) (w 0x103c299806f0e35 0x2c457c853917b2 0x1443008023002a 0x408f8197001e)) (q (w 0xe6300802a8047 0x21fc3f98c3f08b1 0x1bf424c80968077 0x1240948a6f0eba) (w 0xa5446087150956 0x1f44028803b112e 0xda01dc70b0642 0x13ac1a287d10eba))) (q (q (w 0x8c3e880390076 0xac017856b0002 0x5c1fe40238066 0x1d7412240378162) (w 0x4bc226403b8fa2 0xdc01c87d10076 0xcc01188971182 0x3c006802f0002)) (q (w 0x363ea802f0006 0xd0c517893d1285 0x22c00281b90756 0x1d32011c1130166) (w 0x3c461f838912b6 0x128422483a10e0a 0x98c1d8840f0412 0x14400a8255150a))))))) (q (q (q (q (q (q (w 0x181405986010046 0x8e006802b0002 0x14cc28a83330955 0x5c5ec84ff0fa2) (w 0x225c46080ff002a 0x14438583210072 0x181401180f9000a 0x56006802b0002)) (q (w 0x16a011c0850001 0x113439b402f8256 0x225c460802f006f 0x181430080230fa2) (w 0x54006802b0002 0x1ffc0678800805f 0x230430080370fea 0x14400b83fd112e))) (q (q (w 0x15ac00a802f015e 0xac00086050a46 0xf4200ac7d5001a 0xbfa017c08505de) (w 0xa044dd8bd313be 0x18143ee8845087e 0xf1c0dc8c450192 0xd1c1e882f50ba2)) (q (w 0xe40178003015e 0x340158001001e 0x1cc40a4003802a 0x8c006402f8fce) (w 0x1f5401b87d08047 0x1f5201cc8971182 0x4ac097893700ae 0x401180330072)))) (q (q (q (w 0x8e01580030c02 0x1fd43fc8937018d 0xdc0ae81290fc6 0xbc44b88c10e6e) (w 0x5c1fe860517b2 0x180401180af00a2 0x3400a84670006 0x1f82001c02b0002)) (q (w 0x1f543ef87d3019e 0xc46e8000801b 0xe000800300c6 0x15ac30286010019) (w 0x4015800301f6 0x1ca43ec400d8a46 0x1ae43ea87cf0fa6 0x3b4066800d112e))) (q (q (w 0x36000800301f6 0x18c00082350005 0x9a001c00d0002 0x600080030c12) (w 0x1f5c3a083ef0fb5 0xe3e887a70f9e 0x48404480cd0129 0x36000800f12a6)) (q (w 0x14542db40159362 0x13e41fd82d30296 0x2b200bc46506c6 0x8e407740238122) (w 0x52a013c7590fae 0x5a411f83f717de 0xb1415a803d07b6 0xae0008465054a))))) (q (q (q (q (w 0x42a017c0150f11 0x53415f81e7032e 0xad401e8147028a 0xce00780010506) (w 0x1e9c3c480910101 0xde01787590f9e 0xf34313829f0e31 0x118c02e403981f6)) (q (w 0x70407d838f0077 0xf600085ff11f2 0x8c4313820904dd 0x181401e404981f6) (w 0x641b880048097 0xe45248601093a 0x1f7c2128001006e 0x1f7a026c7590faa))) (q (q (w 0x13e3ac87d50912 0x292426580fb0075 0x13c300803b8002 0xdc02587df084a) (w 0xe82025c7d50eb2 0x13e3ac87d50832 0x1f44027860511f1 0x9a027c7d50096)) (q (w 0x106402787df0052 0x3c3ea804b0fa2 0x1d2014c7a70eb2 0x12e3f082950de6) (w 0x1352028c6070051 0x1f5c0ab85050266 0x40078039003a 0x8400e40558fb6)))) (q (q (q (w 0x3c02a87d1004e 0x1e9c3e780370002 0x182402887df0052 0xf3419240278052) (w 0x1a64023405581f6 0x1d0402a87d3112e 0x12c3ec80010266 0x11e3ed87d9001e)) (q (w 0x1f44046841d0229 0x1f3c01b8001008e 0x29bc01487a70eb2 0x182401380510fbe) (w 0x183c04a40278052 0x132014c00101f6 0xdc059825d04ca 0x13c00080270436))) (q (q (w 0x994086849c808f 0x7cc232860f04ba 0xdc1868029008e 0x109400080270436) (w 0x1d643ea804f0fbe 0x18d42a38934808f 0x214136825d02ce 0x12e10d83930166)) (q (w 0x1d0409580310341 0x1f4444b83391182 0x1f7c21280470096 0x1f3c01b87d5009e) (w 0xc600080270eb2 0x9b4099814d09a9 0x743eb85050c1e 0x182418687db0052)))))) (q (q (q (q (q (w 0x410d87cf001e 0xc2014c6070fbe 0x1d43f040478c06 0x1bcc3ec87cf008e) (w 0xdc0188029052a 0xc4304800f004e 0x11941b8811c804f 0x308459b40298002)) (q (w 0x2b4c1cc816b000a 0x13a456082d70a26 0x4232800f01f6 0x14541cb85b68063) (w 0xc433981c90296 0x4300846506c6 0x4111805c8063 0x1d6401187a6806f))) (q (q (w 0x8e00083490f12 0x61a023c3cd1469 0x63c0a5401f803e 0x19cc29f81d90392) (w 0x8a025c00505f6 0x2502011c027084e 0x9e00084651672 0x5b4010c0010041)) (q (w 0x3741d4404d8faa 0x1bcc0008a4908d2 0x150c3e982950e42 0x16d2027c7e10fb2) (w 0x11c00240518656 0x2e2023c0010012 0x15600083cd0032 0x1f3c00883b104b5)))) (q (q (q (w 0xc741e680b88023 0x17f202bc0010046 0xf3414f802315ca 0x443ea405b8002) (w 0x1e2402b81608023 0xa6014860a80af 0x16c425848d14ad 0x16e0118001079a)) (q (w 0x16c3c480110fb5 0x4602b860b0052 0x1e24008804702c1 0x21c1d880168023) (w 0x1e243ea87df082e 0x180405087d10002 0x181402a87d10f12 0xd0c59b40478022))) (q (q (w 0xf2c05f82d680af 0x15c0028017004a 0xecc1bc83890e7a 0x11c3d787b70f52) (w 0x15414d8ac10fa2 0x1804011800108ca 0x20aa00bc0110c0a 0x51c28f857f03da)) (q (w 0x295c4ba88370b86 0x212c06681970416 0x189c21783f90306 0x14055801b05e6) (w 0x18040118001079a 0x6e00782bb0c0a 0x1ec43d581550f71 0x1f4421c87af0f52))))) (q (q (q (q (w 0x5c30080010036 0x5e3c480110c0a 0x2cc429d820b12e9 0x25842bc8b190796) (w 0x240028a33073e 0x40088017067a 0x8c43d89008023 0x18200bc0010436)) (q (w 0xe9c00283bd1446 0x8c00080170c16 0x147c189857e802f 0x115415b88ed05a6) (w 0x1564161853b03ae 0x9cc04a814b0366 0xac1de80a91446 0x5c3008605000a))) (q (q (w 0x8c000801106ee 0x400c80048023 0x43c4803f02c2 0x1a43e840178bfe) (w 0x43ea81c1079e 0x1e2400b85ff0022 0x6e020800e802f 0x1f4405084170cb5)) (q (w 0x1e2400787cf0036 0x14c0b0401b8f4e 0x1f543ed87df0036 0x11943c48017001e) (w 0x55c069401b8002 0x1e9c3ea87df0fae 0x6c00785230002 0x2b200bc5df002e)))) (q (q (q (w 0x1f841e787d1003e 0x1e9c3ea87d70fa6 0x5c3c4801f801e 0x44291801b0fb6) (w 0x5c0008348802f 0x1e9a00dc601002f 0x181400b4025805a 0x1fcc50a85e4805b)) (q (w 0x230c47e83730fce 0x534128866b0cce 0x8242a085150d96 0x110c190859d0296) (w 0x2cdc34883fb0842 0x1416c84030376 0x145c00c808902ea 0x42328363001e))) (q (q (w 0x1fcc2b087f0800b 0x28447887e70fca 0x4400780050fa2 0x1e9c016801b002e) (w 0x14c59c804a800b 0x3c2328363000a 0x1600b80110002 0x6c0088523003d)) (q (w 0x2802002c789000a 0x6cc182810b1a66 0xcc13b82730296 0x8c006863f11b6) (w 0x180401586050022 0x1e2400280170002 0x148c012800e800b 0x140008021003a)))))))) (q (q (q (q (q (w 0xaca002c02f0f12 0x1d2c185838d07be 0x1c1c35f83d50cc6 0x43ed85ff0fc2) (w 0x1dbc00287d90b8a 0x164056400d8c0a 0x43ea800d01ea 0x5f4263400d8f4e)) (q (w 0x10ec06b88f90f9e 0x1f8423481610046 0x17fc00687d50fa6 0x13c3eb40118c0a) (w 0x17142ff87d50fb6 0x1814002800d0022 0x1043e7400d8f12 0x884000800f05d6))) (q (q (w 0x463ea87df0fb6 0x103c265813502ed 0x8c02087cf0086 0xa5436087db0faa) (w 0x340088439001e 0x14431240118f4e 0x5e14a86c10f9e 0x162008c6010021)) (q (w 0x23fc00086250552 0x212a00cc00f112e 0x400c804304a6 0x1e9c00680350046) (w 0x1f7c00b87d28033 0x34007801b8faa 0x29243ea401d8032 0x74021840f003f)))) (q (q (q (w 0x1f4200ec0110032 0x64006801d000e 0x29da008c7a70022 0x6600083cd04b6) (w 0x1f3c0048ae51369 0xf3401187d50032 0x263d384390002 0x2400cc0df02c1)) (q (w 0x4400284e50002 0x107c59e4009801a 0xd342d782ed1262 0x1f4430081270fb6) (w 0x1b6404480a1013a 0x5c25080ad06d2 0x1f7c3eb87d302ae 0x3c01180010faa))) (q (q (w 0x177c004800d0022 0x33a448140118f4e 0x49c0c3834d01ca 0x107c21187d10112) (w 0x7c003801b015a 0x1f543ef87e10fa6 0x3400780230002 0x1e243d380090022)) (q (w 0x180c003c789002a 0x3630380068013 0x10d444d8179006d 0x4600381610046) (w 0x10d402181370025 0x58400280070046 0x62008c0110012 0x1427280090002))))) (q (q (q (q (w 0x1842002c011001a 0x10d420383b1152a 0x1f4c05687d10112 0x1401187e1079e) (w 0x1c004866f124e 0x163c480150f12 0xa401880a70a2d 0x140118001004e)) (q (w 0x405386f6800f 0xcc43a040098046 0x1dbc3ea87db0fc2 0x8c2ff812f0252) (w 0x7dc074400d800a 0x1f643ed87e10fa6 0x14011800f0faa 0x1f4408182e08023))) (q (q (w 0x4e00680050012 0x1b0400284270015 0x2e009800d052a 0x1f3a006cc170009) (w 0x216459783b10b2a 0xec49b87d3081e 0x8c05381290012 0xc4c3ef87d50c02)) (q (w 0x1430280070fb2 0x1f4409481a0800f 0x8c14a86c1000e 0x2c00286050c02) (w 0x1d041ca86dc800f 0x1f543eb87df0fb6 0x3c2ff800d196e 0xf40014009800e)))) (q (q (q (w 0x1400787d5009a 0x182c0038009001a 0x2400840038012 0x40c022400b8006) (w 0xc0068cb70016 0xe002800f0012 0x24dc004c3190fa9 0x401181290072)) (q (w 0xc0068601000a 0x1f3c69581a08017 0x4a43ea87d70e82 0x1814300800b0fa2) (w 0x3400180050046 0x1814001400b800e 0x55c024818c8007 0x1e9c3ea87d70012))) (q (q (w 0x13942508669001a 0x3c00080050016 0x249448c4009800e 0x1f3c3ef838917d6) (w 0x2e3ea87d70e82 0x1401181290011 0x2400587d08013 0x109c00680070006)) (w 0x140118131000a 0x10692 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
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
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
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
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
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
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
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
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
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
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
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
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h55 h59 h61 h71 h73 h80 h95 h96 h123 h125 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u97 := (R (R Z4066 u32 32) u96 96)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have good : Claims4 f s2568064 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4123,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z1218,Z2200,(R u128 (R u127 Z3292 127) 128)⟩,⟨(R u1 Z424 1),(R Z1446 u96 96),Z2356,Z3635⟩,⟨(R Z666 u73 73),(R Z1795 u97 97),(R (R Z2646 u119 119) u123 123),Z3833⟩,⟨(R u18 Z974 18),Z2016,Z2912,Z3959⟩⟩,⟨⟨⟨Z159,Z4157,Z159,Z159⟩,(R (R Z1286 u73 73) u81 81),Z2239,Z3337⟩,⟨Z531,(R (R Z1497 u95 95) u125 125),Z2378,Z3706⟩,⟨(R (R Z748 u7 7) u16 16),Z1852,(R Z2699 u114 114),Z3873⟩,⟨Z1038,Z2044,Z2968,(R (R Z4019 u32 32) u96 96)⟩⟩,⟨⟨(R u65 Z239 65),Z1337,Z2276,Z3465⟩,⟨Z575,(R u63 Z1566 63),(R Z2456 u64 64),Z3758⟩,⟨(R (R u80 Z829 80) u96 96),Z1894,Z2753,(R (R Z3903 u32 32) u96 96)⟩,⟨(R Z1074 u81 81),(R Z2086 u33 33),(R Z3016 u114 114),Z4056⟩⟩,⟨⟨(R u71 Z343 71),(R (R Z1392 u95 95) u123 123),(R (R Z2328 u111 111) u125 125),Z3559⟩,⟨Z631,Z1764,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3799⟩,⟨Z948,(R u98 Z1943 98),Z2794,Z3931⟩,⟨(R Z1151 u55 55),(R u34 Z2134 34),Z3194,(R (R Z4078 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4129,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1235,(R Z2220 u123 123),(R u128 (R u127 Z3298 127) 128)⟩,⟨Z512,Z1464,Z2361,Z3644⟩,⟨Z681,(R u34 Z1802 34),Z2654,Z3840⟩,⟨(R u82 Z997 82),Z2020,(R (R Z2934 u59 59) u61 61),(R (R Z3966 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4163,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u18 Z1299 18),Z2247,Z3380⟩,⟨Z546,Z1506,(R u63 Z2385 63),Z3721⟩,⟨(R u80 Z804 80),Z1867,(R (R Z2721 u55 55) u61 61),Z3880⟩,⟨(R Z1048 u17 17),Z2059,Z2977,Z4038⟩⟩,⟨⟨(R Z296 u66 66),Z1355,(R Z2297 u61 61),Z3491⟩,⟨(R u80 Z610 80),(R u63 Z1572 63),(R (R Z2460 u16 16) u64 64),Z3762⟩,⟨(R u82 Z910 82),(R Z1903 u97 97),Z2761,Z3913⟩,⟨(R u18 Z1083 18),Z2093,(R (R Z3092 u59 59) u64 64),Z4062⟩⟩,⟨⟨(R u71 Z347 71),Z1403,Z2332,Z3575⟩,⟨Z639,(R Z1769 u33 33),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3806⟩,⟨Z952,Z1958,(R Z2805 u114 114),Z3938⟩,⟨(R u71 Z1167 71),(R u98 Z2154 98),(R (R Z3200 u61 61) u64 64),Z4108⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4136,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1248,Z2224,Z3319⟩,⟨Z518,(R Z1473 u61 61),Z2365,Z3680⟩,⟨Z707,(R u34 Z1814 34),(R Z2670 u50 50),Z3848⟩,⟨(R u82 Z1007 82),Z2028,Z2947,Z3972⟩⟩,⟨⟨(R u1 Z212 1),(R u82 Z1319 82),Z2254,Z3399⟩,⟨Z556,Z1510,(R u63 Z2394 63),Z3733⟩,⟨(R u80 Z810 80),Z1880,Z2736,Z3884⟩,⟨Z1057,Z2064,(R Z2991 u50 50),Z4044⟩⟩,⟨⟨(R u71 Z331 71),(R Z1367 u59 59),Z2307,Z3500⟩,⟨Z620,(R u98 Z1735 98),(R u80 Z2476 80),Z3771⟩,⟨Z924,(R u34 Z1910 34),(R Z2776 u50 50),Z3918⟩,⟨(R u82 Z1107 82),(R (R Z2114 u73 73) u97 97),(R u128 Z3109 128),(R (R Z4068 u32 32) u96 96)⟩⟩,⟨⟨(R u71 Z351 71),(R Z1415 u32 32),Z2339,Z3589⟩,⟨Z652,Z1780,(R (R Z2615 u55 55) u59 59),Z3823⟩,⟨Z962,(R (R Z1983 u7 7) u55 55),(R (R Z2881 u55 55) u64 64),Z3949⟩,⟨Z1186,Z2170,(R u128 Z3217 128),Z4112⟩⟩⟩,⟨⟨⟨⟨(R u65 Z128 65),Z4153,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1268,Z2230,Z3327⟩,⟨Z524,Z1490,Z2374,Z3686⟩,⟨Z724,(R u98 Z1836 98),Z2682,Z3860⟩,⟨Z1025,Z2040,(R (R Z2961 u123 123) u125 125),Z3978⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R u82 Z1328 82),Z2258,Z3460⟩,⟨(R Z560 u73 73),Z1534,(R u63 Z2401 63),Z3739⟩,⟨(R u80 Z818 80),Z1887,(R Z2749 u119 119),Z3896⟩,⟨Z1065,Z2076,Z2997,Z4049⟩⟩,⟨⟨(R u71 Z336 71),(R Z1388 u95 95),(R Z2324 u111 111),Z3524⟩,⟨Z625,Z1746,Z2488,Z3787⟩,⟨Z936,(R u34 Z1924 34),Z2783,(R (R Z3925 u32 32) u96 96)⟩,⟨(R u82 Z1115 82),(R u34 Z2122 34),(R u128 Z3116 128),(R (R Z4074 u32 32) u96 96)⟩⟩,⟨⟨(R u1 Z417 1),Z1429,Z2344,Z3613⟩,⟨Z659,Z1790,Z2623,Z3829⟩,⟨(R Z967 u81 81),Z2011,(R u128 Z2899 128),Z3955⟩,⟨Z1211,(R Z2191 u59 59),(R Z3228 u125 125),Z4118⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4124,(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z1232 u96 96),Z2211,(R u128 (R u127 Z3293 127) 128)⟩,⟨(R u1 Z426 1),Z1447,Z2357,Z3639⟩,⟨(R Z670 u73 73),Z1799,Z2647,Z3835⟩,⟨(R u18 Z981 18),Z2017,Z2922,Z3960⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4158,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u18 Z1290 18),Z2240,Z3339⟩,⟨Z536,(R Z1498 u125 125),Z2379,Z3716⟩,⟨(R (R Z749 u7 7) u16 16),Z1854,Z2700,Z3874⟩,⟨Z1039,Z2047,Z2969,Z4025⟩⟩,⟨⟨(R Z272 u2 2),Z1341,Z2283,Z3467⟩,⟨Z585,(R u63 Z1568 63),(R Z2457 u16 16),Z3759⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1898,Z2755,Z3906⟩,⟨Z1076,(R Z2088 u33 33),(R Z3017 u114 114),Z4059⟩⟩,⟨⟨(R u71 Z344 71),(R (R Z1393 u95 95) u123 123),Z2329,Z3560⟩,⟨Z632,Z1765,Z2525,Z3800⟩,⟨Z949,(R u98 Z1944 98),Z2795,Z3934⟩,⟨(R (R Z1153 u7 7) u55 55),(R u98 Z2145 98),Z3195,Z4103⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4131,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1236,(R (R Z2221 u111 111) u123 123),(R u128 (R Z3316 u96 96) 128)⟩,⟨Z513,(R Z1469 u61 61),Z2362,Z3651⟩,⟨(R u80 Z700 80),(R u34 Z1810 34),Z2655,Z3841⟩,⟨(R u82 Z998 82),Z2021,(R (R Z2935 u59 59) u61 61),Z3969⟩⟩,⟨⟨⟨Z194,Z4164,Z194,Z194⟩,(R u18 Z1303 18),Z2250,Z3392⟩,⟨Z547,Z1507,(R u63 Z2388 63),Z3722⟩,⟨(R u80 Z805 80),Z1868,(R (R Z2722 u55 55) u61 61),Z3881⟩,⟨Z1051,Z2061,Z2978,Z4039⟩⟩,⟨⟨(R u71 Z328 71),(R Z1363 u59 59),(R Z2299 u61 61),Z3493⟩,⟨Z615,(R u63 Z1573 63),(R (R Z2461 u16 16) u64 64),Z3763⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R Z1904 u97 97),Z2762,Z3914⟩,⟨(R u18 Z1089 18),Z2096,(R (R Z3093 u59 59) u64 64),Z4063⟩⟩,⟨⟨(R u71 Z348 71),Z1404,Z2333,Z3577⟩,⟨Z643,(R Z1770 u33 33),Z2594,Z3808⟩,⟨Z953,Z1959,Z2859,Z3939⟩,⟨(R (R Z1177 u95 95) u119 119),(R u98 Z2157 98),(R (R Z3201 u61 61) u64 64),Z4109⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4137,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1256 u17 17),Z2226,Z3321⟩,⟨Z519,Z1478,Z2368,Z3682⟩,⟨(R u80 Z713 80),(R u98 Z1826 98),Z2679,Z3854⟩,⟨(R u82 Z1009 82),Z2029,Z2958,Z3975⟩⟩,⟨⟨(R u1 Z213 1),(R u82 Z1322 82),Z2255,Z3430⟩,⟨Z557,Z1519,(R u63 Z2396 63),Z3735⟩,⟨(R u80 Z812 80),Z1881,Z2745,Z3885⟩,⟨Z1058,Z2065,Z2992,Z4045⟩⟩,⟨⟨(R u71 Z332 71),Z1369,Z2309,Z3505⟩,⟨Z621,(R u98 Z1736 98),(R u128 (R u80 Z2477 80) 128),Z3773⟩,⟨Z926,(R u34 Z1916 34),(R Z2778 u50 50),Z3919⟩,⟨(R u82 Z1108 82),(R (R Z2115 u73 73) u97 97),(R u128 Z3110 128),(R (R Z4069 u32 32) u96 96)⟩⟩,⟨⟨Z353,Z1423,Z2341,Z3591⟩,⟨Z653,Z1781,(R (R Z2616 u55 55) u59 59),Z3826⟩,⟨Z963,(R (R Z1984 u7 7) u55 55),(R (R Z2883 u55 55) u64 64),Z3950⟩,⟨Z1188,Z2174,(R u128 Z3218 128),Z4113⟩⟩⟩,⟨⟨⟨⟨(R u65 Z129 65),Z4154,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1274,Z2231,Z3328⟩,⟨Z525,(R Z1494 u95 95),Z2375,Z3688⟩,⟨Z736,(R u98 Z1837 98),Z2692,Z3861⟩,⟨Z1027,Z2041,(R (R Z2964 u123 123) u125 125),Z3979⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R u82 Z1329 82),Z2259,Z3462⟩,⟨Z565,Z1535,(R u63 Z2402 63),Z3741⟩,⟨(R u80 Z821 80),Z1888,(R (R Z2750 u119 119) u125 125),Z3897⟩,⟨Z1069,Z2077,Z2998,(R (R Z4050 u32 32) u96 96)⟩⟩,⟨⟨(R u71 Z340 71),(R (R Z1389 u95 95) u123 123),(R (R Z2325 u111 111) u125 125),Z3540⟩,⟨Z626,Z1751,Z2499,Z3789⟩,⟨Z937,(R u98 Z1936 98),Z2787,Z3928⟩,⟨(R u82 Z1120 82),(R u34 Z2125 34),Z3117,(R (R Z4075 u32 32) u96 96)⟩⟩,⟨⟨(R u1 Z420 1),Z1430,Z2345,Z3620⟩,⟨Z660,Z1791,(R (R Z2641 u119 119) u123 123),Z3830⟩,⟨(R u18 Z971 18),Z2013,(R u128 Z2900 128),Z3956⟩,⟨Z1212,(R Z2193 u59 59),(R u63 Z3246 63),Z4119⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81) u97 97),Z4127,(R (R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81) u97 97)⟩,(R Z1233 u96 96),(R (R Z2217 u111 111) u123 123),(R u128 (R u127 Z3295 127) 128)⟩,⟨(R (R Z509 u66 66) u73 73),Z1453,Z2358,Z3641⟩,⟨Z671,(R u34 Z1800 34),Z2652,Z3837⟩,⟨(R u18 Z983 18),Z2018,Z2932,Z3964⟩⟩,⟨⟨⟨Z172,Z4160,Z172,Z172⟩,(R u18 Z1293 18),Z2242,Z3341⟩,⟨Z544,(R (R Z1499 u95 95) u125 125),Z2380,Z3718⟩,⟨(R u80 (R u71 Z752 71) 80),Z1855,Z2710,Z3875⟩,⟨Z1043,Z2053,Z2971,Z4033⟩⟩,⟨⟨Z283,Z1344,Z2285,Z3488⟩,⟨(R u80 Z597 80),(R u63 Z1569 63),(R (R Z2458 u16 16) u64 64),Z3760⟩,⟨(R u82 Z906 82),(R Z1900 u97 97),Z2756,Z3908⟩,⟨(R u18 Z1077 18),(R Z2089 u33 33),Z3071,Z4060⟩⟩,⟨⟨(R u71 Z345 71),Z1394,Z2330,Z3572⟩,⟨Z633,Z1766,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3801⟩,⟨Z950,(R u98 Z1948 98),(R Z2801 u114 114),Z3935⟩,⟨(R (R Z1154 u7 7) u55 55),(R u98 Z2148 98),(R (R Z3198 u61 61) u64 64),Z4104⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4132,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1239,(R (R Z2222 u111 111) u123 123),Z3317⟩,⟨Z516,(R Z1470 u61 61),Z2363,Z3665⟩,⟨(R u80 Z701 80),(R u34 Z1811 34),Z2656,Z3842⟩,⟨(R u82 Z999 82),Z2025,(R (R Z2938 u59 59) u61 61),Z3970⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4166,(R u1 Z199 1),(R u1 Z199 1)⟩,(R u18 Z1306 18),Z2252,Z3393⟩,⟨Z548,Z1508,(R u63 Z2390 63),Z3724⟩,⟨(R u80 Z807 80),Z1872,(R (R Z2724 u55 55) u61 61),Z3882⟩,⟨Z1052,Z2062,(R Z2989 u50 50),Z4040⟩⟩,⟨⟨(R u71 Z329 71),(R Z1364 u59 59),(R Z2300 u61 61),Z3495⟩,⟨Z618,(R u34 Z1719 34),(R u128 Z2473 128),Z3764⟩,⟨Z917,Z1905,Z2767,Z3916⟩,⟨(R u18 Z1094 18),Z2102,(R (R Z3094 u59 59) u64 64),Z4064⟩⟩,⟨⟨(R u71 Z349 71),Z1410,Z2335,Z3579⟩,⟨Z647,Z1777,Z2598,Z3813⟩,⟨Z960,(R Z1979 u55 55),Z2872,Z3940⟩,⟨Z1182,(R u98 Z2160 98),(R u128 Z3214 128),Z4110⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4139,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1262,Z2228,Z3323⟩,⟨Z521,Z1479,Z2370,Z3683⟩,⟨Z716,(R u98 Z1827 98),Z2680,Z3858⟩,⟨(R u82 Z1011 82),Z2031,(R (R Z2959 u123 123) u125 125),Z3976⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R u82 Z1323 82),Z2256,Z3445⟩,⟨Z558,Z1532,(R u63 Z2398 63),Z3737⟩,⟨(R u80 Z814 80),Z1882,(R (R Z2747 u119 119) u125 125),Z3886⟩,⟨Z1063,Z2067,Z2994,Z4046⟩⟩,⟨⟨(R u71 Z333 71),Z1370,Z2320,Z3506⟩,⟨Z622,(R u98 Z1739 98),(R u80 Z2479 80),Z3774⟩,⟨Z934,(R u34 Z1917 34),Z2781,Z3923⟩,⟨(R u82 Z1109 82),Z2117,(R u128 Z3114 128),(R (R Z4070 u32 32) u96 96)⟩⟩,⟨⟨(R (R Z377 u7 7) u16 16),Z1424,Z2342,Z3595⟩,⟨Z654,Z1782,(R (R Z2619 u55 55) u59 59),Z3827⟩,⟨(R Z964 u81 81),(R u71 Z1997 71),(R (R Z2884 u55 55) u64 64),Z3951⟩,⟨Z1189,Z2179,(R u128 Z3219 128),Z4114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z130 65),Z4155,(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R Z1282 u73 73) u81 81),Z2233,Z3333⟩,⟨Z529,(R (R Z1495 u95 95) u125 125),Z2376,Z3697⟩,⟨(R (R Z746 u7 7) u16 16),(R u98 Z1839 98),Z2693,Z3866⟩,⟨Z1032,Z2042,Z2965,Z3980⟩⟩,⟨⟨(R u65 Z237 65),(R u82 Z1331 82),Z2270,Z3463⟩,⟨Z573,Z1536,Z2435,Z3745⟩,⟨(R (R u80 Z827 80) u96 96),Z1892,(R Z2751 u125 125),Z3901⟩,⟨(R Z1070 u81 81),Z2080,Z3001,Z4053⟩⟩,⟨⟨(R u71 Z341 71),(R (R Z1390 u95 95) u123 123),(R (R Z2326 u111 111) u125 125),Z3542⟩,⟨Z628,Z1754,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3792⟩,⟨(R Z940 u17 17),(R u98 Z1937 98),Z2788,Z3929⟩,⟨Z1126,(R u34 Z2128 34),(R Z3121 u123 123),(R (R Z4076 u32 32) u96 96)⟩⟩,⟨⟨(R u1 Z421 1),Z1440,Z2348,Z3632⟩,⟨Z664,Z1792,(R (R Z2642 u119 119) u123 123),Z3831⟩,⟨(R u18 Z972 18),Z2014,(R u128 Z2905 128),Z3957⟩,⟨Z1214,(R Z2195 u59 59),(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64),Z4120⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z88,Z4128,Z88,Z88⟩,(R Z1234 u96 96),(R (R Z2219 u111 111) u123 123),(R u128 (R u127 Z3296 127) 128)⟩,⟨(R (R Z510 u66 66) u73 73),Z1455,Z2359,Z3642⟩,⟨Z680,(R u34 Z1801 34),Z2653,Z3839⟩,⟨(R u18 Z985 18),Z2019,(R (R Z2933 u59 59) u61 61),Z3965⟩⟩,⟨⟨⟨Z184,Z4161,Z184,Z184⟩,(R u18 Z1297 18),Z2243,Z3352⟩,⟨Z545,Z1500,Z2381,Z3719⟩,⟨(R u80 (R u71 Z755 71) 80),Z1866,Z2719,Z3876⟩,⟨(R Z1044 u17 17),Z2056,Z2972,(R (R Z4035 u32 32) u96 96)⟩⟩,⟨⟨(R Z295 u66 66),Z1349,Z2294,Z3489⟩,⟨(R u80 Z598 80),(R u63 Z1571 63),(R (R Z2459 u16 16) u64 64),Z3761⟩,⟨(R u82 Z907 82),(R Z1901 u97 97),Z2757,Z3909⟩,⟨(R u18 Z1081 18),Z2091,Z3085,Z4061⟩⟩,⟨⟨(R u71 Z346 71),Z1398,Z2331,Z3574⟩,⟨Z634,(R Z1768 u33 33),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3803⟩,⟨Z951,Z1955,(R Z2804 u114 114),Z3936⟩,⟨(R (R Z1155 u7 7) u55 55),(R u98 Z2151 98),(R (R Z3199 u61 61) u64 64),Z4105⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4135,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1242,Z2223,Z3318⟩,⟨Z517,(R Z1471 u61 61),Z2364,Z3670⟩,⟨Z704,(R u34 Z1813 34),Z2665,Z3847⟩,⟨(R u82 Z1000 82),Z2026,Z2946,Z3971⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4167,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1316 82),Z2253,Z3397⟩,⟨Z555,Z1509,(R u63 Z2392 63),Z3726⟩,⟨(R u80 Z808 80),(R Z1877 u33 33),(R (R Z2726 u55 55) u61 61),Z3883⟩,⟨Z1053,Z2063,(R Z2990 u50 50),Z4041⟩⟩,⟨⟨(R u71 Z330 71),(R Z1366 u59 59),(R Z2302 u61 61),Z3496⟩,⟨Z619,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u80 Z2474 80),Z3765⟩,⟨Z922,(R u34 Z1906 34),Z2768,Z3917⟩,⟨(R u82 Z1103 82),(R (R Z2112 u73 73) u97 97),(R (R Z3096 u59 59) u64 64),(R (R Z4067 u32 32) u96 96)⟩⟩,⟨⟨(R u71 Z350 71),Z1414,Z2337,Z3582⟩,⟨Z648,Z1778,Z2604,Z3816⟩,⟨Z961,(R (R Z1982 u7 7) u55 55),(R (R Z2880 u55 55) u64 64),(R (R Z3946 u32 32) u96 96)⟩,⟨Z1185,(R u98 Z2161 98),(R u128 Z3215 128),Z4111⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4140,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1265,Z2229,Z3325⟩,⟨Z522,Z1481,Z2371,Z3684⟩,⟨Z722,(R u98 Z1828 98),Z2681,Z3859⟩,⟨Z1023,Z2039,(R (R Z2960 u123 123) u125 125),Z3977⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R u82 Z1325 82),Z2257,Z3449⟩,⟨(R Z559 u73 73),Z1533,(R u63 Z2399 63),Z3738⟩,⟨(R u80 Z816 80),Z1886,(R (R Z2748 u119 119) u125 125),Z3895⟩,⟨Z1064,Z2070,Z2995,Z4048⟩⟩,⟨⟨(R u71 Z335 71),Z1381,(R (R Z2323 u111 111) u125 125),Z3517⟩,⟨Z624,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u128 (R u80 Z2480 80) 128),Z3784⟩,⟨Z935,(R u34 Z1922 34),Z2782,Z3924⟩,⟨(R u82 Z1113 82),(R u34 Z2119 34),(R u128 Z3115 128),(R (R Z4073 u32 32) u96 96)⟩⟩,⟨⟨(R (R Z378 u7 7) u16 16),Z1428,Z2343,Z3596⟩,⟨Z658,Z1789,(R (R Z2620 u55 55) u59 59),Z3828⟩,⟨(R Z966 u81 81),(R (R Z2005 u111 111) u119 119),Z2898,Z3952⟩,⟨Z1192,Z2185,Z3222,Z4115⟩⟩⟩,⟨⟨⟨⟨Z146,Z4156,Z146,Z146⟩,(R (R Z1285 u73 73) u81 81),Z2235,Z3335⟩,⟨Z530,(R (R Z1496 u95 95) u125 125),Z2377,Z3703⟩,⟨(R Z747 u16 16),Z1850,(R Z2697 u114 114),Z3868⟩,⟨Z1037,Z2043,Z2966,Z4017⟩⟩,⟨⟨(R u65 Z238 65),(R u82 Z1332 82),Z2275,Z3464⟩,⟨Z574,(R Z1552 u96 96),Z2446,Z3756⟩,⟨(R (R u80 Z828 80) u96 96),Z1893,(R (R Z2752 u119 119) u125 125),Z3902⟩,⟨(R Z1072 u81 81),Z2083,(R Z3015 u114 114),Z4055⟩⟩,⟨⟨(R u71 Z342 71),(R Z1391 u123 123),(R Z2327 u125 125),Z3543⟩,⟨Z630,Z1763,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3793⟩,⟨(R Z941 u17 17),(R u98 Z1942 98),Z2789,Z3930⟩,⟨Z1129,(R u34 Z2131 34),Z3177,(R (R Z4077 u32 32) u96 96)⟩⟩,⟨⟨(R u1 Z423 1),(R Z1442 u96 96),Z2354,Z3633⟩,⟨(R Z665 u73 73),(R Z1794 u97 97),(R (R Z2645 u119 119) u123 123),Z3832⟩,⟨(R u18 Z973 18),Z2015,(R Z2908 u119 119),Z3958⟩,⟨Z1215,(R Z2196 u59 59),(R u128 (R u127 Z3291 127) 128),Z4122⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
