import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s2456618 : Store4 := (node (node (node (node (node (lf 1161964990027153418) (lf 56630151028807) (lf 64329148424243) (lf 2031651)) (node (lf 10738720922) (lf 8855446076609906966672) (lf 3490077) (lf 126458199326806)) (node (lf 15906218155) (lf 12765570287955624935450) (lf 3244381) (lf 15906218155)) (node (lf 136901614297257) (lf 1941733) (lf 123154966773776) (lf 136901614297257))) (node (node (lf 13892968607) (lf 58829174317131) (lf 136905641320661) (lf 16912859260)) (node (lf 88521357631633) (lf 133055538446547) (lf 3244331) (lf 126458870415456)) (node (lf 1466419) (lf 53332555767837) (lf 3506535) (lf 1466419)) (node (lf 103366643826858) (lf 132506789404841) (lf 131951596797976) (lf 103366643826858))) (node (node (lf 1253401) (lf 7315529805) (lf 1711436585663037532) (lf 119859250413626)) (node (lf 125356406571176) (lf 48934106587159) (lf 3473729) (lf 131956831289446)) (node (lf 7852171315) (lf 6510338079) (lf 3359091) (lf 7852171315)) (node (lf 139100906021045) (lf 129758144512202) (lf 128653330300956) (lf 139100906021045))) (node (node (lf 120407194837147) (lf 1712209) (lf 3187075) (lf 2031683)) (node (lf 102816082665643) (lf 53332287234073) (lf 3457359) (lf 102816082665643)) (node (lf 11437260579666835947542) (lf 1859683) (lf 3383707) (lf 11437260579666835947542)) (node (lf 1441185969645944864) (lf 139104127639725) (lf 131951999451166) (lf 1441185969645944864)))) (node (node (node (lf 5033517067) (lf 12027736546106405347394) (lf 1666395090623021106) (lf 1425475)) (node (lf 2214846489) (lf 50033618231379) (lf 3440927) (lf 16644751446)) (node (lf 15906218125) (lf 120960977617098) (lf 3408225) (lf 15906218125)) (node (lf 1116994424494424216) (lf 1612345848116297798) (lf 131951059927056) (lf 1116994424494424216))) (node (node (lf 3422773267) (lf 99739700883462732043010058) (lf 9298276040562678857908) (lf 117659958689846)) (node (lf 319523) (lf 6241853525) (lf 3162419) (lf 16644833376)) (node (lf 63225878470707) (lf 105180088500219139439820828) (lf 3359083) (lf 63225878470707)) (node (lf 1548349) (lf 8855486620552901755048) (lf 10469269532) (lf 1548349))) (node (node (lf 118759605141657) (lf 15906480331) (lf 16980549853) (lf 126456320278586)) (node (lf 3288670247) (lf 12617996333166656897046) (lf 3178821) (lf 133056611369066)) (node (lf 7852236853) (lf 6376054863) (lf 3178869) (lf 7852236853)) (node (lf 1135011022027194524) (lf 129207784521898) (lf 10603487262) (lf 1135011022027194524))) (node (node (lf 1286173) (lf 62127843434569) (lf 3326211) (lf 13825253454)) (node (lf 102266259734699) (lf 123709622509721) (lf 3342675) (lf 102266259734699)) (node (lf 12349530290) (lf 106994141370980030466244642) (lf 3506559) (lf 12349530290)) (node (lf 614467) (lf 1974385) (lf 1425443) (lf 614467)))) (node (node (node (lf 1433745) (lf 7047028807) (lf 134156727894194) (lf 15033811040)) (node (lf 2214830105) (lf 102157552558725185994768402) (lf 3178789) (lf 15369715802)) (node (lf 7583703081) (lf 1810525) (lf 3514795) (lf 7583703081)) (node (lf 11584834534455804051498) (lf 15571149026) (lf 85772107743256) (lf 11584834534455804051498))) (node (node (lf 116560313417877) (lf 129207314784459) (lf 136905641238745) (lf 15369420854)) (node (lf 368681) (lf 14564368595) (lf 3522871) (lf 15705350250)) (node (lf 133602945179827) (lf 123709890977949) (lf 3244397) (lf 133602945179827)) (node (lf 8389107771) (lf 1630362445917470794) (lf 10469531676) (lf 8389107771))) (node (node (lf 50029859659795) (lf 15906480269) (lf 2072825) (lf 16644522042)) (node (lf 7046897705) (lf 14497276114) (lf 3342661) (lf 16644964464)) (node (lf 12685090997) (lf 53332555800657) (lf 3449251) (lf 12685090997)) (node (lf 4228341815) (lf 68727060930637) (lf 113260301500446) (lf 4228341815))) (node (node (lf 8117414157133615939724) (lf 62128917192781) (lf 3514795) (lf 131955220676686)) (node (lf 7315234859) (lf 136903762026649) (lf 3473751) (lf 7315234859)) (node (lf 3825655861) (lf 133056612303075) (lf 86871082516496) (lf 3825655861)) (node (lf 11953940565911115726914) (lf 1657386792527921232) (lf 14362001443) (lf 11953940565911115726914)))) (node (node (node (lf 13892968593) (lf 15638143177) (lf 68727329415253) (lf 15704899690)) (node (lf 2214797329) (lf 133605361377491) (lf 3326245) (lf 16644784218)) (node (lf 132503030849709) (lf 53332555816989) (lf 3342691) (lf 132503030849709)) (node (lf 103916399648923) (lf 62129454243913) (lf 10201096216) (lf 103916399648923))) (node (node (lf 30238650327059) (lf 1679437) (lf 2072701) (lf 138550679928886)) (node (lf 1876137) (lf 16443449557) (lf 3522875) (lf 2031717)) (node (lf 133053122248883) (lf 139103053766813) (lf 3457393) (lf 133053122248883)) (node (lf 8389107765) (lf 130307900334283) (lf 123155772080156) (lf 8389107765))) (node (node (lf 85231410240267290920763402) (lf 1504253957957607498) (lf 2040033) (lf 15033172035)) (node (lf 58827831877675) (lf 53332287348821) (lf 3162443) (lf 16913465468)) (node (lf 31339772796967) (lf 12986944728738600517664) (lf 3391869) (lf 31339772796967)) (node (lf 4094107681) (lf 139104396091627) (lf 10604027934) (lf 4094107681))) (node (node (lf 86441664369572614550798358) (lf 114912858284177) (lf 3244315) (lf 119861129461846)) (node (lf 7315365933) (lf 51133398278219) (lf 3391835) (lf 7315365933)) (node (lf 3825541145) (lf 893029) (lf 9664225296) (lf 3825541145)) (node (lf 1876173) (lf 16175177961) (lf 15435874339) (lf 1876173))))) (node (node (node (node (lf 1812045835) (lf 56630687899719) (lf 1666395641519816786) (lf 16912449571)) (node (lf 1318945) (lf 8855446076609906933904) (lf 3522845) (lf 128657222615126)) (node (lf 12685025453) (lf 12765570287405265141786) (lf 3342685) (lf 12685025453)) (node (lf 136901614297241) (lf 2007269) (lf 15369109520) (lf 136901614297241))) (node (node (lf 10035389090458612408332) (lf 58829979639883) (lf 136905641320629) (lf 102266795671606)) (node (lf 123705863954589) (lf 5973385299) (lf 3309867) (lf 128657893703776)) (node (lf 32439284441139) (lf 68725987057741) (lf 3211625) (lf 32439284441139)) (node (lf 103366643826842) (lf 136904835915977) (lf 16644243480) (lf 103366643826842))) (node (node (lf 48929945346069) (lf 5436448781) (lf 1711436585663037500) (lf 123157785346106)) (node (lf 1324087979945549858) (lf 48934106488855) (lf 3506497) (lf 16644882534)) (node (lf 4094107701) (lf 6376087639) (lf 3391859) (lf 4094107701)) (node (lf 103916399599773) (lf 129758144512170) (lf 131951865233436) (lf 103916399599773))) (node (node (lf 120409073885339) (lf 53331750412365) (lf 3227907) (lf 117661569302606)) (node (lf 129204361732267) (lf 12691760790363645214744) (lf 3490127) (lf 129204361732267)) (node (lf 11437260579116744491030) (lf 63229100089443) (lf 3408255) (lf 11437260579116744491030)) (node (lf 1441185969377509408) (lf 130307900154029) (lf 133051511095326) (lf 1441185969377509408)))) (node (node (node (lf 94568470151309) (lf 1646665) (lf 134706483716307) (lf 13825851470)) (node (lf 2214846481) (lf 63228026216531) (lf 3473695) (lf 138552827412566)) (node (lf 11812593834) (lf 120960977617050) (lf 3440993) (lf 11812593834)) (node (lf 1531963) (lf 1612345848116297766) (lf 133050571571216) (lf 1531963))) (node (node (lf 99516339658901) (lf 99740291233316286277107722) (lf 16712114409) (lf 119858981978166)) (node (lf 352291) (lf 7852466261) (lf 3326259) (lf 138553498501216)) (node (lf 63225610002451) (lf 105181121517887267174711324) (lf 3391851) (lf 63225610002451)) (node (lf 4094124085) (lf 9150666052578913616040) (lf 11678220316) (lf 4094124085))) (node (node (lf 1269787) (lf 14832771277) (lf 16980549821) (lf 128655343566906)) (node (lf 3825541159) (lf 12617996333166656798742) (lf 3195205) (lf 16644915306)) (node (lf 12416622771) (lf 6376054815) (lf 3309941) (lf 12416622771)) (node (lf 516155) (lf 1941613) (lf 11678236702) (lf 516155))) (node (node (lf 33537051025421) (lf 62128917192783) (lf 3350935) (lf 15369617486)) (node (lf 1417261) (lf 136903762043081) (lf 3359063) (lf 1417261)) (node (lf 1507511) (lf 133606435250403) (lf 3539327) (lf 1507511)) (node (lf 680003) (lf 62129722695761) (lf 12214255651) (lf 680003)))) (node (node (node (lf 1695889) (lf 5973352521) (lf 134156727763122) (lf 1425509)) (node (lf 2214830097) (lf 102158438020455122562727954) (lf 3195173) (lf 126458467762266)) (node (lf 7583703057) (lf 53332555817045) (lf 3539297) (lf 7583703057)) (node (lf 11584834534455804051482) (lf 1900775) (lf 86871619387416) (lf 11584834534455804051482))) (node (node (lf 47830433718291) (lf 129207314800843) (lf 16712016089) (lf 128655075131446)) (node (lf 10773348927599370633250) (lf 14832804051) (lf 3211577) (lf 16107044965)) (node (lf 133603213615283) (lf 139103053766869) (lf 3285391) (lf 133603213615283)) (node (lf 68723570860085) (lf 1630362445917470762) (lf 113260167282716) (lf 68723570860085))) (node (node (lf 32437673615371) (lf 8707854109071898132620) (lf 2072817) (lf 138550948364346)) (node (lf 12416589993) (lf 1769687) (lf 3162439) (lf 138554572243056)) (node (lf 16443187381) (lf 53332555800609) (lf 3187075) (lf 16443187381)) (node (lf 4228341791) (lf 68727060930605) (lf 117658348077086) (lf 4228341791))) (node (node (lf 8117414155484147122316) (lf 62128917192777) (lf 3547567) (lf 133054732320846)) (node (lf 4094042157) (lf 123709622395033) (lf 3490135) (lf 4094042157)) (node (lf 3825655849) (lf 1876069) (lf 11678122000) (lf 3825655849)) (node (lf 1679561) (lf 1657386792527921200) (lf 14630469667) (lf 1679561)))) (node (node (node (lf 1433759) (lf 127557846040777) (lf 68727329415221) (lf 16107552880)) (node (lf 6509830169) (lf 119861130461395) (lf 3162407) (lf 138553095848026)) (node (lf 97318524493969) (lf 68725718605909) (lf 3359079) (lf 97318524493969)) (node (lf 103916399583387) (lf 62129454243881) (lf 119856968712216) (lf 103916399583387))) (node (node (lf 47830836371475) (lf 5436448843) (lf 68727329366109) (lf 12482797626)) (node (lf 1482925) (lf 16443482325) (lf 3350935) (lf 2031845)) (node (lf 133053390684339) (lf 6510338139) (lf 3482023) (lf 133053390684339)) (node (lf 8389107757) (lf 130307900334251) (lf 10469810204) (lf 8389107757))) (node (node (lf 85232590831888008332066826) (lf 1504253957957607494) (lf 1974497) (lf 1876035)) (node (lf 58827831861259) (lf 53332287348809) (lf 3244363) (lf 58827831861259)) (node (lf 31339772796951) (lf 12986944728738600452128) (lf 3416479) (lf 31339772796951)) (node (lf 3825606689) (lf 132507057873101) (lf 15369224222) (lf 3825606689))) (node (node (lf 10551960982613844549658) (lf 123709085573265) (lf 3277083) (lf 123159664394326)) (node (lf 11879686315) (lf 51133398212635) (lf 3440987) (lf 11879686315)) (node (lf 11511025036863824265240) (lf 958565) (lf 113259361976336) (lf 11511025036863824265240)) (node (lf 1876181) (lf 16175177905) (lf 15704342563) (lf 1876181))))) (node (node (node (node (lf 2885902347) (lf 56630687948871) (lf 1666395641519816754) (lf 12215238710)) (node (lf 2214846493) (lf 8855446076609772716176) (lf 3359007) (lf 131955757547606)) (node (lf 15906250925) (lf 121510733439131) (lf 3318163) (lf 15906250925)) (node (lf 136901614280857) (lf 1892455) (lf 126453501706256) (lf 136901614280857))) (node (node (lf 1812127763) (lf 50033081278475) (lf 139104664576213) (lf 12214362166)) (node (lf 1008894837821505680) (lf 6241820755) (lf 3326251) (lf 131956428636256)) (node (lf 63225878454323) (lf 53332555702301) (lf 3309929) (lf 63225878454323)) (node (lf 103366643761306) (lf 136904835915945) (lf 138548666662936) (lf 103366643761306))) (node (node (lf 118757994471572) (lf 7315628109) (lf 1711436585662906428) (lf 12483076154)) (node (lf 1324114368224616482) (lf 47834326425623) (lf 3522881) (lf 138553901154406)) (node (lf 3825639445) (lf 6376087631) (lf 3424627) (lf 3825639445)) (node (lf 139100906021037) (lf 129758144315562) (lf 16644276252) (lf 139100906021037))) (node (node (lf 120409073901723) (lf 62127843434573) (lf 3260675) (lf 119860592590926)) (node (lf 129205167038635) (lf 136903762043093) (lf 3539279) (lf 129205167038635)) (node (lf 12349530290) (lf 106993846205060452603936802) (lf 3441023) (lf 12349530290)) (node (lf 1441184869865881632) (lf 9298240007368016167084) (lf 16644292638) (lf 1441184869865881632)))) (node (node (node (lf 112161729937549) (lf 5436416071) (lf 133605898215603) (lf 14362722390)) (node (lf 53328528793617) (lf 50033618214931) (lf 3490079) (lf 123159932829786)) (node (lf 1450033) (lf 120960977551514) (lf 3473761) (lf 1450033)) (node (lf 33539064487963) (lf 1612345298024710182) (lf 16644177936) (lf 33539064487963))) (node (node (lf 117108525703317) (lf 120410416455883) (lf 16712114393) (lf 123157516910646)) (node (lf 417827) (lf 5973385237) (lf 3359031) (lf 15436914790)) (node (lf 92487031301390908245950482) (lf 123709890978005) (lf 3457387) (lf 92487031301390908245950482)) (node (lf 4094124077) (lf 1925227) (lf 100066027552796) (lf 4094124077))) (node (node (lf 32437673631771) (lf 15906513101) (lf 778303) (lf 131953878499386)) (node (lf 3825606697) (lf 12617996332616565440534) (lf 3227973) (lf 138554169589866)) (node (lf 12685058227) (lf 6375989279) (lf 3342709) (lf 12685058227)) (node (lf 516151) (lf 68727060930667) (lf 100066161770526) (lf 516151))) (node (node (lf 85837127663781805736280084) (lf 53331750412305) (lf 3449251) (lf 126457662455886)) (node (lf 3288703019) (lf 136903762043033) (lf 3408215) (lf 3288703019)) (node (lf 1499314) (lf 128658297356515) (lf 83572547584016) (lf 1499314)) (node (lf 811075) (lf 62129722695729) (lf 12482723875) (lf 811075)))) (node (node (node (lf 11745353873) (lf 7047094345) (lf 133605831098546) (lf 1876142)) (node (lf 53328528777233) (lf 120410953392339) (lf 3227941) (lf 128657491050586)) (node (lf 11216124826914660876304) (lf 53332555817037) (lf 3162467) (lf 11216124826914660876304)) (node (lf 11584834534455803985946) (lf 1892578) (lf 11678187544) (lf 11584834534455803985946))) (node (node (lf 30238650343447) (lf 119860593524939) (lf 16712016057) (lf 131953610063926)) (node (lf 1417385) (lf 16443416787) (lf 3359035) (lf 16108003440)) (node (lf 133603213631667) (lf 121510733455517) (lf 3375473) (lf 133603213631667)) (node (lf 68723570860077) (lf 1630362445917274154) (lf 117658213859356) (lf 68723570860077))) (node (node (lf 50029859659787) (lf 1695823) (lf 2072801) (lf 13825065027)) (node (lf 15637881001) (lf 1761490) (lf 3211591) (lf 16644980850)) (node (lf 9002857885867424759956) (lf 53332555735073) (lf 3219847) (lf 9002857885867424759956)) (node (lf 4228309023) (lf 110016382146554406048989228) (lf 119857371365406) (lf 4228309023))) (node (node (lf 1302559) (lf 62128917192721) (lf 3383707) (lf 16644685902)) (node (lf 3288702989) (lf 9150593986187843141784) (lf 3211609) (lf 3288702989)) (node (lf 3825655833) (lf 827491) (lf 100065222246416) (lf 3825655833)) (node (lf 1745097) (lf 1657386792527724592) (lf 15033172003) (lf 1745097)))) (node (node (node (lf 1695903) (lf 1663051) (lf 13724904574675183108148) (lf 16241770610)) (node (lf 6509830161) (lf 133055269994707) (lf 3309863) (lf 15033213024)) (node (lf 132503030849705) (lf 68725718605853) (lf 3424615) (lf 132503030849705)) (node (lf 102816351084699) (lf 13282128667113555558440) (lf 123155503644696) (lf 102816351084699))) (node (node (lf 47832446984211) (lf 6241755211) (lf 68727329235005) (lf 113262180548666)) (node (lf 1876141) (lf 1761367) (lf 3375425) (lf 16913309820)) (node (lf 1482805) (lf 6510338135) (lf 3506545) (lf 1482805)) (node (lf 8389107741) (lf 130307900137643) (lf 15369207836) (lf 8389107741))) (node (node (lf 85232590957988797898440714) (lf 1504253957890457670) (lf 138555110064352) (lf 16107044931)) (node (lf 10994520700901422022666) (lf 53332287348761) (lf 3359055) (lf 10994520700901422022666)) (node (lf 31339772698647) (lf 12986944728738332016672) (lf 3506557) (lf 31339772698647)) (node (lf 1441185969646010416) (lf 132507057873069) (lf 126454441230366) (lf 1441185969646010416))) (node (node (lf 10551960982613844549654) (lf 123709085556881) (lf 3326235) (lf 14362124374)) (node (lf 12684992683) (lf 12765570287955625001034) (lf 3490139) (lf 12684992683)) (node (lf 136901614297269) (lf 1876195) (lf 117657408552976) (lf 136901614297269)) (node (lf 125358554317000) (lf 1990771) (lf 16107044899) (lf 125358554317000))))) (node (node (node (node (lf 5033385995) (lf 12027664488512367419458) (lf 1666395641519685682) (lf 12483674170)) (node (lf 53328528793629) (lf 1728595) (lf 3408159) (lf 133055269191766)) (node (lf 15906349229) (lf 120410684874907) (lf 3375457) (lf 15906349229)) (node (lf 136901614182553) (lf 57731273482311) (lf 128652524994576) (lf 136901614182553))) (node (node (lf 5570224147) (lf 58829174300683) (lf 134706483601589) (lf 113261912113206)) (node (lf 1008894837687255184) (lf 7852433491) (lf 3211569) (lf 133055940280416)) (node (lf 32439284424723) (lf 68725987057693) (lf 3342697) (lf 32439284424723)) (node (lf 102816283967642) (lf 136905372803273) (lf 86871887822876) (lf 102816283967642))) (node (node (lf 118759605084308) (lf 14832738507) (lf 1711436585126035516) (lf 15369453626)) (node (lf 1384489) (lf 12617996333166656897094) (lf 3547567) (lf 131957099724906)) (node (lf 7852204085) (lf 6376087583) (lf 3506547) (lf 7852204085)) (node (lf 139100906021021) (lf 1062978719843958954) (lf 138548935098396) (lf 139100906021021))) (node (node (lf 119857371906203) (lf 53331750412361) (lf 3293443) (lf 123159127523406)) (node (lf 129205167055019) (lf 136904298930391) (lf 3162451) (lf 129205167055019)) (node (lf 12349530290) (lf 106994141352965631956762658) (lf 3473791) (lf 12349530290)) (node (lf 581699) (lf 9298240007367613317292) (lf 138549069316126) (lf 581699)))) (node (node (node (lf 1302673) (lf 5973286983) (lf 134156727894226) (lf 14631157850)) (node (lf 6509830175) (lf 63227757748243) (lf 3522847) (lf 14630559834)) (node (lf 7583703085) (lf 120410617757850) (lf 3490145) (lf 7583703085)) (node (lf 33539064422427) (lf 15571149026) (lf 138548129792016) (lf 33539064422427))) (node (node (lf 116560313385109) (lf 129206509478091) (lf 16712114361) (lf 12214640694)) (node (lf 811043) (lf 7852499029) (lf 3424567) (lf 15704342629)) (node (lf 102816619602099) (lf 123709890977997) (lf 3506539) (lf 102816619602099)) (node (lf 4094124061) (lf 59930565173323) (lf 102265050841116) (lf 4094124061))) (node (node (lf 32437673615379) (lf 15906611405) (lf 25636356158) (lf 133053390143546)) (node (lf 7046832169) (lf 14497276114) (lf 3293509) (lf 133057014022256)) (node (lf 16443154611) (lf 1843297) (lf 3252619) (lf 16443154611)) (node (lf 516127) (lf 68726792478765) (lf 102265185058846) (lf 516127))) (node (node (lf 85837127663781805736280076) (lf 62127843434513) (lf 3482023) (lf 128656685744206)) (node (lf 4094009387) (lf 123709622493337) (lf 3424599) (lf 4094009387)) (node (lf 1515577) (lf 133056343867619) (lf 85771570872336) (lf 1515577)) (node (lf 630857) (lf 62129722499121) (lf 13825064995) (lf 630857)))) (node (node (node (lf 13892837521) (lf 7047159881) (lf 2007157) (lf 15436464230)) (node (lf 6509830173) (lf 133605361361107) (lf 3309861) (lf 131956025983066)) (node (lf 97318524526737) (lf 68725987057755) (lf 3309923) (lf 97318524526737)) (node (lf 11584834533905444192282) (lf 1908841) (lf 102264782405656) (lf 11584834533905444192282))) (node (node (lf 47830836387863) (lf 128656686547147) (lf 1121530463204868280) (lf 16644489270)) (node (lf 1482921) (lf 14832836821) (lf 3391803) (lf 16241279077)) (node (lf 102266796671155) (lf 121510733389981) (lf 3408241) (lf 102266796671155)) (node (lf 68723570860061) (lf 1630361895557480490) (lf 119857237147676) (lf 68723570860061))) (node (node (lf 50031738740763) (lf 12322848423588720623686) (lf 2040049) (lf 14362001475)) (node (lf 1400875) (lf 1777753) (lf 3342663) (lf 138554706460786)) (node (lf 1499191) (lf 12986944728738600517712) (lf 3375485) (lf 1499191)) (node (lf 4094107697) (lf 110016824868412175078228012) (lf 123155906297886) (lf 4094107697))) (node (node (lf 18144022454295) (lf 114912858316945) (lf 3457297) (lf 138552290541646)) (node (lf 7315267629) (lf 1794139) (lf 3359067) (lf 7315267629)) (node (lf 3825639449) (lf 860261) (lf 102264245534736) (lf 3825639449)) (node (lf 1745101) (lf 1657386792259289136) (lf 1876003) (lf 1745101)))) (node (node (node (lf 1695919) (lf 50033081294923) (lf 13724936101521842143284) (lf 2031790)) (node (lf 88521357631641) (lf 133055538430163) (lf 3162411) (lf 15369764960)) (node (lf 1080961228892078224) (lf 68725987057749) (lf 3457383) (lf 1080961228892078224)) (node (lf 846779546229620890) (lf 136905372803303) (lf 15369175064) (lf 846779546229620890))) (node (node (lf 47832447049751) (lf 6241787981) (lf 68726792364093) (lf 117660227125306)) (node (lf 1876149) (lf 48934106587207) (lf 3408193) (lf 128658296356966)) (node (lf 3825639475) (lf 6510338127) (lf 3539313) (lf 3825639475)) (node (lf 103916399665309) (lf 129207851638955) (lf 126454307012636) (lf 103916399665309))) (node (node (lf 102815008792731) (lf 13960339658) (lf 3162371) (lf 16241279043)) (node (lf 10994736873683535806474) (lf 53332287332377) (lf 3440975) (lf 10994736873683535806474)) (node (lf 11437260579666835947558) (lf 1013430876934635680) (lf 3359103) (lf 11437260579666835947558)) (node (lf 1441185969646010400) (lf 139104127639757) (lf 128653464518686) (lf 1441185969646010400))) (node (node (lf 10551960982613777399830) (lf 123709085524113) (lf 3391773) (lf 15369683030)) (node (lf 11611234445) (lf 12765570287955625000986) (lf 3539291) (lf 11611234445)) (node (lf 101717107875993) (lf 1908965) (lf 119856431841296) (lf 101717107875993)) (node (lf 47834058006599) (lf 64329148555315) (lf 16241279011) (lf 47834058006599))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15ca36dc299059d 0xcfc12b46dd8226 0x158424246df84d6 0x12f2370c4bd090b) (w 0x1b840f046e38ac2 0x73c02b80788dcb 0x131623984c48dcf 0x11c426146e983c6)) (q (w 0x190a375c48d03c6 0xdac1c746ed80ae 0x1bc622a86a88ddf 0x142a379c1cd0c09) (w 0xd041ae450b8aa2 0x15c32446f5811e 0x121428346f78d26 0x1bee2b4844e8df3))) (q (q (w 0x1f437ec48d08e2 0x11d42af844e8dff 0x1c062b0850688eb 0x141c381c5610abd) (w 0x1c1e1ae8705889e 0x125a25ac5610969 0x1c2605984cf0a0a 0x11bc28f470b83e2)) (q (w 0x1c3611983088a3f 0x157c387c5610a69 0x1c4e239848e8e23 0xf5c266854f0a61) (w 0x4d40b443d783e2 0x1c5e02581a48e2b 0x1ea38cc1350341 0x22c2c0471b80ae)))) (q (q (q (w 0x72c303471d811e 0x12442a984a88e3f 0x772254c0b3025a 0x54c21441dd8362) (w 0xfc4387851a82a7 0x1c860a581368a37 0x1332391c4b50979 0xca40f885010a9e)) (q (w 0x1c9e0e581e08e4b 0x130c394c5110a1d 0x1cb629d84e08e57 0x12ba271c51109c5) (w 0x1be41ad446d88da 0x13de2b084f6895f 0x156c25b46f98a0e 0x1cc627b85568e5f))) (q (q (w 0x12640f8846b09a1 0x1cd62b2844e8e67 0x13ba39bc5610959 0x122624487398aa2) (w 0x137a39dc56109d5 0x156c2ac473d8e72 0x11c6238848c8e7f 0x2cc25985550925)) (q (w 0x19fe33f80c0891b 0x3023a0c4c903e1 0x11ac24c47438d7a 0x514384446b8166) (w 0x7342e6414583e2 0xdf41c184108933 0x1d16073810a8e13 0xd6a3a3c0e70789))))) (q (q (q (q (w 0x158426e4749867a 0x13e23a6c5070e97 0xbfc276874f8ab6 0x1d46396848a89db) (w 0x1d4e0d881af0b8d 0x113c0f086e30abd 0x18823aac1bd0dc7 0x172a3abc5ab037a)) (q (w 0xd3433a4759839e 0x1bac03e475b8bca 0x12340bd475d839e 0xd8c2ef448d8d72) (w 0x1a8a3b0c5e30ebf 0xe0c207476386c6 0x14442b4476586fa 0x1da623785388ecf))) (q (q (w 0x16e4355831d0d19 0xe0412683e68ed7 0x7d40fb82848edb 0x14a62b0852883eb) (w 0x15123b7c287061d 0x15842a045458aa2 0x1dc604f80808a83 0xc2c1878247046d)) (q (w 0x174400f85ca8ee7 0x68a3bac341067e 0x64a3bbc14b02a2 0x117a391c1df0e46) (w 0x424887798aa6 0x156c2a1477b8166 0x118422f80008a87 0x11860ba85a288bf)))) (q (q (q (w 0x12e23bec0650615 0xdf41b7447388e6 0x1dfe25a855686df 0x1302387c70f09b9) (w 0xd042e8446f88de 0xd342eb4781867e 0x14e23c0c7810cce 0x14e60f1846f88de)) (q (w 0x7c3bac7750c21 0x14b629d852c8f07 0x14aa3c2c1290325 0x11cc0c8452b8ab6) (w 0x139e2a984e68f0f 0x8a4264855309b1 0x1b7430d422983e2 0x1e261e6844689b3))) (q (q (w 0x14723c5c3cd07e9 0xcbc184478d8aa2 0x91e123830a865f 0x6223c7c0bb023d) (w 0x14b41da4791816a 0x43bc84c88f27 0x49c3bd477983e2 0x4d40b641278246)) (q (w 0x1e5609a81a68ef7 0x1e5e30683430c1d 0x18421b6c37d06d9 0x14f23ccc60b067e) (w 0xaec207453d8a22 0xc3a3cdc2970616 0x1c141ac4247848e 0x1e7e3a785628f3b)))))) (q (q (q (q (q (w 0xc5c3d0c44f05fa 0x8943bc47a38676 0x6f40ef47a5843e 0x1ea6379844e8f4f) (w 0x1de23d5c3cd0761 0x30a144c28d0512 0x30e1c683890736 0xbbe17982ef03f9)) (q (w 0xa560fe82950469 0x722179c3170601 0x1be41ac477988aa 0x14f428747ad85fe) (w 0xe6c08883f28a7b 0x133c28284970166 0xaac0a481bb03e2 0x14d42ab8441088e))) (q (q (w 0x1ec609a84108f5f 0x77c30e86f30e3e 0x6e420b81470836 0x1ed600b87588f67) (w 0x1ede1a780170ee9 0x1ece0dc87b30885 0x1ee61cc827307e1 0x78c30587b50ae5)) (q (w 0xfd4068826b04ea 0x14d425e811107e6 0x1ebc3db83588f77 0x133c1ce81f1063e) (w 0x125c2aa85050a46 0x50c0dd80b30926 0x15cc3da81e303c2 0x9c413a82730c16)))) (q (q (q (w 0x18241f983f504d6 0x141c25e86130bd2 0x1cca291c7bb0a6a 0x1eec1ac80b30556) (w 0x141c30985e90c12 0x172a399c27304e2 0x11023dac08f002e 0x1edc2ab86210e66)) (q (w 0x9ac30582750ae6 0x1ede228861e8e67 0x5c3cc47338e66 0x111a1a7c34f0eea) (w 0xd3c1ad87330372 0x141c31085230dba 0xf741d5434f8aae 0x148e21384210182))) (q (q (w 0x142e277850b06b1 0xe42399c26b07e1 0x9ac30d43a18742 0x188428383d906ba) (w 0x1e742af83170ac2 0xda41c443d9889e 0x1d9c27947758a2e 0x1e661658767889e)) (q (w 0x113a373c6fd0dcd 0xc9c3ce47bb8ac6 0x5fe0bf816a8f7b 0x158a3dfc3170f39) (w 0x113c3e0c5590ab6 0x7c23e2c4410f87 0x155c22144d189a2 0x3041d083e68f8f))))) (q (q (q (q (w 0x2d4291838e8743 0x103c21384250742 0xea21d0c1f706d6 0xea2212c3e7016a) (w 0x1c8405b843708ae 0x159c2274427826e 0xe22390c53b0a47 0x1c0c1a7451b8a36)) (q (w 0x23c18b80eb089e 0x754228862107ce 0x7dc1e586150b96 0x20c04047038c36) (w 0x157c38083568f93 0x1f2e22c86108e03 0x1e62279c51109e5 0x111a3ccc03f03aa))) (q (q (w 0x1c7c0d8844f0f82 0x15aa3e0c1350c0e 0x65e227819708e6 0x172a3bfc77f088d) (w 0x131c25847cd8102 0x113c0b0856b0963 0xb3c172861e8f9f 0x1f4e210861e8fa3)) (q (w 0x1f5638f809b0f39 0xbc617887d78b2a 0x5fc06083dd08b9 0x185417882f50fb3) (w 0x60c21b42f18c22 0xea43edc59505eb 0x115c1f380b50faa 0x1f643eb47d58c2a)))) (q (q (q (w 0x7dc30a82f10faa 0x1e5c30883170872 0x104c09a81310c1e 0x187a178c7d10fa6) (w 0xbc617887d588b2 0x7543ebc01d0b95 0x143c2888569089e 0x1f6612f826106ae)) (q (w 0x2743eec00f0ae5 0x1e642e586f307b2 0xc5c3ec860b040a 0x1f5430843d98c0a) (w 0x1e5c17883d90fb3 0x185c30787d10c1a 0x16ac04b834e85e3 0x6942af805f0ac2))) (q (q (w 0x1c0c07581070f52 0x109c22b861b07ce 0x7dc1e586150c0a 0xf6621083170872) (w 0x60c21b83f90849 0x103c20983bb07b2 0x187c16e84210b2a 0x183421c81f70c2a)) (q (w 0xbc43ec82d70fa2 0xbc630787d10f2e 0xbc617887b70c41 0xfe61dc87d3081d) (w 0x157422342f185e2 0x25c1ac850f0a22 0x18842d583cb0eae 0x64a212c611067a))))))) (q (q (q (q (q (q (w 0xfc2e5455d836e 0x109c379816100ca 0x5bc0c184ad0c0a 0xea41a784370ac2) (w 0xf9c05a80eb012e 0xf2c30a84570c36 0xb742ca81210b56 0x104c30684250c3e)) (q (w 0xadc15d8611059e 0xc4419a832d0666 0xbc40fb830f0612 0x68430342b787f2) (w 0x18541d082b68577 0xd5c3dc87ae856f 0x157c2b085070a6a 0x17a430486f3089e))) (q (q (w 0x9ac30b861b0c26 0x186c178c25f0c16 0xcb618b833b0f82 0x108c060818102cd) (w 0x156c2b187a90c3e 0x104c20b84410ab2 0x92411c83cb065a 0xcec1ed83e3049a)) (q (w 0x7f41ef8621062e 0xcb63ec8615056e 0x92419683090c1d 0x185415b81fd049e) (w 0x10a41d2838e865b 0x103c20a814f0182 0xf7c1f1832d06d6 0xade30a82b703fa)))) (q (q (q (w 0xbc630d83cb05e1 0x72c0d8877f0321 0x4d41e4860701ae 0xadc1e58121081a) (w 0xcce2178168865b 0xaee0d481b10575 0xb5c04d83970fb5 0x14dc1ab835b07e2)) (q (w 0x111c2ac855b0a12 0xccc20883bb0576 0x97c305826b065a 0x934310831705e2) (w 0xcec1e5823907be 0x1c7c3e1432d8c36 0x103415d81a1088e 0xc5c08081070792))) (q (q (w 0xcb4228862107ce 0xcec15b83cb0c2a 0x187a15dc6110c3e 0xaee15d832d88ae) (w 0x1e8c1a7c1350e3d 0xa1c228862107b2 0x187c15b82b10676 0xad420883bd043a)) (q (w 0x185412481fd0772 0x2342e543a1856e 0xea6009801d0ae6 0xaee30883a10575) (w 0x13bc2a884df04b5 0xe86135833d058e 0x3a40318031008d 0x108c1e480c1030e))))) (q (q (q (q (w 0xb5c127830d0816 0x8141d082dd0b2a 0x9241f1825f0c16 0x7f412683db0c36) (w 0xa1c30b8615052e 0xaec30782990c1a 0x1e2018c611056e 0x123c2e58047807e)) (q (w 0x15ac2d584c700c2 0x1bcc3d48353064e 0x12c19e860505e2 0x8141d0824f061a) (w 0x92411c825f0c16 0x93430d83df0c42 0x184414c860d0c2e 0xa5c0fe83db050e))) (q (q (w 0x185415b82bb0c1e 0x165416b803105ea 0xda428d839705ba 0x7c426785050a2e) (w 0xa1c1d082db05b2 0x17a41fe83ad0c12 0x182c13582050c26 0x924126823904be)) (q (w 0x7f41ed861b0c22 0xa643068615052e 0x185c15b82bb0c1e 0x172a018c61f0796) (w 0xc2126c60700ca 0x1c44227403188b2 0x14542a984c8856f 0xc430f42bb83e2)))) (q (q (q (w 0xbc6069816a8063 0x7c217ac4510c41 0x156c3dd43a1899a 0xeee0ca83b9896e) (w 0xc41dec36b0729 0xf6610e825e8063 0x15ca1edc1b10321 0x75412643df813a)) (q (w 0x1dec38f424d83a2 0x274283874887c7 0x9dc2af85730ac2 0x1bcc12f844f04c2) (w 0xfe6306833d045e 0xa243d2803d0599 0x1b7c16d82d9044a 0x141c27784e106ae))) (q (q (w 0x159c2b085510a76 0x81419e855f0aca 0x182c205c7a904d6 0x184c2f4860907f2) (w 0x186c30a81fd0472 0x183419e86050c2e 0x138412d43f9862e 0xcf42b384258a76)) (q (w 0x109e102826b089e 0xc24125825f0c16 0x183c1238231049a 0x18540fe833d07f2) (w 0x181430b860d0c36 0xcba126c2d50f96 0x93417a432f8462 0x4d41998412849b)))))) (q (q (q (q (q (w 0x14442b4844f0e3e 0x15cc04e87490a1e 0x8bc12f826104ee 0x30a117c60d067a) (w 0x141428b849d06d2 0xb6c16c81f1099e 0x1544283851d06ae 0x18242af85650ac2)) (q (w 0x81419e86130bd2 0x14143ba40c384d6 0x414484670732 0x1b7c1638225051a) (w 0x158429084dd09d6 0xd5c28785070a22 0x9de1358205067a 0x16540c1834f02d1))) (q (q (w 0x30c227827705ba 0x17a4304822f0c16 0x8e41d683fd0c26 0xcf40ab86170c36) (w 0x1c7a117c3170c1a 0x7f4123875900ca 0x183419e844f0c2a 0x92c12f860b0186)) (q (w 0x183c11883090622 0x8e41d683fd045e 0xb54306861503fa 0x9340ab86170c36) (w 0x1812061c2f50f96 0x184c2f486090816 0x8e626781f0845f 0x10a2123c2310611)))) (q (q (q (w 0x92e2078415029e 0x1842061c0c30c3d 0x21c1ac424d88aa 0x30e22b80c2810f) (w 0x172a13bc701089d 0xa26047809d0fba 0xb3a061c0c30c3d 0x144427e428d85ca)) (q (w 0x141c3da835a85eb 0xc5c227855f0ac2 0x1bca199c4510c42 0xccc142434f869e) (w 0xbdc3cb825f04c2 0x8ba142c4570c22 0x182c10286df043e 0xf6c3038135050a))) (q (q (w 0x48401883c501ae 0x12e430883170c36 0x14ec270856b098e 0x18341a7844f0ace) (w 0x115c22886210c2e 0x1eba117c2f70f2e 0xafc138838907d6 0x141c3ce835b05b6)) (q (w 0x154428e855f0ac2 0x8d2142c44f0aca 0x23c2b985cb002e 0x87417e8285013a) (w 0x158c2ad84f9045e 0x186c18b834f089e 0x184422884570c42 0x7dc30985e90c12))))) (q (q (q (q (w 0x185c30682f70f2e 0x103c1b0828d08b2 0x8be06184210826 0x12c0ce81970c0d) (w 0x4841e2830f01ae 0x1b7c39084e0850b 0x874119860b040a 0x1084209834f050a)) (q (w 0x186c146860d067a 0x183c22c84570c22 0x30c30b8031045e 0x8be01f81608187) (w 0x202142c0a30101 0x98412f428d80be 0xd3e11a83c08667 0x187a1edc3b90325))) (q (q (w 0x1e7c17f40c38186 0x81412b43eb889e 0x102e10286de87f3 0x103c30f842b071d) (w 0x54a061c0c306d6 0xdfc1d541538706 0xf9e1c083e68757 0x37a1f2c38107c9)) (q (w 0x7a411540df8156 0xe761bb839c8457 0x107220fc37b083d 0x2b4096441d86f6) (w 0xf561bc83d4825b 0xa42149c1eb0525 0x2ac06e429183d6 0x31605480c481bb)))) (q (q (q (w 0x81a104c1e70411 0x2bc1b3420783ce 0xd96057836486cf 0xbca1b4c0af06d1) (w 0x72c0ee42f38676 0x11e0ea804683bb 0x1232214c0ad0951 0x7a43d2442b8c02)) (q (w 0x123e19d87be891b 0x2254c33b0f59 0x11a4000446788ce 0x118e231800088d3) (w 0x2ca000c4650001 0x124c05944658922 0x124e24a80b28923 0x7c2059c4970165))) (q (q (w 0x15ac22741f18996 0x11fe2ad847e889f 0x120223bc53b08ed 0x131c24144818a22) (w 0x12562a985148907 0x126a24bc55309a5 0x154c24f449b8aa6 0x12462aa8490893f)) (q (w 0x118a0f8c55503e1 0x153c24944638a9e 0xe862a783a08927 0x119a000c5330001) (w 0x141411c44678a0a 0x11f625d847c8473 0x12aa252c4bb0949 0x12ec23444ab8976)))))))) (q (q (q (q (q (q (q (w 0xd9e0f6836688d3 0xda21b2c1ed06c9 0xdd41b3436983da 0xd961ba836486cf) (w 0xdc21b4c37506d1 0xd2c023437186fa 0x12b61a58798808f 0x77a1fcc22307f1)) (q (w 0x11d425e44b7835e 0x12ee15b83f48973 0x97a237c46f07e9 0x1cf412e44c7845a) (w 0x104415a84148993 0x132e3a8807a856b 0x148a266c07b0b95 0x186430d87ab0a5a))) (q (q (w 0x134e01d8468899f 0x6ec23544dd80fa 0x13ae25c81e289c3 0x104a237c46f03c1) (w 0x132c12c44ef850e 0x36438544cb84de 0x12ee1e684ba89f3 0x1e227ec2870615)) (q (w 0x77a282c6fb08e2 0x12e40ef450f898a 0x79626281e48a23 0xf9a28ac4010889) (w 0xf041e485178202 0x12360ff848c8a37 0xc3228ec2390a49 0xc1c12f452180ca)))) (q (q (q (w 0xf4c1e8870a8a67 0xade15b83f087a7 0xc3229bc3cd07e1 0x146a29dc21d0096) (w 0xa1c168451b8466 0x154605187588a9f 0x1e822a9c6150181 0x9ac13b45558446)) (q (w 0x156604d81de84ef 0xd6a1eac53107a9 0x186c13587050512 0x14c61b583c08513) (w 0x156e11f823d04ad 0xb1c16580270525 0x99c0ff825a8abf 0x7f414b80c28ac3))) (q (q (w 0x140419545638c2a 0xa6416a43a18742 0x91411e83b08a03 0x149e23585268acb) (w 0xf9a2b3c2310ac5 0xf24018810103e6 0x21a2b4c36b0a62 0x1942d585cb064e)) (q (w 0x53409c408780c6 0x1e20a6c1a7034a 0x4840b044af895e 0x1c0625e81e28ad7) (w 0xcbe0fb829d065d 0x1c9a381c7c30889 0xb1a385c1b10972 0xa1c1634711840a))))) (q (q (q (q (w 0x1d4637786168e43 0x1d2211bc2370619 0x109429147498e52 0x33c1ce4425840a) (w 0x100c21d83f107ea 0x10941858365050e 0x8e403084950a4a 0xc9c19185ab0e82)) (q (w 0xd741ad82d905b6 0x1bec2a287690e52 0x186c13587350a46 0x18443048613065a) (w 0x187431083ad0b96 0x1dd610e8258884b 0x25c2d58061061a 0x186c13585230e5a))) (q (q (w 0x172c3088425065a 0x9ac3a486fa884b 0x7f23a4c32d0c36 0x20219ac337066a) (w 0x25c2d5833780c2 0x145a3bfc0830b96 0x145e1e083c9049e 0x1094188877f0e91)) (q (w 0x128406f44258c22 0xb5c16944a18926 0x1bec394835d0e93 0x1dfe196861b04d6) (w 0x1842d580950fb9 0x2562e5877f0f92 0x9ac382c70506b5 0x18323bfc32d0c36)))) (q (q (q (w 0x2563088425012a 0x96a212c0830f99 0x114404a4797840a 0xe7204ac60f0c3e) (w 0xc7c191851d8a3a 0xd6c1ae80cf042e 0x1da439483f107ea 0xfd23ccc5230df6)) (q (w 0x28436e82590e1e 0x1841868081043a 0x9ac1e687988f3f 0x184c1c284570c36) (w 0x188430c861f0c12 0x100c21d83b08f43 0xc2c1868287043a 0x1e9619385ab00c2))) (q (q (w 0x1ea6135832d0c35 0x14ac39487a506b6 0x1cd43dd86fb0a8a 0x183c3d0861706c6) (w 0x187431086190b96 0x186a3d0c0950c22 0x25c2d547a588ae 0x186c1e685cb0f3e)) (q (w 0x188430f84570c32 0x184430787a10f52 0x52c09d4095812a 0x18123cfc16d02d6) (w 0x1e86090812902da 0x25630f84510129 0x181c2d587a10ab9 0x1094025806500c2)))))) (q (q (q (q (q (w 0x18843dd872f0efe 0x25422883110b96 0x183c308861d0c3e 0xbac17281fc812b) (w 0x96c15f840285cb 0x10ec3a0849506ca 0x1bd41ad82d905b6 0x1514396872907a2)) (q (w 0x1cd429186fb0f32 0x183215fc08f04d6 0x10cc1c9442585a6 0x115c30d82bf084a) (w 0x184430e86090c26 0xe1431083ad012a 0xb641ab42bf8c3e 0x43c2354357863e))) (q (q (w 0xfc41fa84d10736 0x182430987b90f66 0x1dd41e044258bd2 0xc7c19184250796) (w 0x1cfc310808f06b6 0x148c3b4872d0f76 0x113c26286fb0e52 0x187c22b861b04d6)) (q (w 0x185c1b780950c22 0xa7418442bf857e 0xafe3db82be8877 0x1824309808f0f31) (w 0x6c40ef455d870a 0x1dd6067851c8deb 0x1dfe1f883f5042e 0x186c13583cd0ab9)))) (q (q (q (w 0x1e6630f862108ae 0x18623d0c1b10e4d 0x49420247998f32 0x129423580dd0836) (w 0x11023d4c5e90c26 0x1ea4268831f0832 0xfc41fa80ed0736 0x89c11087b90766)) (q (w 0x186c267826b079a 0x14d41b186090c26 0x1cd42a284750aae 0x115c30c87bb0a56) (w 0x187c31087990c2e 0xafc04a86110c3a 0x68204ac61f08a2 0xfc430d42bf8272))) (q (q (w 0x111a1d3c397074e 0x127c06e479987de 0x116404a47a988ca 0x115c14440958c3e) (w 0x1884144c3170c3e 0x187c2288611012a 0x1e9204ac61f08b2 0xa2c38847ad84ee)) (q (w 0x187c18b87ac8e23 0x1d9e3b387108f5b 0x159e1d185670ad1 0xc222b4c18f076d) (w 0x18423d7c24f0492 0x183a3d6c2d70f5a 0x1ece04a87ad0a02 0x147c1c483610781))))) (q (q (q (q (w 0x185c10282c709e2 0x158c14382310a62 0xc630780c30062 0x103a061c26b0a6d) (w 0x185c1b682050e42 0x13cc061861b073e 0x186423a86fb0a6a 0xe5c10c84310062)) (q (w 0x1eb416b86110c3e 0xc63d9860d012a 0x1bbc30b84270c21 0x1ecc30680950062) (w 0x108c09984128063 0x187c01887a48863 0xc8c2b087748063 0x109c13b835707ea))) (q (q (w 0x141c13583cd0186 0x1bec27184750a6a 0xc430c87a509e3 0x184c31087b30c1a) (w 0xb5c308861f0c12 0x1842018c61f08a2 0x172a144c6210512 0x25c04785ab066e)) (q (w 0x8143a845318106 0x9ac298835a8a6f 0x141c144860f0c22 0x14c630f87a508ea) (w 0x18642b384270c2d 0x188430883e90186 0x1b6c30684750a6a 0x254144860f0c3e)))) (q (q (q (w 0x187c3d283970062 0x14de29b825a884f 0xd4c1c2836d0849 0x18641e684f10efe) (w 0x1824309826b0a6e 0x11d42ab8535097a 0xc8c18f86fb09c6 0x1b6c30686110c42)) (q (w 0x254144860f0a62 0x187c3d284270062 0x103a018c61f08a2 0x116401840958536) (w 0x7dc21d40318c3e 0x8a2144c51b0a2e 0x74266429b8012 0x3a608080e8884b))) (q (q (w 0x45608a8491094d 0x100c2048141083d 0x105c0b78436884f 0x9d400985728923) (w 0x182c23a850706b6 0x8cc14444a78062 0x182c1d484a68513 0x184422b861b0062)) (q (w 0x129e02584248753 0xc32266c3350619 0xc32278c233094e 0x145e119870d0a66) (w 0x81e0f884d5040d 0x11aa1d4c3a90c3d 0x1f226ac10f0222 0x1dec3034531807e))))))) (q (q (q (q (q (q (w 0x8e42a5841c8a67 0x11040a482ab0a6f 0x1ba42894441888e 0xecc3dc829a8a97) (w 0x148c267852b0ed2 0x182430983630f76 0x186430d83cd0062 0x1ce410482ca8537)) (q (w 0x14c03d45618e6a 0x125c26985608ac7 0xd4413984d10e82 0x13c2269c323063e) (w 0x13c61ae85130e26 0x183c188851704c2 0x182c30883a9062e 0xe5430b45618062))) (q (q (w 0xc7c2b083710536 0x18441d483170646 0x158631087490c3a 0x8cc21d801303e9) (w 0x21c27e41f58a2e 0x125c1048607058e 0x9cc26987410ac6 0x17a4304861306ba)) (q (w 0x183c191831f0622 0xc430883a9062e 0x13cc23884750a0e 0xd442ae40878df6) (w 0xa6c1e68617010e 0x158430681f50c32 0xc44018860b0c36 0xc5c3078323063e)))) (q (q (q (w 0x188430e86110752 0x9842788610810f 0x182c1d483110a2e 0xcb404341f58062) (w 0x36e06d83b6810f 0xc430580870fad 0xc5c3078501010f 0xa6e30883a90c42)) (q (w 0xd9c12f821d099d 0xaec018860b070a 0x141c1ae826104e6 0x1824309861b08ea) (w 0xe4c1cf861e8577 0xc8c1fe81f50576 0xc5c3078087063e 0x7d61d486110c42))) (q (q (w 0x137430280530a65 0x7421285cb007e 0xb24163820309a2 0x80e2f486090c26) (w 0x80c14384a70615 0x185c37d847109e6 0x1834191831f03ea 0xc430580870536)) (q (w 0x184431083170c1e 0x1b720fac3a90622 0xe9c1fa821b04f2 0x186c23a83cd0a6a) (w 0xa5c30c845703fa 0xc341858233045a 0xc430586210c2a 0x1bec238807a8407))))) (q (q (q (q (w 0x80c02580610b96 0x7d416b83510c3e 0xc9c30785ab010e 0xc443088621062e) (w 0xac414f40878752 0x21e3db808683eb 0xb1a101c28b0591 0x1ed4043422d8516)) (q (w 0xf7c018860b0c22 0xc63ea8611010e 0x102a043c4e30a5d 0xb743064279843a) (w 0xaee22c86368537 0x3d412182ad0289 0x1be037806d019a 0x181207ac2e905a5))) (q (q (w 0x79427241458036 0x13c02984688487 0x77c0a38444855b 0x15423342e98372) (w 0x18c0d2432d80a2 0xe7e22b863486cf 0x103a1d3c3190951 0x69215cc2b90562)) (q (w 0xa2c27643a981ce 0x1be417e43df845a 0x1324388442586b2 0x92411a4497840a) (w 0x1bea253c3c90786 0x108c20844c9839e 0xbb42ce44cf8266 0x1e02269c1750d52)))) (q (q (q (w 0xdc41ca44ed8f06 0x13f63d586aa89e3 0xb4a28bc01b09d9 0x60c0b441f583ea) (w 0x14ce1e784428a5f 0x10522aec2990829 0x53e14c840f029e 0xa640a781370829)) (q (w 0x53e269862c826f 0xf0220ac5170c21 0x182a074c3c901d2 0x105620a833f0a2e) (w 0xe4a269c01d09d9 0x134c20a42198432 0x81e0f38206882b 0x57a203c543080d))) (q (q (w 0xe3c35644d38252 0x6421c7c37d06fe 0x7460e881230366 0xf22276c3630809) (w 0xfda28bc3c30492 0x1f5420a456184de 0x159e01f82c88ac7 0x19342f0804d0b85)) (q (w 0xf761ee83c28b97 0x972303c26b04b1 0x184e33886c1040a 0x1b760d88787089d) (w 0x1ba606e84670945 0x304377c0e10215 0x73c24c46f98bb6 0x12640c185e48933)))))) (q (q (q (q (q (w 0x1c462ed80c08e1b 0x88c3c5870f04b1 0x384060472184de 0x1c8622687208ea3) (w 0x54e20882b502a5 0x1c3215ac1030215 0x34c085470d839e 0x38c1f083c28eeb)) (q (w 0x1dfe0c1861e87c3 0x1e060e681450e19 0x1e0e13682750ce1 0x1e1e18b83190b8d) (w 0x1e02386c01b0e19 0x302386c70d0efe 0x6c38f477f8d76 0x29c17381888f03))) (q (q (w 0x1e96111825685cf 0x11640c480b50ef1 0x1c340b6814b0aa2 0x60430f45518de6) (w 0x70c3d6c5530ef3 0x2040a58551014e 0x1c340b68199001e 0x154600d86f30f02)) (q (w 0x6920fac1f505a9 0x1dec2a881f500ca 0x1ece00d86f30f02 0x2f407f833500e5) (w 0x6242a982e705d6 0x52c01787790e1a 0x1dec0b68551053e 0x20400782d30562)))) (q (q (q (w 0x6c37987b305aa 0x5b207fc70d0f02 0x1bcc3d980ff033a 0x1a6a07fc01b0f02) (w 0x52e3c385b7064e 0x1262101c50b0405 0x39c253429f828a 0xb9e0e685ac8563)) (q (w 0xf22175c1cd0289 0x105c277433581ce 0x13be0a5876a894f 0x1262285c3cd0bbd) (w 0x9fc0fe42eb85d6 0x464388427d84fa 0x38c1ee427f823a 0xa040f982828aa3))) (q (q (w 0xa0e135835a8503 0x16de163873d04ad 0x9620e3c1c706cd 0xd1411186fb09c6) (w 0x1cf6111830086cf 0xada3b5c0630615 0x18c2e742b7879a 0x1e060de81b10b4e)) (q (w 0x5aa3c3c3170ba9 0x5d42754435886a 0x88c36644eb8136 0x1ed61de85e28f67) (w 0x13ba3dbc1cd0c51 0x1472277c3110616 0x7fe1bb81e703fe 0x1c742b8809d0bad))))) (q (q (q (q (w 0x18d413586268a3b 0x159e1a585668e3b 0x1ea1fcc34507f1 0xcf41ab47bf869a) (w 0xd1e1a3871a867b 0x13221abc34b0a61 0x1d9412544c98682 0x14c61bd85368497)) (q (w 0x1ba229bc3450ecd 0x8140ff46e98156 0x132e1a684ca83ff 0x1c2a1e9c37907a5) (w 0x72c36e470b8396 0x16de1a485b68dbb 0x1372275c1cd09d5 0xd343cb434b8696))) (q (q (w 0x74e0e9834689bb 0xd5a116c3430459 0xcfc303434783aa 0xa0e19f828286af) (w 0x155213bc33f04ed 0xd0c1ef433f868a 0xf7e1a484968687 0xc2a1d3c28b074d)) (q (w 0x1cfc3c444978622 0x149c1ce45558a12 0x160413786668a4f 0xf0c28b83e68c0f) (w 0x1c6e11183b68a2f 0x100a0a9c13502a5 0xdf406044038516 0x1d9e09780c08ecb)))) (q (q (q (w 0x243e0c0ef0f51 0x103e14c840e8f87 0xc322aac5550505 0x70c3b347cb80c6) (w 0x13420e1c1a7034a 0x5f40b347cd89aa 0x59e2ed87110ece 0x8741ca874706e1)) (q (w 0x384085810504b2 0x11642eb444d889a 0x115c2f0474784d6 0x1c3c22647478e8e) (w 0x15c408687470ac2 0x42c0818719022e 0x11360e585cf01c2 0xe5c226801f0ba1))) (q (q (w 0x42c13f85e10726 0x6040be871101c2 0x792226c1cb0b9e 0x1e2c2ea853f0f02) (w 0x179a29fc26f0e42 0x164c04c853f08a2 0x5ac0b7870d0312 0x17442b883c30bbe)) (q (w 0x7c05a80bb034a 0x9fc3ac40b581c2 0x17940c0816684ff 0x173c3ac80e10932) (w 0x5f42f241678396 0x38415a453f8e22 0x72c2e781510e22 0x2d42f042b58eb2))))))))) (q (q (q (q (q (q (q (q (w 0x43413f8105022e 0x1c64226836f0df2 0x173c05d80e10312 0xad43ac870d0396) (w 0x59c08540b58a7e 0x126405a875901a6 0x101205ac49902d6 0x4141e141678a86)) (q (w 0x874187427f8a2e 0x11361438496856b 0x155c17f84a70889 0x125e37d847505ea) (w 0x582253c3bd0bbd 0x6043b2453f8252 0x116420a46f982fa 0x1c8638f80308e1f))) (q (q (w 0x1d1e33382230d19 0x18fa269c1cb09a5 0x1d662cb85cf006e 0x3023c0c69f0181) (w 0x72c29146ad8d5a 0xf6e0e583da8fa3 0x1ec229cc5390ac1 0x77a0a9c153085e)) (q (w 0x9fa217c1750112 0x37a1fdc3c307f6 0x72c0c88193000a 0x94612883e68ac3) (w 0xdec06581470165 0x1f560e780b48fa7 0x4b420e84ab0a99 0x2ec3c8412d8282)))) (q (q (q (w 0xebc1e086828283 0xebe10e83610796 0x9ac33184c70a35 0x18fa255c68504c2) (w 0x1c340b547918e8a 0x1f6618f82388faf 0x13823edc2330cf1 0xfec08544e18372)) (q (w 0x6c431f87dd81ce 0x6c2e947df8872 0x1f7430647e1811e 0x13542a647e38c7e) (w 0x174c14685b48fcb 0xa36041808f012e 0x174e0ee863f03c6 0x113a3f3c7e10c19))) (q (q (w 0x13143448459082a 0x1f9e3f387a08fd3 0xbcc3ed47eb8d16 0x1fa43f587e28fb7) (w 0x1a2422884590cf6 0x1c123f1c3610d06 0x1e6623a85570f32 0x83c36e812507a5)) (q (w 0xebc1e186df01ae 0xd842f886570796 0x10543e8872d0cf6 0x1a2c22b868508b2) (w 0x96a1d7c68908a2 0x198c1d783f1070e 0x1cb43b486870512 0x12ac34284150fa2))))) (q (q (q (q (w 0x116433d86830cf2 0xd84344845708a2 0x135409f85608513 0xff41b48519094a) (w 0x19e425587070512 0x11cc3cc8317063e 0x10542f8867d089e 0x1f7431f8111021e)) (q (w 0x19ec3f087e903be 0x1f8c30687df08b2 0x114434584570d0a 0xa261b086830d12) (w 0x6c43d083550f11 0x14d43c58557097a 0x15f400c860c870f 0x1e2c13582750cc6))) (q (q (w 0x19ec20a84750a6a 0xebe228868b08b2 0xa2434484570d0a 0xc7c0a3853087a7) (w 0x1e2422181df0646 0xc7c26844ab879a 0xaac29847e38646 0x1c143e2879d04e2)) (q (w 0x12ac0dc84d50fc6 0x12f429a85570f72 0x198a255c3cd08ea 0x1f9420e47e98032) (w 0x1f8425547e5828e 0xa241b183d30c1a 0x10542f8867d0cae 0x114434584590cf6)))) (q (q (q (w 0xa2634484570d0a 0xd8c343815302d5 0x18fc30687dd0d06 0x114414481cb0f6e) (w 0x145a0a9c3610d12 0x1164344428981ae 0x12ae19187d887a7 0x19ec3f384150971)) (q (w 0xee42b043d387a6 0x18343f081df027e 0x19ec342810f09aa 0x19f422c8457082a) (w 0xee60d884a50be2 0x12e622c841508e9 0xe1c33d46878d12 0x1c1a3dbc4590972))) (q (q (w 0x1f8c13982b7042e 0x110c0ef814709aa 0x19ec2ab87e10f12 0x195c22c84b9082a) (w 0x18341e685f10cfa 0x1f9e22b86888fb3 0xe423f5c4510d11 0xd841ca47ed886a)) (q (w 0x54e0a986810fdf 0x1a2c20a87df0dc5 0x116433d87e108a2 0xc7c13582288fbf) (w 0x1ee400483170646 0x1eac1d987890f16 0x1304294873f0ed2 0x6c43d08387097e)))))) (q (q (q (q (q (w 0x243d44229879a 0xecc0dc81bb0736 0x14b40f083f30f56 0x11d429184bd0a6a) (w 0x1fb43408229079a 0x1a2c3f087df0d06 0x116422884150cf6 0x54c2f8867d0cae)) (q (w 0x1c2c31f40098d12 0x114434584150fba 0x8a622c867b0fc2 0xe1e22887b70d15) (w 0xecc0b981710f85 0x14b42e981e10f56 0x19f423a8523097a 0xe1c1e681530be2))) (q (q (w 0x1a2c3f082290d06 0x116422884150cf6 0x35c0e842298c52 0x241148688870f) (w 0x642be40098c1a 0x8a613582750cc6 0xefc0d2804b0fb5 0xf4c34545d3843a)) (q (w 0xfd421f835a87a7 0x1d3c2e9825e8c53 0x9ac33182610f76 0xa340f081a90c52) (w 0x1a2422c84150cf6 0x2434583d30c7e 0x1a1c29a8507097a 0x1a22004c7eb0d06)))) (q (q (q (w 0x1fa2004c009075e 0x8a4383820f04b6 0xc8c18f83b909a2 0x113c3cc872d098a) (w 0x19f432b81b10fa2 0x1a2c20a81130afa 0x116433d87e108a2 0x4343c880090c1a)) (q (w 0x1a2434180090c1a 0x97e12283d68453 0xecc0dc81b10f85 0x12f429687d90f56) (w 0x1a2c1e684b90a46 0x19f422c8451082a 0x2408881530be2 0xeca004c6890452))) (q (q (w 0xc5c1ad41538a5a 0x243f386848453 0xa3600d87d48013 0x42a004c0090c1a) (w 0x4840b6411d823a 0x5021dcc409075f 0x14c22f41418e1a 0xf5624983d487a7)) (q (w 0xf5e1e681530fa1 0x124e1a0808f0a21 0x8a225cc20f0711 0x13c1e9422984ea) (w 0x144613887cc87a7 0x107a2bec1cb08e9 0x126c232441f854e 0x174e0e587848937))))) (q (q (q (q (w 0x11922f8c6fd0f7d 0xe422f462987a6 0xda61b4838a8c7f 0xd94202841f0811) (w 0x119423584950a9a 0xfcc10a839c8717 0xe7607980f907ea 0x107e0f884f505c5)) (q (w 0x3ee07d81050789 0x1022082c1250ac1 0x14ac1db467b86c6 0xc2340c3630f76) (w 0xc5c34c46858de6 0x3f40e446878db2 0x17207ec1a3034e 0x111202ec46308f2))) (q (q (w 0x5c423241c9862e 0x15ec13585888d17 0xe941c946f38f06 0x1bf618b8702874b) (w 0xbfa230c4610c6d 0x1bec28282f50582 0x88c17942c18f3a 0x1c0e3c385e685e7)) (q (w 0x1e0e2e181bd0da5 0xc02160c0570581 0x1eec382874f0476 0x13843f14301862a) (w 0x1e1e10a85308f0b 0x1623c8c12907b5 0x15ba23cc46308f2 0xe323ccc097013a)))) (q (q (q (w 0xf3433847b7840a 0x1cac14147c38cde 0x4a414584088e57 0x1b3418b86948f9b) (w 0x194c0e985e68fb3 0x132e10e84ca8fb7 0x16822b5c03f0ad5 0x26c2c945a18136)) (q (w 0x1ad406047df811e 0x1f9e02b86508fc3 0x160c06047e98d32 0x1b4c19385c28fd7) (w 0x129e25385dc8fe3 0x111a3f9c7c30ced 0x3a23fac6770f86 0xae412540e98466))) (q (q (w 0x1fde13587068573 0x1a6a3edc7db0d35 0x1f123fcc65300ae 0x16f406047fb879a) (w 0x15bc13a85c28ffb 0x42608482508fff 0x64a128c0a90fa5 0x72c0ca41938396)) (q (w 0x6460e58190832b 0x1e921a4c3490f2d 0x7342174797868a 0x8a619d8228885f) (w 0x1ea2293c3770a4d 0x2ac3e047a58156 0xf561bc83d48f53 0x65a12fc37904bd))))))) (q (q (q (q (q (q (w 0xd0425741978396 0x2c6058839c8683 0xeea093c0ad024d 0xcec101439d8396) (w 0xd361a685f08407 0x8ba1ddc1cb0a7d 0xd1439e422f83aa 0x73e0e78492868b)) (q (w 0x96219dc33b0df9 0x7dc11b449384da 0x8de3b9829d0566 0x1a8a080c1010181) (w 0x9bc1a442b3879a 0x145e0838516895f 0x64a29fc0ff02d5 0x169a0dbc1b7009a))) (q (q (w 0x17422f8c097011e 0x23c2ee46fd811e 0x1f0619c85c48e7b 0xc2233dc28b0cf5) (w 0x26c2b647d38622 0xd8c38d4801813a 0x176e04785da9007 0x158a0b2c15102c9)) (q (w 0x1c3c3ad4563803e 0xa6427845638ac6 0x6c30f44f185aa 0x7dc124843a8e1f) (w 0x926086810a83ef 0x158a21dc0650101 0x105620a84590e1e 0x158e04580850add)))) (q (q (q (w 0x1c3e20a805705fd 0x1a8a37ec6fd0ccd 0x2742c3475b811e 0x1bd60e586f4900b) (w 0x177a403c08f0ba9 0x3c2bb475b8eb6 0x1a8a405c09d1013 0x2642c04805900a)) (q (w 0x1a32400c8010b3a 0x1cc41a24807900e 0x142c2f043458f12 0xace15986a48a17) (w 0x1bd4398c16f02d5 0x19941358696901b 0x204611187aa901f 0x204e2e8808b0af5))) (q (q (w 0x17c42dc80850bad 0x174413585e08be3 0x205e04785e4902b 0x2042342c4150d09) (w 0x14fc3ea481986c2 0x1c8620a87209037 0x6940d181330ea1 0x1d46008851c8347)) (q (w 0x190c047880b0b9d 0x207602f87709017 0xc2159c2b30d55 0x22c3df4031882a) (w 0x1054089875c903f 0x169c04985708ebb 0x208e12481e29043 0x20962e180970d49))))) (q (q (q (q (w 0xfaa40bc8170d51 0x158c41043eb882a 0x5bc09087228ac7 0x1e2391c16b02da) (w 0x105403e4079882a 0xb1e20a82c680fb 0xd621aec41506b9 0x105403d4359882a)) (q (w 0x1fe20a807e80f7 0xbf217fc41505fd 0x10541ad42fd882a 0xb2e20a82ca86b7) (w 0xb22166c4150599 0x105418142c9882a 0x96620a82588607 0x95a12dc41504b5))) (q (q (w 0x105412e4257882a 0x1bfe20a86fe84bb 0x1e723aac4150ea9 0x10543e7479d882a) (w 0x11d620a84748f9f 0x1cd2227c415089d 0x10543dd4735882a 0x1bee20a86fa8f77)) (q (w 0x65a291c4150a45 0x10542af4197882a 0x141620a85048abf 0x15f22adc4150ab5) (w 0x1054309457d882a 0x1c2e20a870a8c27 0x1b72383c4150e0d 0x105415b46dd882a)))) (q (q (q (w 0x13ae20a84ea856f 0x1f12382c4150e09 0x10541ed47c5882a 0x125e20a849687b7) (w 0xf5a3e8c4150fa1 0x105425d43d7882a 0x1b8e20a86e28977 0xb02340c4150d01)) (q (w 0x105418042c1882a 0xe7620a839c8603 0x1fea3c8c4150f21 0x105424947fb882a) (w 0x1ef620a87bc8927 0x1b9a3fbc4150fed 0x105421246e7882a 0x109614382cc882b))) (q (q (w 0x1b3a244c4890599 0xb84268482188ae 0x1b8437a42df85be 0x1cc40ef42e183a6) (w 0xd6c12283f48dc3 0x209e13885070a6a 0x20a6131831506b5 0x1ea415c3110f11)) (q (w 0x18c0e1482d809a 0x1214283835c8387 0x1d363a6835a905f 0x28602f80a10101) (w 0x162a418c0d10a4d 0x23c2f1809d001e 0x20d623886fa9067 0x116436a483780fe)))))) (q (q (q (q (q (w 0x20ce41986a78d4e 0xca241cc73f0f75 0x6a4415483b8a06 0x20f614583ea9057) (w 0xc241fc28b0605 0x1c4c03d48418042 0x3c40ca484389ca 0x210c12c419581f2)) (q (w 0x1c0623a87009087 0xb32422c28b05fd 0x46437748478516 0x212e2a287349093) (w 0x208a426c31106b5 0x1da4291482381ce 0x1fc162825c909f 0x101c3dd42c589c6))) (q (q (w 0x143e287844e880f 0x148a411c8230061 0xc5c1ac47938f26 0x1bae375807a90a3) (w 0x1f1a429c52d0a45 0x1ea3e3c3cd08ea 0x9d41ad4855890a 0x2166135835c90af)) (q (w 0x17242dc4e30df5 0x88c3c940038006 0x217e18b870490bb 0x111a430c2230605) (w 0x11c403d48639072 0xb6c26848658df6 0x216c1fc486785b2 0x9a413284d087f3)))) (q (q (q (w 0x9a6193870484cb 0x12da431c1b110c5 0x12de03a87d5010a 0x42c3ba81030fc1) (w 0x88c1ef415182a2 0x121438b87be87bf 0x54408681e3097a 0x19c40b7828d0216)) (q (w 0x6c2f0808b003e 0x3840b580110b12 0x5ac36881810fc2 0x1eea0a8c16d025e) (w 0x13cc37d47178faa 0xede42983b68fc3 0x1932429c7d50e01 0x65a434c69700ae))) (q (q (w 0xa8c14941978252 0x1072149c2cb059a 0x6c44318443055e 0x1ea435c4750aae) (w 0x5c40b981ad0c52 0x113c38086e30e26 0x21b60ea80b48c53 0x122601f8489068d)) (q (w 0x47408581190181 0x9ac25d4119825e 0x19b433d8662825f 0x19ee33286730cde) (w 0x1f7c2ce80890bad 0x1d8e3b186a08fbf 0x17442f080c30bcd 0x1134164486f8bbe))))) (q (q (q (q (w 0xb2639a87390f3a 0x186a226c205108d 0x3941e2484782a2 0x13b6276869490e3) (w 0xa6e2ca829b0c21 0x175a3c1c78303c1 0x176c34f48738e06 0x1bcc30386a48bb7)) (q (w 0x1d840b387168c0f 0xf0a0b3c5e30bba 0x20d40e945e381ce 0xb0618b82c08de7) (w 0xfc23b0c26f04b5 0x20da41ac20d0422 0x182a41bc07510da 0x2d2305c0b5003a))) (q (q (w 0x1f5205ac60b0036 0xc405ac0b500ea 0x1c3c20081c88c17 0x66e0cd810a8803) (w 0x8c012806b0005 0x5aa001c7bf00fa 0x7c01840238302 0x1f61c0810080d7)) (q (w 0x7da080c1cb1059 0x72c37341f7849e 0x128605584a0849f 0x1c8a373c1cb10c5) (w 0x22c3ae470f8396 0x1b96372807a8e47 0x1d92244c2050911 0xd1a0e0c1c50382)))) (q (q (q (w 0x29402441c58e26 0x2960da85328093 0x15fc34b84af0d25 0xa1c17f41b58cf2) (w 0x166c01a862a895f 0x199402b863c8a67 0x15c430459b8ba2 0x1d76071810a8cf3)) (q (w 0x126624c88730e09 0x21723d9c7b30d35 0x1a3433386a30566 0x2341368704905b) (w 0x20c03885f0811b 0x21863fb86d080e3 0x218e2f081130ae1 0x175a417c82f00f5))) (q (q (w 0x44c37144998932 0x1d14069871490db 0x1c6c043825c81a7 0x1c5618b8676810f) (w 0x1d4c2d781bd0ca5 0x1c5638a86648ea7 0x78a163c205058d 0x134405984d502f2)) (q (w 0xf220bcc41f0472 0xee203ec3c100fa 0x24c2c0423986c2 0x1932049c7990b72) (w 0x99c3f143b984d6 0x11923ccc35906ba 0x33422382e901ee 0x128243ac1e103be)))))))) (q (q (q (q (q (q (q (w 0x64c0c8800501da 0x1be109806e90ef 0x1e2243cc4590bc9 0x21e42f848399072) (w 0x21ee07f87d490f3 0xa43ec22304b1 0x1bec371847708e2 0x11c416240038a46)) (q (w 0x21f41a484a6858b 0x129e045857488ef 0x182a2bfc08b0afd 0x81c1c4460b84aa) (w 0x19d443086a8840f 0xd6c037835890c3 0x12f4283872703be 0x72c243848508fe))) (q (q (w 0x138c12e447f835e 0x1f863f082cc890f 0x178243ec0190061 0x17322c4c5890116) (w 0x2d403544a7894e 0x11443bf406b84aa 0x21fe05f80b9017a 0x1a94351876309f9)) (q (w 0x1adc201867c89fb 0x100e1bd83750d1e 0x175233ec01d0a39 0x3543b3457f8afe) (w 0x3561bf816b02da 0x1c02440c0890bc9 0x4c33e488382de 0x182e00c860a910b)))) (q (q (q (w 0x1bba443c0130b65 0x78c3a98031021a 0x5ac17346ef83be 0x1c141f786e685cf) (w 0x1c2c2e348898e16 0x442b7488b88a2 0x170c44581130062 0x24a445c2e708ae)) (q (w 0x222c446c5f1001e 0x6e4288488b88b2 0x13ac287831f04e6 0x5d404d879d0e0e) (w 0x16ec16b82ed0b22 0x11642dc85b10b52 0x11442e384570b86 0x13ae0b585ad05ce))) (q (q (w 0x16ee13588870ffd 0x13ac16948878b86 0x16cc089800289d7 0x15bc3ff82f70b4e) (w 0xa8400d801f0126 0x16c42d483bd0022 0x170401885c30b72 0x170c2b781130976)) (q (w 0xc00880308007 0x115c22c85b9110e 0x222c17384510b8e 0xfc3f0400389d6) (w 0xa1c173800f0b4e 0x16d40b585ad040a 0x103415045a989d6 0x39c03283fb0342))))) (q (q (q (q (w 0x169c2e083a90e8a 0x122425d81a90062 0x24c2b7811310da 0x11642dc826b0b52) (w 0x16b417384510b8e 0xa1c0b5888b0b5e 0x115c2e184eb0b6a 0x164400e80488543)) (q (w 0x15bc089870102ea 0x16b417384590126 0x16cc22b85c302d6 0x4c00185bf0542) (w 0xc2df82a10b66 0x11642dd85b88007 0xc2024c4570b86 0x159c2d380938036))) (q (q (w 0x1241ae85070e76 0x13ac2da800305ae 0x5ac2d682e7050e 0xe22c85b9111a) (w 0xd1c2d9801d0b4d 0xe4c2da85bf0692 0x141c389874b05aa 0xb5c219835d0a26)) (q (w 0x16e4446816b0b5a 0x169a024c00308b2 0x13bc3be804b008e 0x1c1423883110296) (w 0x16b417384510df6 0x22340b5888b0b5e 0x16d400184590b72 0x16ec0018049059e)))) (q (q (q (w 0x115c2e184590b72 0x52c14c84ee8007 0xa8600d85aa8093 0xd428242d58faa) (w 0x61402585ad0b22 0xb54001877702fa 0x44391856e85cf 0x115c2e185ad006a)) (q (w 0xfee2c8800302de 0x1ff42d9872b0ddd 0x16e4228818100d6 0x5bc22b85c308b2) (w 0xccc2d944898006 0x130c394828306b6 0xfec0c387fd0dde 0x170c2dc84510912))) (q (q (w 0xb54001816f08ae 0x169c22c85f105ce 0xb9e16a80310036 0xd6c2d9887d0ffd) (w 0x77c26187290506 0x115c2e184590b72 0x1d4c16a800302de 0x1164446845105ce)) (q (w 0xcce22c888c85cf 0x5bc29087530a1d 0x52c16a83330006 0xc4422c85b908a2) (w 0x215425e43fb85ce 0x5f40c080c10dde 0x12c001816f0b7a 0xfec2d382d50666)))))) (q (q (q (q (q (w 0x16e4228814b061a 0x1226173831108b2 0x1bbc0c281870ff9 0x11d401a84bd0b22) (w 0x12c001816f0a0a 0x16e4228814b061a 0xccc173831108b2 0xfec2d384890b5a)) (q (w 0x1ac2d9414b85aa 0x169c10e8843030f 0x9ac0c342e78296 0x170c22c85b905ce) (w 0xd5a049c09308ae 0x1ac25e85b30e96 0x16e40c087fd0dde 0x5bc22b85c308b2))) (q (q (w 0x1ddc228814b043a 0xb5419980930096 0x1241ad41818006 0x8bc0048139110e) (w 0x12f426187370e52 0x5bc22c85b908ae 0x1ddc22880fd0242 0xb5419980930096)) (q (w 0x16b415085a70006 0xf343c940498302 0x1d1408585c101ae 0x1240f1810d0062) (w 0x115c2e182d50666 0xc0b784510b8e 0x143a024c14b043a 0x11443a9800302de)))) (q (q (q (w 0x223402485af0396 0x2dc3c7400388b2 0x24e15c82ce8093 0xf0a001c0030b89) (w 0xadc2f040fd8a2e 0x12c3e441398bce 0xa341f1861c8297 0x21c437c418185d6)) (q (w 0x111c10e861f0796 0x150417a855705fa 0x5b409084090a8e 0xc743ab836102d6) (w 0x183414583710b56 0xff41ca871f1036 0x1f5400d81810872 0x61e0e687d5028a))) (q (q (w 0x11e2150c3bd0f3d 0x10542548033044a 0x184414d828b0406 0x20430e80830146) (w 0x1d405a81cb0ef6 0x16542f4860900d2 0x183438f805f0ee2 0x1f5400d881b0067)) (q (w 0xa12051c2eb030e 0x80e38f861100be 0x61c05183170036 0x116432840a38faa) (w 0x1b402182cc830f 0x13fc27d84830e72 0x10e145834305fe 0x1c34036c16b0d09))))) (q (q (q (q (w 0xf2c1e34285851a 0x136412187608573 0x15cc053845b0c36 0x21ec3068205001e) (w 0x2d4040806d02de 0x1d5c05186170faa 0xa142ca80910872 0x1872036c28d0b56)) (q (w 0x29e38f86850ef6 0x10e05a82050085 0x604021853f0c19 0x1654048806d0096) (w 0x16ac3ab831d050a 0x185c34284390faa 0x1832021c28d0146 0x1b605383fd03ea))) (q (q (w 0xa343ea83170405 0x1b415e80330086 0xbdc14686850086 0x1c6c2fd40338faa) (w 0x21aa021c0ab015e 0x13541ff806d8a9a 0xf340e883b30dba 0x113c23987d10a5a)) (q (w 0x28e0e581b10f8e 0x1b60e584d500d9 0x1bd41ed807702c1 0x12c426281710246) (w 0x29e0d881cb089e 0x9cc0db80570651 0x140c26881290ba6 0x113c23984d500da)))) (q (q (q (w 0x1b9c11f81b10396 0x1e1c1f94181814e 0xecc36e80a307fe 0x1f44296876903a2) (w 0x1f1c157844f08e6 0x1b9c11f81cb0362 0x85427c40a3879a 0xfcc0b9823f0146)) (q (w 0x1f443b481dd0976 0x1f1c157844f098a 0xf3437381cb0362 0xe641ca86c28147) (w 0xabc35c866109a2 0x1b9c0e581b10f8e 0x149a0dbc651079a 0x6dc0f7856506c6))) (q (q (w 0x135437387d10a5a 0x43c32883cd00da 0x6de35c81110c02 0x9942f280210ce9) (w 0xdc40db82b70302 0x1354036803107fa 0x1ae433086010146 0x72c0d887c7055e)) (q (w 0x194436583cd0dce 0xf6c0a585e48043 0x5c409180a70dea 0x72c22784c50042) (w 0x1e2010c6510362 0xd3203cc1cb07a6 0x6c30e40a78116 0xce43e5414b8faa))))))) (q (q (q (q (q (q (w 0x141401383028303 0x9e37d82f500a2 0x874188874d04b1 0xc220dbc30f0616) (w 0x121410e8507109a 0x6dc025807b1086 0x143c240806e836f 0xc9c37d87bd04d2)) (q (w 0x74622886d480df 0xd4282818d02c1 0x1b8a0b0c44f0962 0x5d428741ef887e) (w 0x80e135826883eb 0xae015818502a9 0x96a0aac03b00fd 0x1fdc13581858586))) (q (q (w 0x1f1c0a3850e847f 0x1f8c121c4d509c2 0x197c3828707042e 0x14d43c582b7019e) (w 0x1b240e886d708ea 0x17fc35b814b1066 0x2cc0d9864e84cb 0xfb422180f30e8a)) (q (w 0x187435b85ff019e 0x20cc0f783f48367 0x1b5c0a584750a6a 0x14c40a381de83df) (w 0x12f40f781b3087a 0x1c1c15484750aae 0x197c255832304ca 0x1adc419814b0e0a)))) (q (q (q (w 0x1d1432741b38dae 0x20cc287813f0ac2 0xeb40a587bb0e5e 0x10fc07b84d50c3a) (w 0x128c0d983f107ee 0x197c2ff84ab0fc6 0x1c1423a85350d6e 0x1b5c13288330296)) (q (w 0x96c00f86728367 0x1cb40d9820f0c3a 0x20cc0a587070a46 0x115c36a41b383a2) (w 0x6ce0d986cf03a3 0x1b5c21f83f51041 0x43436a86e308a2 0x14d441987050366))) (q (q (w 0x162a0a5c14b08ea 0x9ac13a86730032 0x52c0e886cf0c3a 0x6343e7414b8d4e) (w 0x6920c6c5050a1e 0x87406b830d1056 0x6ce1e687ab0766 0x168a0e8c85b0f2d)) (q (w 0x20641ca41ef88b2 0xa161de814a84cb 0x1641b280290811 0x219c3a0847d092a) (w 0xcfc17e821f044a 0x23c16d82d906a6 0x1d02014c28b012e 0x52a02cc313062a))))) (q (q (q (q (w 0x49c0c842258aba 0xb0e04586e2824f 0xb3636583670d31 0x163216ac0110b19) (w 0x17943ea80110586 0x6940d482490036 0x14e2161c0e70493 0x22c368839702de)) (q (w 0x4641c9816b0faa 0x179400f86750d76 0x1634045886485cf 0x39c173863703aa) (w 0x16342f28745021a 0x18dc0ea80a685cf 0x179416186750096 0xcd2053c01f0b1a))) (q (q (w 0xdbc368808b0996 0x29c38c81190faa 0x442f2858d05ce 0x12c35d81990036) (w 0x39c00f86750586 0x43404586e4814f 0xb0c02585e50216 0x39c05381a10352)) (q (w 0x1f5400d80110b1a 0x116c35440a78036 0xb34137826d0da2 0x163404585e48333) (w 0x124c29d87be83ab 0x1bec188872d08e2 0xb0e13687050a46 0x21d2166c0a709e1)))) (q (q (q (w 0x17422f8311037a 0x87411386d9061a 0xd8c06b83b708aa 0x9416686c30492) (w 0x11c435487bf0096 0x1bfc16184bd0aae 0x14040a584750df6 0x180435c86610316)) (q (w 0x19d42f2828d0d96 0x7542c682f7014e 0x8da124c01b0022 0x1bec23887bf0096) (w 0x29c33a85e5051a 0x92400d801103aa 0xfc3bd86368587 0x92434482c30dfe))) (q (q (w 0x1794146801103aa 0xa340cc42498036 0x29e12480a70cea 0xb520ccc4550db1) (w 0x214a053c01f014e 0x155c28a424990c6 0xb0e23a83db07d6 0xb3643c80850005)) (q (w 0xb9e2f381dd0b9d 0xfda01bc0370e45 0x3dc1ea42eb909e 0x15c4044856c81ef) (w 0x26404585928113 0x6c40c940898112 0x1440aa409980ae 0xbf6246825882ab)))))) (q (q (q (q (q (w 0x334094817110ed 0xa6614c814a85ff 0x52a09dc3fd0275 0x4cc0a541318262) (w 0xc0e211814a8267 0x52a187c4110295 0xdac0a543158826 0xca61fe8370863b)) (q (w 0x52a199c40d0295 0xff414e4297852e 0x4d609a814a853b 0xdba19ac4210295) (w 0x1e6c0a5433f87fa 0x92e125814a8687 0x52a1a6c77b0295 0xff43cf43538db6))) (q (q (w 0x25604a814a86cb 0x52a197c3fd065d 0x133c0a54137826e 0xdae207814a86cf) (w 0x52a1b7c7b10295 0x10c40a543718e32 0xf1e24b814a877b 0x7da1eac5010295)) (q (w 0x68c0a541f787fa 0xf8e3ca814a8347 0xafa11bc3fd046d 0xff433d42bf87fa) (w 0x5361fe814c87e3 0x52a0b3c3fd02cd 0x11dc0a543fb8e12 0x34e069814a881b)))) (q (q (q (w 0x52a1fec3fd0805 0xcc35540938126 0x112c187414b8d1a 0xa643b941c18382) (w 0x100e09487ce861f 0x54e291836302a5 0x103e05a866d0cde 0x188401880330c1d)) (q (w 0x104613985108067 0x193432187f70c79 0x10563fb86348827 0x15d2210c05500f5) (w 0x4430240138026 0x108c0a284a68847 0x18e40d8850e8847 0x1102218c6230846))) (q (q (w 0x155c382879d04e6 0x3443c2444788ea 0xfcc22383f5042a 0x14d43718701104e) (w 0x3140af421588ea 0x1c1c13a801282bf 0x108c16b82bb0c5a 0x189c1cf8255016a)) (q (w 0x4c135839e8027 0x18b416b84230e0e 0x4e14f86370576 0x18b20a5c14b1059) (w 0xa7e2118627082a 0x20f42a2874f0051 0x9dc42f87350f76 0x1aa2014c31704d6))))) (q (q (q (q (w 0x1de4342439f8d0e 0x10543b3816c882b 0x1a140b586850c2a 0x111e1948394882b) (w 0x101a20ac01b0829 0xa2c3c8883d087a 0xfe435844078252 0x7e41be866b069e)) (q (w 0x95a1a7c6910702 0xf340a943f9843a 0x2e400d8552887b 0x112e3ea80bd017e) (w 0xc223bc4590d75 0x114435e4479802a 0x2f422b877e88fb 0x1faa240c0b9017e))) (q (q (w 0x120e04e85db002a 0x1a7c05e80bf0172 0x176a246c4770913 0x124e23b80830102) (w 0x5a42cf81750c61 0x5bc21b82ed0276 0xdfc1c184930dea 0x2fc05e80b90e86)) (q (w 0x1174323857d097a 0x4ee240847710fe 0x167c2ac816f02d1 0xf6c31881210a5e) (w 0x117409d804b0f22 0x6c423b869f0896 0x2fc05c887f0e86 0x191c2be84bd017a)))) (w 0x13b8902 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1805979736741134346),(1,1277980),(4,1753174),(9,14564114486),(16,9150639005135713214519),(17,16711606441),(19,3357640721874572009491),(20,1393953123574362071898012385410446308762173498),(21,75264635128894884081279129),(24,1425470),(25,16913219758),(27,4169356004614346055697),(33,1630431714076123171),(35,10551929453568162258970),(36,131953543487632),(44,117269494288334069109948482),(46,222849156487367541195838472202),(53,207),(54,2535583484941555220921680679804962),(55,170157800777973701560060336633980609863706),(56,67707963312575267686416417),(60,963203791195364248659031220246),(61,1288063580436160538),(62,1058470170803470504),(63,1288063580369010710),(67,32342381646400779262148650),(68,86871620321313),(70,3579082724900241399825),(73,9298276030116445962354),(74,9003029041347177382002),(76,11585118278274758623263),(80,102815008792721),(81,20771479611373917140677596261791432738),(82,14020088509751536082989),(83,16644530351),(88,13578424996245335941165),(89,14905419600110310195234),(90,639039),(97,111225787599529900205940815),(98,161635054714919),(105,8670811988390866919538),(106,128105655492780),(109,13355924648406880313355),(110,1342104577746755594),(111,1342130966025822218),(116,8670987648569691291822),(122,15101255833),(123,277331515939561726011110653986),(125,129206173704365),(126,9298240006267967348906),(127,118209916428351),(128,1288061931168718877),(130,777516413888008654013172457516),(132,138554573168781),(138,277328793864097631546246447120),(140,72846193189352766977728682),(142,132502896591017),(147,52174227238944534428444760434744295434),(150,4317051569788667977746),(151,37783101309056311812931632),(152,100617462112370),(153,102816485367922),(154,102816619585650),(155,8338914727845095194738),(156,623994321178661605931961794590),(157,125908511309939),(160,136351858401343),(162,12215115830),(165,623994323983093688972834766890),(166,842273197286178931),(167,8265118744350733107257),(168,1080966727188471920),(169,4243237584543737692202),(170,10551947485560871051283),(175,767611684168092490685460398120),(176,153523003167104309697983012889),(178,103916131229874),(179,70730646661362233630933022),(188,239462751230767198360411412969347189093790166393569312),(191,12282306713),(192,1139531115805499549),(194,12322825909438941618199),(195,15101018170),(198,18740527172059267785285654),(200,1414163272303001642),(201,1414163272303001626),(202,1414190210337841178),(203,517946396431958042),(204,16644841596),(205,851283145722814619),(209,68915708536074926610923634),(217,7708211984171665776226566818062434),(218,827016490278295077665666449487),(219,542281209391555010142201446431),(224,9334903784442890092658),(225,68916852234211894783967389),(226,1950106471098482719),(227,1139531114798727325),(228,14020088509750865256508),(231,53330340937759),(232,3948013103325702045758),(233,1288079525166710815),(234,136350046224417),(238,1441220604195176496),(242,1950091627758747680),(247,15100739608),(248,14499591248083033849922),(250,279256165937053721),(251,1067473522573025395),(255,31737512876698645807292456),(257,37783101264010418793480221),(259,59485062437019639940397353020015870024),(260,1468229558850879559),(266,170160127251588877270725038999603215876128),(268,15503925449),(274,1017933926738837618),(276,106390084321065885076029457),(277,12175328519691929477130),(278,12618090910408166268998),(279,11437373169657520209951),(283,8634062632476034154611),(284,1666456668978700370),(287,826978101976098343808904986647),(289,67959316865511071794808827680395640864),(291,1058466873409683661),(292,8855148803290304872478),(293,9298276030116244635762),(294,16979968096),(295,409860003831472150),(296,1819518574713471015),(299,1504246261309063238),(300,183623811194954),(301,183623811194950),(302,183623744045126),(303,307042076882487431396084695084),(306,109416309633898077133430863),(308,4612122911575868964893),(315,4169401060405654708286),(316,100952795824878851417890895),(318,1026944424327389329),(319,9298240006267967250602),(320,1080987069898670224),(321,12987016787981905813536),(322,15772475506),(324,9298240006267967209515),(326,1433663),(328,12470404365078758055954),(329,846853145309220564801958363154),(330,68916704768358342830153928),(331,120410819158130),(332,120410953375858),(333,1008923975953350745),(334,117661972979827),(335,72543814246064357064032310),(336,129208119935159),(342,15089733922307694649371),(344,8670987648019868377263),(345,9298240005718076661856),(346,120410617364555),(347,4612194984016132833342),(348,1058470170803388525),(349,15100985398),(351,6936818044912748806259),(352,309514329630169992153807454239),(353,309519769833269760531089547290),(354,1062178850905948235340437512218),(355,12618036865563303231567),(356,542264284430116438528821035030),(357,1540279456911376406),(358,10604478497),(362,16644431888),(367,123314123386405014953541657),(368,4612095878432829997087),(370,1121521666105204940),(371,96723363565939879458504734),(372,114859759342597480827494432),(373,508963937866727472),(375,1026944424662892697),(376,12282372265),(377,104576695564622343550132250),(378,3514715),(382,55497297290311987246705503496892071954),(383,6368961373795883989433495803322417),(384,3579078220201102409754),(385,136905640812658),(391,8634062633025789968498),(394,134154512908402),(398,129208120270962),(404,15705333875),(406,14942272563556993196059),(407,8670983144970533838963),(409,124808731189362),(410,136905641074802),(411,120407261962397),(413,4612208489316584243260),(414,12987070831177098764368),(415,15436898419),(416,240188175866973202366140203030),(417,1017933926604423282),(418,309519165923766794971609792538),(419,1288077325875019807),(420,1504258906229702735),(421,8296213655892576266989453028089866),(422,12550856818),(423,69219046881151811542712382),(425,120411020517490),(427,1504264404458922058),(428,1585320401323098144),(429,1585320401323032608),(430,1585320401054597152),(434,12483747955),(435,1121520564580032626),(436,108211921663782136115421222),(437,1099002568590942322),(438,15705358563),(439,1099002566443196530),(440,846779546565165170),(451,11585325462549315379253),(453,503638508409663170661393010583121042931746),(455,1876070),(462,32989308600346),(463,1135043460573380701),(464,2515266406971510306941989988876316),(466,16711999657),(467,284755528844466903997535723546),(468,1058449279075868826),(469,1117024664621220008),(471,1499187),(475,481939041164967978),(476,8855274878243026100282),(477,11437499272096421175318),(478,1121511768487010418),(483,440744437123730365029233950746),(489,14351864159359312584731),(490,14698602610),(491,4612194984015730008106),(492,13960339531),(493,32989308665882),(494,1085496717980573866),(495,34760565381073157921366095),(496,1139539913509036205),(497,842273747041992818),(498,1135039063399415980),(499,1135039063399170220),(501,414381199000584218),(504,7505070978810781986970028349177906),(508,1504313881341321286),(509,15369388146),(510,1666451723256750181),(512,517286689366230118061172669833153459150879),(513,4243030392569445408790),(515,309519769796358257985093820442),(517,100949475365906288218857546),(518,826991703018776325691009523742),(519,70730646877534465519370282),(520,2292159902540046377448017102250018),(521,594278926303777227467062198304),(522,12550766751),(526,1675403390463148084),(527,247614909629780805311978291224),(528,10551947471814962438155),(529,12214255649),(530,1540347076876484630),(531,112443752373284640605765714),(532,282280554095039643588122443794),(533,74955503988154381854113816),(535,1441184869798633497),(536,9297996782740024262710),(538,16712016055),(541,120409073909919),(542,37783175123059703584112682),(544,63140865383266934065693321275441217602),(547,15705366643),(549,1876031),(550,103367400792108542871592982),(551,3539006),(559,1751936541212688394),(560,136351656902713),(561,1787965338231652362),(562,14315123789751604543522),(563,1823994135250616330),(564,1842008533760098314),(565,15089887040847405711394),(566,3449143),(567,34156139261155254525624352),(568,3514655),(569,3547451),(570,3383358),(571,1876193),(572,10671497278),(574,16711983228),(575,47688082829932397457917331615655370778),(576,1974501),(577,567044244480218676177085931553),(578,3383583),(579,235850546364486),(580,125909115199521),(582,15369363489),(583,4612122917624927993888),(584,1121523865060548665),(588,623989487689330235919275655198),(589,10884029392041627942946),(591,3186987),(592,32040223802813787805122570),(594,3350827),(597,122408351372412926619615298),(598,396364600662482975),(599,1558361475721682970),(600,3547447),(602,3383611),(603,1441184320109928477),(604,13208337187768711716937),(605,4612194984014522073136),(610,3547457),(611,120410483581133),(612,28723388447),(614,8412701696994047139994),(616,15052993570294320398402),(617,11437499272096421175334),(618,15089945614031377539106),(620,131953073455153),(622,12322888959833724805151),(624,15089999657227509891106),(625,3514703),(627,3187027),(630,916146359274931756155043266610),(633,3514711),(635,3383643),(638,7342856270845887814182767992504394),(642,279240771163602966),(645,8855491084563197567006),(647,34088887451680),(653,76171182131347190535807180),(654,123155906691105),(655,3481959),(657,3473470),(660,3383659),(661,3416427),(662,3481963),(664,35365286459720864111280180),(665,8043600154838469697559),(667,34760417753075723381891134),(670,3023201),(671,118209782210623),(673,3416435),(674,3449203),(677,1589804757080735776),(679,14497275987),(680,1085496717980590253),(682,309519165923789313519502458912),(685,1504253408134668358),(687,846853145309220565352855535686),(689,86871888756769),(690,1630361895557636173),(692,109411734719749163661615131),(693,93698355346359405259448351),(702,3383355),(703,981871589849776161),(708,1080950781652107297),(717,8043708259925788049435),(720,1080947480969617441),(731,26599578134329822517215302),(741,8855274911783164182555),(745,11585073225236054728730),(749,125909115060257),(753,1062978719843836079),(760,123155906789409),(771,1080987069696835665),(773,1695889),(777,100954161410918088182521930),(788,2028404387190879880142831814443039),(799,117570471175457090184601610),(828,104576031409769848825667615),(830,123159195025441),(831,963869287847886934),(832,4243233078743140909098),(835,1135043460169736285),(837,117269494108169190139822114),(854,1035926881885814886),(878,68723436568618),(879,12322934001327489499206),(880,1441252490233741344),(881,34088887386144),(883,68726725247035),(884,2435231450700189941770),(885,2287648493109543952410),(886,8264979067335235330075),(888,16980574304),(889,409861654910861343),(890,1441220604195176480),(891,8486484160886587252763),(893,3506238),(894,1008919576832491553),(895,34087008198678),(896,34088618950688),(897,9298140884736309698590),(898,436899746759032864),(899,436897547735777312),(901,68723436552224),(902,12416393279),(903,824191721117319194),(904,810742502202261534),(905,3547423),(906,9298140911124588765262),(907,3408030),(909,13355924648408021327914),(910,8855364996965891448886),(911,12483674175),(912,1523886),(913,508937546298998801),(914,2028478672963555933725056765018140),(915,1441184870067208224),(916,3514721),(918,3481935),(919,3416379),(920,1499193),(921,13577312604388730871887),(922,3440702),(924,3449175),(926,1035914782559707169),(927,3416445),(928,14315123807345938333762),(929,1135006073687965820),(931,8265123242997524987979),(932,1761369),(936,123157047656481),(937,138550948626493),(938,562984041503260701),(940,7896044219949998620695),(941,1053965468711075873),(942,129204428857517),(943,8633787858466026315806),(945,8634112177563386011744),(946,124806650757288),(947,8412557571359201657000),(948,3481969),(949,990912328639144093),(950,1135039063399211180),(951,120410080493651),(953,1053962723422486682),(954,101716571013289),(955,102816753819802),(959,136351522848936),(960,1008905284121591904),(961,792357796324418876072712863776),(962,2535548817784198423396314847182882),(964,14020088508102268911676),(965,13577366650333239574576),(966,3449191),(968,517946946456313882),(972,8276094665860160089353458796740640),(974,436899747295903776),(976,1441220604195110944),(977,4612122917624525439038),(978,30225285546889652440727562),(979,11806479191216153165853),(980,30225396254380090508771338),(982,833266548458504364),(983,130306826453197),(985,9298212975317508284491),(986,1058472916629209118),(987,13208332681419566997542),(988,13577312604388663763017),(989,3407934),(992,1139547059999432732),(993,8855491110951476633678),(994,563013732344234046),(995,4612208498113751007292),(997,990912328102273181),(998,111829881506892948957519927),(999,279253966913945622),(1000,3473467),(1001,120410617757789),(1002,1294399),(1003,12282175551),(1004,9298212975316300472413),(1005,86447494243346119557873696),(1006,1135036313881764015),(1007,123155906756641),(1008,391858252256100374),(1009,123315045737123898500644930),(1010,289712427748052568062283882530),(1011,1116994968276426779),(1012,1117012566837813275),(1014,136904701657271),(1015,1892451),(1016,9298239962829606887517),(1017,9298240005716868702286),(1018,940910601039015841510602686524),(1019,4169401058206027333664),(1020,9298140900131283918875),(1021,4612208498113751253054),(1024,123155504037921),(1025,109412029908202684592807978),(1026,1053965467771551777),(1027,1008926173902356513),(1028,102265252167696),(1029,123157785034785),(1030,1441252494461591584),(1031,8855419053355559501905),(1032,109412398870107956041179215),(1033,927828394321231905),(1034,8855364983771751915550),(1035,136354475524129),(1038,102815008792729),(1039,10551893428619366842385),(1041,11806974655895043506208),(1042,1080987066341130273),(1044,12986944727088460570656),(1047,29319698112933787565547546),(1048,31738066224965565326655522),(1050,1657386792527667271),(1051,30238650351638),(1052,4612194984015327379516),(1053,123313975794438577060413468),(1054,4243165518152533000218),(1055,12765664862997775466522),(1056,13892837438),(1058,12765664863547799822362),(1059,131953946189936),(1060,132503701938349),(1061,3039294),(1064,12987070831177367224352),(1067,12987016787981905428497),(1068,12987016787981637378080),(1069,2744382),(1070,3984978655114472964138),(1071,4612122917624391122976),(1072,74962256262181961551298592),(1073,1080950781651591198),(1075,123314123386405015691821122),(1076,8855419042361449373723),(1078,508940846780121105),(1079,7464550728467797728603775821422622),(1081,9298167939323516395550),(1082,64475265903537215234865255472750149664),(1083,6368939089060312379133258705018920),(1087,2072805),(1088,136350045315097),(1089,101708986712096),(1090,15034081313),(1092,37783101264017565619281952)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2456618,get4 s2456618 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2456618 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf3412187b90fc5 0x112c32d85f706e6 0x1ad408884770d3e 0x9e433544938902) (w 0x124c358851b00fa 0x22243d083170d22 0x11dc34f81f906fa 0x1ad437d84e30c8e)) (q (w 0x2e443f87430902 0x1f622580bf017a 0x14d409d867f0906 0x1ab4323857d097a) (w 0x2f405c84770d3e 0x4ee2258031017e 0xe4213cc2890db9 0x4ee09d837f06fa))) (q (q (w 0xe44356848900f9 0x1a441b5867f0062 0x11d418b84bd0a6a 0xdfc1c1837d1072) (w 0x1ad423b869f0896 0x21fc3a181b10902 0x191c05e80bf0172 0x48413c407d8276)) (q (w 0x4ec03e86b107f6 0x21fc3a1848106fa 0x191c05e80bf0172 0x167c40e85bc80fb) (w 0x1a7c04d80970bb6 0x138204dc07d08ee 0x1b8c38083f301a2 0x17dc1b984930fc6)))) (q (q (q (w 0x11d429a87b90cb6 0x120435a83cd0896 0x5e2068c4770d3e 0xba40dd82ab04e2) (w 0x20e43fd879d06b6 0xf341c787b901a2 0xaf432d85f706e6 0x1c4426487290136)) (q (w 0x2f405f80b90036 0x14d425e84770d3e 0x178c35884750aae 0x1ad403e838106fa) (w 0x26e23e844b0902 0x2f405f80b90efd 0x26e22580310136 0x104426a88670e0d))) (q (q (w 0xdcc28786e3028e 0x1ad4225865b0bee 0xc8c18f809b0cfe 0x2fc05e80b90e86) (w 0x21fc24084770d3e 0x178c35887c7091a 0x1ad4225838106fa 0x21fc3a1807d0902)) (q (w 0xc405f80bd0172 0x10ec2ed40d18896 0xc5c348807d0106 0x2f405c887f0e86) (w 0x4ee23b869f017e 0x27c006802f00e5 0x2f405f843b001e 0x3603181fb03f2))))) (q (q (q (q (w 0xfec31881d70ad5 0x1dac14e836f042a 0x10fc09d800d0e22 0x113c25880d10352) (w 0xc5c19386910b7a 0xdf4188887f0e86 0x17dc1b981fb0706 0x11dc34f844b0cb6)) (q (w 0x19fc03e84810d6a 0x2e405f80bd0136 0x10dc2088882801b 0xb5c3bf82d905d2) (w 0x1e7438284bd0aae 0xdfc1b9838308ea 0x1a7c225865b0bee 0x19fc24086b508ee))) (q (q (w 0x2e405f80bd0136 0x21fc35e402f801a 0xcdc2de402f805e 0xbc04180970bb6) (w 0xa2039c4770d3e 0x21fc3a18095069e 0xe0c1be866b04d6 0x112c32d837303f6)) (q (w 0x120435a84770d3e 0x26c33f807d0316 0x1a4405c80bf017a 0x176c017402980e6) (w 0x9d4382402f88ee 0xbc00b8583013a 0x120435a800d0052 0x3622584770d3e)))) (q (q (q (w 0x178409c82750bad 0x194a00bc5df0ae2 0x14f4114402988a2 0x7f2017c2750f16) (w 0x3414a4073801a 0x25600682ee80fb 0xb9204dc00d0181 0x3413e409f801a)) (q (w 0x2f600687668173 0x68a05fc00d0999 0x340e140c1801a 0x36006811881a3) (w 0x143c37182af0fc9 0x96a08cc7c71072 0x5f40b5413b85fa 0x5e604f82d2828f))) (q (q (w 0x1822049c2990125 0x11443ee417d803e 0x148c396825c8347 0x5f432a81e903ce) (w 0x212c204417d839a 0x7e622c86608387 0x7ee0be834d0c49 0x7a40f3885b0dbd)) (q (w 0x19520e5c63b0396 0x19640fd81cb00d6 0x1c820e5c65d03f2 0x115c0e541fb8036) (w 0x1f5c2cc41cb8cc2 0x7f60be862505ba 0x16dc13680150af1 0x182429f865703fa)))))) (q (q (q (q (q (w 0x7ac0f481e7016a 0x70a00ac17d0c4a 0x70e0e581eb03da 0x5b432c80150242) (w 0x5aa00ac17d0c4a 0xebc0e141838306 0x5f431280150faa 0x8c403e830a802b)) (q (w 0x560fc801480fb 0x8e0a380230135 0x51e089808b0e01 0x19320bec54f0811) (w 0x1cc4375415182a2 0x70e073810b021a 0x20ba0b2c1650341 0x152c42b41cb84d6))) (q (q (w 0xc64407409d813a 0x1c7a0f3c79d0e0e 0xe9c12641e9851a 0x115414d40918122) (w 0x5ac38687d501fe 0x183c2d5809103d7 0x5ac38685950066 0x7a402f80650096)) (q (w 0xd343ea801b0faa 0x1f5407f800903d2 0x3fc004405f82d6 0x21a032c7d502d6) (w 0x1eb2043c0b50446 0x2460f4816b01ca 0xd8c04382370c1d 0x5ac07f82550c32)))) (q (q (q (w 0xa343ea834d01ae 0x194102805f03d2 0xa3430b8091016a 0x39419487ec810f) (w 0xd340b584150282 0x21a048c1e90faa 0x5ac0f480910eee 0x1ddc3d6408780be)) (q (w 0x2460b581e900be 0x3c27284d903c9 0x20410e808304ba 0x24408383dd078a) (w 0x5bc3ea81a50352 0x21c1f1833f02d6 0x185c102805f03d2 0xf7a040c0b500ca))) (q (q (w 0x8dc019860f03d6 0x5ac07f80b504aa 0x1864032805f0faa 0x21c02f81e907c6) (w 0xe4a019c0810c2e 0x10540a0805f886a 0x7a40b587d50066 0x1f540e68145051a)) (q (w 0x2bc3db85f88067 0xcc01840658152 0x20601987068063 0xd4402c820f03a1) (w 0x208a043c0150066 0xcc3d140918066 0x58c2338250816b 0xcc00a803f045e))))) (q (q (q (q (w 0x3fe04785e081cb 0x1a92083c0330f75 0xcc0fa414188b2 0x7361b186c6828b) (w 0x4ea0e8c0330dfd 0x4ee01986fb09c6 0x20f20f2c0330f39 0xcc23c41e98066)) (q (w 0x7b6019884083d7 0x78a09dc2610275 0xcc0f041e38066 0x1ee019807a83c3) (w 0x77a03fc03300fd 0xcc0b141df8066 0x7d6019875482c7 0x123a0fcc0330f4d))) (q (q (w 0xcc3e741fd8066 0x8de0198474842b 0x113a126c03304ed 0xcc39a42518066) (w 0x9e601986fa84ef 0x118a13ec0330a45 0x540004289802a 0xa3600a84668003)) (q (w 0xd2a14ac01508d1 0xe8214dc033002a 0x543a0429d802a 0xb7600a84d0855f) (w 0x117a0f8c01503e1 0xcc28242e5802a 0xbf600a844085df 0x1c9218cc0150a61)))) (q (q (q (w 0xcc29b4327802a 0xcb600a832c866f 0xab2174c03305d1 0x5437442ad802a) (w 0xade01982b68697 0xd021a7c0330e09 0x5425543418066 0xdbe01987c486a3)) (q (w 0x1f8a1b9c033078d 0xcc25d437d802a 0xe0601986e286ff 0xf4a1c1c0150c7d) (w 0xcc340438f802a 0x97e00a825e8723 0x17219dc0330675 0xcc180405d802a))) (q (q (w 0xe8601987fa8603 0xfaa1d3c0330fed 0xcc37043af8066 0xb7e00a82de878f) (w 0x18a21e9c0330e01 0x107a1eec0150066 0xcc3e343df802a 0xfae00a886687c7)) (q (w 0x21721dbc033076d 0xcc13443f38066 0xb2601982c884d3 0x1e0a160c0330581) (w 0xcc43043fb8066 0x1056019886c8823 0x11ba20fc0330a1d 0xcc37944358066))))))) (q (q (q (q (q (q (w 0x10ee00a8798886f 0x11fa162c0330589 0xcc43a443f802a 0x112e01988888883) (w 0x28a046c0330119 0xcc09c40a3802a 0x54019806e8273 0x1e600a807880df)) (q (w 0x6da0b0c03302c1 0xcc01341b78066 0x80e0198202804f 0x4ba161c0330585) (w 0xcc175412f8066 0x90e019824285d7 0x49a227c0150f09 0x5402c4127802a))) (q (q (w 0x166019818c802b 0x5520c6c033047d 0xcc40f41558066 0x5e0198016847f) (w 0x1f8221ec0330879 0xcc201445f8066 0x104e01984128807 0x20e2231c03310bd)) (q (w 0xcc0a944678066 0x57e019815e82a7 0x101a14fc033053d 0xcc21844078066) (w 0x46601981188863 0x51a210c0330841 0xcc0e141478066 0x72e01981ca8387)))) (q (q (q (w 0x79a04ec0330139 0x6c01840338066 0x11a622c86d083cf 0x1684047881d0bc1) (w 0x1ea237c6a5104a 0x178421082e500a2 0x170c23880150142 0x9e40f2860704ce)) (q (w 0x17f435980810066 0xf5434b82d305ae 0x19c4234846f0d4a 0x9a42f3403380d6) (w 0x141a050c5d70b4e 0xa641854469846e 0x11d6008803088df 0x1c6c1d880f10695))) (q (q (w 0x39c01840f18446 0x178417086968697 0x15da170c6d30c9a 0x92417081b1028e) (w 0x8dc25e81df0fb6 0x15c20efc27908e2 0x9bc2c785770132 0x138c0da81df0b12)) (q (w 0x9be083872f04f2 0xd2420681470b09 0x77c13781b50b12 0x6d613c84e30012) (w 0x8d2137c86305cd 0x116407d83ab03e6 0xe4c22d82f101aa 0x39c1a6810b067e))))) (q (q (q (q (w 0xd9406ac01f0562 0x204c07a81b4846b 0x5bc09081df0112 0x116c0b5816d08aa) (w 0x4406a82a1046a 0x1c8a06ac01f0036 0x5462bb81510eb2 0x163c36980370b49)) (q (w 0x1dd406b81510dba 0xde0b780090312 0x38c085810d07a5 0x5fc01b824882a3) (w 0x4840b781510136 0x9bc11f8576806f 0x1cb426287130fa2 0xd7c130825909ca))) (q (q (w 0x874118804b012a 0x9fc07d83330616 0xcc404d80e30216 0x224409856302fe) (w 0x5bc09880370106 0x116c0b5816d08aa 0x6c00883d508b2 0xde1b280d5003e)) (q (w 0x47400681650135 0x70c124400d9092 0x40c2b181a50096 0x5bc3ba809b01a2) (w 0x35400680490036 0xdc073810b0022 0x46018800d82d6 0x64a00dc22701b5)))) (q (q (q (w 0xbba01bc191000a 0x173a044c3db02b6 0x23c2f340d1811e 0x36e18881e881ab) (w 0x1be0de806f0701 0x38e102848704f1 0x21640a182171061 0x12f428381e103c6)) (q (w 0x96411e834e81cf 0x3ee13c84e304c6 0xfdc1fa80f901cd 0x83c172801481f3) (w 0x108402882fb04ae 0x9e4238807a802b 0x50e1a880b28263 0x1a82085c10b0061))) (q (q (w 0x34432141518e7a 0x7bc22c888081a3 0x205a07ac0f503ce 0x79c3ef82d305da) (w 0x46c01840f581ea 0x35606a86aa8237 0x100a010c0210db1 0xc620b2c79103b2)) (q (w 0xb0c17482670556 0xc5c23181fd0392 0x41c39f83010362 0x20120b5c237097a) (w 0xeba0bfc75b001e 0x136c11541898a9e 0x8341ae41918512 0xc8c1be83eb0596)))))) (q (q (q (q (q (w 0x6d609481628327 0xc2070c0e10061 0xea401840c18182 0x7260d687268387) (w 0x512069c0d30061 0x139c1574145889e 0xc7c133855f03b3 0x20439c872d0ab6)) (q (w 0x77e13b827d03ca 0x12720f7c1fd0b49 0x1a32062c0c5051a 0x75c17f420d8dda) (w 0x6d601f81b483af 0x1bd2115c26b09b9 0x8dc25e870b03ae 0xd7a11ac1070e5e))) (q (q (w 0x117c16b807701b6 0x9e42798083045a 0xfc0e840db8516 0x8f60d88118845b) (w 0x1a94355823f8d46 0x1d7212bc5f50d3a 0x21cc2254117822e 0x205405042598bce)) (q (w 0x11c41a386368143 0x1794130c00904f2 0x9be03680a284cf 0x4c20afc49b02bd) (w 0x205c13fc6990fce 0xbcc325428980ea 0x1d440b428d8c86 0x1b640d885d28543)))) (q (q (q (w 0x116c14442b18c6e 0x15c0d8870e8513 0x19da170c6ab0597 0x8e41ca42e78596) (w 0xa2c03a87170a86 0x1a6413f80f50012 0x194402b81648473 0x1a6407a8009007e)) (q (w 0x8e613f82390846 0x1632178c60b0aed 0x22c179c0310032 0x9ac07383f685f7) (w 0x14ac3f783b081cf 0x194c38b8223079a 0x193414284550c96 0x1d4144863d01a2))) (q (q (w 0x19e217fc27f0472 0x1b1c162c223058a 0x15c07a80090ce2 0x1d6a180c27905ea) (w 0x2403a86fd058a 0x9e417a805701ea 0x115413286d8858b 0xc0416286750d96)) (q (w 0xbfc14287170a56 0xa2413f823900ea 0x8e423a857e8473 0x9fc17d827f00ea) (w 0x98c191835a8473 0x11ac16f843a84c7 0x10ac0bbc26302ee 0xe0c03c4265824a))))) (q (q (q (q (w 0xa263a4808080f3 0x8d2162c2350ced 0x18dc36c86b9075a 0x1f603e80be85bf) (w 0xd94328845305bd 0x39e29a80e685bf 0x18041c281ad0afa 0x1340ca42fb8da2)) (q (w 0xaa4122825f053a 0xfdc1418859042e 0x130c25a87690e52 0xf1c21a84bd0982) (w 0x10e41d682f705f6 0x656368826b0d72 0x44c122c2d50061 0xb7c11c86d1032a))) (q (q (w 0x6ac20f41958ca2 0x11cc2a181d70716 0x94438b810f0222 0x18dc368812907ba) (w 0xb5603a86b90c02 0xb7c1d68385032a 0x65633a84390ca2 0x1ae431b82350db1)) (q (w 0x65416f845c85f7 0x39a0cac2850d52 0x652073c4bd0392 0x72622d819580d6) (w 0xbea008c0110329 0x72432882d50872 0xa141d683850022 0x100a0cac2a10023)))) (q (q (q (w 0xb402241c988c2 0xcc404a835f0172 0xfc0ea86510392 0x2404183650846) (w 0xcbc03a80850006 0x65411c801101ea 0x1cc420f4011850a 0x1160088446805b)) (q (w 0xa6c041c3eb0875 0x1b64098826300a6 0x1ae430086750d52 0x9e423882370a0e) (w 0x2e61368288812b 0xf1c25e84850201 0x1cca080c651035e 0x220cac37706f2))) (q (q (w 0x9b40db41c9868e 0xa6423a86750b1a 0x2520dbc6a90012 0x205c0db865108a6) (w 0x25611c804500ea 0xc341e3821d0ad1 0x141c02584c50a52 0x6de42c81cb0a26)) (q (w 0xd3c29585650539 0x6dc16d82d90e2e 0xce41b083d50012 0x171422e83950872) (w 0x254368810104d6 0x11411c82f70cea 0x194403a88170d72 0x1ac00886cb0d52)))))))) (q (q (q (q (q (q (q (w 0x6bc04484b68203 0x6be11b84bd009a 0xb5c01f83530011 0x8e404a841103a2) (w 0x18dc03a8817008a 0x90418c40958202 0x6c41a786e7088a 0x11aa0dbc2370aae)) (q (w 0x64c0e5c319014a 0xb6c16c81b70646 0x12c0b981710592 0x164283855709e6) (w 0xfc11b827905de 0xb6c104829280b3 0xab416484d709d2 0xfc023804b009e))) (q (q (w 0xf5423884f30012 0x18dc04a825504f2 0x205c32886a90202 0xbdc1c280750c02) (w 0xbba04ac239008a 0xe414a4101855a 0x116c04a40398202 0x6de22a80948203)) (q (w 0x12f41988753078d 0xccc0b641d5846e 0x4c41ca804b0616 0x11404a81b703aa) (w 0x22c12240458472 0x8415d4045808a 0x4408081b70da2 0x22022c045012a)))) (q (q (q (w 0x84368409588de 0x40608683808043 0x12c02687c10619 0xe3c3478464836f) (w 0xe3c03d41d580ae 0x107c104c1ab08ca 0xf740eb810f0222 0x180435c83650c6e)) (q (w 0x9e423886d10ca2 0x8e61d6825108e6 0x8e204ec1130139 0xe4281424588a6) (w 0x6bc00d85650656 0x18dc1b182830552 0x1b2c36886750822 0x8dc28386010d86))) (q (q (w 0x14ac21c83650ca2 0x114c12280750e2e 0x1ac13f82f7008a 0x106c43b401b8d52) (w 0x15140b48121080a 0xe6128847304ee 0x21dc1ff80f70885 0x1b7406b811c81ef)) (q (w 0x3dc09e81250efe 0xeb419f85510072 0x944239855707d2 0x19d413186010d72) (w 0x3340b781b10a0e 0x1c2c11b84bd0dea 0x194417d86d90062 0x1aa402283ad0036))))) (q (q (q (q (w 0x1a1c02b82c28073 0x3a207bc6d90d32 0x1b640d880f7003e 0xe3c23240e98ca2) (w 0x11419f80e881ef 0xe601c801b0d52 0x13dc39f84010131 0x6c425e84bf096a)) (q (w 0xe601c823881d3 0x101208ec01b0db1 0x180435c80a504ca 0x3641e783b2814b) (w 0x5dc20d842a81b3 0x29630086b9014a 0x55c052801f0ce9 0x107c06682770a8a))) (q (q (w 0x119200fc70b0362 0xac40b8805300f2 0x364018801f0c6e 0x155c239852b019a) (w 0x1c2c20f84710e52 0x15f41b182510e2e 0x180436186cb04f2 0x194408e81b10d72)) (q (w 0x1d4022801b0072 0xf343dc837c8037 0x6c354401f8486 0x6a01cc1990037) (w 0x3431b407988b6 0xc435c83ad046a 0x20d41c4400d8ca2 0x159420c82dd0732)))) (q (q (q (w 0xd8c23383e30486 0x33400686cb079a 0x107c3b4851f0a5a 0x1b440d887d10e16) (w 0x1ae430086c30ca2 0xe402280790036 0x9ac00a8282801b 0xe603586748037)) (q (w 0x9e4271821d0816 0x2422986d10de2 0x6dc2e2833908de 0x13402586c30db2) (w 0x3402287e90ca2 0xb5c1a940798262 0xb5c0c440a590b2 0x110208ec31703fa))) (q (q (w 0xb9402e8311037a 0x8740038025061a 0x12f417b80e303a2 0x9602582370aae) (w 0x97411d80070321 0x19d4102813d8692 0x1b0c300827909c6 0xd3c12083ea82d3)) (q (w 0xc4414d86e703ca 0xeb40b48233061a 0x13c029804b05ee 0x180435c827908e2) (w 0xa6c1f541698d52 0x141c33a8263058e 0x9e42798471046e 0x1aa436186010d72)))))) (q (q (q (q (q (w 0xd0c125828700d6 0x14c025816906da 0x5a621c83d50012 0xc3410e80e30071) (w 0x1b0c2e281690662 0x1341ea80090096 0xdec1bc84428073 0x340228038809b)) (q (w 0xe603c865104fe 0x4fc076804d0851 0xe7406685570076 0x8dc20f82ef07b6) (w 0xe41ea80090e16 0x340ab86510362 0x98201cc27f00f2 0x3413f803907aa))) (q (q (w 0xe621f807a801b 0x3201dc4690149 0x113434c40798542 0x1d403b859b0d86) (w 0x3d413c84f30012 0x36c154813a827f 0x8140f48155066e 0x180436186990cea)) (q (w 0xff413c84710012 0x4fc07a82770a8a 0x36e022800d00f2 0x163441f827b07b1) (w 0x9e417a80090d32 0x22c06d87e901ea 0x1b0a06dc079001a 0x4b4221413b808a)))) (q (q (q (w 0x117c1e2803f0796 0x87411182f90d96 0x155c0aa820501c6 0xc6c13c8471046e) (w 0x19d400c861e825b 0x48406b8373025a 0x1b640d88099073a 0x19442c687e908aa)) (q (w 0x1e406d808b0012 0x3d412884730276 0x1fa00cc699001a 0x66403c407f88e2) (w 0x1dc212830a81b7 0x4b607a80090096 0x1fc01f816d0845 0x81409683db0242))) (q (q (w 0x1b0c32886750362 0x3d413c84f30012 0x2140018331008a 0x36c00c8079001a) (w 0x36006808b05e6 0x13a426f87390525 0x1dc02782ad027a 0x6607a8009040a)) (q (w 0x32022c4570019 0x21a4098407788a2 0x190c21b868c80f3 0x140c07d832a80ff) (w 0x6542be8534810b 0x1b4c165864c8117 0x3a41e340db84d6 0x18f433b87150362))))) (q (q (q (q (w 0x1a3206dc80f01b6 0x78a074c64305c2 0xb2c36940fb8222 0x118c0d88640825b) (w 0x4c425e87f9078e 0x3a406d813b846e 0x19dc094809881b7 0x94413584730c7a)) (q (w 0x1e638e880f00f2 0x193431a81b10f21 0x194a09ec8690da6 0x1a6a09fc64108c6) (w 0x13dc2574155886e 0xd6c009850705a2 0xb0418b87910012 0x5c40ea416980ae))) (q (q (w 0xf7420f8111021e 0x5a42f9862b0f22 0x4fc04581550362 0x19dc0d8816882ab) (w 0x4f409f81550cca 0x1dc06d807f00f2 0xee431e4079808a 0x4b413582e681b7)) (q (w 0x96a096c80f01b6 0x5a60f88155841e 0x1144074812d0275 0x1b4a074c00d008a) (w 0x4b602b826b02d6 0x19c433b87150895 0x4b640780db025a 0x110207dc17301f5)))) (q (q (q (w 0xb9429280b30162 0x2c602882e9065a 0x3ec05882850519 0x13dc3b4873f0842) (w 0x143428484c50e26 0xc5c1ad85130a0e 0x194c31e864d0c46 0x2c61c286450bda)) (q (w 0xc5c1a282850c65 0x18e431386350362 0xbb4169413b80ae 0x93c01a85a502d7) (w 0x8b4004416f88c6 0x2c409d816f0313 0x1a52058c451025a 0x1a3c2f98285047a))) (q (q (w 0x2c434d86410d2e 0x34022807908a2 0xa1411f40b181d2 0x17d434e86ab0d4a) (w 0x1e422880b10c86 0xa203cc00d008a 0x3421b80db08c6 0x5541714029808a)) (q (w 0x44408784f502ee 0x1c2c37a826302d2 0x1a3c2f984510d36 0x138c040834f0552) (w 0x141c25e822b04f2 0x2c613c84e3046e 0xf8c37a83970921 0x1a5a074c1b1056e))))))) (q (q (q (q (q (q (w 0x1a4c40786650162 0x3403c80290c82 0x114409f4029808a 0xa403f407981b6) (w 0x172c01c85c28053 0x17f403a83110672 0xab404140398d66 0x17f435986d304c6)) (q (w 0x20e02f800c80ff 0x9e4271818d03a1 0xa41b283d48163 0x7440c283a6825b) (w 0x9e4271864d01b6 0x87401c830c8277 0x1ec309804b00fe 0x11c411b85070162))) (q (q (w 0x2409d827909c6 0xa422b8083025a 0x203433b4039801a 0x18f411b84bd00ee) (w 0x203435540398072 0x342be84bd08a2 0x1b3201cc0390c86 0x1ea03fc6af046a)) (q (w 0x3e41c04083855a 0x20a058c2370a6a 0x212041c27908e2 0xe9c14180830552) (w 0x2160d782370a0e 0x3e601c801305a5 0x2e605c84750aed 0x27c1ac82310fa5)))) (q (q (q (w 0x102414382d105ae 0x151411b85070252 0x27e194836104ee 0xe5404f80b90c79) (w 0x27e07c800d0052 0x180a042c6030109 0x2ac05785fb07ae 0x1c740c281d08157)) (q (w 0x9e42718627053e 0x11c405cc347015f 0xe404f800904f2 0x12c03e409f808a) (w 0xb8c092820b07b6 0x13d40bb863302f6 0x16b4188810f0966 0xc7c0b480cd01d2))) (q (q (w 0x80c225870b04c6 0x10c431a871d0362 0x17ac0098639053e 0x12f4313862f0c46) (w 0x9e427182370a0e 0x1ee41ef4013857a 0xf0417783cb006a 0xb3c03e83070096)) (q (w 0xb5c15e82370a6a 0xaa40a283de80fb 0xadc03e864a81f3 0xaa407c820b0732) (w 0x3ec14185af0622 0x193406d820304c6 0x17b432486530826 0x8dc28384bd0c8a))))) (q (q (q (q (w 0x1f619f8013057a 0x5cc0b880ed01ed 0x6c437a86dd0f22 0x17f435986d307ba) (w 0x3de0948237097a 0x8dc25e80e90469 0xe9c16b808501d3 0x1f407b826b0116)) (q (w 0x7a03ec01305ee 0x8d4225870b01f6 0x18f42f786770ce2 0x4c03e866d0cd2) (w 0x4e11b8535097a 0x11c400980b90011 0x11403b809f04f2 0x7e01c8029001a))) (q (q (w 0x1de00f83d50051 0x11411680af0011 0x11601c80770012 0xf540048457015d) (w 0x32c05480c480ef 0xd74428880e80fb 0x14cc0f7859c810b 0x58a045c2d705da)) (q (w 0x4a41dd804f00fa 0x14cc0e9859680fb 0xd400482d305da 0x82c039409f807e) (w 0x9dc2a2817c815f 0xa4419181d88173 0x63c15380e50f12 0x10f4276840901b2)))) (q (q (q (w 0x11b42ab812906c6 0x41c29582770a8a 0x1a3c2f9804f00a6 0x14d41e687b900ae) (w 0x474362404f846e 0xe7c0f240c58d26 0xd8c05c82d70116 0xd617780350252)) (q (w 0xc44320813b0129 0x18f41d382830036 0x8dc28385ed0c8a 0x193413c84e308e2) (w 0x1c1ab408b8096 0x8a4326400780f6 0x25632085770ca6 0x4fa05cc26b0691))) (q (q (w 0x21cc1a740f781b6 0x2e40044125902a 0x3c303412d814a 0x4fe0fe81de8277) (w 0xeda0a2c1370011 0x15142048287056a 0x178c018416384ee 0x5be1f0803082d3)) (q (w 0xc20bbc19b0061 0x29c018417b8fba 0x5f63a88030814f 0xc20c2c1a30061) (w 0x3d40044031822e 0xd843e6831c822f 0x63e00685e4831b 0xfd40d6839904bd)))))) (q (q (q (q (q (w 0x6460eb838105d6 0x63a0ccc1a90701 0xd1c2e7419b83ce 0x240d1c2510e26) (w 0xdec1ba8404836f 0x74e0898808837b 0xbc20eac4510335 0x56c0e84147828e)) (q (w 0x5d40b5859683b3 0x173c00f81b7028e 0x79c326819b0c86 0xf4c0798208828f) (w 0x6f41288713039e 0x3ce09482770a8a 0x5d42d2816b0391 0x1aac36980fb01e6))) (q (q (w 0x6f411a85e70c06 0x9dc25e87130a8a 0x66c1d6823704a2 0x3ce0a3812903aa) (w 0x7ac2c741b783da 0x6441e981cf8226 0x9ac1d382830552 0x1aac36286d30cee)) (q (w 0x15140de81b7046a 0x9dc283853508e6 0x7541d6823704a2 0x3ce07981470252) (w 0x1b9c06b821d0571 0x175c43986dd016a 0x201c145840700ae 0x15e09480d5022e)))) (q (q (q (w 0x424373831100e1 0x12c1e180fd0796 0x6c436e879101ae 0x754068812901aa) (w 0x11640f380f3067e 0x8d43ed40718336 0x9dc3898545037a 0x66a05ac12904a2)) (q (w 0x182c04a40f388b2 0x11c052800881fb 0x1ac31e808b00f2 0x173c13c84710e52) (w 0x1c40cd86430c9a 0x1b4c096867680f3 0x8dc28386ab0d8a 0x21da045c27909c6))) (q (q (w 0x944239817103b2 0x12f437a870b019a 0x6c411b8557009a 0x2940c980088213) (w 0x175c2e884d50896 0x2b40ad81090bc2 0x134066817110ee 0x22c0d8870b0dea)) (q (w 0x155c28384bd075a 0x13cc1288473046e 0x4942eb40ad84f2 0x1ac05680cd8052) (w 0x3cc03c807103aa 0x182c28e407983ce 0x3ce0f68079015b 0x45c04788150691))))) (q (q (q (q (w 0xc9c12380ae8213 0x110c22283d10622 0x13417b8417066a 0x48400c83da815f) (w 0xa1c15180af062a 0x175c01f84ad08be 0xbdc0d881090d4a 0x138c11b8557075a)) (q (w 0xb3403480d504f2 0x1bf40328151040a 0x6608b82770f1a 0xb6c1e283870631) (w 0xcf410e821f0796 0xcec20586e7049a 0x23c07f8703102a 0x11cc11b8507022e))) (q (q (w 0x6c413c84e304a2 0xfc106883680cb 0x6440380650bae 0x54406880d50dfa) (w 0x1e408b807103aa 0x11640f380f30336 0x660cd84570336 0x9dc2a281bd0589)) (q (w 0x8b42f340658252 0x5d40b0842e80e3 0x8dc25e85e70b4a 0x16c000847a80f3) (w 0x8541ed8037007a 0x1792000c25108e6 0x57a008c0190022 0x6b40d580c90152)))) (q (q (q (w 0x12c420f83d309a6 0x9dc2a281bd04a2 0x79c008403d8252 0x16e03080be8023) (w 0x62030c4510021 0x12c3b740af872a 0x151409481970812 0x7c2e740bf84ee)) (q (w 0x5e400840c98c86 0x42606881a281e7 0x1841d6823500e1 0x15140848129037a) (w 0xefc05f407184ee 0x3fa05fc36101ae 0xdc03e414786ae 0x175c0d8803f0f22))) (q (q (w 0x2fc1e2821d028e 0x4a403880d50dfa 0x18400c83850212 0x138c12884730962) (w 0x2bc0f3806b04f2 0xf9c07980718012 0x344064407d80c2 0x4422b807c81a3)) (q (w 0x80c02d85ae80fb 0x190c329863d0192 0x3d403080bf0c9a 0x2bc1e2806b00e2) (w 0x16e03e823103e6 0x102409481e70191 0x131c14382770a8a 0x7dc3b687af01ea))))))))) (q (q (q (q (q (q (q (q (w 0x2bc1b0806100b6 0x16e008845700fa 0x1c603083ad0169 0x34203ec0f70c85) (w 0x63440340af83ce 0xd0202bc11700ae 0x2cc2e7809f065a 0x1c4c0f081bb003a)) (q (w 0x144c0b88173098a 0x25413a809d0226 0x194c3208577062e 0x17b4322864d0c86) (w 0x182c038801102ae 0x19f40f6806100b6 0x39c369401d8c16 0x8d40eb86030d56))) (q (q (w 0xf42398545037a 0x8dc128827700ca 0xeb403e803d8252 0x1960308019070a) (w 0x6413b854500ad 0x15e05781e700c2 0x115c02d801d00ca 0x74c058401d8022)) (q (w 0x190c31e80db0192 0xb7202dc5ed0c9a 0xeb401e406582aa 0x184035838500b6) (w 0xf600884570032 0x140b881730941 0x6c436e83db0002 0x79c06a85c90bb2)))) (q (q (q (w 0x25c17b8117075a 0x1a2a02dc129011e 0x127c0da822f0196 0xeb40f380df0bae) (w 0x1a742fa8129022e 0x9441ed80050962 0x16c35581b10dba 0x3ac03080af0252)) (q (w 0x16035803d003a 0xf200ec8850079 0x116400e800500ae 0x1600c82850022) (w 0x4633b81cf01cd 0x50a00cc451031d 0x112c20d80d90f72 0x1d7c0b385e70a16))) (q (q (w 0x3ec11685dd0bae 0x8dc29a84bd0156 0x4a40de81070a56 0x7603f82770a8a) (w 0x102411082a51075 0x1d8c27e86e70106 0x17d415986ab0cce 0x14ac0ab8013035e)) (q (w 0x151409482f7020e 0x3e2009c00504ee 0xe9c07d82630732 0x17442f3886f0896) (w 0x17742eb85e10b92 0x141c25e82bd0026 0x640c782370a6a 0x9dc2a28129037a))))) (q (q (q (q (w 0x3a2009c00501a2 0x20542f383a705ae 0x8b42eb85e10ba2 0x6403f80130012) (w 0x1ac0688129037a 0x63c00282770a8a 0x190c22880fc8027 0x4c0c782370a0e)) (q (w 0xd402787f8807b 0x31201ac00502ae 0x1a3201ac0350dee 0x22027c6ab0132) (w 0x4f40278035003a 0x944239815700fe 0xf40948013000a 0x9642f0401d8032))) (q (q (w 0xf400c801d0bae 0x64066401d8026 0x592009c013003a 0x6d405480e500a6) (w 0x45c12884b1007e 0x76c000401d8252 0x17842e481b10146 0x14ac06c841b003a)) (q (w 0x6f420287cd020e 0x15141b18409051e 0x7608b812904ee 0x7406a8451102d) (w 0x54440585f100d2 0x4e00280130eb6 0x8200ec4510ca1 0x79c0094021800a)))) (q (q (q (w 0x1a5c09d84628027 0xf622a8012806b 0x1b02027c1b90f51 0x11640c74057839a) (w 0x4c22c802080b7 0x3c2c04013807a 0x4c0028446807b 0x18610b837c8027)) (q (w 0xe840f282ab0839 0x20410b82b680e3 0x1534038844f04e6 0x190c08c81b909c2) (w 0x3ec0c386450bda 0x19343298237097a 0x7400980050c96 0x740c3880a803b))) (q (q (w 0x1c60ea845c803b 0x4c0ab81370fb5 0x1d4128871306da 0x1c4c0e4800503aa) (w 0x1284093407d84a2 0x11cc055810f047a 0x6c4026870b04a2 0x1bd40b981710aae)) (q (w 0x51203fc237097a 0x17f4363886900b2 0x134044805300fe 0x55c03e81b10dea) (w 0x12f41b6801d0026 0x140ea82370aae 0x1660f685e680a7 0x75402981e70bcd)))))) (q (q (q (q (q (w 0x1afc0ac836880fb 0x8f401b83ed0a32 0x2ac03f806d09aa 0x9dc3c6825108e6) (w 0x155c0d8804d0e16 0x8dc25e86f502e2 0xdc0f685e0806f 0x4c00e81d500fa)) (q (w 0xd203fc053000a 0xb640e54035826e 0x4fc041c3eb05b6 0x98c01a8009040a) (w 0x1b1c2f0807f0ce2 0x5cc01b85fd0d82 0x6c437a804d02e2 0x141c2ab805300fa))) (q (q (w 0x55c1b68237097a 0x140ea801d0026 0x1e40b58188806b 0x754038801d00ea) (w 0x440ea8059006f 0x1b4c11b80370bce 0xe140ea801d0c06 0x1943e14011806a)) (q (w 0xfbc2c380810c16 0x135411e831f0646 0x2ac225841500da 0x13413c84e30e16) (w 0xd60d882370aae 0x181c1ea84630d2d 0x4ec0404037801e 0x178401b80090106)))) (q (q (q (w 0x1ac338804504c6 0x13401a85fd0d8e 0x141c2ab817102e6 0x7540098237083e) (w 0x7400881b1000a 0x75400e801304ae 0x79c06a4011800a 0x1b40918000806b)) (q (w 0xd5418b837f03b6 0x23c05583cd08ce 0x155c0d8804d012e 0x3fa000c117046e) (w 0x5fc01a800103ce 0x44c01e85d68003 0x5c409181dd045e 0x1a9415986ab04de))) (q (q (w 0x12c400085f50d3a 0x5fc11b8251097a 0x140ea8011022e 0x1154000c01d0026) (w 0x176411e40058042 0x179c2f085df0b92 0x422c80048023 0x422b819a8003)) (q (w 0x1622b818e8003 0x42e6801f0c59 0x1294082401380d6 0x444087806508d6) (w 0x1cb439782a90646 0x1c5c040834f0e16 0x179c0d8826b0fa2 0x17642e885e10bae))))) (q (q (q (q (w 0x1ac06480390b92 0x760098019075a 0x18b400680770051 0x3603580010b9a) (w 0x8dc39685070259 0x1ac2e885cf0fa2 0x4943da85dd0bc2 0x3403580390bae)) (q (w 0x18200ec019003a 0x17241d381390486 0x4442f3826b0bb2 0x6c42aa84350bc2) (w 0x32400c85e70a16 0x175c2e8826b0bbe 0x1ac00e80390bc2 0x1ac01c40138026))) (q (q (w 0x1794006c013001a 0x6422880108033 0x4c00e800d0b9e 0x360f3805b03f6) (w 0x421181830fbd 0x66c22c819b001a 0x4e07f81408023 0x108c00781831001)) (q (w 0x66c00884590002 0x60f38005001a 0x7fc1ef40058316 0xc841fa8211019e) (w 0xa0c0208195064a 0x9ac39986df074e 0x19d423086a90b8a 0x14d439680910da2)))) (q (q (q (w 0x8dc13e84bd0a0e 0x87411985f10002 0x5ec1e483cb038e 0x41a5833f02d2) (w 0x29405c8688801b 0x1b44354806b0cea 0x141c1a581c70be2 0x413e872d046e)) (q (w 0x4342f88380801f 0x69c0d4817700c6 0x46000834b0342 0x1174006800f0d85) (w 0xfd408d8606801b 0x8dc0088535017a 0x8cc000810d108e 0xf240b783cb0216))) (q (q (w 0xd2c19f816902f6 0x1172007c001001a 0xdc406981350382 0x41a5800d001e) (w 0x3419f8184801b 0x10542bd400f8002 0x40e184750352 0x6a4080810a8023)) (q (w 0x66000834b0386 0x43400181f50115 0xd2c00c810b00c6 0x3c035800d08a2) (w 0x18da001c17d0002 0xd8c361400d808e 0x660538000801f 0x7635082b302a5))))))) (q (q (q (q (q (q (w 0x10f433682030b7d 0x109c1c18548803f 0xc24025828705de 0xaa41db821d061a) (w 0xa0c00383630622 0x180c33b86c5074e 0x1c4c11b85070c72 0x151413e872d04a2)) (q (w 0x7e00f802184ee 0x62014c14d0001 0x10f42f3403588a2 0x1a8a01bc5e10bba) (w 0x4cc000401d803a 0xf60df80008073 0x2020c34b0001 0x674000404580c6))) (q (q (w 0x14e0d08000809b 0x202cc1a50001 0x1406e405b833e 0x18e070800080c3) (w 0x2032c34d0001 0x143d2406d86ce 0x1d61de800080e3 0x202ec00500b9)) (q (w 0x1f2c00040778182 0x1f615f800080f3 0x203fc8470001 0x5ec00040818122) (w 0x2260d980008107 0x2045c1850001 0xcc000408f8302 0xce00280f08003)))) (q (q (q (w 0x13a012c0050049 0x8041fc4005800a 0x98c2e080f900f2 0xc4422886cd04d2) (w 0x8ac1d3828304d6 0x19bc35f86af01f6 0x1a8c36385fb0bbe 0x8dc28384bd0c66)) (q (w 0x64001827d0e5a 0xc4403c404f80d6 0x103c1da8283043a 0x141c00f8021079a) (w 0x7e13e852d046e 0x58c095805d00f5 0x1c4c17b8069008a 0x861db822704a2))) (q (q (w 0xba404681730229 0x170c3f883fb03f2 0x15c0a983cf0042 0x1acc33886c10da6) (w 0x12f400f86350bfa 0x7401b82370aae 0x35c001804f006a 0x23c06a401d80d6)) (q (w 0x5441c8843d043a 0x74009817f0be2 0x7600c800301ae 0x7e31a84150ae9) (w 0x86014804b0261 0x11401080a10bad 0x74228806b0052 0xd8c044401d8032))))) (q (q (q (q (w 0x17c40a880d5008a 0x114400e801302fe 0x9f42ab852d0032 0x11ba009c003046e) (w 0x76130836b0892 0x134112800d0011 0x1c4c1b6801d0096 0xc00985e504a2)) (q (w 0x134187400d88ba 0x94023401d844a 0x1a742fa86670d56 0x113a010c5d70d42) (w 0xa7c08c828305b6 0x18d431386390c66 0x113a012c5eb0c5e 0x21bc08c82830732))) (q (q (w 0x17442ee85e70bbe 0x8b42f085c90bb2 0x8dc29a8507004a 0x94010862c804b) (w 0x7400482510e26 0x1144036809b018e 0x1ac006836d00c6 0x1aa2006c0130006)) (q (w 0x422886750076 0x742288266803b 0xd4a00ec06b0026 0xdb41b58093085a) (w 0x8600e80130006 0x17642f381190bbd 0x18ca012c5e10b92 0x18bc31a86390232)))) (q (q (q (w 0x6a401281c50bd6 0x1bc2d6402580b2 0xa62f5862f0c72 0x11401480470141) (w 0x1c4c00480250096 0x8b42eb402584a2 0x8400480250c5a 0xc006806b003a)) (q (w 0x1022006c17d0026 0x5b41438121001e 0x3e13b85450ee6 0x1b2c007804d02d9) (w 0x34001806b00ca 0x1640d4802c8007 0x11d403d8248801f 0x12c39882510e26))) (q (q (w 0x34001800f801e 0xc03180228007 0xe006800f001a 0xc3ef8183102e) (w 0xe00c8457001a 0x19a2006c4570031 0x118c31c400f832a 0x19c2009c71d0c56)) (q (w 0x7636086971006 0x7e0e8803f003d 0xe9c14180430029 0x141c128871304d6) (w 0x14b413c84e3046e 0x8dc29a800f04fa 0x860138032802b 0x19dc3d98363000e)))))) (q (q (q (q (q (w 0x1b4c34d86c50d9a 0x944389833f0106 0x9f4296827909c6 0xabc24f80608047) (w 0x4bc18f87b901da 0xa0c003843d079a 0x1a5c349869504c6 0x94438986650d1e)) (q (w 0x138c11b85350a0e 0x1fcc207400784f2 0x9ac00e86c6804b 0xe6c103401d804a) (w 0x3bc0a4841900e2 0x19bc3fa836f06c6 0x54138866d0fe6 0x14d419f8083001e))) (q (q (w 0x9f428f82370aae 0xa602a831708c6 0x15c33880330d8d 0x47402880550052) (w 0x14b419f8083057a 0x84c00e81c904fa 0x8c042800708c6 0x4c38985070a5a)) (q (w 0x20c128823704fa 0xe3200ec33f024a 0xbbc1ef815d041e 0xa0c414801b0626) (w 0x1a6c3628677074e 0x141c12887130c06 0x9f428f827909c6 0x6e11b8535001e)))) (q (q (q (w 0xa0c07c82170971 0x19942f9869304c6 0x3ec13e851f0a0e 0x14d40078251098a) (w 0x12c0084023846e 0x8c231811d04d6 0x2040ba801b010a 0x94411b84c50a0e)) (q (w 0x415e808306c2 0xd4035801d0026 0xc00981890006 0x1262008c06b006a) (w 0xe6c07c401b902a 0x98c1e680c30f72 0x1a5434d83a70506 0x141c33285f30d26))) (q (q (w 0x8dc29a800f057a 0x9c17280868047 0x1ecc1d384210506 0x1c4c30186cd0cee) (w 0x14d4007850704a2 0x1fcc17e402d846e 0xc5c109826b04e2 0x8c016885108c6)) (q (w 0x14d42838001001e 0x1c4c0e482370aae 0x6c008801304a2 0xc01a806b003a) (w 0x53c169400182fa 0x1c4c1a380810012 0x175c3168251098a 0x1408c40118002))))) (q (q (q (q (w 0x1d8c22886ab0296 0x1d1c21080270066 0x14b407d806b0cce 0x94413e84c50e26) (w 0x18b400c80110d46 0x17d434e85d70d4a 0x1600180010d1a 0x46c0854011815a)) (q (w 0x117c14380750f02 0x11441028083067e 0x147400880310cce 0xfc35080190082) (w 0x18b42eb8005022e 0x1d1c07140118002 0x1a8c28e860b0cce 0x1a8400281170022))) (q (q (w 0x600680030002 0x1b343d983630041 0x108413e852d0d8a 0xa0a002c2510e26) (w 0x16a006c66f0fb2 0x4606b81a90096 0x1afc33780b90d05 0x1a6a00dc27909c6)) (q (w 0x1ee40144007800e 0x19dc3f98025023a 0x7611b8535057a 0xd8c00e88110009) (w 0x34003827d0a5a 0x312002c2370a0e 0x1c002866d002a 0x444224005824a)))) (q (q (q (w 0x1c5401281210fea 0xb92006c66307e2 0xa0c04380270086 0x341d382230842) (w 0xbd42968545001e 0x1c4c28385350aae 0x9dc002801b000e 0x94411b827904fa)) (q (w 0xc03f8451024a 0x6419f808b00d6 0xd8c01940058002 0x6422b8004800f) (w 0x14b42108006800b 0x9e4013827d08e2 0x1a3435187470cce 0x5f400285d70d42))) (q (q (w 0xc19f808b00d6 0x79c00080650032 0x175428583f28003 0xe2ef85e70ba2) (w 0x600084590031 0x160208329072a 0x177c2ea802f0ae1 0x17842f388630bae)) (q (w 0x124081807c800f 0x42c23a83a5023e 0x160008019000a 0x6403183a50135) (w 0x40c3b2400d8002 0x1641ca810b074a 0x3e0008019001a 0xfea003c131000d)))))))) (q (q (q (w 0x12143b484bd07ee 0x1ec00b40118916 0xe5c00380450022 0x43423a83930c0e) (w 0x12c006806b0216 0x6422c8451001e 0x5f40008005050a 0x1da003c01908b2)) (q (w 0x7c004400d8332 0x218c1c9843305a6 0x1dc0d4800d08ea 0x640038001016e) (w 0x10cc169400d800a 0x714009400f8726 0x240a5800304a2 0x11402980d7001e))) (q (q (w 0x114401c8459007a 0x1c142800d00d6 0xe00280010032 0x1cc1d182190435) (w 0x11d4140800b04a6 0x19c14b8307060a 0x1164006806b0006 0x1c05d83e500ea)) (q (w 0x14142801908a2 0xf401540038002 0xc0c00182cd0fbe 0x1422c80070072) (w 0xe00c84570032 0x4001805f0031 0x3ce 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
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
  intro h23 h32 h55 h59 h60 h61 h67 h71 h95 h96 h97 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u3 := (R u67 Z88 67)
  have u68 := (R u71 (R u67 (R u65 Z115 65) 67) 71)
  have u75 := (R u71 (R u67 (R u65 Z125 65) 67) 71)
  have u83 := (R u71 (R u67 (R u65 Z126 65) 67) 71)
  have u99 := (R u71 (R u67 (R u65 Z127 65) 67) 71)
  have u7 := (R u71 Z300 71)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2456618 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),Z1752,Z2922,(R Z4013 u60 60)⟩,⟨(R (R (R Z773 u75 75) u95 95) u111 111),Z2061,Z3456,Z4118⟩,⟨(R u82 Z1109 82),(R Z2300 u61 61),Z3745,(R u82 Z1109 82)⟩,⟨Z1429,(R u98 (R u82 Z2586 82) 98),Z3909,Z1429⟩⟩,⟨⟨(R u71 Z346 71),Z1855,Z2994,(R Z4033 u23 23)⟩,⟨Z805,(R (R Z2116 u73 73) u97 97),Z3521,Z4135⟩,⟨Z1235,Z2342,Z3791,Z1235⟩,⟨(R (R Z1495 u95 95) u125 125),Z2680,Z3936,(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨Z565,(R u34 Z1917 34),(R (R Z3198 u61 61) u64 64),Z4055⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),Z2174,Z3617,Z4154⟩,⟨(R u18 Z1297 18),(R u63 Z2392 63),Z3833,(R u18 Z1297 18)⟩,⟨Z1533,(R (R Z2747 u119 119) u125 125),Z3956,Z1533⟩⟩,⟨⟨Z648,Z2011,Z3318,(R Z4099 u60 60)⟩,⟨Z1051,Z2241,Z3684,Z1051⟩,⟨(R Z1364 u59 59),Z2488,Z3881,(R Z1364 u59 59)⟩,⟨(R (R u32 Z1630 32) u64 64),Z2788,Z3977,(R (R u32 Z1630 32) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z1769 u3 3),(R (R Z2938 u59 59) u61 61),(R Z4020 u23 23)⟩,⟨(R u32 Z783 32),Z2065,Z3463,(R Z4122 u60 60)⟩,⟨(R u82 Z1121 82),(R (R Z2323 u111 111) u125 125),Z3759,(R u82 Z1121 82)⟩,⟨(R Z1446 u96 96),(R (R Z2615 u55 55) u59 59),Z3914,(R Z1446 u96 96)⟩⟩,⟨⟨(R u1 Z423 1),Z1874,Z3017,Z4039⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z2128 34),Z3553,(R Z4139 u60 60)⟩,⟨Z1248,Z2351,Z3801,Z1248⟩,⟨Z1500,Z2696,Z3941,Z1500⟩⟩,⟨⟨(R (R Z616 u68 68) u75 75),(R u98 Z1937 98),(R u128 Z3215 128),Z4059⟩,⟨(R u18 Z971 18),(R Z2193 u59 59),Z3632,Z4159⟩,⟨(R u18 Z1306 18),(R u63 Z2399 63),Z3842,(R u18 Z1306 18)⟩,⟨(R Z1552 u96 96),(R (R Z2752 u119 119) u125 125),Z3961,(R Z1552 u96 96)⟩⟩,⟨⟨Z671,Z2017,Z3327,Z4106⟩,⟨(R (R Z1070 u69 69) u81 81),Z2256,Z3706,(R (R Z1070 u69 69) u81 81)⟩,⟨(R (R (R Z1390 u75 75) u95 95) u123 123),Z2513,Z3885,(R (R (R Z1390 u75 75) u95 95) u123 123)⟩,⟨(R u34 (R u1 Z1666 1) 34),Z2859,(R Z3981 u23 23),(R u34 (R u1 Z1666 1) 34)⟩⟩⟩,⟨⟨⟨(R u71 (R u67 Z332 67) 71),(R u34 Z1802 34),(R (R Z2960 u123 123) u125 125),(R Z4025 u23 23)⟩,⟨(R u32 Z789 32),Z2086,Z3488,Z4126⟩,⟨(R u32 Z1200 32),Z2329,Z3763,(R u32 Z1200 32)⟩,⟨(R Z1469 u61 61),(R (R (R Z2642 u83 83) u119 119) u123 123),Z3918,(R Z1469 u61 61)⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z1886,Z3111,Z4043⟩,⟨(R u18 Z890 18),(R u98 Z2145 98),Z3579,Z4144⟩,⟨Z1265,Z2359,Z3813,Z1265⟩,⟨(R u32 Z1504 32),(R (R Z2721 u55 55) u61 61),Z3947,(R u32 Z1504 32)⟩⟩,⟨⟨Z631,(R u98 Z1950 98),(R u128 (R u127 Z3291 127) 128),(R Z4063 u60 60)⟩,⟨(R u18 Z985 18),(R (R (R Z2219 u75 75) u111 111) u123 123),Z3641,(R Z4163 u60 60)⟩,⟨(R u82 Z1325 82),Z2446,Z3861,(R u82 Z1325 82)⟩,⟨(R u63 Z1566 63),Z2767,Z3969,(R u63 Z1566 63)⟩⟩,⟨⟨Z721,Z2025,Z3337,Z4110⟩,⟨(R u18 Z1083 18),Z2265,Z3721,(R u18 Z1083 18)⟩,⟨(R u32 Z1395 32),(R (R Z2539 u81 81) u97 97),Z3897,(R u32 Z1395 32)⟩,⟨(R u34 (R Z1729 u2 2) 34),(R (R Z2880 u55 55) u64 64),Z3995,(R u34 (R Z1729 u2 2) 34)⟩⟩⟩,⟨⟨⟨(R u71 Z336 71),(R u98 Z1839 98),Z2971,(R Z4029 u23 23)⟩,⟨(R u32 Z794 32),Z2102,Z3496,(R Z4131 u60 60)⟩,⟨Z1212,Z2333,Z3774,Z1212⟩,⟨Z1479,Z2653,Z3926,Z1479⟩⟩,⟨⟨Z524,Z1905,Z3177,Z4049⟩,⟨(R u82 Z909 82),(R u98 Z2157 98),Z3596,(R Z4149 u60 60)⟩,⟨(R (R Z1285 u73 73) u81 81),Z2365,Z3829,(R (R Z1285 u73 73) u81 81)⟩,⟨(R u32 Z1513 32),Z2732,Z3952,(R u32 Z1513 32)⟩⟩,⟨⟨Z639,(R (R Z1982 u7 7) u55 55),(R u128 (R u127 Z3296 127) 128),Z4085⟩,⟨Z1032,Z2224,Z3661,(R Z4167 u60 60)⟩,⟨Z1343,(R Z2458 u64 64),Z3874,Z1343⟩,⟨(R u32 Z1618 32),Z2781,Z3973,(R u32 Z1618 32)⟩⟩,⟨⟨Z747,Z2044,Z3445,Z4114⟩,⟨(R u18 Z1094 18),Z2281,Z3735,(R u18 Z1094 18)⟩,⟨(R u32 Z1411 32),(R u34 (R u18 Z2560 18) 34),Z3904,(R u32 Z1411 32)⟩,⟨(R u98 Z1740 98),(R u128 Z2896 128),Z4005,(R u98 Z1740 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z199 1),Z1754,(R (R Z2933 u59 59) u61 61),Z4015⟩,⟨Z777,Z2062,Z3458,Z4119⟩,⟨(R u82 Z1113 82),(R Z2302 u61 61),Z3749,(R u82 Z1113 82)⟩,⟨Z1430,(R u98 (R u82 Z2587 82) 98),Z3911,Z1430⟩⟩,⟨⟨(R Z377 u7 7),Z1866,Z2995,Z4034⟩,⟨Z807,(R u34 Z2119 34),Z3524,Z4136⟩,⟨Z1236,Z2343,Z3794,Z1236⟩,⟨(R (R Z1496 u95 95) u125 125),Z2681,(R Z3938 u60 60),(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨Z569,(R u34 Z1918 34),(R (R Z3199 u61 61) u64 64),Z4056⟩,⟨(R (R Z938 u3 3) u23 23),Z2179,Z3618,(R Z4156 u60 60)⟩,⟨(R u18 Z1299 18),(R u63 Z2394 63),Z3835,(R u18 Z1299 18)⟩,⟨Z1534,(R (R Z2748 u119 119) u125 125),Z3957,Z1534⟩⟩,⟨⟨Z654,Z2013,Z3321,Z4103⟩,⟨Z1053,(R Z2247 u60 60),Z3686,Z1053⟩,⟨(R Z1367 u59 59),Z2499,Z3882,(R Z1367 u59 59)⟩,⟨(R (R u32 Z1631 32) u64 64),Z2789,Z3978,(R (R u32 Z1631 32) u64 64)⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z1799,Z2946,(R Z4022 u23 23)⟩,⟨(R u32 Z785 32),Z2076,Z3464,Z4123⟩,⟨(R (R (R Z1177 u83 83) u95 95) u119 119),(R (R Z2325 u111 111) u125 125),Z3760,(R (R (R Z1177 u83 83) u95 95) u119 119)⟩,⟨Z1447,(R (R Z2616 u55 55) u59 59),Z3915,Z1447⟩⟩,⟨⟨Z497,Z1877,(R u128 Z3108 128),Z4040⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z2131 34),Z3561,Z4140⟩,⟨Z1251,Z2354,Z3803,Z1251⟩,⟨(R u32 Z1501 32),Z2699,(R Z3943 u23 23),(R u32 Z1501 32)⟩⟩,⟨⟨Z618,(R u98 Z1942 98),(R u128 Z3216 128),Z4060⟩,⟨(R u18 Z972 18),(R Z2195 u59 59),Z3633,(R Z4160 u60 60)⟩,⟨(R u82 Z1316 82),(R u63 Z2401 63),Z3848,(R u82 Z1316 82)⟩,⟨(R u63 (R u32 Z1557 32) 63),Z2753,(R Z3963 u23 23),(R u63 (R u32 Z1557 32) 63)⟩⟩,⟨⟨Z679,Z2019,Z3328,Z4107⟩,⟨Z1076,Z2257,Z3716,Z1076⟩,⟨(R (R (R (R Z1392 u75 75) u83 83) u95 95) u123 123),Z2525,Z3886,(R (R (R (R Z1392 u75 75) u83 83) u95 95) u123 123)⟩,⟨(R u34 (R u1 Z1668 1) 34),Z2871,Z3983,(R u34 (R u1 Z1668 1) 34)⟩⟩⟩,⟨⟨⟨(R u71 (R u67 Z333 67) 71),(R u34 Z1810 34),(R (R Z2961 u123 123) u125 125),(R Z4026 u23 23)⟩,⟨(R u32 Z791 32),Z2089,Z3489,Z4127⟩,⟨(R u32 Z1202 32),Z2330,Z3764,(R u32 Z1202 32)⟩,⟨(R Z1470 u61 61),(R (R (R (R Z2645 u83 83) u99 99) u119 119) u123 123),Z3919,(R Z1470 u61 61)⟩⟩,⟨⟨Z516,Z1892,(R u128 Z3114 128),Z4045⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z2148 98),Z3582,Z4145⟩,⟨Z1268,Z2361,Z3823,Z1268⟩,⟨Z1507,(R (R Z2722 u55 55) u61 61),Z3949,Z1507⟩⟩,⟨⟨Z632,Z1955,(R u128 (R u127 Z3292 127) 128),Z4064⟩,⟨(R u82 Z1007 82),(R (R (R (R Z2221 u75 75) u99 99) u111 111) u123 123),Z3642,Z4164⟩,⟨(R u82 Z1329 82),Z2448,Z3866,(R u82 Z1329 82)⟩,⟨(R u63 Z1569 63),Z2768,Z3970,(R u63 Z1569 63)⟩⟩,⟨⟨Z722,Z2028,Z3339,Z4111⟩,⟨(R u18 Z1087 18),Z2267,Z3722,(R u18 Z1087 18)⟩,⟨(R u32 Z1399 32),Z2541,(R Z3900 u23 23),(R u32 Z1399 32)⟩,⟨(R u98 Z1735 98),(R (R Z2881 u55 55) u64 64),Z3997,(R u98 Z1735 98)⟩⟩⟩,⟨⟨⟨(R u71 (R u67 Z343 67) 71),(R (R Z1850 u68 68) u99 99),Z2972,(R Z4030 u23 23)⟩,⟨(R u32 Z796 32),(R (R Z2112 u73 73) u97 97),Z3498,Z4132⟩,⟨Z1214,Z2335,Z3784,Z1214⟩,⟨Z1481,Z2654,Z3930,Z1481⟩⟩,⟨⟨Z525,(R u34 Z1906 34),Z3194,Z4051⟩,⟨(R u82 Z910 82),(R u98 Z2160 98),Z3613,(R Z4150 u60 60)⟩,⟨(R (R Z1286 u73 73) u81 81),(R u63 Z2385 63),Z3830,(R (R Z1286 u73 73) u81 81)⟩,⟨(R u32 Z1515 32),Z2733,Z3953,(R u32 Z1515 32)⟩⟩,⟨⟨Z640,(R (R Z1983 u7 7) u55 55),(R u128 (R u127 Z3298 127) 128),Z4088⟩,⟨Z1043,Z2228,Z3665,Z1043⟩,⟨Z1344,(R Z2459 u64 64),Z3875,Z1344⟩,⟨(R u32 Z1623 32),Z2782,Z3974,(R u32 Z1623 32)⟩⟩,⟨⟨(R Z748 u7 7),Z2046,Z3446,Z4115⟩,⟨(R u82 Z1103 82),Z2285,Z3737,(R u82 Z1103 82)⟩,⟨(R Z1418 u60 60),(R u34 (R u18 Z2561 18) 34),Z3906,(R Z1418 u60 60)⟩,⟨(R u98 Z1742 98),(R u128 Z2900 128),Z4007,(R u98 Z1742 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z211 1),Z1763,(R (R Z2934 u59 59) u61 61),(R Z4017 u23 23)⟩,⟨(R u32 Z780 32),Z2063,Z3460,Z4120⟩,⟨(R u82 Z1115 82),Z2309,Z3756,(R u82 Z1115 82)⟩,⟨Z1436,Z2594,Z3912,Z1436⟩⟩,⟨⟨(R u1 Z417 1),Z1867,Z2997,Z4036⟩,⟨(R Z827 u96 96),(R u34 Z2122 34),Z3525,Z4137⟩,⟨Z1242,Z2344,Z3799,Z1242⟩,⟨(R (R Z1497 u95 95) u125 125),Z2682,Z3939,(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨(R (R Z613 u68 68) u75 75),(R u34 Z1922 34),(R (R Z3200 u61 61) u64 64),Z4057⟩,⟨(R (R Z940 u3 3) u23 23),Z2185,Z3619,Z4157⟩,⟨(R u18 Z1302 18),(R u63 Z2396 63),Z3837,(R u18 Z1302 18)⟩,⟨Z1535,(R (R Z2750 u119 119) u125 125),(R Z3959 u60 60),Z1535⟩⟩,⟨⟨Z660,Z2014,Z3323,Z4104⟩,⟨Z1058,Z2252,Z3688,Z1058⟩,⟨(R (R (R Z1388 u75 75) u83 83) u95 95),Z2511,Z3883,(R (R (R Z1388 u75 75) u83 83) u95 95)⟩,⟨(R (R u32 Z1632 32) u64 64),Z2801,(R Z3979 u60 60),(R (R u32 Z1632 32) u64 64)⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R u34 Z1800 34),Z2958,(R Z4023 u23 23)⟩,⟨Z786,Z2077,Z3465,Z4124⟩,⟨Z1182,(R (R Z2326 u111 111) u125 125),Z3761,Z1182⟩,⟨Z1453,(R (R Z2620 u55 55) u59 59),(R Z3916 u60 60),Z1453⟩⟩,⟨⟨Z498,Z1880,(R u128 Z3109 128),Z4041⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z2132 34),Z3572,Z4142⟩,⟨Z1259,Z2356,Z3806,Z1259⟩,⟨(R u32 Z1502 32),Z2700,Z3944,(R u32 Z1502 32)⟩⟩,⟨⟨Z621,(R u98 Z1943 98),(R u63 Z3246 63),Z4061⟩,⟨(R u18 Z981 18),(R Z2196 u59 59),Z3635,Z4161⟩,⟨(R u82 Z1319 82),(R u63 Z2402 63),Z3849,(R u82 Z1319 82)⟩,⟨(R u63 (R u32 Z1560 32) 63),Z2755,Z3964,(R u63 (R u32 Z1560 32) 63)⟩⟩,⟨⟨Z694,Z2020,Z3333,Z4108⟩,⟨(R u18 Z1077 18),Z2259,Z3718,(R u18 Z1077 18)⟩,⟨(R (R (R (R Z1393 u75 75) u83 83) u95 95) u123 123),(R (R Z2537 u81 81) u97 97),Z3895,(R (R (R (R Z1393 u75 75) u83 83) u95 95) u123 123)⟩,⟨(R u34 (R u1 Z1669 1) 34),Z2872,Z3985,(R u34 (R u1 Z1669 1) 34)⟩⟩⟩,⟨⟨⟨(R u71 Z334 71),(R u34 Z1811 34),(R (R Z2964 u123 123) u125 125),(R Z4027 u23 23)⟩,⟨Z792,Z2091,Z3491,Z4128⟩,⟨(R Z1205 u23 23),Z2331,Z3765,(R Z1205 u23 23)⟩,⟨(R Z1471 u61 61),(R (R (R (R Z2646 u83 83) u99 99) u119 119) u123 123),(R Z3922 u23 23),(R Z1471 u61 61)⟩⟩,⟨⟨Z518,(R (R Z1900 u69 69) u97 97),(R u128 Z3115 128),Z4046⟩,⟨(R u82 Z906 82),(R u98 Z2151 98),Z3589,Z4146⟩,⟨Z1274,Z2362,Z3826,Z1274⟩,⟨Z1509,(R (R Z2724 u55 55) u61 61),Z3950,Z1509⟩⟩,⟨⟨Z633,Z1958,(R u128 (R u127 Z3293 127) 128),Z4079⟩,⟨(R u82 Z1011 82),(R (R (R (R Z2222 u75 75) u99 99) u111 111) u123 123),Z3644,(R Z4165 u60 60)⟩,⟨Z1337,Z2450,Z3868,Z1337⟩,⟨(R u63 Z1572 63),Z2776,Z3971,(R u63 Z1572 63)⟩⟩,⟨⟨Z724,Z2031,Z3341,(R Z4112 u60 60)⟩,⟨(R u18 Z1088 18),Z2274,Z3726,(R u18 Z1088 18)⟩,⟨(R u32 Z1400 32),(R u34 (R u18 Z2551 18) 34),Z3901,(R u32 Z1400 32)⟩,⟨(R u98 Z1736 98),(R (R Z2883 u55 55) u64 64),Z3999,(R u98 Z1736 98)⟩⟩⟩,⟨⟨⟨(R u71 (R u67 Z344 67) 71),Z1852,(R Z2989 u60 60),(R Z4031 u23 23)⟩,⟨(R u32 Z797 32),(R (R Z2114 u73 73) u97 97),Z3505,Z4133⟩,⟨Z1215,Z2339,Z3787,Z1215⟩,⟨Z1490,(R Z2671 u60 60),Z3931,Z1490⟩⟩,⟨⟨Z528,(R u34 Z1910 34),Z3196,Z4053⟩,⟨(R u82 Z912 82),Z2170,Z3614,Z4152⟩,⟨Z1288,(R u63 Z2388 63),Z3831,Z1288⟩,⟨(R u32 Z1516 32),Z2736,Z3954,(R u32 Z1516 32)⟩⟩,⟨⟨Z643,(R (R Z1984 u7 7) u55 55),(R u128 (R Z3316 u96 96) 128),Z4095⟩,⟨(R Z1044 u23 23),Z2230,Z3680,(R Z1044 u23 23)⟩,⟨Z1349,(R Z2460 u64 64),Z3878,Z1349⟩,⟨(R (R u32 Z1628 32) u64 64),Z2783,Z3975,(R (R u32 Z1628 32) u64 64)⟩⟩,⟨⟨(R Z749 u7 7),Z2052,Z3449,Z4116⟩,⟨(R u82 Z1107 82),(R Z2297 u61 61),Z3739,(R u82 Z1107 82)⟩,⟨Z1424,(R u98 (R u82 Z2577 82) 98),Z3907,Z1424⟩,⟨(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2912,Z4009,(R u98 (R (R Z1745 u66 66) u97 97) 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z212 1),(R Z1768 u3 3),(R (R Z2935 u59 59) u61 61),(R Z4018 u23 23)⟩,⟨Z781,Z2064,Z3462,Z4121⟩,⟨(R u82 Z1120 82),Z2320,Z3758,(R u82 Z1120 82)⟩,⟨Z1440,Z2597,Z3913,Z1440⟩⟩,⟨⟨(R u1 Z421 1),Z1868,Z3001,Z4038⟩,⟨(R Z829 u96 96),(R u34 Z2125 34),Z3546,Z4138⟩,⟨Z1247,Z2345,Z3800,Z1247⟩,⟨(R (R Z1499 u95 95) u125 125),Z2690,Z3940,(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨(R (R Z615 u68 68) u75 75),(R u98 Z1936 98),(R (R Z3201 u61 61) u64 64),Z4058⟩,⟨Z970,(R Z2191 u59 59),Z3620,Z4158⟩,⟨(R u18 Z1303 18),(R u63 Z2398 63),Z3840,(R u18 Z1303 18)⟩,⟨Z1536,(R Z2751 u125 125),Z3960,Z1536⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z2016,Z3325,Z4105⟩,⟨Z1064,Z2255,Z3697,Z1064⟩,⟨(R (R (R Z1389 u83 83) u95 95) u123 123),Z2512,Z3884,(R (R (R Z1389 u83 83) u95 95) u123 123)⟩,⟨(R u34 (R u1 Z1663 1) 34),Z2805,Z3980,(R u34 (R u1 Z1663 1) 34)⟩⟩⟩,⟨⟨⟨(R u71 (R u67 Z331 67) 71),(R u34 Z1801 34),(R (R Z2959 u123 123) u125 125),(R Z4024 u23 23)⟩,⟨(R u32 Z787 32),Z2080,Z3467,Z4125⟩,⟨(R u32 Z1197 32),(R (R Z2328 u111 111) u125 125),Z3762,(R u32 Z1197 32)⟩,⟨Z1455,(R (R (R Z2641 u99 99) u119 119) u123 123),Z3917,Z1455⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z1881,(R u128 Z3110 128),Z4042⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z2134 34),Z3575,Z4143⟩,⟨Z1262,Z2357,Z3808,Z1262⟩,⟨(R u32 Z1503 32),Z2706,Z3945,(R u32 Z1503 32)⟩⟩,⟨⟨Z630,(R u98 Z1948 98),(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64),Z4062⟩,⟨(R u18 Z983 18),(R (R (R Z2217 u99 99) u111 111) u123 123),Z3639,Z4162⟩,⟨(R u82 Z1323 82),Z2435,Z3854,(R u82 Z1323 82)⟩,⟨(R u63 (R u32 Z1563 32) 63),Z2762,Z3965,(R u63 (R u32 Z1563 32) 63)⟩⟩,⟨⟨Z695,Z2021,Z3335,Z4109⟩,⟨(R u18 Z1081 18),Z2262,Z3719,(R u18 Z1081 18)⟩,⟨Z1394,(R (R Z2538 u81 81) u97 97),Z3896,Z1394⟩,⟨(R u34 Z1719 34),Z2875,Z3993,(R u34 Z1719 34)⟩⟩⟩,⟨⟨⟨(R u71 Z335 71),(R u34 Z1813 34),Z2965,(R Z4028 u23 23)⟩,⟨(R u32 Z793 32),Z2096,Z3495,Z4129⟩,⟨Z1211,Z2332,Z3773,Z1211⟩,⟨(R Z1473 u61 61),Z2647,Z3924,(R Z1473 u61 61)⟩⟩,⟨⟨Z519,(R (R Z1901 u69 69) u97 97),(R Z3121 u123 123),(R Z4048 u60 60)⟩,⟨(R u82 Z907 82),(R u98 Z2154 98),Z3591,Z4147⟩,⟨(R (R Z1282 u73 73) u81 81),Z2364,Z3827,(R (R Z1282 u73 73) u81 81)⟩,⟨Z1510,(R (R Z2726 u55 55) u61 61),Z3951,Z1510⟩⟩,⟨⟨Z634,(R Z1979 u55 55),(R u128 (R u127 Z3295 127) 128),Z4081⟩,⟨Z1023,Z2223,Z3651,Z4166⟩,⟨Z1341,(R Z2456 u64 64),Z3873,Z1341⟩,⟨(R u32 Z1617 32),Z2778,Z3972,(R u32 Z1617 32)⟩⟩,⟨⟨Z725,Z2041,Z3395,Z4113⟩,⟨(R u18 Z1089 18),Z2276,Z3733,(R u18 Z1089 18)⟩,⟨(R u32 Z1406 32),(R u34 (R u18 Z2557 18) 34),Z3902,(R u32 Z1406 32)⟩,⟨(R u98 Z1739 98),(R (R Z2884 u55 55) u64 64),Z4002,(R u98 Z1739 98)⟩⟩⟩,⟨⟨⟨(R u71 (R u67 Z345 67) 71),Z1854,(R Z2991 u60 60),(R (R Z4032 u23 23) u60 60)⟩,⟨Z804,(R (R Z2115 u73 73) u97 97),Z3517,Z4134⟩,⟨(R Z1234 u96 96),Z2341,Z3789,(R Z1234 u96 96)⟩,⟨(R Z1494 u95 95),Z2678,Z3933,(R Z1494 u95 95)⟩⟩,⟨⟨Z531,(R u34 Z1916 34),Z3197,Z4054⟩,⟨(R u82 Z914 82),Z2172,Z3615,Z4153⟩,⟨(R u18 Z1290 18),(R u63 Z2390 63),Z3832,(R u18 Z1290 18)⟩,⟨Z1532,Z2745,Z3955,Z1532⟩⟩,⟨⟨Z647,(R (R (R Z2005 u99 99) u111 111) u119 119),Z3317,Z4097⟩,⟨(R Z1046 u23 23),Z2236,Z3683,(R Z1046 u23 23)⟩,⟨(R Z1363 u59 59),(R Z2483 u111 111),Z3880,(R Z1363 u59 59)⟩,⟨(R (R u32 Z1629 32) u64 64),Z2787,Z3976,(R (R u32 Z1629 32) u64 64)⟩⟩,⟨⟨(R Z750 u7 7),Z2055,Z3452,Z4117⟩,⟨(R u82 Z1108 82),(R Z2299 u61 61),Z3741,(R u82 Z1108 82)⟩,⟨Z1428,(R u98 (R u82 Z2583 82) 98),Z3908,Z1428⟩,⟨Z1751,Z2921,Z4011,Z1751⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
