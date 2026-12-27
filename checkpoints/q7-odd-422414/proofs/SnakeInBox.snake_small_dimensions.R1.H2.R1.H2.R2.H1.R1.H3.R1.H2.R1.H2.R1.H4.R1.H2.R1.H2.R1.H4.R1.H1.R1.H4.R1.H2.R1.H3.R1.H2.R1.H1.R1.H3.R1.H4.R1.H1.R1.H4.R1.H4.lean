import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1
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
private def s2546959 : Store4 := (node (node (node (node (node (lf 90119) (lf 1368103) (lf 1876173) (lf 3277079)) (node (lf 2080514063) (lf 1360113478899417102) (lf 7852433429) (lf 3342675)) (node (lf 12282159251) (lf 6863008549520194945170) (lf 127558517047462) (lf 133050571571216)) (node (lf 1302559) (lf 138001260109979) (lf 2007157) (lf 102266258800686))) (node (node (lf 4764917767) (lf 7046766631) (lf 14631403723) (lf 3195173)) (node (lf 711647915559436422) (lf 62125695688745) (lf 1126020867820241050) (lf 3342691)) (node (lf 50031738724379) (lf 12416622741) (lf 7584194605) (lf 86871887822876)) (node (lf 18144022470681) (lf 68723839311917) (lf 16376463544) (lf 15369420854))) (node (node (lf 11275468937) (lf 1400875) (lf 5436432399) (lf 3359031)) (node (lf 1204243) (lf 132503030849705) (lf 139103053766813) (lf 3506545)) (node (lf 102814874558603) (lf 101717107859607) (lf 1657386792527921200) (lf 100066161770526)) (node (lf 35736342700049) (lf 106115557073053) (lf 139105067180253) (lf 12885729344))) (node (node (lf 86321394720907) (lf 7315365933) (lf 132505178579089) (lf 3178821)) (node (lf 14161436819) (lf 8855301943827363070096) (lf 958565) (lf 3506557)) (node (lf 51129237069837) (lf 12953526455) (lf 7718330419) (lf 12483584058)) (node (lf 1368227) (lf 106115557171361) (lf 3227907) (lf 827488)))) (node (node (node (lf 1138823) (lf 100617059377319) (lf 1468213065706651654) (lf 3244315)) (node (lf 25840603750407) (lf 97318524477583) (lf 14161600663) (lf 3490139)) (node (lf 12282159239) (lf 3825639475) (lf 1621353596925313064) (lf 286744)) (node (lf 1288047087694561294) (lf 1126003273486450842) (lf 13724904574675183108148) (lf 11677728814))) (node (node (lf 13355786375) (lf 7046897705) (lf 6241787981) (lf 3326245)) (node (lf 82209907356971112272592904) (lf 35737416605713) (lf 53332555817045) (lf 3342697)) (node (lf 50029859659787) (lf 16443154581) (lf 139104396091565) (lf 102265050841116)) (node (lf 18144022437905) (lf 95509714816837451367415836) (lf 16846315739) (lf 105565599039546))) (node (node (lf 5033385995) (lf 90067113590792198824411146) (lf 183623408467982) (lf 3473723)) (node (lf 3422773267) (lf 106114751766673) (lf 138553297944732) (lf 3162487)) (node (lf 120407194820755) (lf 101167352037526) (lf 1085498367919587536) (lf 119857371365406)) (node (lf 88521357631633) (lf 139100905906333) (lf 139104127525053) (lf 138551351017536))) (node (node (lf 112710479093899) (lf 11611234445) (lf 1728595) (lf 3162439)) (node (lf 10182981059645553156114) (lf 63225878470707) (lf 2007269) (lf 85771570872336)) (node (lf 121506840682651) (lf 864792845495992488) (lf 134706483716307) (lf 14630469667)) (node (lf 368681) (lf 106115489988768) (lf 3350935) (lf 16912449632)))) (node (node (node (lf 1335435) (lf 100617059360903) (lf 4899528713) (lf 3522845)) (node (lf 87420906365067) (lf 1071953480082866342) (lf 1558296054712647706) (lf 3408225)) (node (lf 10330428900450345598984) (lf 7852204085) (lf 16175145129) (lf 12482723864)) (node (lf 88521357582479) (lf 35738222026805) (lf 16980549813) (lf 133052584837166))) (node (node (lf 11208417415) (lf 15637749927) (lf 13758980237) (lf 3309867)) (node (lf 114909770817679) (lf 62126769446953) (lf 68725987057749) (lf 3506539)) (node (lf 85231410240267290920763402) (lf 3825655847) (lf 1135039063399366828) (lf 10469769244)) (node (lf 53328528793617) (lf 139101174472891) (lf 2072701) (lf 12483076154))) (node (node (lf 10403045515) (lf 102816082649227) (lf 6510223433) (lf 3350935)) (node (lf 10403094675) (lf 132504104607913) (lf 1585320401323032608) (lf 3342711)) (node (lf 120409073868947) (lf 35737953558569) (lf 1085497268139327664) (lf 131951999451166)) (node (lf 88521290514576) (lf 9298023808193998979228) (lf 1139548160517701820) (lf 16241279043))) (node (node (lf 112711552966797) (lf 15906250925) (lf 16309248211) (lf 3359055)) (node (lf 1237015) (lf 100617462112403) (lf 16040927399) (lf 100065222246416)) (node (lf 121508719763613) (lf 1414163272303001626) (lf 138005018599603) (lf 1876131)) (node (lf 1482915) (lf 680003) (lf 3383707) (lf 16242221170)))) (node (node (node (lf 1006706695) (lf 6715398561535624495238) (lf 1663051) (lf 3473695)) (node (lf 96217938927759) (lf 1450033) (lf 121510733439131) (lf 3539297)) (node (lf 50029859676187) (lf 12685058227) (lf 199018852991018) (lf 1875992)) (node (lf 87971601793166) (lf 68723570860085) (lf 2007273) (lf 12214362166))) (node (node (lf 22541666230281) (lf 12416524425) (lf 15906611405) (lf 3506479)) (node (lf 7674566190327676371080) (lf 97318524526737) (lf 68725987057693) (lf 3375473)) (node (lf 102815008792731) (lf 3691307031) (lf 16175194287) (lf 138548935098396)) (node (lf 53328528777241) (lf 139100906021037) (lf 1711436585662906428) (lf 138550948364346))) (node (node (lf 13624369291) (lf 3288703019) (lf 6510223377) (lf 3473729)) (node (lf 12013723795) (lf 8855301943827497320616) (lf 133056209641634) (lf 3375485)) (node (lf 8043618171440365453450) (lf 11511025036863824265240) (lf 7852679219) (lf 11678277678)) (node (lf 319523) (lf 1441187618913452064) (lf 2048238) (lf 15369715802))) (node (node (lf 1140973579) (lf 8707709976289488486540) (lf 133055538421906) (lf 3539279)) (node (lf 30238650327047) (lf 102816619585683) (lf 15235342503) (lf 119856431841296)) (node (lf 8117414157133615939732) (lf 103916399648923) (lf 1126034063570518194) (lf 16241680498)) (node (lf 1482925) (lf 696387) (lf 3490065) (lf 138554572243056))))) (node (node (node (node (lf 155655) (lf 30239724216359) (lf 1867980) (lf 3424537)) (node (lf 3154255887) (lf 1360113478899384334) (lf 1728711) (lf 3359067)) (node (lf 100615985488007) (lf 8929043885775664726162) (lf 130857454583974) (lf 138548129792016)) (node (lf 18144022454287) (lf 138001260044443) (lf 68727329415253) (lf 105564793733166))) (node (node (lf 9597689991) (lf 3825606697) (lf 13691871370) (lf 3227941)) (node (lf 783705509597364358) (lf 35737416622097) (lf 1126020867820175514) (lf 3178857)) (node (lf 32437673615379) (lf 16443187381) (lf 8389500973) (lf 10940022812)) (node (lf 18144022470673) (lf 68723839311901) (lf 16980599027) (lf 131953610063926))) (node (node (lf 1138699) (lf 3959791659) (lf 183623811153990) (lf 3211577)) (node (lf 1812111379) (lf 106114751783057) (lf 139103053652125) (lf 3539313)) (node (lf 120407060603019) (lf 100617327796375) (lf 1657386792527724592) (lf 102265185058846)) (node (lf 53328528744465) (lf 139101174472877) (lf 139104664527069) (lf 15369502784))) (node (node (lf 95117487743115) (lf 7315234829) (lf 16107839692) (lf 3195205)) (node (lf 7748434236364146507923) (lf 1466419) (lf 1876195) (lf 3539325)) (node (lf 51131384569877) (lf 12416639145) (lf 7718199347) (lf 12885426211)) (node (lf 1400995) (lf 106115288670369) (lf 3260675) (lf 1876064)))) (node (node (node (lf 1204359) (lf 11745435815) (lf 1630343) (lf 3277083)) (node (lf 2080497671) (lf 131403519221927) (lf 14094483606) (lf 3539291)) (node (lf 819742003734659206) (lf 4094074931) (lf 1974505) (lf 1335320)) (node (lf 1288046537603203086) (lf 1126003273486385306) (lf 16980549875) (lf 11677769774))) (node (node (lf 10134610055) (lf 11879653543) (lf 14027432139) (lf 3162407)) (node (lf 82209907429036952849072140) (lf 62126769446957) (lf 68725987057755) (lf 3359083)) (node (lf 50031738740763) (lf 9002857885867424759956) (lf 132507057627309) (lf 105563585773596)) (node (lf 35736342749209) (lf 106115557187765) (lf 16846315707) (lf 12482797626))) (node (node (lf 9597722763) (lf 102816082665643) (lf 1712209) (lf 3506491)) (node (lf 5570256915) (lf 132504104607917) (lf 138553297830044) (lf 3211639)) (node (lf 102815008776331) (lf 100617260679318) (lf 1085498367919587504) (lf 10603986974)) (node (lf 106113677910173) (lf 7084401006900703232156) (lf 1139548161054703836) (lf 14630469699))) (node (node (lf 95118293082253) (lf 15906218155) (lf 63228026200147) (lf 3211591)) (node (lf 99516339626131) (lf 63225878437907) (lf 16040927459) (lf 86871082516496)) (node (lf 103914386186381) (lf 1531963) (lf 134706483716275) (lf 14631067738)) (node (lf 10773348927599370633250) (lf 106115221553312) (lf 3482023) (lf 16107044965)))) (node (node (node (lf 1335443) (lf 12282355879) (lf 7047094345) (lf 3359007)) (node (lf 96216999387275) (lf 1071953480082866318) (lf 1558296054712582170) (lf 3473761)) (node (lf 10330428900450345582600) (lf 4094074901) (lf 7315480619) (lf 12885426200)) (node (lf 87421577519247) (lf 35738222026797) (lf 1135041812513980596) (lf 138550143057966))) (node (node (lf 13355901063) (lf 12416589993) (lf 14832771277) (lf 3359023)) (node (lf 114910844559503) (lf 62125695639569) (lf 53332555767837) (lf 3539307)) (node (lf 85232590957988797898440714) (lf 3825655831) (lf 1080994217999302828) (lf 15369207836)) (node (lf 53330676293663) (lf 103916399665309) (lf 68727329366077) (lf 15369453626))) (node (node (lf 11476787339) (lf 783720904639398026) (lf 7583965257) (lf 3375425)) (node (lf 12013707411) (lf 132503030800529) (lf 193520556703776) (lf 3449251)) (node (lf 120409073868939) (lf 35737953558553) (lf 1990771) (lf 133051511095326)) (node (lf 105563922088092) (lf 1581121) (lf 9335178535360133824700) (lf 16912449603))) (node (node (lf 774704907479523466) (lf 12684992653) (lf 14698569875) (lf 3408207)) (node (lf 17044108140563) (lf 133602945179827) (lf 15637995687) (lf 102264245534736)) (node (lf 121508719730829) (lf 1414163272302936090) (lf 138005018468531) (lf 16107044899)) (node (lf 1417385) (lf 811075) (lf 3178761) (lf 16912449637)))) (node (node (node (lf 2617368583) (lf 1384489) (lf 745547) (lf 3490079)) (node (lf 96217938911371) (lf 35737416622125) (lf 138003407855819) (lf 3162467)) (node (lf 32437539397651) (lf 12148170901) (lf 199018181902378) (lf 16107044888)) (node (lf 87971601760398) (lf 68723570860077) (lf 16443580601) (lf 119858981978166))) (node (node (lf 9740205152083120300038) (lf 15637881001) (lf 14832738445) (lf 3522863)) (node (lf 7674638247921714299016) (lf 132503030849709) (lf 68725718556701) (lf 3408241)) (node (lf 120407194837147) (lf 11437233557518980268054) (lf 1958063) (lf 10603487262)) (node (lf 35736342732817) (lf 139100906021021) (lf 1711436585126035516) (lf 12885450816))) (node (node (lf 13624500363) (lf 4094009387) (lf 7583965201) (lf 3506497)) (node (lf 14161207443) (lf 8855234388183685070992) (lf 827491) (lf 3391869)) (node (lf 8043618172539877081226) (lf 106115288719541) (lf 64329148555315) (lf 12214255651)) (node (lf 352291) (lf 1441187618913386528) (lf 3162371) (lf 131956025983066))) (node (node (lf 17043571204103) (lf 1433647) (lf 7852433491) (lf 3162451)) (node (lf 10256632912558071889926) (lf 133603213631667) (lf 16040648871) (lf 9664462864)) (node (lf 8117414157133615939724) (lf 138001394393267) (lf 1126034063570387122) (lf 16912449571)) (node (lf 1876141) (lf 630857) (lf 3522833) (lf 138554706460786))))) (node (node (node (node (lf 548871) (lf 30239724199943) (lf 1630279) (lf 3490073)) (node (lf 25840603750411) (lf 1360112928808026126) (lf 1728663) (lf 3391835)) (node (lf 10671546503) (lf 8929061900174174208146) (lf 130857051930790) (lf 10469212184)) (node (lf 1288047087694594070) (lf 846779546229620890) (lf 68727329415221) (lf 11677491246))) (node (node (lf 10134560903) (lf 7046832169) (lf 14631395466) (lf 3260709)) (node (lf 783713206178758790) (lf 62126769446959) (lf 1126020317460381850) (lf 3211625)) (node (lf 50029859659795) (lf 12685058197) (lf 110016824881924623227781164) (lf 95667980976156)) (node (lf 35736342749213) (lf 68723570810909) (lf 16980599003) (lf 133053121708086))) (node (node (lf 1812062219) (lf 3959808043) (lf 183623811153934) (lf 3359035)) (node (lf 1812127763) (lf 132504104607919) (lf 138553297944780) (lf 3277173)) (node (lf 120409073885339) (lf 101167352135846) (lf 1657386792259289136) (lf 105563719991326)) (node (lf 53330676293657) (lf 139101174472861) (lf 139104664527037) (lf 131954281152576))) (node (node (lf 112709673787531) (lf 11879686315) (lf 14027423888) (lf 3293509)) (node (lf 1220629) (lf 32439284441139) (lf 1908965) (lf 3383707)) (node (lf 51131384569869) (lf 12953526453) (lf 138005152948451) (lf 12886237248)) (node (lf 1466531) (lf 106115490054320) (lf 3293443) (lf 16107044960)))) (node (node (node (lf 1335431) (lf 12282306727) (lf 5436416071) (lf 3293467)) (node (lf 3154239495) (lf 96218744414351) (lf 1794139) (lf 3318163)) (node (lf 10330320810210796666888) (lf 7852171315) (lf 16175145129) (lf 11677319192)) (node (lf 88521357615255) (lf 1126002723126591642) (lf 16443662517) (lf 15369355310))) (node (node (lf 11208351879) (lf 12416524455) (lf 14832738507) (lf 3211559)) (node (lf 97316511015053) (lf 62125695672337) (lf 53332555816989) (lf 3391851)) (node (lf 50031738707987) (lf 1499191) (lf 139104127393965) (lf 10469531676)) (node (lf 53328528793625) (lf 106115557187757) (lf 16846119099) (lf 119859250413626))) (node (node (lf 10403029131) (lf 96218878664843) (lf 6510223437) (lf 3522875)) (node (lf 5570453523) (lf 132503030833297) (lf 193520556802128) (lf 3252619)) (node (lf 120407194820747) (lf 1515577) (lf 1085498367919390896) (lf 10604027934)) (node (lf 106113677910161) (lf 9298023808194401697964) (lf 1139548161054703804) (lf 786499))) (node (node (lf 112710479126669) (lf 12685025453) (lf 63228026183699) (lf 3293511)) (node (lf 12080816274) (lf 92487031301390908245950482) (lf 15638225095) (lf 10939924496)) (node (lf 121508719730843) (lf 33539064422427) (lf 134706483585203) (lf 786467)) (node (lf 1384611) (lf 581699) (lf 3514795) (lf 16108003440)))) (node (node (node (lf 89070240874630) (lf 11745419399) (lf 5436416009) (lf 3408159)) (node (lf 87420906365063) (lf 1071953480082833550) (lf 1558295504352788506) (lf 3490145)) (node (lf 1269787) (lf 7852236853) (lf 199018853187658) (lf 14630469656)) (node (lf 720663361889681550) (lf 35738222026781) (lf 942135) (lf 102266795671606))) (node (node (lf 13356032135) (lf 11879653513) (lf 15906513101) (lf 3408175)) (node (lf 114910844690577) (lf 62126769446929) (lf 68725987057741) (lf 3342701)) (node (lf 87421711769747) (lf 3691405351) (lf 1135037413527748780) (lf 131951865233436)) (node (lf 18143888220177) (lf 139100906021045) (lf 1711436585663037532) (lf 131953878499386))) (node (node (lf 13624270987) (lf 837764100167843978) (lf 5436416017) (lf 3408193)) (node (lf 14161191059) (lf 132504104607889) (lf 1859683) (lf 3187075)) (node (lf 6862900449933387776138) (lf 35737953542169) (lf 7852679267) (lf 138549069316126)) (node (lf 105563922088080) (lf 35738221944865) (lf 1139544861982818492) (lf 14630518874))) (node (node (lf 1171471) (lf 15906349229) (lf 16309182611) (lf 3457359)) (node (lf 17044108140551) (lf 133603213615283) (lf 16040878279) (lf 105562780467216)) (node (lf 6936696433977169445004) (lf 1414162721943142426) (lf 133605898215603) (lf 16107462768)) (node (lf 1482921) (lf 598083) (lf 3293453) (lf 16913309820)))) (node (node (node (lf 4764852231) (lf 3288670247) (lf 614411) (lf 3522847)) (node (lf 96217938911367) (lf 35737416622121) (lf 1126020867820241098) (lf 3195235)) (node (lf 50029725442067) (lf 16443154611) (lf 1941613) (lf 16241279000)) (node (lf 87421510402190) (lf 68723570860061) (lf 2007225) (lf 12214599734))) (node (node (lf 9664798854) (lf 15637749897) (lf 15906480269) (lf 3162419)) (node (lf 7674638256168252850316) (lf 106114751783081) (lf 139103053766861) (lf 3457393)) (node (lf 102814874558611) (lf 101717107957927) (lf 1974385) (lf 10940039198)) (node (lf 53328528777233) (lf 106115557138589) (lf 139105067245805) (lf 119859653066816))) (node (node (lf 7453250302387237781643) (lf 4094042157) (lf 62128917192777) (lf 3522881)) (node (lf 12013756563) (lf 8855301943827497320592) (lf 860261) (lf 3416479)) (node (lf 1286173) (lf 12416639157) (lf 64329148424243) (lf 12215148598)) (node (lf 417827) (lf 1441187618644951072) (lf 3187075) (lf 133055537627226))) (node (node (lf 1140973575) (lf 26941189349391) (lf 5704933397) (lf 3277139)) (node (lf 100615985488019) (lf 133602945163411) (lf 130857454813382) (lf 15369109520)) (node (lf 8117414155484147122316) (lf 102816351084699) (lf 1099011914909499570) (lf 16912769148)) (node (lf 1876149) (lf 696393) (lf 3277077) (lf 1876149))))) (node (node (node (node (lf 9518817198302440800262) (lf 10846928731713944436742) (lf 4899528711) (lf 3522841)) (node (lf 2080497675) (lf 97318524510351) (lf 1630359) (lf 3473755)) (node (lf 12282224791) (lf 1482805) (lf 1908841) (lf 10603446296)) (node (lf 1288047087694594062) (lf 1126003273486450858) (lf 68727329169461) (lf 119858445107246))) (node (node (lf 11208302727) (lf 3825541129) (lf 1679437) (lf 3309861)) (node (lf 1187857) (lf 62125695688721) (lf 1810525) (lf 3309929)) (node (lf 32437673615371) (lf 16443220149) (lf 139104396091597) (lf 100066027552796)) (node (lf 53328528793629) (lf 68723570745373) (lf 16980598971) (lf 138550679928886))) (node (node (lf 2885902347) (lf 3959775243) (lf 183623811121166) (lf 3391803)) (node (lf 3422740499) (lf 132503030849681) (lf 121510666272924) (lf 3342709)) (node (lf 102815008776339) (lf 101167352135830) (lf 132507057660081) (lf 10603749406)) (node (lf 53330676293649) (lf 139100905971869) (lf 139104664395965) (lf 133053792796736))) (node (node (lf 95118293049483) (lf 12684992683) (lf 16107839632) (lf 3342661)) (node (lf 46731190542357) (lf 32439284424723) (lf 1941733) (lf 9663873040)) (node (lf 85837127663781805736280084) (lf 12953526441) (lf 138005152948403) (lf 1335363)) (node (lf 1859747) (lf 106115490054304) (lf 3326211) (lf 16241279072)))) (node (node (node (lf 1204363) (lf 11342766215) (lf 7047028807) (lf 3391773)) (node (lf 3154370575) (lf 792729753094504590) (lf 1558296054712647754) (lf 3375457)) (node (lf 10330428900450345598996) (lf 4094107701) (lf 1908905) (lf 12214255640)) (node (lf 88521357615247) (lf 1548349) (lf 139104664576181) (lf 131953073193006))) (node (node (lf 13355835527) (lf 11342766217) (lf 15906480331) (lf 3244331)) (node (lf 97317584773263) (lf 35737416572945) (lf 68725718605853) (lf 3457387)) (node (lf 50031738707979) (lf 3825655859) (lf 1135039063399366860) (lf 119857237147676)) (node (lf 35736342749201) (lf 106115557187741) (lf 1135045111048782010) (lf 12483035194))) (node (node (lf 11476770955) (lf 102815948431499) (lf 7583965261) (lf 3277117)) (node (lf 10134659219) (lf 106114751733905) (lf 193520556802080) (lf 3309943)) (node (lf 120409073901723) (lf 35737953558581) (lf 1085498367650955440) (lf 15369224222)) (node (lf 106113677893777) (lf 9298010295745849426076) (lf 1139548161054572732) (lf 16107044931))) (node (node (lf 112711552868493) (lf 11879686285) (lf 12470512450370236071954) (lf 3342663)) (node (lf 12080873621) (lf 102816619602099) (lf 15638225063) (lf 95667175669776)) (node (lf 103914654638229) (lf 1414163272303001642) (lf 138005018599635) (lf 1335392)) (node (lf 1417379) (lf 614467) (lf 3547567) (lf 16241279077)))) (node (node (node (lf 1105927) (lf 12282290311) (lf 7047028745) (lf 3440927)) (node (lf 96216999387271) (lf 1071952929991475342) (lf 138003542139091) (lf 3514795)) (node (lf 32437673631771) (lf 12416622771) (lf 199018853187626) (lf 786456)) (node (lf 87971601793174) (lf 68723839311931) (lf 25099649078) (lf 105565330604086))) (node (node (lf 7305658333200028598407) (lf 15637815465) (lf 14027432077) (lf 3457327)) (node (lf 6493974569610265067656) (lf 106114751783085) (lf 53332555702301) (lf 3285391)) (node (lf 87421711769739) (lf 3691405335) (lf 1974511) (lf 133051376877596)) (node (lf 35736342732825) (lf 103916399599773) (lf 1711436585663037500) (lf 133053390143546))) (node (node (lf 11476885643) (lf 1417261) (lf 7584096337) (lf 3440961)) (node (lf 10403111059) (lf 7084346957107568115856) (lf 13060808269526108487714) (lf 3219847)) (node (lf 8043492070650799079562) (lf 35737953443865) (lf 7852679251) (lf 11677319203)) (node (lf 105563922071696) (lf 1441187618913452080) (lf 2056431) (lf 14630559834))) (node (node (lf 17043571204107) (lf 15906218125) (lf 133605361344659) (lf 3490127)) (node (lf 30238650343447) (lf 133602810945683) (lf 16040878247) (lf 9664225296)) (node (lf 8117288054694580748428) (lf 103916399648939) (lf 1126034063570518226) (lf 16241279011)) (node (lf 1876137) (lf 630851) (lf 3457297) (lf 133057014022256)))) (node (node (node (lf 2617434119) (lf 3825541159) (lf 120410282221707) (lf 3178789)) (node (lf 6420178585566483398790) (lf 26941189333009) (lf 990912328639266970) (lf 3309923)) (node (lf 50029725442059) (lf 12685090997) (lf 8389533805) (lf 16912449560)) (node (lf 1318945) (lf 68723839311925) (lf 1908921) (lf 12214640694))) (node (node (lf 11275411590) (lf 8560118009301034123400) (lf 8707854109071898132620) (lf 3326259)) (node (lf 7674638256168252833928) (lf 97318524493969) (lf 121510733389981) (lf 3482023)) (node (lf 120407060603027) (lf 101717107957911) (lf 1657386792527921232) (lf 95668115193886)) (node (lf 53330676293661) (lf 139101174472885) (lf 139105067245757) (lf 12885688384))) (node (node (lf 9887797121271134789642) (lf 7315267629) (lf 62128917192721) (lf 3547567)) (node (lf 14161240211) (lf 8855301943827497287824) (lf 893029) (lf 3473789)) (node (lf 33537051025429) (lf 106115288719529) (lf 7718330451) (lf 12482723875)) (node (lf 811043) (lf 106115557171377) (lf 3195139) (lf 138553095848026))) (node (node (lf 25840603766799) (lf 1360113478899417126) (lf 6241820693) (lf 3293523)) (node (lf 10671546515) (lf 133603213598867) (lf 130857454813350) (lf 131951059927056)) (node (lf 8117414157133615890572) (lf 138001260109995) (lf 1126033512673722546) (lf 100067235512366)) (node (lf 1026919682631073954) (lf 11953940565911115726914) (lf 3211543) (lf 1026919682631073954))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1ff637d82a70f11 0x1ffe15382b50f05 0x1ffc37782a50de9 0x200622b84428fff) (w 0x194c309c6e50c25 0x194a402c1851007 0x200c1ed48078dca 0x202e09581849013)) (q (w 0xf7432ec5ef0cb9 0xf742f6865a901b 0x4ac3d7480f8c36 0x204e37286329023) (w 0x1a3a40ac1b309a5 0x20660c488178c26 0x1a3c322c6e50c89 0x1d4422f86ea9037))) (q (q (w 0x207e0e384d2903b 0xd1a410c8070c65 0x10ac2014823869a 0x209e37286b8904b) (w 0x17e230ec5ef0c39 0x9041c545f98d2e 0x20ae40986b89053 0x1cd2416c2a507b9)) (q (w 0x1862417c7db095a 0x1cd2418c6370d7e 0x70c2694833872a 0x4ac0c3483588be) (w 0xa0241cc1b3106f 0x1cfc3a1883b848a 0x6cc0d786fa907b 0x79417f8014907f)))) (q (q (q (w 0x187c36a863c9083 0x67231ec1eb05da 0xe5c1eb4843820e 0x153c21a854a908b) (w 0x9c01f48478bae 0x21264188186804f 0x212e0d680f70311 0x194a426c3170601)) (q (w 0x18dc141484f8c8a 0x62430c88518bd6 0x215610984fe90a7 0x62242bc58b0af5) (w 0x1a4242cc3db1006 0x5242dc6db0dba 0x21763bf875d0136 0x196c42fc6970d29))) (q (q (w 0xf6c431c4d110c3 0x19d635f867490cb 0x18e433bc6970ced 0x21a640b84d090cf) (w 0x21ae36d86dd0ca9 0x21b62f6869509a1 0x1a3c437c6e50d05 0x21ce1e2817e90e3)) (q (w 0x191a43ac5ed0c95 0x21e630a88778dba 0x5243ac8750d11 0x21bc36c476b8ed6) (w 0x21f63be801490f7 0x523b2c7650029 0x1d8400a476f8ede 0xfac13683ce8ec3))))) (q (q (q (q (w 0x9c41f4487f87ce 0x220e10982909103 0x18da442c86107b5 0x214432c46378bd6) (w 0x17c4319828290a3 0x1dc63b880148c67 0x1b9432048878806 0x139c27485ca8c83)) (q (w 0x1d763ae80149113 0xa4a31dc5ef0c75 0xadc1f4488b849a 0xd2a447c3c3111b) (w 0x14ec2ec48918426 0x225625e84029127 0x186a44bc6dd0db5 0xadc0ff45ed8bda))) (q (q (w 0x226633083fe8c37 0x226e27384e90b99 0x1df63fa877d03fd 0x17a60f585e90c51) (w 0xcf400a8051052d 0x92c1c5838701ba 0x227604d81988c53 0xe1a30dc2bd0c35)) (q (w 0x227e1d683e504ca 0x138c450c4e90af1 0x22961d883889147 0x1a3a453c0530719) (w 0x22ae14188a99026 0x22b60f081e50695 0x53c0a581470ed5 0x22c62938548915f)))) (q (q (q (w 0x52c459c09b0339 0x22de2c58578916b 0xf6a45cc5a50bb1 0x5240cb48bb90a2) (w 0x22fe3728670917b 0x230e22388c18d1e 0x1fe2462c6dd0d09 0xb143fc48c78a16)) (q (w 0x19d430c48c98f26 0x233616583e89197 0x233e0f081e50689 0x84c30d83190689) (w 0x14ec281461b919e 0x84c14b48cf8426 0xe5c1ca873891a3 0x1cdc1ca87b691a7))) (q (q (w 0x1c941d1879291ab 0x2366407818891af 0x5246dc7590029 0x13a42bb48ad915a) (w 0x94414948dd89c6 0x130c1e4817c91bf 0xeac177838691c3 0x139427485a091c7)) (q (w 0x239e2f586bc91cb 0x1cc43f484af0fa9 0x1b9637286aa91d3 0x23ae1ce824506e5) (w 0xf72476c2a307b9 0x201c35548ef90a2 0x1294216842291e3 0x1b9436c48f38942)))))) (q (q (q (q (q (w 0x23de09a819691eb 0x23e608280ff0029 0xe2247dc4e70a69 0xdc247ec317063e) (w 0x176a47fc3d9109e 0x1c30f89018daa 0x914142490383d6 0xa0441083da920b)) (q (w 0x17742ed8006920f 0x177635585188bb7 0x1772355c8970d75 0x5243b745dd8be2) (w 0x242613282548be3 0x191c485c6dd0c69 0x243642783728c8f 0x1282487c3530f29))) (q (q (w 0x17bc3264911829e 0x193628e85ba8bdf 0x16d2489c6450db1 0x209c33849158972) (w 0x1af42f586588ce3 0x1af61a987168bd7 0x65a413c8950939 0x544250491781b6)) (q (w 0x246e35f86ae9233 0xc9c2e5491d8c92 0x9b4149491f8ba2 0x91428c492184ce) (w 0x146448e83729247 0x249636e86ac923b 0x249e1c7851d0ba1 0xa02494c5ef06dd)))) (q (q (q (w 0x242c356482b9056 0x198436a867a8d5b 0x242e1d885ce8cf7 0x1bfa495c2990a85) (w 0x9ec152878f0546 0x24be28f85ba925b 0x24c62d484710949 0x1caa499c51f0a85)) (q (w 0xd42454935873a 0x10cc20149378062 0x24ee0a4819c9273 0xd2a49ec26d0795) (w 0x9143d4493f85c6 0xb7c0f982dc9283 0xb7e13a888085bb 0xfa2385c70b0029))) (q (q (w 0x2e2440c3eb063e 0x24405e82cf007e 0x1c48086609287 0xc641f3466187fe) (w 0x240a426c84d0602 0x52173c2e505ce 0x2440cc41ed83da 0x25161e0817e9203)) (q (w 0xe324a3c2fb0695 0xe2a4a4c5d705f6 0x25362eb894b875a 0x253e1f5826d07cd) (w 0x133a4a8c38f0ba1 0x117c2694953910a 0x255e34b86c092ab 0x2566219843b0175))))) (q (q (q (q (w 0x133a4adc2c30525 0x257e0c2895d902e 0x258624e8115094e 0x258e252842d0941) (w 0x25962d582fb0afd 0x61a4b3c6dd0c29 0xe5c0d7837110f2 0x127402c842292d3)) (q (w 0xe8c1ec496b8942 0x14d621c853492db 0x13324b7c2d10a95 0x25c622b84451182) (w 0xfa4b9c51f0a29 0x153a4bac2390052 0x259c34249778a16 0x106c08c84928d0b))) (q (q (w 0x1524138853492cf 0x1afc34349798a9e 0x1abe28d848f0d5e 0x25ee2a5852b0805) (w 0x61c4bec81709a5 0x2606040845912ff 0x17624c1c1170309 0x168c2e549858b56)) (q (w 0x2f4011803e930f 0x12ac2494023817e 0x262e43884ce9313 0x15e234ac9570d29) (w 0x4ec0cc495785f6 0x263e0d6870c931b 0x134c4c8c8c10885 0x26561c7838a9327)))) (q (q (q (w 0x14fa4bec97d0309 0x115c3c7499788ae 0x266e1e283e69333 0xffa4cec98f0e7d) (w 0x71438646678cce 0x268643585ba933f 0x6124d1c85b0b69 0x19744b64817902e)) (q (w 0xdc24d2c4cf0d32 0x1a5426649a7873a 0x1b6c2dd49a98a7e 0x19c429f46db8dba) (w 0xf924d5c4571002 0xcc1a449ad85a2 0x115c2a14033806a 0x26c643884d0935f))) (q (q (w 0xd1a4d9c2330691 0x83427f40db81b6 0x16d24dbc50f136b 0xd224dcc53f0d56) (w 0x261a4ddc78306c2 0x23e44ce49bd8b16 0x16741a347598eb2 0x2676095837491f3)) (q (w 0x124a4dfc1c70ddd 0x19941ff49c18256 0x230646084d08ccb 0x6c404089c3888a) (w 0x19ec1ff49c588b2 0x230e46184d28cf7 0x1292344c6970d11 0x201c34149c782a6))))))) (q (q (q (q (q (q (w 0x172c3c9468387b2 0x1522403c4a70956 0x1440cd49c98a16 0x2040c349cb832e) (w 0x273e1a983dc939b 0xc12013c22f004d 0x78410c422f83ca 0xc1627485928433)) (q (w 0xc0a26cc1e709b1 0x78c12a430383ca 0x94e0f1825284ab 0x14ca180c1e50601) (w 0x139c297453389ce 0x14c627385308a5f 0x10222c9c1e31211 0x1374284440987da))) (q (q (w 0x162627085888a13 0x1492176c1dd05d9 0xfc4237452589be 0x9260ed824888df) (w 0x135a103c1d9040d 0x1c447044d783be 0x21360f2884c91c3 0x186a31ec1dd0c79)) (q (w 0x7bc31443df87be 0x17962f280068c37 0x1a2f3c5e7000d 0x178400345df8bbe) (w 0x1e2f180068bc3 0x7aa2f1c61f03d5 0x188c0f5461f8c42 0x188e31281ea8c43)))) (q (q (q (w 0xffa0f5c62703d5 0x1b2c2cb43ff8cc6 0x189e36785968c4b 0x165a314c6d10b2d) (w 0x1b7430745978d92 0x180e36986028c1f 0x18122fbc6bf0bed 0x197c2fd46058d2e)) (q (w 0x181e32f86068bf7 0x1a6a308c65f0c21 0x1b54334465f8daa 0x18ae36a862a8cc7) (w 0x1a722cbc6d50b2d 0x1b5c2ef46698dae 0x187e36b861e8bbf 0x17821ffc6d707fd))) (q (q (w 0x1b3431045e18d9a 0x1e35b80068c43 0x17d2311c6b70c45 0x1a3430645f58d1a) (w 0x19b6346866c8c1b 0x179233fc68d0cfd 0x1a3433245e58d1a 0x18fe328863e8ccb)) (q (w 0x522f3c6510bcd 0x7c400a41e183c2 0x79e0f3801483e3 0x520f1c1e30029) (w 0x7bc00a41e583ca 0x19463b3801483df 0x52346c73d0029 0x1dd400a46978ef2))))) (q (q (q (q (w 0x1a7639180148d37 0x7fa00ac6ed0029 0x440ff400d801a 0x4e00981fe8023) (w 0x7fe26d83f309ad 0x260226bc4e309b1 0xc6c07644d98362 0x1afe46286728d6f)) (q (w 0x1762364c121134d 0x340f246cb8b46 0xe541ec46cd8022 0x1b4602b82528d9f) (w 0xe341c4826704a5 0x1b5600780df0da7 0x150a36bc36d0a31 0xe5c36ec3db0bd6))) (q (q (w 0x1c8e46581868ddb 0x4540cc473d8892 0x1dd6249876780ea 0x1e3c3bcc5370bb1) (w 0x153c13888fa9213 0x1a1424a49818a92 0x173c13a8532934f 0x274e1d085e893a3)) (q (w 0x4842dd887b0925 0x5da4eac39d095e 0x275e09b81990096 0xf6a4ecc3c107d1) (w 0x259a4edc3970bd6 0x26841ed49dd895e 0x277e26a857e9343 0x5ec067832501d9)))) (q (q (q (w 0x94a067c19702ee 0x3446d49e180a6 0x1b424f1c0110026 0x27961c483870a5a) (w 0x1c8c22249e78ba2 0x5624f4c0810e47 0x116c39149eb8016 0x11a44ef49ed8102)) (q (w 0x18744e649df85c6 0x3f41a349ef8d16 0x142c4bc49f185fa 0x208e171882293e7) (w 0x153c28e82991341 0x17424d0c50b0a92 0x14dc2a449f58762 0x27e6205848a93ef))) (q (q (w 0xa644fdc38f07d1 0x27fe202844293fb 0x28060c2880307b1 0x173a495c51d1255) (w 0x147429f4a038776 0xb40f04a058b96 0x282604a819a940f 0xfac1f3826d05b5)) (q (w 0x5340a488da9417 0x283e44b85b6941b 0x284616583ad07d1 0x172a509c51f0a7d) (w 0x45425149d193a2 0x106424e4a158832 0xf742f58544942f 0x46425784909433)))))) (q (q (q (q (q (w 0x287614c83e89437 0x5fc0bd80d101d9 0x287e017848a81a3 0xa6423089bf07b5) (w 0x207a4dfc54b0a92 0x118432d86ef10be 0x278a40fc549137e 0x112c40f49bf8f1a)) (q (w 0x1e0c4df850d0a92 0x163c1c783c50792 0x14dc29388070ba2 0x201e2568725094e) (w 0x11ba40fc1bf12a5 0x74204467b8cf6 0x115c222880113c7 0x288e10084fe9443))) (q (q (w 0x1332512c08b0cc1 0x179c3374a2790be 0x28842368045003a 0x123c2498801088a) (w 0x130c2014a2188ae 0x28ae32e86789453 0x264a35ac5e90d69 0x7141ec4a2d8836)) (q (w 0x28c628f85b4945f 0x13f2519c2d507d1 0x278c2214a3589ae 0xb542a749e3888a) (w 0x11bc1fe89e2946f 0x1c2ef867d0cd6 0x11400e89e38196 0x110c2228493091e)))) (q (q (q (w 0x133434788bf10de 0x28ee0e783e89473 0x11cc51ec14311b5 0xfaa51fc49d0946) (w 0x134a520c1cf05aa 0x4244fc4a43931e 0x291e2f486a8948b 0x29262dc885b099d)) (q (w 0x26fa525c5a90ef1 0x10642224a4d863a 0xe341dc8252949f 0x25264a4898494a3) (w 0x207a529c3b10715 0xc641814a55872a 0x61252bc38d0716 0x5041c54a5990d2))) (q (q (w 0x297606e834694b7 0x1b4236ac0e10da9 0xd1252fc38904ca 0x17a43634a6185f6) (w 0x299625f840294c7 0xd34533c5810b41 0x197444b83d90b72 0x112c26886990d22)) (q (w 0x28324d0c50b1342 0x1bba534c499148a 0x1d6438680910386 0x67c39f81970332) (w 0x111433885428eb3 0x72403a87ff14d7 0x65c0ce84190396 0xf92536c13b0946))))) (q (q (q (q (w 0x235c3c18a6f86c2 0x150c2dd8299071e 0x1a4c34888e7112e 0x29b439284b909a2) (w 0x147c2ca877f020e 0x1e4c3bc878f08ae 0x127a536c73f0f0e 0x26042178a718906)) (q (w 0x175c28584fd0a92 0x1545384a7389ae 0x65c0ce80b10146 0x29cc2ca877f020e) (w 0x13fc27e8035141a 0x175c26b87910a16 0x1e0c3ff86ec8163 0x16ea376c1cb0392))) (q (q (w 0x12e41ce84d110b6 0x4ec376819690b7 0x1dfc083885b0e4a 0x1e3c22b851f0b2a) (w 0x1e4c3c487910162 0x1e4453685ad0f02 0x2c639f87890f0e 0x267c506802d1375)) (q (w 0x1dfc08381970336 0x2c40cf873f0b2a 0x2c63c487870f22 0x2422376c0350431) (w 0x26ee2d2899f88ae 0x1bb627f86ed09f9 0xd2c1a48317045d 0x29c6081821714db)))) (q (q (q (w 0x111433a869309a5 0x67420c807514eb 0x5245384a778946 0x29dc506c14f141a) (w 0x1e442ca877f020e 0x1e1c4dd87870b4a 0x41c50681969377 0x1cfc3c885950efe)) (q (w 0x1e2405889bb033e 0x27ca058c7870e7e 0x28363c789bb8a6e 0x29de3c6844b08ae) (w 0x92442d8a650e49 0x25cc28b862f083a 0x9742c285550c42 0x150c2da85bb044a))) (q (q (w 0x1e2c3c6851f0a7e 0x239c34786e50eae 0x134434888970d26 0x24e44f9441d894e) (w 0x29a43ac46218a6e 0x1dfc310878f083a 0x1cfc3c68a770b2a 0xd341ee46218f26)) (q (w 0x2c444a86208c5f 0x1e1c3c487910f1a 0x188632e862e8163 0xf62317c0871449) (w 0x4fc2504759872e 0x107c46d847313e7 0x4fc51e48db947e 0x12e45398725144b)))))))) (q (q (q (q (q (q (q (w 0x1e4c26984cf0896 0x28fe1cb83da947b 0xb2c2d08a4d068d 0x197451f878306c2) (w 0x1e0414c8a3d0d32 0x26dc3bc85ad108e 0x1c340d685950efe 0x13f4201840b090e)) (q (w 0x1e443c685370a16 0x264a51ec4d70f26 0x285e2028483142e 0x16043c183610b41) (w 0x12e42dd85b511ae 0x140410b88db0e4a 0x14fc2018507142e 0x165447388970efe))) (q (q (w 0x1e3426986930d22 0x127a46bc4570f26 0x102c4c98419144a 0x1c9427e84050906) (w 0x1e0429f885b0a0e 0x1a4c2eb85ad11ce 0x147c4c784d311ae 0x1e4451e878f08ae)) (q (w 0x1e243c3879309ae 0xbac48148d78162 0x61c1b883090116 0x197430e85ef07b2) (w 0x149c412854885d7 0x13f42418403093a 0x263e2d285370a16 0x2812512c4571485)))) (q (q (q (w 0x1682502c5070b32 0xbaa51ec59106ba 0xdcc1ed82b1048e 0xee43c18781022e) (w 0x14b42e8838f0786 0x1c9451e89bf04ae 0x140410b820d11b6 0x1c340d68a17140a)) (q (w 0x239c2ca877f0806 0x1a64349865d0bde 0x263c3c78457144a 0x1d5c3c2878b0f1a) (w 0x1e1c3c888d70b4a 0xbae26b80b10f12 0x1c340d6841d1419 0x1e3449c879314ee))) (q (q (w 0x1e3417588950f22 0x2c605887890f0e 0xbae2c883b50b9d 0xe1c1c580dd0605) (w 0x235e28384fc883b 0x40446dc2f90695 0x28161938304931f 0x1512506c3c90ba1)) (q (w 0x1b944b949db93b6 0x14fc4dc86b90aaa 0x142c3c784570a3e 0x12ac20d87910a0e) (w 0x112c43649b98162 0xf1c1e489be90db 0x1cfc0958248944b 0x13f422589fe9487))))) (q (q (q (q (w 0x3a24ffc5370a92 0x60c088810d061e 0x3c4083873f0232 0x122c279834881d3) (w 0x226420880e88307 0x176c24585b90bfa 0x155c235846d000e 0x101400e804508d2)) (q (w 0x110c2228989091e 0x181c45f886f112e 0x133434c868f0d22 0x12ac3ab87850f16) (w 0xd1a074c5950efe 0x13f43c0848705de 0x135c4a9839706ba 0xb3414c82d3137e))) (q (q (w 0x28dc3c181c50a9e 0x1e3c377870d0a6e 0x11ae225845708b2 0x254a074c0e90f21) (w 0x106c07445fd872e 0x12ac2ca877f08d6 0x100c213870d1372 0x3a6058878d0f22)) (q (w 0x146c31881071485 0x11b42af85e50916 0x101400e804508d2 0x1b942218493091e) (w 0x148434788bf10de 0x1e144b889a9099a 0x115c2ca877f0eae 0x1bbc0cf80b888d7)))) (q (q (q (w 0x111441a84d300ea 0x141445f885f004e 0x14fc20286b90d82 0x10f421a85d71356) (w 0x28942ea85cf0a3a 0x11ac25384ad0e4a 0x143c3c7845709ae 0x2c428385990a16)) (q (w 0x100c3c480e90f26 0x14863c8870d0f1a 0x21bc221840f1441 0x1334235868f117e) (w 0x3b2235c7570f0a 0x5ec0bf873f026a 0x264c038819f035a 0x26dc20289bf144a))) (q (q (w 0x1e0651e870d09fa 0x71428084051325 0xf145128783041a 0x22662438348906b) (w 0x26fc10689ab8a02 0x17442e7852d0b3a 0x1c943c085d7106a 0x1e3420184a7095a)) (q (w 0x27fa3c0ca3d0e1a 0x1a3c3c788bf0a4e 0x1dfc3c084cd08d6 0x11ae3c684030b2a) (w 0x115c3c785371161 0x148426b846b0896 0x1e2407487930162 0x3a63c687910806)))))) (q (q (q (q (q (w 0x3a2235c8710925 0x65a058c0b10836 0x23e42bc40e9822a 0x1e0623b857e8a43) (w 0x1e1451c850b1331 0x147c4d448358eae 0x12141a348b188ae 0x22c4285878e91f3)) (q (w 0x16824ccc4ab0a0e 0x133c2c686990c42 0xb3416981c5137e 0x28dc2a787830532) (w 0x11643c786ef0a6e 0x1e1451c844b08ae 0x188605885530eae 0x1542341c3970d05))) (q (q (w 0x1c32295c52b059a 0x2664255841b0c42 0x1bbe1cb89a08aa3 0x15463c485510f25) (w 0x12b42e78a250e49 0x20d641a850f094e 0xf644ccc86109a5 0xf1422b8783038a)) (q (w 0x173c392878f071e 0xd3425384ad100e 0x1c3441a85a10c42 0x106c2a9878d0806) (w 0x188605885a30b16 0x15423c7c2750b9d 0x13422a8c7890c42 0xff428446218d2a)))) (q (q (q (w 0x187c36286a50b12 0xc5412e86c58c46 0x150c2da85bb044a 0x1a4c34888e7112e) (w 0x115c28f88b1099a 0x3dc0c248078aa6 0x10e4217849c906b 0x1e2c40389089163)) (q (w 0x1d5e05885a90eae 0x1e4c3c5c4bd1379 0x11c420188b10eae 0x1e2405885a90f1a) (w 0x122a3abc5510f0e 0x45450b897d01e2 0x1cfc0d6899f0942 0x11c4250870d0276))) (q (q (w 0x714269470d8b52 0x12e43868724900f 0x1e1c3c480b10f26 0x1c363ab84a70aa2) (w 0x16a423888b10805 0x1e2642f84d28e4b 0x129c38687251379 0x15443c3878d0eae)) (q (w 0x3b40be40b18162 0x1c3617d83888aa3 0x15ea3abc4571425 0x1e2a3c6c58d05ea) (w 0x26f2392c4030e4a 0xf923c5c4030a4e 0x19e42234793875a 0x267e0e481989213))))) (q (q (q (q (w 0xe224dcc4d70a09 0x1a542a149ff81b2 0x288653284a2942f 0x17a2512c4690915) (w 0x86251cc2ab0562 0xa642a04a43805a 0x29362d083e50a0e 0xf9a534c1cf07cd)) (q (w 0x10b42014a7386c2 0x298e531858894ef 0x29e623b81510949 0x1a6253dc42f0a91) (w 0xc64180480d901a 0x29ee53d898094fb 0x25ba53fc1cb07d1 0x1a54269496f8a1a))) (q (q (w 0x11dc4f94a818a7e 0x91c48149f38b52 0x2a1611582189507 0x2a1e28783630b41) (w 0x2554544c6950a89 0x21041c44a8b88be 0x2a3e07e8196951b 0x176243ac87506e5)) (q (w 0x169c2ec4a918b52 0x2a5617183449527 0x152254bc58f0b9d 0x13f254cc4030872) (w 0x16642a44a9b8a16 0x173254ec5270b96 0xa641f24a9f84e2 0x2a8e02580729543)))) (q (q (q (w 0x2552552c3050b41 0x134a50bc45f142e 0x90428b4a899512 0x2aa62838544954f) (w 0x672555c2150529 0x12ac2fe4aad820a 0x2abe128838a8bfb 0x2692558c1350eb9)) (q (w 0x12e44a949a58972 0x15c0f14ab38746 0x12ac4318a3e956b 0x2ac609b8ab0956f) (w 0xa0255cc5eb1265 0x49c2f34abb9042 0xc442dc4abd8246 0x178a55fc39f07b2))) (q (q (w 0x28fa560c29b053a 0x1792561c397121a 0x1de2562c1250252 0x12b452a4ac78b56) (w 0xe441aa83d89593 0xa6c14e81ea9597 0xe2c18c838c959b 0x4c008875c959f)) (q (w 0xa245424ad18f42 0x345684a85805a 0x235e26a88d695a3 0xa52569c3bb0715) (w 0xb1c1494ad5812e 0x4ac23584cc95af 0x2b66276854888d7 0x164e14a8593052d))))))) (q (q (q (q (q (q (w 0x15f248cc5ad1231 0x82c27f42f785ee 0x2b76438848e95b7 0x51c3ae4adf899e) (w 0x1e845684ae18296 0x276616489d895a3 0x5e2571c2ff0711 0xef41f34ae5827a)) (q (w 0xf041de8ad095cf 0x3ae0758ae495d3 0x8f605f823d0045 0x1e063ae88410f01) (w 0x2b9617a858d0af1 0xa42575c1cd07d5 0xeac5684aed8416 0x3741c34aef875a))) (q (q (w 0xa9c1404af18716 0x2bd608c818695e7 0x209a020c2390081 0x244c49748278b4a) (w 0x1282489c39d11d6 0x15fa57bc5a5112a 0x14742a14af98b52 0x36401581e495f7)) (q (w 0x271e2d689c695fb 0x20ae49982451055 0xf6a49dc0ff1275 0x4143b7490d921a) (w 0x2c0606c81e495ff 0x15fc2bb831d0601 0x2c161f181d69607 0x2c1e14b80570b25)))) (q (q (q (w 0x15fa45ec0ff1179 0xc742bf4b0988e2 0x240a585c4710aee 0xc042bf425b84b6) (w 0x295a586c4711616 0x2ae451f4b0f84a2 0x84c1a44ab9856a 0x78c0f082969623)) (q (w 0x41407f876a9627 0x14141188218962b 0x71438a4b1789fa 0x1af635e879c9633) (w 0x1eba2f8c14d0be1 0xc0a58dc5ad048a 0x16b41c5838d0756 0x191e323836e963b))) (q (q (w 0x1c2a58fc0ff032d 0x5340cc4b2181fe 0x2c96260817a9647 0x122a586c5a91619) (w 0x18844994b2788f2 0x173421c84c69653 0x15e41bc8b2b8b9e 0x2cbe15386f2965b)) (q (w 0x9fa598c2a5139d 0x136c48148219042 0xe7439a4b3387e6 0x171e2e38a04966b) (w 0x2816016802f0a09 0x128a59bc5ad0715 0x2ce62d2813b0982 0x2a52528ca510711))))) (q (q (q (q (w 0x17bc13f836f0402 0x40c5804a958c76 0x13fa59dc349068a 0xe641b74b3d8a16) (w 0x80449f42e585ca 0x2cfe09b8198927f 0x2d062d3858b12ad 0x2d0e041808f0dd5)) (q (w 0x2a025a2c45b0a89 0x115c53a4a8188ae 0x2d261d18730968f 0x1efc3a281b10de9) (w 0x1d4408b87349697 0x12e42674b4d8f6a 0x2d4607b88d8969f 0x11125a9c2330b41))) (q (q (w 0x23c3a24b5588ae 0x9242f2863096af 0x1c0416187c68493 0x27d62d389f48c63) (w 0x1fc4008800d0d2d 0xaf415b800c96b3 0xaf415b86cc96b7 0x44006876096bb)) (q (w 0x16b41c64b5f8f66 0x1afc2224b61829e 0x78414846bf8926 0x2d8e008800d03c6) (w 0xa4c1488051140d 0x2d7e0098b5e940f 0xe2c1c285ab0605 0x2d9e5788a0696cb)))) (q (q (q (w 0xe2a5b1c01316c5 0x126423c4b6796ce 0x34008868c8933 0x19c42224b698e9e) (w 0x2da25b5c41b1266 0x1d925b4c74f0026 0x1f0c00680110026 0x14e415d8a0696db)) (q (w 0x2dbe04e8764940f 0x23ea5b8c5390521 0x23ee2a5854f086a 0x2dce04d809d03e1) (w 0x1d925b7c09b16dd 0x12925bac1470296 0x106c4e14b7781c2 0xe1a5bdc45916f3))) (q (q (w 0x8b41484b7d863e 0xee420e4b7f8466 0x2e0e2d684a29703 0x2df2527c8bf149d) (w 0x8b41474b7d862e 0x12b439c4b858466 0x51c3b74b878956 0x15125c4c7af0296)) (q (w 0x10401b46218c42 0x10645f8444806f 0x2e2e2f486a103fd 0x11125c6c41b0885) (w 0x4d458f4b8f8836 0x2c7e0a38b1e9723 0x27404c809b0029 0x2e5623c89369727)))))) (q (q (q (q (q (w 0x2e5e082809d0339 0x78c5ccc47311e5 0x9440a785ad172e 0x2e7608388ac9737) (w 0x325cfc2110695 0x134a5d0c36506ce 0x2544564ba388b2 0x29125d2c1070122)) (q (w 0x52c0a788ad08f2 0x2cde0a78b36974f 0x6725d4c02f0339 0x2eb65808bab8146) (w 0x2b8a5d4c1051751 0x12e43ef4ae38b56 0xe2a5d7cb870e5e 0x2ec60a5819900a6))) (q (q (w 0xe12593c5ab164d 0x2bf41c44bb3862e 0x162c2e64afd8332 0x2bf65d88afc976b) (w 0xf9a5d8c0830de1 0xe0c14b4bb78756 0x10e429943838bb2 0x3c48b88f29773)) (q (w 0x23a65d788e8922f 0x173a5ddc36707d5 0x2aaa5dcc5cd1772 0x135c27f4aab940a) (w 0xa525dfc5ab177b 0x2da25e0c02b0062 0x131a5e1c2c10576 0x2f165148433112a)))) (q (q (q (w 0x9525e3c45709a1 0x7cc5bf829500a6 0x2da25e4c233045a 0xf925e5c2cd05a6) (w 0x8ac5b44bcd8762 0x2f3e2a4854f0a52 0x152a5e2cbc50ba1 0x2f4e2858bd18a6e)) (q (w 0x1d3c5e28bd584da 0x14dc2a64bd78a52 0x2f665eb852904da 0x1d140dd8b4316f5) (w 0xaec16586eb0e7e 0x1c8429b854d1796 0x2254514874b0e92 0x2f5c5ec85d1094e))) (q (q (w 0x6ee29481f90e9e 0x1d0239fc05902a9 0x2f5e3a98b7b8b2a 0x8cc5ecc5370a9d) (w 0x2f6e3a789390a22 0x2f6c2d085c313ed 0x170e288874f1272 0x100a4fbc1c50e0d)) (q (w 0x1d3c2e58bdb8a4e 0x2f7e18f85a097bb 0x1d3c5ed4be18b22 0x15242eb85cc97c7) (w 0x24e42c88be117c6 0x170c5b44be18e9e 0x2d4a2e1c50b17c2 0x175c2a4854f0b7a))))) (q (q (q (q (w 0x2f3c27f45bd97ba 0x16f42c584d70a6e 0x151c4de8bbc8b7b 0x16822a3c5bd0456) (w 0x2f6c2a545bd86ce 0x2da429b874f0a8e 0x17522a3c5c30a16 0x2f6c5a9c59117be)) (q (w 0x1d3c28585c30a8e 0x170e20d87488a8f 0x12825dec41b0925 0x173a5e7c1450b5a) (w 0x91428b43c7878e 0x2f76255874897b7 0x2f7e39081b90e0d 0x17425f0c50f09fd))) (q (q (w 0xd843c94be3894e 0x28a41e485d497cb 0x22de2d188b697cf 0xfaa5f4c3610689) (w 0x3841174beb86be 0x23422b6c31d0ada 0x440f048d18a76 0xadc1e183e497db)) (q (w 0x2fc6029829097df 0xd241a280d9045d 0xf041de8b6897e7 0x2fc65f8829497eb) (w 0x2fde1b3836516d1 0x22b25fcc0ff1625 0x41c421814b028e 0x2ff628888fa97f7)))) (q (q (q (w 0x2ed241ac1a11069 0x26c46f4bb58b46 0xe2c1288b0097ff 0x141034c018712) (w 0x1a8c352862b07fe 0x1626e82210a12 0x20fc37581c70e95 0xb441658ad08d4b)) (q (w 0x300e22b87a2907f 0x301616482cf15a1 0x39417185810655 0x225c0b383710b72) (w 0xcae1ce860f10ee 0x2c92307c45709a5 0x6fc4324b258276 0xf2c2e84865872a))) (q (q (w 0x1262603c43d00da 0x139c29a449981be 0xbae2d382ea8a6b 0x2d2a4e4c5371391) (w 0x14dc4b746a58d4a 0x2c262d48b0892df 0x14aa53cc5a914f1 0xecc075452b88c2)) (q (w 0x1b3600986cc81d7 0x2bb2572c5ab15c9 0x175c5df4aed8a76 0x2e7e0848b9e9697) (w 0x19ea599c1df1665 0x2c538467b87e2 0x9260ed824894e3 0x2f9a559c1bf1565))))))))) (q (q (q (q (q (q (q (q (w 0x52448b4bbf83f6 0x2f9e0f98bfc922f 0x25ea4a1c0091285 0x16ac3c0497b83f6) (w 0x302629c85d88f03 0x2cb2037c06f180d 0x14dc4d04b2d8b4e 0x2c2e2d48b0a9343)) (q (w 0x2c9a529c5a714a5 0x3c5874b278b5a 0x250e0e68942961f 0x2d7a037c43b00dd) (w 0xac50f4b5f8f66 0x301e1088a6c943f 0x27aa605c0f70e21 0x217c26749eb8012))) (q (q (w 0xd6c1df83e4981b 0x304622c8702981f 0xa445f8826b04a9 0x304e1ad83e484ab) (w 0x128a60ac41b13a9 0x139c2a54c178b4a 0xac1a44c1989ca 0x307644b892e9837)) (q (w 0x4d45474c1f8d22 0x3f417e834a9843 0x7ba612cb6f1847 0xbcc17e8b6d049a) (w 0x30a628f8516984f 0x1caa615c4571459 0x29745474c2d8372 0x26c59f4c2f81fa)))) (q (q (q (w 0x266e0e5899a9863 0x15e2523ca470a11 0x72c5734c3389ee 0x30de19385a0986b) (w 0x1c1a61cc45b0df5 0xc741a34c3b8386 0x84c1a24c3d8b42 0x440098b12987f)) (q (w 0x2d6e15b82bd16b6 0x146a52ec0fd14b9 0x10f44c04c418836 0x12ac3e449818a92) (w 0x311606b81569887 0x7e447186d10711 0x16ac1c348e38756 0x312620d8040988f))) (q (q (w 0x1402625c20d14c1 0xcf41c34c4d8a0e 0xa3e14985d7051e 0x34008801303cd) (w 0xbbc3664c4f89c6 0x314e00981e098a3 0xadc3c94c558022 0x316622d870098af)) (q (w 0x193a62dc5ad0bb1 0xaf41f246238c46 0x2ddc1c4464f86ce 0x11c42bb4b7782a2) (w 0x307e60f8bc698bb 0x128a62fc0f50bcd 0x2da2630c5ad028a 0xfac1d683ab059e))))) (q (q (q (q (w 0x67c0de86eb07ce 0x24ca631c1bf0e8a 0x2b5a355c92f0d56 0xedc6284ad78a72) (w 0xe12632c38d0716 0x3142633c3b305de 0x311a634c2c9059e 0x4f41c24c4785f6)) (q (w 0x2984018834698d7 0x227c5b44c6d85f6 0x31c62d385cc98df 0x306a639c0510d19) (w 0xbbc1824c1b805a 0x84414b4c7585f6 0x31ce0158c7298ef 0x1baa63cc45b0d55))) (q (q (w 0x4041a34c7b854e 0xd241068c5098fb 0x4241a44c7f868e 0x320e1d78bde9903) (w 0xb441c7864d0a95 0x225c1d683ab16d2 0x320c22584d10d22 0xec43aa874b0972)) (q (w 0x25dc28583af0e42 0xeb41d58b6905a2 0x318c267464d8a6e 0x24bc370885f06ce) (w 0x1d2c32687510972 0x1d541d78721071e 0xeb41d58b690762 0x318e2878aa48c9b)))) (q (q (q (w 0x41c5884c8386ce 0x2a6e2eb8a9a990b 0x16842de8365189d 0xd741b18c4e8b7b) (w 0x169c1da8388990f 0x15c02d89309913 0x2c860828b209917 0x1c6400880130e15)) (q (w 0x15ea646c719001a 0x173a647c5ab0daa 0x92c5784c918b4a 0x4c00681e295e3) (w 0x32560418b789927 0x61c41b81170e5d 0x326628585a0992f 0xe1a64dc345107d))) (q (q (w 0x165464d4c9d8b4e 0x440068b5903c2 0x162c2c886cd0026 0xb2c4d68c9909d2) (w 0x141c53349ad87ca 0x22dc2ca8b5894cf 0x23940098c4f0d9a 0x326e4d683bf0786)) (q (w 0x78464d834515a1 0x443668013001a 0x26b41df83c311ca 0x327e122836e9937) (w 0x14442d085c512dd 0x16824b7cc9b135a 0x91448e49ad8b16 0x1bcc2568c94923b)))))) (q (q (q (q (q (w 0x325639487af0f5a 0x2b4264dc41b0fa9 0x3434b83610b2a 0x1b3445b80110026) (w 0xd942948c4f09ce 0x1bb2650c96f06ce 0xec464e4ca38a6e 0x32961d88c70993b)) (q (w 0x9ec653c50b1945 0xd941b38c4f06c2 0x30645b14ca992de 0x32a44df82c50a72) (w 0x26fe4b7836706ca 0x2c2654c2410521 0xb2c5e84cab8a72 0xf0c4b785cd0b36))) (q (q (w 0x1e522e6cca1137e 0x142c2a54bd1848a 0x26fc16585cd0bae 0x16543ce45cd9942) (w 0x4c006876e937f 0x6e43734ca18022 0x4ac3904cad837a 0x4643944caf8242)) (q (w 0x6a40d686fa9963 0xa0441888369967 0x32de0088014996b 0xf9a650c7e31941) (w 0x4c5ac4cb9877e 0xa04433844496b3 0x303660686389977 0x1bcc0de84591929)))) (q (q (q (w 0x14dc27f4c958e52 0x32fe4b18402997b 0x16a465f4cc188e2 0x23c40c4cbf88e2) (w 0x1122662cbc71987 0x45c41a4cc7811e 0x332e0e683e89993 0x65a666c2331941)) (q (w 0xa941ed4ccf8056 0x334e0d5871699a3 0x33561a981ab07b1 0x214a66bc2210a11) (w 0x67c1f34cd9811e 0x162431f86c699b7 0x1f12176c30d05da 0xb6231fc92d0ffe))) (q (q (w 0x147c5ed4cdd8466 0x2e411a82d899bf 0xbec2bd4235817a 0x338e16483e899c3) (w 0x2f243ac8750925 0x5ea13bc27704e2 0x1fc0c34ce5894e 0x19745174ce78256)) (q (w 0x33ae258866499d3 0x65a4e9c39f13a5 0x12c43334afd95fa 0x12d467544b1896a) (w 0x191e323827e896b 0x81a675c55317e5 0x6e13f82810036 0x24ca22ec45d09a5))))) (q (q (q (q (w 0xf6c32c88e708ae 0x178c315801a99db 0x33be23b89188037 0x237a678c0990331) (w 0x12ac26848df8126 0x179c337840899e7 0x283e50786548cdf 0x2402651c22b1945)) (q (w 0x285428d4cf5826e 0x285632286e506e6 0xebc09c81cb15f9 0x33e609385da99ef) (w 0x23ea5f0c20b17c1 0x162267dcbd304d6 0xad45a245898d8e 0x16ec28984928d8f))) (q (q (w 0x256e120895a99fb 0x33ca0c5c8790315 0xd9461a4cf388be 0x34061618a3a99ff) (w 0x340e09584ab14b1 0x150c268851d17c5 0x196432d88e710be 0x3416342896697c7)) (q (w 0x341e309865319a9 0x173a541c2431505 0xdc2684c5a30b16 0x26b2685c3d9065e) (w 0x112c4e44d0d8a1e 0x9fc19a836e9a1f 0x191a688c8130c8a 0x194c422832f0662)))) (q (q (q (w 0x100a323c3971a22 0x344e2a68d118872 0x33e268ac1ff17b5 0xd941f34cf98246) (w 0x346625585b89a2f 0xdd268dc51d17a5 0xa641414d1d866a 0x348644a85ce9a3f)) (q (w 0x21604480850bc9 0x1422044c0e10601 0x9842a185410826 0x135c2804d2384ba) (w 0x349e41882809a4b 0x270267eccfd06e5 0x299c2db4d298836 0xe5c1528cec94cf))) (q (q (w 0x1186230840299db 0xd145f88bc11601 0x3422695c2131622 0x8ec4da4d2d9452) (w 0x34be0418444936b 0x1492698c4570a89 0xc7c1a245258d6a 0x23c41b46b58632)) (q (w 0x34d6340846e9a67 0x339a491c41b1245 0xa02673c4ab12ba 0xedc5684d378106) (w 0x20642694d398766 0x296e1288a5a9a77 0xe241c6826707a1 0x62441882849a7b))))))) (q (q (q (q (q (q (w 0x350614a80b09a7f 0x1fe21d4c6230751 0x9d45ea462397a6 0x116422b86fe97ab) (w 0x257e08c895e9a87 0xa4a6a2c50f0a05 0x1d026a3c24b0572 0x31d464c4d49811e)) (q (w 0x352e047818898eb 0x31c2649c0111925 0x3282638c4e909ce 0x1b326a6c3b9076a) (w 0x257a6a7c2cd05a6 0x23743f8495f895a 0x2d663f88b589aa3 0x354e1518083120d))) (q (q (w 0xd124d7c2a5135d 0x340088d5583c2 0x356604186f49aaf 0x26bc6adc695178d) (w 0x2f1c34a89969abb 0x35861528b569abf 0x2622310c4570c41 0x12ac37c4d638836)) (q (w 0x10cc2324d658e06 0x2f765ee87549acf 0x35a639a83a30ff1 0x35ae39a81190fb5) (w 0x35b65e388611059 0x199a682cd0515e9 0x134225bc4b70966 0x187457a4d6f894e)))) (q (q (q (w 0x35ce2838a8a9ae3 0xd226bac20d17e5 0xa0c1ee8201069a 0xf644168d689aef) (w 0x446288c889af3 0x340098cb69913 0x35ee0958794996f 0x35526abc6cd1aad)) (q (w 0xccc66c4d5583ca 0xce43194d7d8662 0x17fc07d46338ca6 0x21dc3298d0a8bff) (w 0x1cf2685c6150c26 0x4c26bfc3ed07de 0x32e06585e10c12 0x1d42098c21703cd))) (q (q (w 0x1786283850b0eae 0x1a72304c6b91551 0x2aa6008800d0026 0x1a6a6c0c4c10ba1) (w 0x360e008800d0026 0x36162a5827511f5 0x361e1e6827302ed 0x16826c4c58d1931)) (q (w 0x15ac2d04d8b8b1a 0x363e0d3872a9b1b 0x27224cec2451339 0x12b44b34d918a4e) (w 0x364e13a854a92cf 0x324a6cac87b0b69 0x165434b4d9784ca 0x2b4400680110026))))) (q (q (q (q (w 0x366e08b81869b33 0x1a2a6cec2cf16bd 0x259c0d38d719ae2 0x106c08c89ec9b3f) (w 0x23c0d38c969b43 0x368e3d687490e5e 0x313a6d2c2cb189d 0x2bd26d3c3c3077e)) (q (w 0x369a6d4c4ad10d2 0xefc5dc4da78a1e 0x31ec3a84dab83f2 0x36b657a8da298f7) (w 0x1d526d7c2450f69 0x20c41545e18bc2 0x27726d8c6fb1872 0x4c6ab49dd9ae2))) (q (q (w 0x7d40fc82da9aaf 0x36ce04787429ae3 0x1ca2597cb2f0f69 0x80411f4dad9b5a) (w 0x36d636c892e847f 0xf9a6dbc3ad19c5 0x6c46734db997ea 0x1c6c0e287c499cf)) (q (w 0x6cc0d687129b77 0x27de0d989f69b7b 0x4c008800d0ed5 0x1b9c1648c8c9b7f) (w 0x1c126e0c1b1035a 0x2f7c6e1c1ad034e 0x360e3f68d8297bf 0x23c22b811712fd)))) (q (q (q (w 0x3716382871b0e22 0x332a6dfc7d91b7d 0x324c64e4dc78592 0x1bf637e8cb69b93) (w 0x32b438281c30dd1 0x32340dc8aa8996f 0x37361e18dc69b97 0x36b63a18db31b59)) (q (w 0x134c26784ab1821 0x1fe425c87349b9f 0x1a6430e8d329ba3 0x1c841958b689ba7) (w 0x36b46578dd30eaa 0x1874348848d170e 0xb546c1432b8d32 0x73c5dd4b878592))) (q (q (w 0x73c1f54dad859e 0x8dc5308aa49ba7 0x37561af81f50456 0x1b9a61dc1b11875) (w 0x375e61d86eb035a 0x1c7a6ecc0830df1 0x35940e187150956 0x1c6c0dc87349bb7)) (q (w 0x377e09c838a9bbb 0x372c64681b90e65 0x378635a8bf29b97 0x1a160c386851779) (w 0x3b40ba4de3822a 0xb241658d429bcb 0x37a647286cc9bcf 0x36fa4a7c1cf129d)))))) (q (q (q (q (q (w 0x34ea6f5c3c1077a 0x29a26f6cb431a86 0x1b3445b4a69878a 0x35d60fa8d749bdf) (w 0xb241388d8103a1 0x15fa6c0c3e707ca 0x37c65f484f789ee 0x122a6c6c4eb1b19)) (q (w 0x37d61a48df389f6 0xd0c6fbc4870a01 0x37c46c68c5d0b32 0xd126fcc4710b52) (w 0x37e46fa44f789ee 0x20aa6fcca9108e2 0x1fc22f8dfb854e 0xf9416781d09bfb))) (q (q (w 0x7cc0fa83cf07ce 0x37fe1b088f8879f 0x168424284f10691 0xd842ec8dff0ada) (w 0x15dc2cc8df69c03 0x37d427b83431b1a 0x13de2ec83611c02 0x373c5d1cba30df1)) (q (w 0x373e27c848a9b1b 0x15f22b9c57311f1 0x2a8247cc5a109de 0x2d0c0e888530782) (w 0x13f2429c27b1416 0x23e42b284870b32 0x15cc2eb834717d2 0x2a86243850491f3)))) (q (q (q (w 0x13cc2454e018686 0x168470081829c07 0x15cc47c85710ace 0xd8427b81838bae) (w 0x159e2b685a089ef 0xf3e1678dd3079d 0x12ac0d6895d1015 0x1ee409587de8adb)) (q (w 0xf9c1de8bec8ae7 0x2ca247cc94f039e 0x73c4ec4e01854e 0x206603a881893b3) (w 0xbec2d58dff1be1 0xd841a34df1930a 0x37c427b4dff85f6 0x7441de8c1289ef))) (q (q (w 0x37c60fc8a0b05b6 0xc9c537829919b1 0x17642788aa50b42 0x38165f4820106c2) (w 0x34fa703c4871535 0x38263b08245011e 0x9ec6f888530021 0x382e08a897c90a7)) (q (w 0x383621f849f0896 0x129c4ac8819099d 0x100c20f80651c1a 0x3c40fc8531090a) (w 0x9143ab87b89033 0x239c31b82851b5e 0x141c04781890c32 0x336414c8819154a))))) (q (q (q (q (w 0xfc7038e0910a6 0x8041b088e518fa 0xc470285af09ae 0x244a018c0f117d2) (w 0x1a7440cc4b9022e 0x214e3b0887d0d36 0xc627b81ad0061 0x25864b1841f12c1)) (q (w 0x1a64195861d1b45 0x100c4b088e9099e 0x175c6f881cf10a6 0x239413d85051932) (w 0x121c53981f906c2 0xc7426b8109090a 0x3641a1822f0632 0x3c427b81ad0062))) (q (q (w 0x13cc070848a8063 0xd1c6f88aa5045e 0x2a9206cc3610692 0x1c02195c361187a) (w 0x2d421f485388b2 0xc642988a6f14e6 0x8bc456806503f2 0x38424d84970806)) (q (w 0x16bc1b083470916 0x85c27884f30bb2 0xd24195850b01b2 0xc413d836111ca) (w 0x23c5a3403189ee 0x36612287b8816b 0x35d224bc42f0945 0x13dc018849b86be)))) (q (q (q (w 0x31d470383468063 0x10145124c7586c2 0x135c63a4a2581e2 0xc46d1c77909ee) (w 0x23c22b8d3a9be3 0x238e17788e29a77 0x38166288c6917c9 0x176447184f11549)) (q (w 0x330c2674e0986c2 0x23e470485ad11d2 0x4240808e0517d2 0x239413d80f11bda) (w 0x2c9c7044cc386c2 0xd1c1a484f305f2 0x9ec66183610656 0x314463487929987))) (q (q (w 0xd1444f8bec9c0b 0x347c1f24bed9c0a 0x74434c83af0c76 0x2d0c6a18a0b09a6) (w 0x23947024e0d84f6 0xd1c1a482011c1a 0x13dc66180309c0b 0x320a018cdf1035a)) (q (w 0x13dc0188c8383ea 0x1a3c22c80408063 0x330e29b86ca89ef 0x314e008800d18a5) (w 0x2a4a6f8c5cd0061 0x12142bb4e0f8a6e 0x26b427884eb0692 0x20ba708c5a30b16)))))))) (q (q (q (q (q (q (q (w 0x38443654e1388ae 0xc470ac3611c23 0x38661e18d809c2f 0x55254fca9f1771) (w 0x12142018af712c2 0x239408080f10b4a 0x1a3c26784d31c26 0x37b45348d4b0c26)) (q (w 0xc40d6836101e2 0x38423c49619be2 0x238416481d09c27 0x3740698a6f14e6) (w 0x168411786cd0b7e 0x122c20184f3147a 0x35d445c85d91c26 0x16fe4728349068e))) (q (q (w 0x16fc6fa84f10acd 0xd241a38e170062 0x2fb22b3c36112c2 0x4240808ded059e) (w 0x16fe13d88e301e2 0x37d46c082f908f1 0x29bc2df8c7f068e 0xec463885a706c2)) (q (w 0x8ac70645bf9526 0xd1c1a48c690402 0xd241158c5092c3 0xec46388bcd068e) (w 0x37c40d685be97db 0xc670b80310ace 0x60e1b081830ef1 0x142c19584d71c0d)))) (q (q (q (w 0x60e0c185678ef2 0xa6463d8dd30e41 0x1d4428f893310b6 0x115c3aa874306c2) (w 0x1a4c47380310ea2 0x60c3a8845709a6 0x36b45fa4d818062 0xf3c5fa4dd394e6)) (q (w 0x2da25fac03107ce 0x2fd41ad835f13b2 0x2f7c61d86eb0062 0x2fd60188d81033e) (w 0x1bac6c0c1cf1ba5 0x1baa61dcbdf1876 0x374e3a88c7b142e 0x2ff60f982d117f9))) (q (q (w 0x9ec63d8b431079 0xefc2c88d20907b 0x1d3c2d28e1916d2 0x34861b08e151aea) (w 0x106c2568caf0925 0x29a43908d210e92 0x1a3c31d886f107a 0x1d0c22b84d30d32)) (q (w 0xd844b787511876 0x2ad241ec03117ea 0xe241c3834701ae 0x16ac17d8c6d0c9a) (w 0x25be63a87788c9b 0x2ad62c0838f1499 0x239c44b85b5125e 0x2fd626786930d22))))) (q (q (q (q (w 0x147c6c087210972 0x25bc3a8851f1ba6 0x20f432684d70eaa 0xebc1f3496f8062) (w 0x20f44b7819f17be 0x834637496f86c2 0x258424385010686 0x238c54f84d70b32)) (q (w 0x67c5e685a70e9e 0x19342e683b107ce 0xc413d883d12de 0x15ac6fb403186c2) (w 0x143c1a48be90b42 0xef45ef456b841a 0x339c38a464d991a 0x1de416a85a90dce))) (q (q (w 0x1b9c0e78704907b 0x20f438d8dfd1032 0xdca41ec3e707ca 0x12ac09584cf1036) (w 0x206c6fc87149037 0x1c7c122883d071e 0x193240dc0310e22 0xfac13686e7079e)) (q (w 0x206c0d8819f07ce 0xa9c45543cf8062 0xb6a326c07f12aa 0x4643d6481b84e2) (w 0x121c195483d8e52 0x22ae3bc8a9b0a16 0x32322b3c3cf0acd 0x1c144a781cf15ce)))) (q (q (q (w 0x1c6c6fe88190dce 0xc42b387110e3e 0x29ba1e7c3cf1aea 0x24ca2b3cd71064e) (w 0xf3c383481988be 0x17341e7c3610062 0xc438c8d2c929f 0x19324aac3cf078a)) (q (w 0x35c44aa8bf30402 0xf94534819f0dce 0x1c6c383827b07ce 0xc41e783c5129e) (w 0x370c6e243cf86c2 0xc44a783cf0e0e 0x19361538a8a879f 0x253e4c1880b0e5d))) (q (q (w 0x15ac471889f1919 0x15ae1b085ab05f6 0x73c14c8a170dcd 0xd841d783e707ca) (w 0x135c455871b0a3e 0x1c7c1e7827b0ad6 0x320c702489f8062 0x1c6c1b08cc501e2)) (q (w 0x9ec2b584d71156 0x227c38284b9079e 0x29ca2b5c0310e3e 0x15ac0cf8dc3075e) (w 0x8dc27f456b879e 0x2124140489f841a 0x25563998aa89157 0x9944fa816914a5)))))) (q (q (q (q (q (w 0x2f342e682db1036 0x206e1d883e703a2 0xec41f3819f0b7d 0xb4453083cf0ad6) (w 0x2f3413d881b0456 0x32322dfc3cf0ad6 0x16fc16482cf11c6 0x169c018827b179a)) (q (w 0x1c1c1b0856b079e 0x41c1a440318062 0x9ec0c18a0b041a 0x37ea1e7c0310396) (w 0x12e437487350106 0x24cc59a456b9a86 0x18f22dfc245152a 0x32437f8523053e))) (q (q (w 0x24bc2dd84e1061a 0xe3c2dc8c9f06e6 0x15ac2df829907ca 0x350c2a9832d048a) (w 0x12e470040c98bde 0x32437987290f6a 0x20c57940c99a86 0x32438180d90ff2)) (q (w 0x1a4431d88e7112e 0x350c26986990d26 0xa7e49787da8193 0xf3c65b81830191) (w 0xc3628f885a8193 0x138655285670b41 0x159e374864d0e69 0x327c49785590fed)))) (q (q (q (w 0x1a442f788970b72 0x12e41ce84cf0d32 0x1c0c32687f88ad7 0x1bcc32687b48b7f) (w 0x141c2b385bf0ad6 0xf3c65b827b09c2 0x24ba064c0c90306 0x24459143cf873a)) (q (w 0x355410b8b3a8acf 0x14bc21a82768ad7 0x40c50442778a62 0x2e94083819a8a5f) (w 0xc40e68c2f0b7f 0x248c39740c98192 0x53446e8cc09037 0xfa24b0c5a908e2))) (q (q (w 0x28a4b7c2cb1b26 0x11c450f4a6980a2 0x2a5601f80b69517 0x66a466c3c11199) (w 0x29a6083819714d2 0x1c02064c3610191 0x368c0644aa98106 0x2bce2d48c5c95cf)) (q (w 0x18fa591c5ab19c1 0x64c639463f84f6 0x30ee2728cbe966b 0x255a5c3c2cf170d) (w 0x14ec42a49578b56 0x1e362d5878c90ab 0x30f262ec1c919e9 0x16b45bb4c3d86ba))))) (q (q (q (q (w 0x31be29d8d2a96ef 0x2942639cdc11b79 0x13745234a518b4e 0x31d617f8c8e948f) (w 0x14920d1c1a31b41 0x7a4691452589be 0xb9e0ee82e683d3 0x2cd2647c1cb1319)) (q (w 0x30646894b3581ae 0x257e0d3895e995f 0x36a24d2c1bf1349 0x14dc3774cc1834e) (w 0x338622c84448ddf 0x2e9e58f8ba7032d 0x339e3c982651299 0x63c0a78b9517f5))) (q (q (w 0x38242798b26972b 0xd1c1a482f909c2 0x9ec1b081cd020e 0x138657380c90062) (w 0x2e9a573c479143d 0xc408380c909c2 0xc406481071bfe 0x13861358c928193)) (q (w 0x304a5d3c6cd1b91 0x3382609c3bf1ae2 0x94a670c6f30106 0xb3c5f54cf584ca) (w 0x32e61ad8cb897d7 0x8bc00780dd1759 0xbe45ca8ce6975b 0xd241a38a9317da)))) (q (q (q (w 0x2c5d64b95820e 0xd841a38b95045e 0x7342e68c13020e 0x32413d83611c22) (w 0x306c4564b958062 0x65c0cd8051185e 0x2e541b08bad820e 0x31743b74b958062)) (q (w 0x30be1d68dc697db 0x1cd2673c1210e71 0x3282689c7510342 0x7845f44d21877a) (w 0x37a400680110026 0xd8447283ab1baa 0x2aa441d4d2384da 0x2e2e26d8b8a9a57))) (q (q (w 0x792415c45b1055 0x31bc0584d2d85f2 0x360629d80b09ae3 0x27ea6c9c4ab099d) (w 0xf0444649fb8586 0x344e689871a911b 0x1cc26d0c7fd0fc9 0x3c46a541a18342)) (q (w 0x65c4e581589b47 0x36a608a89cc9397 0x1eba415c2a71055 0x16a424e4dc19b62) (w 0x45c1b84dc388e2 0x175c6194dc5873a 0x372628f87349867 0x1fa43f287fd1b61))))))) (q (q (q (q (q (q (w 0xaf46374dd38f5e 0xc103435f86be 0x77430f863d0c5a 0x136c26f8bda8007) (w 0x974185821d0006 0x20ec4ce8373050a 0x21dc4928637048a 0xe09586150c32)) (q (w 0x2ef20eec2c307c9 0xc2e5e3821d90e2 0x32ea31ec121095a 0x34ca438c0831936) (w 0x375604780038006 0x338a6f6c9d91941 0xbe463e4ce38786 0x37d61258c929be3))) (q (q (w 0x31bc17c82ef16b9 0x2fc26fbc213068a 0x9a454a4df98412 0x27dc3a24dfb8526) (w 0x70c37a4dbd9b7a 0x9fc6b082849bfb 0x1ea40e287109ac3 0x38060e48a8e9bff)) (q (w 0x29b2702c85f0c1d 0x1a6a703c34b01c2 0x115c5c64e0998ba 0xe2c1dc8c889c1b) (w 0x2640eb4e118b4e 0x38441278c889c27 0x174e28e85d29913 0x2440298ad303ad)))) (q (q (q (w 0x2b4e2d3819d032e 0xe2c1c482f903c5 0x51c09c869c9c23 0x208641083da9c2b) (w 0x1c4a70bc5eb1059 0x363c3a24e199bfa 0x386e0a48b9c9b1f 0x363c0df81b30e41)) (q (w 0x387626084a09b1f 0x210a70fc31b02f9 0x11dc57c4e218136 0x19746684af985fa) (w 0x65c709819c9c47 0x37e61608df89c27 0x14e416082090521 0x2abe5578e109c4b))) (q (q (w 0x36a713c4590de5 0x53470d40db81c2 0x37406f857e9c37 0x71c0e286e69c53) (w 0x38762d28e1c9c57 0x1d3e3a781b30f85 0x38b659b80531085 0x192c1ec882306e1)) (q (w 0x8cc6fa48238cb6 0x2b9a6fac295052e 0x15bc3bc4ae78016 0x38c6128838c9c5f) (w 0x222e5ad888b0021 0x1272528c2f914a1 0x139c2a44b5b883e 0x14d42a64e3389ca))))) (q (q (q (q (w 0x107c0a984a28a6b 0x20b415288509c6b 0x2466239891890a3 0x15025adcb5b12d5) (w 0x52c4534e37854a 0x127a453cbfb05f6 0x35d271cc59300ae 0x16fc5344d75936a)) (q (w 0x32a614c8ca894d3 0x27e22eec2410bb9 0xb2c6494e3b81e2 0x38fe041882a9c7b) (w 0xb9a039c04d00e5 0x53c57e40398072 0x39060828a0885cf 0x390e37f81c10e35))) (q (q (w 0x24ba722c2b50d55 0xda44724e478746 0x1e8a1b4c1fd03ee 0x2f9a363c6f10d8e) (w 0x329c2858cbd0456 0x3926478851497cf 0x392e0a3814b0d35 0x1a5a726c2b50de5)) (q (w 0x27f44994e4f829a 0xad41a98a189ca3 0x39561d18e449ca7 0x3b272bc7ed0805) (w 0x9140584e5981aa 0x39765de87de9cb7 0x1082673cce70fbd 0x168c4dd4421885a)))) (q (q (q (w 0x106c1228cba9cbf 0x398e12a854c9cc3 0x1ef43e4851f1829 0x1c7a60ac7c50e56) (w 0x2e343de4e6581ee 0x39a609584909ccf 0x22fc43787750891 0x233416a85348eeb)) (q (w 0x191e12286468a6b 0x1342735c19f09a1 0x39b63f487c9038e 0x345a65ac2451969) (w 0x32cc3a54e6f877a 0x1ef2659cdd70e2e 0x10cc4434e718366 0x14d4009800d0022))) (q (q (w 0x306444088fb0476 0xb544ec8a41039e 0x2ae229ac5a30bae 0x1efc3f286fb1872) (w 0xe5c61c8e449483 0x39163df87e50df6 0xe5c4e0887b125d 0x1f943ea8c9b0e96)) (q (w 0x39c43a44e738f7e 0x2c403a882a9ce3 0x317444e8b3f0df6 0x20ae3f2876f026e) (w 0x382622b8e091a85 0x146403a895b0161 0x246c37d88371a66 0x1a2c34389ed0c3a)))))) (q (q (q (q (q (w 0x1d2c28f89c10256 0x256e3f287d51936 0x150c4f6c9fd125d 0x27f628f86b90db2) (w 0x24bc61c89fb0161 0x246c36c89fd1246 0x147c4e0868710de 0x1f943ea8c9b0e96)) (q (w 0x1d440d6871a93f7 0x11143b38bbc9ceb 0x1d9e20d88bf10de 0x1dd422a81c90df5) (w 0x19f40038407171a 0x4b423d846f0cf6 0x2ef424785b9025e 0x195445f886f112e))) (q (q (w 0x32bc14c8a3f0ca6 0x1efc2138433072e 0x1fa43f087cd0eda 0x129c20d84c9098a) (w 0x1f542d185d70aa6 0xa6432e8a3e880f 0x10cc4e08caf0d16 0x1f543df8c9b0e96)) (q (w 0x129c20384c50fd2 0x1af2203c5a30bae 0x19743ac834d175a 0x7241cb892f0dc6) (w 0x1fa452087bf0fca 0x101c2d184a70992 0x19ee73987e888ab 0x168c253840708aa)))) (q (q (q (w 0x1f8c21989ba880f 0x2c222ac5a3098a 0x2ef4491811519e2 0x24bc36c886f0dca) (w 0x1f9472283970a3e 0x11543f487d50f7e 0x101c0cf85a3094e 0x21d41638e5a88ab)) (q (w 0x10cc1cb812b195e 0x1efc64d874b0d4a 0x129c26287e90faa 0x129c20384550cf6) (w 0x21d2203c5a30bae 0x115620d8121073a 0x328433dc59f1869 0x10cc4bc8caf05a2))) (q (q (w 0x13143f181cb119a 0x101c2d185d70992 0xe3c1618cca8cfb 0x248c4978c390162) (w 0x21bc48d86d913fa 0x20aa3bac51f0d0e 0x4540cb80ff020a 0x1f940e58775177a)) (q (w 0x19f426487e90faa 0x19f620385a3094e 0x270409589ef0df5 0x1f5464d874b0a6a) (w 0x101c2d184a70992 0x256c3f447758cfa 0x168c2eb84a70eea 0x32ca3bac67d080e))))) (q (q (q (q (w 0x20ae2d184c90a6a 0x67c41589fb0fd1 0x129c203867d0eea 0x10044dd44078b46) (w 0x1dd6262867d8866 0x1c7a415cb190f79 0xdb428c852506ae 0x21bc37283dd1cba)) (q (w 0x1a3c1c983910cba 0x1dec26789530d32 0xe462d1877486db 0x17f43e284571651) (w 0x11ec2918a628a4b 0x16ec11187730fd6 0x2afc3ac892f1a32 0x147c36b447b872e))) (q (q (w 0x149423d87c5125e 0x19745de841b091e 0x1a3c372886f0d32 0x11ee2678691112e) (w 0x14963de8397053d 0x133c348889708f6 0x13343b3868e8eeb 0x256e0cf8dbb08ae)) (q (w 0x115c370ca270dc1 0x256c292c7db0a4a 0xad44e747758eea 0x1c7c38187a712b7) (w 0x67c0b481c91086 0x1a64347865d0ece 0x115c4b884cd00ea 0x1f7c3fc87c90836)))) (q (q (q (w 0x154c25383910eea 0x1dd62d184070992 0x28fc3de8d290e89 0x1a64347865d10de) (w 0x27be14c8dbd099e 0x1d5420d81b306d9 0xa644f787df0f92 0x175c253853d195e)) (q (w 0x101c2628433084e 0x24ba1b6c7750b46 0x6cc3a884570dc2 0x115c23546e1872e) (w 0x1b843e2874508d7 0x1b86292847b0836 0x1fe43aa841b08d5 0xdb4370846b8fbe))) (q (q (w 0x168c2a984a70eea 0x20c65d436d880e 0x91400a84590dc3 0x3400980110836) (w 0xb14058867b1b7e 0x32bc46682370532 0x10042eb853512f2 0x13240e584c50866)) (q (w 0x3fc70445358b46 0x350c0cb8199012a 0x21bc5de8767022a 0xe3c50e8b288eeb) (w 0x33fc6d68d8293df 0x27ee22b8d4313b2 0x1f6c50ece51053d 0x239c34781cb0eea)))))))))) (q (q (q (q (q (q (w 0x133434888970d26 0x1dd43ef4a2793f6 0x27ec266868f144e 0x132425381cb0a6a) (w 0x14d61b685a3080e 0x27ee3ed8d290ea1 0x21bc20d86d71779 0x2044254a278dca)) (q (w 0xa6453786f90f36 0x5c40e78d431266 0x1a4c47386990c3a 0x290422b8e509483) (w 0x24bc51387490e2a 0x1a3c43789fb0a3e 0x1a4444b869311ce 0x2f24fdc4a7099e))) (q (q (w 0x24ca531c2c3039e 0x239c44b89ed93da 0x133458cc6930d22 0x27ec0cf8e7508ae) (w 0x14d41c8846b094e 0x129c20384c906da 0x414580436d8b46 0x1ecc49c8e5e880f)) (q (w 0x724726446b8b56 0x1ed43ba84571652 0x37fc267846b0d1e 0x1eb425384c90f5e) (w 0x168c1b687b90f52 0x1774149446b8b56 0x2c403a868f0532 0x35744b88bc71652)))) (q (q (q (w 0x147c3d781b308ae 0x11ac3a183910f6a 0x1ee42eb84a70f52 0xdb43d6841b0b46) (w 0x19ec264446b8b56 0x32bc11b82cb16be 0x24e42d185d712f2 0x27f229ac5ab0f66)) (q (w 0x1ebc0e584570ece 0x129c29a87b50992 0x16ac2d187b90f5a 0x2c453186f28a6b) (w 0x25c403a8db30102 0x132426287af0876 0x14d43a183910f6a 0x1eb449c841b08d6))) (q (q (w 0x168c253836d0f66 0xe463bc836d8b56 0x2012235c24508a9 0x123a29accd501ee) (w 0x91464f851b13be 0x1b9443786450836 0x13de27b84d08bbb 0x1bea33dc4590106)) (q (w 0x70671587170382 0x1c0a3b3c2d11775 0x1dd63f48c111cda 0x20166088d2f0e05) (w 0x2c432986131a65 0xdc4427875893bf 0x116443489cc909f 0x298e4408ca093f7))))) (q (q (q (q (w 0x23345d6ce6f1941 0x224c0584d298ece 0x38266dd87e49a5f 0x1b62715c4051719) (w 0x1332722c92f0bba 0x147c51384570d1e 0x289e1cb87c50f7e 0x14543ab840511ad)) (q (w 0x22fc37288e7171a 0x147c22b86d90dbe 0x2ef236fc41b125e 0x2ef26cac51f1b2a) (w 0x15b243dc92f10f6 0x3dc662456d81ee 0x147c3a84cc5835a 0x394604780b09c9b))) (q (q (w 0x1f9272dc51f0fc9 0x36d46dd4e459c8a 0x39142a9847b0bba 0x14943ea447b944e) (w 0x149423d8d2e8a4b 0x10041b684a71376 0x16fa23dc4c50866 0x37b46e045259842)) (q (w 0xfa41f3829906ce 0x1f941b58e45071e 0xaf45dd45bf9a52 0x16fc058888d1942) (w 0x248a2dfc1cb19fe 0x224c4dd80b11cb6 0x1d2c4e086871236 0x16fe20d84a70b7e)))) (q (q (q (w 0x1f52513c1cb1a51 0x1004264836d0b7e 0x522dfc4c50866 0x36b40114d298106) (w 0xe3c6654db5970e 0x1a3c37f85dd170e 0x37b620d84cf0cf6 0x37b40e18db50dfd)) (q (w 0x72c38d88930162 0x147c4914db599fe 0x133434786e51bdb 0x36d46c08e4588ae) (w 0x10cc253867d0bb2 0x15b43d14db58876 0x2c4722871b0ea2 0xc4697456d9126))) (q (q (w 0x129c6da867d0ada 0xdb42df84c50992 0x239c44b8a1c8063 0x115c26686930d22) (w 0x129c0e5867d0fb6 0x115c52089ee8adb 0x225c4dd87db053e 0x1d240d684cf0d22)) (q (w 0x16fc01887150ada 0x10cc20084c9094e 0x1f6a018c47b098a 0x6b43a8447b88ae) (w 0x16fe20d89728adb 0x11ba4f7c7f51375 0x1a041a9810f08fa 0x122c2f387a701e2)))))) (q (q (q (w 0x1d4202801d1086 0x27bc3fc89711002 0x4b4247875508d2 0x106c08a812f0256) (w 0x1f4c3bd85531cba 0x22fc34c86070fbe 0x714267868f10de 0x24e43e484a70e3e)) (q (w 0x4b601887f50fd2 0x66443781151cb9 0x25c426680750d1e 0x72c33e87f908ae) (w 0x4be3ef841b094e 0x1d544e081ad1315 0x1f7c20d84a7025e 0x1fa4262812d0e3e))) (q (q (w 0x1bb2018c0310992 0x4b627181f709ca 0x4be090839510e9 0x1efc39881a50e95) (w 0x334c3a5447d9b1e 0x1a066de867d8f7e 0x1efa376c4570ea1 0x1f124c5c1c11c32)) (w 0x91469748339066 0x1cc464d812110ea 0x10e421989c890eb 0x9c1898e)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,282277834196421956409000976398),(2,3874194599633979097127),(3,14794586003383372562438),(6,1026919682631073927),(8,1026919682631073931),(9,1026919682631073939),(10,657604719695413264),(13,50180385215554181418736295569766285346),(17,7674638260567306018956),(19,1368201),(24,1135040711592984635),(25,109413756493959),(27,59848654113911427862478983),(28,136123914096138966376498872388426949271558),(32,227054520451086),(55,626473225306158197038409457805),(57,774704908217745549),(66,122406174417886809864421391),(68,950361788171845811),(88,1425454),(90,4169401050507298209823),(100,1135013221251162159),(101,1683603422718953213516427619811334),(103,8117288055794293751948),(104,8117414168128933568652),(108,1135009369000632363),(109,116010826260627),(116,87971601760283),(117,8117409665079062012051),(150,130857253126318),(151,27808651491859996669722653),(152,1022417731935420554),(193,138554639917239),(197,1418650926796947470),(208,702614320642777113),(209,508956787752542225),(221,9335178533706638016542),(224,9664208929),(238,869298094524981393),(240,91819019944070),(241,94018043199622),(242,98416089710726),(243,124804368777350),(244,1657522582549143597),(245,14905419600110310195234),(246,92918531571846),(247,95117554827398),(248,99515601338502),(255,23757471843),(259,1324087979945549830),(268,819750800968704134),(270,194069977063450),(279,1089973376486105234),(282,4868293345967603203088656224075916),(286,8597119583838905966732),(287,8560118009301033877543),(292,163425616307353245215308726278),(297,95669055742090),(298,8781717634463827353766),(301,16616688737389691836617105506075492358),(315,9298240007363049431182),(327,465521978879489530049099808910),(335,114856808282398596600119356),(366,1080969475564880016),(367,130305081319584),(370,11585118260682304167978),(371,9224358428539813626015),(373,139102986395829),(374,4317051569788667977746),(379,9003105606938620502163),(384,837769598330101906),(385,1089971177462849682),(386,138554908754100),(389,4169401060405855649818),(390,37783101264010968347967517),(405,9298249011815740006550),(431,106115154436265),(436,15369502902),(438,138005018550490),(449,8781492448434473623694),(456,133606837821658),(468,2515266397298923014271456770277404),(483,9335178535359059763357),(487,14020088508101262008349),(495,8412584596255769239727),(511,14499591248083033849922),(515,98416962232458),(516,179225227747334),(526,75566792796825545340256426),(528,14832845003),(554,4612100399624844820509),(558,1585329197751541792),(560,132506453680273),(565,4612100399624844861469),(567,1522279351851835410),(573,1080983763846643793),(574,105563720744993),(587,9224439510927440191642),(588,133055739748507),(589,1089977225179488425),(600,123315045737123898500644930),(602,122408351372412926619615298),(603,123314123386407213708361757),(619,1982691),(620,53328394534929),(624,1067478468093370536),(635,29319845686892974311612430),(644,197919140020264),(656,9224466535821323157654),(658,824246703410618513),(661,1085495067303846033),(663,824246703410520199),(664,138554573168812),(665,131957301805228),(666,19647258425742143007178777),(675,1139543208419901470),(680,66497856865310574325678220),(691,986376289995858059),(693,828762947421618314),(694,8855148785700870299673),(697,9298140900131283918875),(708,1837532977048485940),(713,8781487944834846146698),(715,26106282038),(734,1099005867662516396),(735,1630371792168960091),(737,119857371242526),(739,134706416558269),(742,16980517057),(745,9335178535359059820653),(749,14351864145614343323654),(750,1022614039278982022410461995055),(751,14499438098204019736582),(752,13577938673460035985438),(753,14315123789751604543522),(754,14942159955973048975366),(755,15089733908562725388294),(756,15089887040847405711394),(757,3023169),(758,3514655),(759,3547451),(760,986375739971518560),(762,3318029),(763,3481873),(764,3514641),(765,3547409),(766,37782510941170765541015584),(767,14462490561363849658374),(769,3449113),(770,3514649),(771,3547417),(772,1855611147165237296),(774,3318043),(775,193521630584864),(776,3547421),(777,3383583),(781,5071191717198030884435351511081094),(782,3547423),(783,14499591230488700059682),(784,4169432588352093552672),(785,1135036860281618544),(786,26307608630),(787,27112914998),(788,27381350454),(789,3186983),(791,2028448957264014187361745860968463),(792,8929021365024385925136),(793,11843057419692470886414),(795,3481903),(797,3547439),(798,4169401059853952352285),(799,1080969473349263407),(800,3383607),(802,3383611),(803,4611978784842451386415),(806,4169432588349073522705),(807,106115489980585),(808,80273610948675),(814,3547457),(815,3187043),(816,2028448957264014187361744988487686),(817,3187015),(818,14942313105852063088706),(819,15052993570294320398402),(820,3219811),(822,3318087),(823,21763284487978060213207046),(824,3023183),(826,3481935),(827,3514703),(829,3579082722150455705617),(830,105563720253473),(831,3318099),(832,12886196257),(833,12802603372845937917984),(834,3394610754722914844686),(836,3514715),(838,711649014735487006),(842,3023201),(843,1089951383434608754),(845,1080944184179867760),(846,702641815480746012),(850,105563720646689),(853,4612194975768184848432),(854,2973999),(855,3615976219646072799274),(858,103916131229862),(859,12013707410),(862,100062001111097),(863,3394610781114079592462),(866,289712427452904645289872523298),(867,111230030661435568656228406),(868,11585118278274758623261),(869,16980533486),(870,1026919683100868776),(871,11806208973589243494429),(872,95669055742107),(873,9224214307853307166858),(874,1126015917870137491),(875,13355929138811495735323),(877,1878069771338743868),(878,34156139261156903793066016),(879,71935698462048953664495676),(880,2951812344557387202577),(882,3383659),(886,1080950778497736734),(887,72842392754699580916326432),(894,810742502202146832),(901,80273610948632),(902,9224466514930870706330),(913,2951812335760220307470),(914,139104530235611),(926,2730433392477196206094),(927,7490215850328657715346),(935,1031429878388105249),(939,1657393389933232225),(940,11806479192865622130720),(942,819735405792378934),(944,837749804301860922),(946,864771402066083904),(947,132504104542368),(949,981864992377716826),(951,80273610948704),(952,125903880405126),(954,12987642840560402661468),(956,2048241),(958,1135006073687965820),(960,601707171482019217629267410998),(964,235851754373152),(965,1139544312562614492),(966,133604757168309),(967,9335178535360200933549),(969,869297544769175725),(1022,783705507583754289),(1023,864786795631353905),(1024,1504264404458881094),(1025,2629919),(1026,100954603745421208274419759),(1027,1585320400517603353),(1028,1292568831210160160),(1029,10551947470165694996502),(1030,1589806406348177440),(1031,1292568830941724704),(1032,837722313356206107),(1033,3383599),(1034,1585320400517603359),(1035,1589788262728417302),(1036,13577366650332568223761),(1037,109415830158160997132918812),(1038,8855148803293056737310),(1039,3579082717203525926941),(1040,19647258394225192691089440),(1041,1059731987518848873676346228762),(1042,15302533323),(1043,1139536064748863690),(1044,1126003273486254123),(1045,981890278393331745),(1046,11806425149669892284448),(1047,8855419025868775497821),(1048,2482463),(1049,8855301932278463569979),(1050,10551785325185745502233),(1051,10551947470165694996494),(1052,86441775180659589822799886),(1053,1360119526280519694),(1054,8043618171433854951451),(1055,8892199938323725557814),(1056,1094477525801844870),(1057,100615985512590),(1058,11806479192865622130736),(1059,1130536013192077488),(1060,1364608281359892494),(1061,10551974489564368805902),(1062,7121280982050149761170),(1063,309504657079788838461712367642),(1064,34154552733070276633559054),(1065,1089950282312065105),(1066,127558516924591),(1067,1139548160987381938),(1068,19647258394216945615552526),(1069,37782916796570231252451357),(1070,55011991514685236757053486),(1071,3514721),(1072,2892097),(1073,1445708812874547232),(1074,29319845686888028321480733),(1075,2744623),(1076,1292586425543950368),(1077,3121473),(1078,1932159145617358880),(1079,3383643),(1080,65889999304173803878563857),(1081,76472675527300427052908684),(1082,619035911855675681884833546299),(1083,3416379),(1084,2580767),(1085,4612194975768923045914),(1086,1134987379708313724),(1087,76169447916704787734986908),(1088,106115020226720),(1089,1071957328440713386),(1090,1589806406616612896),(1091,112159985057926),(1092,139105000005852),(1093,589328374592813001318297878667),(1094,869290946961080477),(1095,1139516820342284448),(1096,100617260753046),(1097,2048175),(1098,139103523545307),(1099,3416445),(1100,109413756493990),(1101,139105000005820),(1102,788217906391629963),(1103,1071980968410489001),(1104,1126033512875180210),(1105,137455262802098),(1106,9335178507319298637978),(1107,75566829685807892564893830),(1108,2892079),(1109,14508844018487257410519054),(1110,824241204979908742),(1111,842260551895662682),(1112,1126030213669077197),(1113,788217356300238987),(1114,842269348257251467),(1115,139104530219186),(1116,16980492507),(1117,19647258394225192422604814),(1118,120407261962387),(1119,3383631),(1120,1508759207657734176),(1121,436893149017931790),(1122,3416411),(1123,138554102481008),(1124,9298028305192797995054),(1125,2744607),(1126,1085473624679514269),(1127,127556637876399),(1128,100617059385486),(1129,1134992872366907451),(1130,8929061886975671803965),(1131,130855172120675),(1132,19647110820264355939139598),(1133,842273746773524627),(1134,137455262802130),(1135,8781492448984833335435),(1136,9334975834338937225364),(1137,9224241334399477915822),(1138,1876152),(1139,3481969),(1140,138553096110173),(1141,11585118260681767100442),(1142,11806208971939372072977),(1143,19647110820272602746191886),(1144,2974017),(1145,1126020317459988618),(1146,3121515),(1147,720663362091008147),(1148,4624867290104531573915252033724550),(1149,9298244511517264707756),(1150,1126002723596443802),(1151,19647258443769736931311642),(1152,720663361889640587),(1153,2028404384168011861222355525255174),(1154,1360119526213337102),(1155,19647258394225192691040270),(1156,237499880882190),(1157,9335178535359059861691),(1158,19647258443765338347929626),(1159,6863008486290155315225),(1160,9224362949183414952095),(1161,37783101241481424533692442),(1162,14020088509751603503133),(1163,1126020314104586387),(1164,120960977428627),(1165,3481963),(1166,3984830019282997207066),(1167,1139548160517701813),(1168,1071960626908471438),(1169,1630362444843409455),(1170,3416427),(1171,1139548159443050557),(1172,1950091627960090666),(1173,1657454966879428688),(1174,1080943079768596527),(1175,1711436585461579836),(1176,133605361270938),(1177,1657393389933035568),(1178,7084252354570109820987),(1179,14094229639),(1180,15302631633),(1181,120407194755214),(1182,7084401006900703273116),(1183,100615380688935),(1184,864793387331870763),(1185,7674714816812162318475),(1186,66498041301227763498385548),(1187,1094477526070509718),(1188,1094477526070542490),(1189,9224241334398806737050),(1190,8818412964777196601498),(1191,86446239585456102966550550),(1192,1139548160517701693),(1193,3579082717203525926944),(1194,810742502202245148),(1195,1099011914909311159),(1196,8154384215269987958920),(1197,96718234826095206831693841),(1198,157786428899360),(1199,436899193714614294),(1200,133605360918667),(1201,1126020317460406426),(1202,1094498968359362743),(1203,1558298803491299357),(1204,309504657042854804172140847118),(1205,1126020867820241100),(1206,11806479192865420607517),(1207,8892402627795620307104),(1208,508960090381434894),(1209,1630371792168960074),(1210,13356179593),(1211,132507124760752),(1212,76171219038349435975999696),(1213,1085498367650693293),(1214,3579028655864109285398),(1215,3579028655864109285390),(1216,9298244511517264969869),(1217,10551803340134145040406),(1218,16309403835),(1219,1139544862452711644),(1220,12765709902292852490266),(1221,12886081569),(1222,986376289995956366),(1223,102816619479187),(1224,194069171617862),(1225,436893149286678560),(1226,1126002722589589565),(1227,1657386792527921249),(1228,176478126473248),(1229,1139516820946149533),(1230,11584965138294637977631),(1231,716158662750642318),(1232,72842392754699580916334624),(1233,1589839395724034140),(1234,563003284097794077),(1235,1292583126337929242),(1236,4169450606599229636688),(1237,1044959370713424038),(1238,139104530268344),(1239,13577312604388260847663),(1240,1562802403186180128),(1241,824256049930616982),(1242,1071980968544755881),(1243,130857051807913),(1244,133056880492710),(1245,1135039612551143632),(1246,139104530301148),(1247,12214755424),(1248,132505983991964),(1249,3579082725450802528270),(1250,436899746356125713),(1251,986403780672577675),(1252,16175169744),(1253,65893320078456071998587026),(1254,1288047087694594065),(1255,11806208971389683367961),(1256,9335178535360402260172),(1257,123617277192009961460531234),(1258,4612172457219889520669),(1259,8117288055794293702795),(1260,106114483200145),(1261,309519165813032273038830600224),(1262,4612095863587745275918),(1263,11843593371688433352735),(1264,95669055742095),(1265,55497581224237281752343072148029521926),(1266,626473226486808365650958237870),(1267,626473225859619067144833482926),(1268,2951812335760220307473),(1269,981886983818403975),(1270,940945658153457411926734372944),(1272,1094475876803010707),(1273,1094495670428213395),(1274,1139540462862344379),(1275,86867928686625),(1276,14094090375),(1277,3579082699059637731345),(1278,124526480584163924321730640),(1279,9224218816399394660499),(1280,19647258430245742634549270),(1281,9335178535359059812509),(1282,130857051480199),(1283,8892118868581959295122),(1284,720663361621205127),(1285,72542670448848202592682128),(1286,9335178530961013186717),(1287,1445724207648178236),(1288,1085473625619144864),(1289,1657393389933232208),(1290,1022614038431003756020789370922),(1291,4169450602747650113553),(1292,34155991687204313848217632),(1293,12765709898993713274909),(1295,14094033031),(1296,9224398977979896799386),(1297,130857454813223),(1298,5570617367),(1299,1085473623739965536),(1300,139103523545245),(1301,2744641),(1302,436899197003284512),(1303,11806353092076122865689),(1304,1711436585663078492),(1305,1085473625686147217),(1306,133056880771270),(1307,8892402627796627103889),(1308,123616834470152191827386402),(1309,869298093987963025),(1310,139103791669429),(1311,11806479192865622065184),(1313,819750800968704143),(1314,14094360711),(1315,3874140543242431954978),(1316,4612208489316651335712),(1317,16309428443),(1318,111230178284951948858630252),(1319,227062774890510),(1320,76471457997163262328856714),(1321,1139516821147566234),(1322,3579082717203458818077),(1323,75566792792319196128297106),(1324,29319845686869884500394006),(1325,9224218816400803995787),(1326,828762947421692051),(1327,75564800543957036943392939),(1328,1094477526137757862),(1329,7121235940555579719776),(1330,125359158419613),(1331,14020354227077420752956),(1332,6752292045284460085382),(1333,4169450593403546238990),(1334,8929061901822569136274),(1335,106115490046128),(1336,1089973376687267975),(1337,106115490046112),(1338,436893149286367246),(1339,15302631627),(1340,1094495119531794579),(1341,9298244511517264969931),(1342,851282596369686674),(1343,869298093987979421),(1344,508966138500882464),(1345,2028404386283927206967234424619014),(1346,100067437764751),(1347,16376062121),(1348,4169432588351288246304),(1349,133605360787591),(1350,75566829690313690879967366),(1351,824246703410593939),(1352,16309403867),(1353,16980492475),(1354,53198934889708114599313542),(1355,9335178534809304006837),(1356,8892402627797969510608),(1357,138004884373702),(1358,76473782548160516921622733),(1359,9335178535360401998001),(1360,130857051668631),(1361,774704907479539853),(1362,1135040162575089844),(1363,199023081128034),(1364,1089950282311655439),(1365,1071980967940710535),(1366,87421510336647),(1367,75564800543959785588080774),(1368,6715331001493094449206),(1369,563003284097728541),(1370,111228296676484996410474557),(1371,309514329630138468605683433504),(1372,37783101187441528345460753),(1373,1445681871819456526),(1374,123615100291544634567647238),(1375,114859759342597481028821024),(1376,117269494144196338226946082),(1377,37781330205425513064038426),(1378,122407096840658888262115334),(1379,16309428411),(1380,3579078213603831447581),(1381,11806208973589042167833),(1382,122105197422654854925770786),(1383,1126002723327918234),(1384,819754099772031030),(1385,76471642482610151596671115),(1386,8781442908838572466311),(1387,1085463728873414798),(1388,8892402629996925550791),(1389,1071984269831037097),(1390,1589821252104241226),(1391,3579082731498653696032),(1392,6899902026121131114550),(1393,1094478076094660755),(1394,133605830910133),(1395,133055537864839),(1396,7121294492848293650486),(1397,869295894964723857),(1398,96768768688297),(1399,7121294495598012334134),(1400,9224218816400804126867),(1401,134156727894235),(1402,10551947455322220896270),(1403,1139536064748863642),(1404,1094498968963309715),(1405,1657454962584191024),(1406,9224218816399797379226),(1407,716155363678830688),(1408,98416425255046),(1409,75566829861463123251609746),(1410,833263248648405136),(1411,8781487944834846253198),(1412,133605831172274),(1413,133605831172277),(1414,8966135553747634798738),(1415,75566792792319196463841419),(1416,101167352111254),(1417,8781438389294415822982),(1418,981872140075745370),(1419,8781668101465398689926),(1420,106694824744848143994814544),(1421,1130523909436071979),(1422,599229174824033439647664390290),(1423,102815075917971),(1424,87421308977176),(1425,1099011913835569335),(1426,76472638611294281631244428),(1427,1130512370671730834),(1428,37783101264017566827151392),(1429,9335178535358925602972),(1430,626471413319534464676559814811),(1431,8855274904080005603375),(1432,96718234826095207838384153),(1433,29922832695026112912244742),(1434,85222285762590),(1435,986391685037899935),(1436,1139531115805270173),(1437,828762947891486858),(1438,132507124908198),(1439,720663362090942603),(1440,1139544311555645623),(1441,86871082655759),(1442,1657386792259026961),(1443,508960089173131278),(1444,702630267789516861),(1445,138004280074406),(1446,8855274911783164182555),(1447,1585335794820972573),(1448,160949132097932079029763121166),(1449,1139540463667871925),(1450,1504264404458881038),(1451,864777994169081871),(1452,1089970077414260850),(1453,1126020867820241035),(1454,68915892971992665942253714),(1455,837768498281513018),(1456,986391134678106271),(1457,71939498793112749145948328),(1458,56826413423925238221193362),(1459,75566645222872955261149354),(1460,810742502202261534),(1461,4612194975218428936206),(1462,864790096045736000),(1463,7084337941660231131200),(1464,1085464278964977830),(1465,815247750492995727),(1466,7084391984856363483200),(1467,986399381686542483),(1468,3579082731498519134222),(1469,100066162270238),(1470,1126002723596443818),(1471,1071958427885191337),(1472,626473226671194738295756398762),(1473,990912328102273178),(1474,833262149740863630),(1475,869293696008462448),(1476,716157561896435770),(1477,4206303533759142887458),(1478,183624549400646),(1479,183624549400590),(1480,87971601817747),(1481,788217355763310608),(1482,106115153797167),(1483,96217939001479),(1484,1126020313701834890),(1485,986391134476787871),(1486,824246152782233734),(1487,100617260753031),(1488,1026926830329102471),(1489,12987489691781638602784),(1490,824246152782291087),(1491,76472970675220451356410024),(1492,109412078534791),(1493,52594139911488624389079174),(1494,7121217923957510086752),(1495,1135026963334570077),(1496,819734300642893839),(1497,6936818046562083356826),(1498,139104530301116),(1499,869297544769216672),(1500,9335178535360401997996),(1501,106114684625056),(1502,190221686366234),(1503,1139544861982433437),(1504,1071953480082710663),(1505,8892141388779454971934),(1506,9335178530961550352572),(1507,1585329197751697440),(1508,1071958978312134825),(1509,8892141388778314014750),(1510,1139516821147680944),(1511,990912328639144093),(1512,837769589873303595),(1513,16175169712),(1514,16174784685),(1515,133053122068510),(1516,132506722107568),(1517,1630362445313171503),(1518,9298140884736309698590),(1519,86871888371745),(1520,130857051742377),(1521,6511279955996864819152294406127648),(1522,869297544702066861),(1523,9298244511516862103726),(1524,106115154460838),(1525,869295344739156113),(1526,5866771760855215292512),(1527,1139516820946280621),(1528,1071953480082833547),(1529,8929061902373466046630),(1530,477900470364054043618517418016),(1531,869296444452093982),(1532,71937543343651597648478342),(1533,842273746303697030),(1534,1135039613222002857),(1535,8781492448984833450123),(1536,75564800543955386132258950),(1537,1080963972637270070),(1538,7121262966551994310710),(1539,73146875099735434166681735),(1540,16779190447),(1541,837701420219359255),(1542,166582521921568),(1543,1139516820879220912),(1544,1134986279256858705),(1545,76473413397076021429518480),(1546,76171182054767300943806523),(1547,1139531666702287002),(1548,132507124932784),(1549,101167351849095),(1550,1878069771674288188),(1551,4612194978517769224224),(1552,824246703410618515),(1553,1094475325906346131),(1554,601696894284332867983982583872),(1555,4929100957977402469016370397888576),(1556,1630371792168960042),(1557,508960090314293280),(1558,7084252339176946802713),(1559,869297544030838929),(1560,788217906391654539),(1561,1099011915781652647),(1562,869295895300268189),(1563,127556033904821),(1564,79172421288017),(1565,133606300934298),(1566,127555631227030),(1567,101167352135855),(1568,199018182041642),(1569,9298023757610624966720),(1570,8043492070650799120522),(1571,1094478076094898346),(1572,227055258697742),(1573,1094477526137757865),(1574,124258102853737),(1575,124806650757288),(1576,8412557571359201657000),(1577,1026919682631073959),(1578,8412526040113757872262),(1579,869297544769167533),(1580,1089950282312196177),(1581,15973703867),(1582,87421711687819),(1583,1012654900665982928595003260938),(1584,990912328102273181),(1585,1135040159353831593),(1586,619038935314314707081465405594),(1587,6899906541816393212058),(1588,68915893003520062491336849),(1589,6936818042713054355603),(1590,1094477526137757831),(1591,101167352119471),(1592,139103590383803),(1593,6641625096034969722911),(1594,1099011912291958931),(1595,8781474434036232470663),(1596,4612194975766842572817),(1597,8855148803289835233310),(1598,101167352135827),(1599,8412557571909225906326),(1600,101167352037511),(1601,138554707026089),(1602,101167352111263),(1603,124806986391724),(1604,76472970648196653763477643),(1605,133605361016971),(1606,98967590600728),(1607,986394431937814670),(1608,1139544860909068476),(1609,1026919682631098536),(1610,65893320060433423191719983),(1611,86446239585456102966550542),(1612,16376537272),(1613,14630518859),(1614,1139516821147631786),(1615,1414163272303001647),(1616,98967590600800),(1617,72846340938945192231551143),(1618,1139544861982597307),(1619,1085491767225467048),(1620,1071952929722081323),(1621,16175194158),(1622,79171347030045),(1623,1085498366912757936),(1624,6862891406993494630427),(1625,10604380193),(1626,27505239328232134236430350),(1627,85771571437601),(1628,1139516820879220896),(1629,2951812344557387202574),(1630,132506722255014),(1631,133605965389978),(1632,3579078221848289452046),(1633,16980533489),(1634,34155733486824979280683033),(1635,1504242962169978911),(1636,10551803352778528759833),(1637,869298093987979409),(1638,833264898989719648),(1639,720663361889624199),(1640,11806425149670160719904),(1642,11806208974138932191257),(1643,197919140020263),(1644,1771099121151472033814),(1645,106115490054177),(1646,8855301948225745174700),(1647,13356005721448120803375),(1648,100952168775188633662996527),(1649,1139516820207960209),(1650,6936696433977169379421),(1651,9298140883638609731611),(1652,15975317252734481530905),(1653,6863017558368784269427),(1654,37783101264002722010882080),(1655,1094495670428459155),(1656,788217906391629969),(1657,106390084321065885076029457),(1658,97318457401482),(1659,1126006022265364637),(1660,117570471193471488694116358),(1661,9298244511517264707755),(1662,7708172398800109184398200809152538),(1663,106115020087453),(1664,869298093920854161),(1665,309514329630138465305336471574),(1666,3394610754722914869262),(1667,10588723865274101784601),(1668,139104530170044),(1669,86742825904327642453377050),(1670,139104529875113),(1671,16175169617),(1672,15906668765),(1673,1080950782457413665),(1674,13357037046313215549487),(1675,106115490029728),(1676,14020088509750865256508),(1677,16174678125),(1678,11584821020907001929754),(1679,1360184397399375886),(1680,7121294487350735511648),(1681,9298028311794096201905),(1682,133056477839526),(1683,1292559484488859662),(1684,5387097863744825712655),(1685,91282828253617200577249327),(1686,842273747645841542),(1687,2048046),(1688,1657386792259428400),(1689,10551947470166701637663),(1690,1837531325767770130),(1691,1360113478899417105),(1692,6973711533059362496566),(1693,4169401035662884593686),(1694,623997344747949569275357003930),(1695,14206428078128464511811598),(1696,1071953479478657070),(1697,131951059804241),(1698,130855172645030),(1699,8781492448434943303822),(1700,819741997224288271),(1701,1288055334098952214),(1702,1139514622124294240),(1703,8892357563211104788625),(1704,137454323122290),(1705,2398346971401226027025),(1706,828762946549137542),(1707,8412544060560386654376),(1708,864770297587687439),(1709,1661890391416995872),(1710,34156139337732941200875552),(1711,4169450606599229636640),(1712,91280983642259673844105254),(1713,1558314197057232922),(1714,9298140877039728304144),(1715,14832771216),(1716,9298239962829606625341),(1717,8855419025868774957083),(1718,34155733486830477442932768),(1719,1585388571379499040),(1720,101167352119342),(1721,8596691698436079353873),(1722,8929296112644034846889),(1723,6491118844266153468700924303376398),(1724,792357796324418850233786949664),(1725,6863008500583537827867),(1726,2103176548773827706911),(1727,301758769300455438),(1728,1957934),(1729,1080962878159519856),(1730,9298244511517264814256),(1731,41875144472763757057525538908229812372),(1732,133606837518517),(1733,133606233538741),(1734,12987642854854053601312),(1736,139104395854029),(1737,1585335794821455904),(1738,4612208498112744611866),(1739,1026919682966642856),(1740,8929251052458102587560),(1741,10551803340134145040398),(1742,58337533795946528882434106),(1743,436899193714614286),(1744,1080959577744998449),(1745,1288112509710237727),(1746,8892353066758370107560),(1747,1139538814064664765),(1748,1288114707726852113),(1749,9335178535360402038965),(1750,106114214764689),(1751,1080966172666880043),(1752,43525941701104616088141871),(1753,837756396002205711),(1755,869297544030847121),(1756,58337459954917691727519774),(1757,1080969471202172961),(1758,105563720261665),(1759,981883686357368922),(1760,56220363837385567245828143),(1761,133605428519114),(1762,11585118260681968443421),(1763,869298093786652817),(1764,1080949680865386524),(1765,6641602578040792817697),(1766,1139516820207952017),(1767,124808663982230),(1768,9298239962829606887517),(1769,76171181910642216458256431),(1770,34457743432180414600708127),(1771,86871083065377),(1772,981863889644150799),(1773,9298140877039728304161),(1774,1080949679992872993),(1775,9224218816400468467869),(1776,8929075414271926919334),(1777,5718905044045605888014),(1778,56826155070416369027793036),(1779,869292046472192081),(1780,828761299496566952),(1781,8043649714780571410522),(1782,13356005721447651041327),(1783,76473524235190090077667496),(1784,102816686727315),(1785,131405733748886),(1786,589328374371474593181169139854),(1787,8412584595156324769967),(1788,8892402600856377434251),(1789,4827649293459813953038448256467078),(1790,7084198295981418356761),(1791,864793389546553377),(1792,6752224489640446550161),(1793,128107198865558),(1794,235852828254240),(1795,8929174493463661822102),(1796,131954281152545),(1797,5718927555996428787734),(1798,1504264404459020358),(1799,16980517051),(1800,75564800543959784178663558),(1801,7084337941660902310038),(1802,6899798441129537486876),(1803,13614206068893428342816),(1805,986388934379659398),(1806,1139531116342124698),(1807,66497856869826268782346380),(1808,824254949747802251),(1809,15975389310328519385120),(1810,1085468127255675049),(1811,837748702038335546),(1812,1126033512673271955),(1813,183631797248080),(1814,66195625441946408410366091),(1815,133606837870803),(1816,9224214307853374275723),(1817,132507124932816),(1818,9224362949183079407755),(1819,13577312604388730609711),(1820,39548995546995263852230228404205830286),(1821,14093967383),(1822,72846193216372715340259496),(1823,563012079788089361),(1824,87971601719431),(1825,1080943082922844193),(1827,14020088508101262057501),(1828,176478864818250),(1829,8855279415932480438384),(1830,1080950780377014302),(1831,73148092476746912555384946),(1832,11677196303),(1833,279805883901577738493769228305),(1834,37783101241492970613743633),(1835,16107798640),(1836,14161445013),(1837,131949784834144),(1838,12766281925968196763674),(1840,3357667741824142663694),(1841,72846562218811482409656486),(1842,1134975279509528599),(1843,12323406931515232796736),(1844,12765561280206010277919),(1845,1585355586030764112),(1847,106115020095645),(1848,8043645194133748531233)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2546959,get4 s2546959 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2546959 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x36ea2eec5dd0d1d 0x27be26784cd08ae 0x27044f785dd1a5d 0x162c595838f10ea) (w 0x27be253836d0062 0x133c26684571bb9 0x27bc2e68d2f0bba 0x2cac1c784a710ea)) (q (w 0x17761b680310b16 0x27043ed82a51ae1 0x28bc1a683530f36 0x133c14c86990cba) (w 0xe3c25387bd12a6 0xdb4018858b1656 0x1f5438a872f0372 0xd9c68648758bba))) (q (q (w 0x17346d583c31b7e 0xdb459585dd10ea 0x1a2a2eec0310b16 0xf1424787c319d2) (w 0x11a41a6841b071e 0x237447287191136 0x177451487e30fb2 0xc6018836d094e)) (q (w 0x39522eec2cf1775 0x116c370487588b6 0x18fc3e286f50836 0x20c020865291bb) (w 0x1c6c1a987a28083 0x21ae4358cd09383 0x1b324f7c41b0cf5 0x2a3250ec2f50496)))) (q (q (q (w 0x1f40654a4194b6 0x11142478bbd008a 0x134434788bf10de 0x1bac065c41b08b2) (w 0xe22546c7470e76 0x2b5250ec38b143a 0x27bc37a4ad5842a 0xb341698b5e99a7)) (q (w 0x363e42086d29a1b 0x251a331c6630811 0x78a6dac2170212 0x311c3868057027a) (w 0x39166ff87ae9c33 0x79a290c4850a41 0x106c5a34e55827a 0x2f1c1ea89329cbf))) (q (q (w 0x1ac4372885f0d72 0x23d449743d588ae 0x39b63f487e50b7e 0x3512739c6851519) (w 0x14126a2c53b0416 0x39d629d840b042a 0x210409e81e3070d 0x290652d8a411cef)) (q (w 0x224a52dc53b17c1 0xf543554be186da 0x2c42df82a508ae 0x1ee43d487b50f5e) (w 0x16fc478882c87ab 0x1fa43df87e50d7a 0x1a3c3728c4091e3 0x9040cf88f1099e))))) (q (q (q (q (w 0x79c0a0838b1bca 0x4f45714e7989aa 0x50472a4e799cf2 0x39ee20d84489cab) (w 0x129c70c8e790161 0x138c201843b0f1a 0x2d0c73988f09cf3 0x4540b480b90d4a)) (q (w 0x1d42739c15d094e 0x1b946a587550b7e 0x133c34c868f0c3a 0x39cc6f2819f11e2) (w 0x3c408280250162 0x102c6da8a1f0916 0x24e421d8e790016 0xf54271878d0806))) (q (q (w 0xdb42648be109aa 0x23c625380310722 0x133a739ce5b0fd1 0x106c28a8e731b7a) (w 0x1a1c437891b0d1e 0xe2408a81390922 0xf5447884690aea 0xdb42648be109aa)) (q (w 0x23c625380310722 0xbec643820d0689 0x321e624868e9237 0x1d462e8d43099a) (w 0x39e658f819903ce 0xe3473ec2411881 0x39fe267868f0dca 0x122c03a84051cf5)))) (q (q (q (w 0x21041bb810b00ba 0x1a3c45f8e7f05fe 0x106c56f410b899e 0x39e46de810b08d2) (w 0x33443fc410b89aa 0x42c7364e798f92 0x5cc0b6838f0842 0xecc627891b02e2)) (q (w 0x13541ea88f1076e 0xc41c8836d0992 0x334a085cbe1094e 0x1a945a18a8d10b2) (w 0x8d40cc80f10c7e 0x15d450f848b1272 0x2420586d31cda 0xedc0b880b10216))) (q (q (w 0x23c41c7816d02e6 0x129c26a84e307aa 0x13241c8815d0062 0x3572085cbe106da) (w 0x1ebc058851f1bfe 0x5ce3dc87a90f6a 0x386211ac86b125d 0x30e437043d59b6a)) (q (w 0x10863f286fb0836 0xf7413f834d047d 0x39ac34c865d0c76 0x324c28784211a86) (w 0x2104120824f11ba 0x67c16e863f007a 0x2bf40e483890716 0x39da01ec0b10272)))))) (q (q (q (q (q (w 0xa94310423f8282 0x13444428cd28aeb 0x210611f8d8e8dc3 0x1c5c152808f16a1) (w 0x1e743f286bd0e96 0x3dc6a546bd8f7e 0x1e8c3a8871b10d7 0x8047158500910b)) (q (w 0x22fc44284571ac2 0x1a64347863b0c3a 0x324c28786bd099e 0x3794120824f033e) (w 0x210411f800f0716 0xf470c80b115ca 0x6ac35e403d95ca 0x1af63df874b0e2e))) (q (q (w 0x1af46de821d099d 0xa0210ec1150272 0x90403a8421181a 0x4141c5863f033a) (w 0x2e3a46ec19f0392 0x80428085e1011e 0x20a46b045e188ae 0x22fc47388850bc2)) (q (w 0x1a3c349863b0c3a 0x237435e84cf0d32 0x2c410e8de5033e 0xf4005840b1b6a) (w 0x2b9421d8401094e 0x217c2dc8774807b 0xa0c31a8639112e 0x143c2c085010402)))) (q (q (q (w 0x317400885770c7e 0x363c03a8487090a 0x2c45728199032e 0x39e44978884843b) (w 0x1a4432e861d112e 0x1af46de84cf0d32 0x259210ec0b1043a 0x1402290c2fb0a42)) (q (w 0x102c006850f041e 0xedc0b88521043a 0x2b9401e838f02da 0x42c262840102e6) (w 0xc41b684a717c2 0x356a01ec3910992 0x141c09c89971ce2 0x8546a28503143a))) (q (q (w 0x14ec3ec8a410816 0xa4426a8aa68217 0xa641058a5b0dca 0xa7c3558dbf0db2) (w 0x42c1c783b3076e 0x1f6c22b851f0a76 0x1e1c4158d5c8217 0x1f6c28f87d50216)) (q (w 0xf43ef87ad0f7a 0x1324018836d094e 0x22fc670403d8722 0x24cc5af86b913b2) (w 0x29fc1f382990466 0x42e22b81cb19fe 0x5b63a18cc50e21 0x1aac5af8dad165d))))) (q (q (q (q (w 0x33fc085838f0782 0x2c4064879502da 0x1ebc20d84571126 0x1082064c7b90f6a) (w 0x2de2085c7e50ffa 0x42c0b6cd431686 0xbd46f2819f039e 0x2b8c1c48241009e)) (q (w 0xebc11f88410716 0x90408541718162 0xebc0b481cf0716 0xe2c6598de28217) (w 0xf9c5d0826513b2 0x1d2c047810b07d2 0x42e1d784a70fc6 0x129c0cf81cf02d9))) (q (q (w 0x32cc0c38a8c82d3 0x24cc3be416d9686 0x5b45c38db708ae 0x1a2c343861d11ce) (w 0xd941198299177a 0x45467a838a82db 0x5a41f483e702da 0x129c0b880090216)) (q (w 0x33dc05883af02ba 0x32625380c91126 0x1e6c6628cf70e91 0x224c1ea87150f0e) (w 0x1eb43ed87d5075e 0xdb4253803d0192 0xf61c884c90062 0x35b2064c25103c5)))) (q (q (q (w 0x3792085c1c506a6 0x36cc6cf4169871e 0xd4c674416d8e86 0x2cac3888699071e) (w 0x1ca40df84a7099e 0x162c3d487950f5e 0x1ecc01e836d1452 0x367405e41718062)) (q (w 0x10ec03a81cd19c6 0x100c49c8971192a 0x129c44980b102da 0x36ac3d6841b0f66) (w 0x17343da836d0b16 0x28a40188729007a 0x1ebc3d9803d02e2 0x341439540bd8062))) (q (q (w 0x20415a88d882db 0x5ce1688e3c82e3 0x1f9437d81a30e95 0x1ef20d1c7d50e62) (w 0x2540f6416d82da 0x8e405d8091042b 0x13ac62789ad19ba 0x6745698214843b)) (q (w 0x15dc59686cd090a 0xda40eb821d116e 0x162c59583b9076a 0x254c37087bc842b) (w 0x8fe31f8cb71a86 0x326c0e0804111d9 0x1efc3f286fb1872 0x8744d6834d047e))))))) (q (q (q (q (q (q (w 0x65a020c0b109d6 0x1042bb8b2d090a 0x1b2c63a8391042a 0xed41c78be1094e) (w 0x10cc2c58b2b0772 0xf405e84c70876 0x8fc0d1404186da 0x26b466e8239017e)) (q (w 0x68e0e980b10a1e 0x2b446c1810b1919 0xee41da8b6d1a9a 0x10ec02089c90346) (w 0xe3c2e483b90866 0x2f42538b2b098e 0x2c41b6803d0b16 0x313c6f7404197c2))) (q (q (w 0x329444d8d108217 0x2f41b680410762 0x28a2020c03d0b16 0x2f402083bb1136) (w 0x311a020c03d06da 0x388a05ec70d00ae 0x2cac3da8699071e 0x224c0588779099e)) (q (w 0xf42c5836d094e 0x1ea43d78729037e 0x1ecc01e8a290062 0x246c62741a38062) (w 0x79c05e83b50772 0x2c8c23a8b411b6a 0xd7c5af42158b16 0x2e541df83c30162)))) (q (q (q (w 0x100c3d78439176a 0x10410a87b30346 0xc6018836d007a 0xd2c5cf810103c5) (w 0xd3417188fe807b 0x1061098b110696 0x2f4c64c85290609 0x8560158c768347)) (q (w 0x7d428883671549 0x22243c5421d8b9a 0xeb4180423f8b46 0xa7e1f283191bd2) (w 0x1ee21b6c2f31bd1 0x2d8a1c8ce5d19ce 0x32c21eac36706ca 0x622210c1851016))) (q (q (w 0xa9c69544c58102 0x14dc29d87f70f22 0x316c3ee44c7814e 0x14ec08b81190f6e) (w 0x331422b80b114b2 0x2f5c39b871d01ee 0xcb40e681cf0fce 0xf3c3db4119833e)) (q (w 0x224c45c85ad0ff6 0x144c2a143cf8a76 0xf3c3c882a70502 0x28d2290c1cb0e6e) (w 0x14843fb85370a16 0x14862228447080a 0x142c162897b11f5 0x14ec1e788b90fee))))) (q (q (q (q (w 0x29c2908aa90162 0x1f9a2e4c1cb0e6e 0x23622f0c19f19e6 0x35f4152882d0c66) (w 0x1fea319c08f054a 0x12b425c87dd1172 0xcdc19988fe8d7b 0x1dd62d38b808dc3)) (q (w 0x100a3c3c5a71125 0x1e2e5e9854f086a 0x236429b850b0532 0x1fc4319808f0fee) (w 0x1c740d5835301ee 0x142c163878a9053 0x20a4058853b0fe2 0x1cda3c5c32d17ae))) (q (q (w 0xe3c072815f02fa 0x19743038cd5021e 0x134c21b81150d32 0x1fc4201893912fa) (w 0x1c740d5835301ee 0x196c42f881481cb 0x240a420c45702bf 0x21c04583130186)) (q (w 0x1874303884b021e 0x3dc4be84d30d32 0xaac158884119aa 0xd4c3bb87d10fde) (w 0x1f9c22b871d0356 0x21040af83dc9083 0x115c38e81ab06a6 0x2f5c3c587f70fce)))) (q (q (q (w 0x3942a7478b865a 0x23643fb82990a16 0x1c04429808102e2 0x20a4058853b0f16) (w 0x3dc1a981ab0fce 0x39638e832d17ae 0x116422384051469 0x19d43f3850b0a6e)) (q (w 0x2040d481890c32 0x28da0b8c71d01ee 0x142c0b8870108c2 0xf520b8c7f10a6e) (w 0x18c41f58ad51bf6 0x1d404780b10a76 0xf5638087c70fe2 0x73c08c86bd0e6d))) (q (q (w 0x18c414a820b07aa 0x352c03a80b10a76 0x134c34c861d1096 0x1c043f381ad08ae) (w 0x5c43fb871d01ee 0xcb45eb80e50f8e 0x116c26987e68417 0x6a40c486130d1e)) (q (w 0x82c040871d01ee 0x3943e381710fee 0x134a072c32d17ae 0x1c020b8c4570d32) (w 0x1cdc15a8139133e 0x1d644b683dd0f6e 0x82e072871d06a6 0x66c08280ff0d2d)))))) (q (q (q (q (q (w 0x34d21eac1cb167e 0x16e40b385e70902 0x12441ce86c9019a 0x5340a587dd0f6e) (w 0x3fc08a86970086 0x1f440cd8199020a 0x2cca066c0e50eee 0xab415983a5023a)) (q (w 0x24bc5de841b0a2a 0x17243ee851f1266 0x33408c870100f2 0x21bc37288e7112e) (w 0x134434786930d22 0x1f1c1ea87370972 0x18ec30885ef0416 0x1d407281710cba))) (q (q (w 0x7244c6407988ae 0x12e425587370fba 0x22046fd8d988233 0x1f1c3188c83039a) (w 0x134434c865d0416 0x1c04058853b0232 0x1e400b807d011a 0x39419687f10b62)) (q (w 0x66a03cc45700ea 0x72462e81e101fe 0x18f420287370a0a 0x169473a87dd171a) (w 0x1e1c44987b709ae 0x1eda0b3c4570a76 0x52c3ee87370c7a 0x3fc34b814d18ba)))) (q (q (q (w 0x12060cd8199020a 0x7343e389991661 0x172622b80e50e3a 0x3940b387910902) (w 0x141c72987c682cf 0x101439b84fd07aa 0x16943ee8b8d0c7a 0x1e1c44987b709ae)) (q (w 0x1c0455480b10a76 0x115c03c87fb02ce 0x1f9c03a80e50e3a 0x59e24087e680f3) (w 0x2f1c2e48d810d79 0x59c0e487e70e6e 0x22fc347807501ca 0x1f9a0b3c70100f2))) (q (q (w 0x22e43db87dd0c7a 0x3322e4c53b0f0e 0x17bc30885e1095e 0x1f445f868f112e) (w 0xf5439b85c90ff6 0x2c44ad87c700ea 0x19e432e81670106 0x1e433988c50e3a)) (q (w 0x12e43f340cd81ca 0x1fec06687dd079e 0x1f1c1ea87370b92 0x59c04180b112b6) (w 0x19e4339865d112e 0x39438e807500f2 0x6640828e4e80f3 0x127a066c8bd0336))))) (q (q (q (q (w 0x53402a8197090a 0x33445e84a70d2e 0x135c626864c82cf 0x27401687910fce) (w 0x39406681670816 0x159c04a869682cf 0x22f406681670e02 0x12b43f3416781ca)) (q (w 0x2f1a0b3c1670fba 0x1f9c22b83d5990e 0x17260b380790fba 0x2a7c542859b0a01) (w 0x2eea2cdc3e907ce 0x1edc6cc883b0532 0x1fc41df83b10786 0x16942cd45e1865a))) (q (q (w 0x1e444f687fb0bc2 0x225c22383cf080a 0x1a4431d88bf11ce 0x2f1c34c868f0d26) (w 0x59c03c853d08ae 0x3942e484d7019a 0x37920b3c7e7065a 0x27ba1e7c13b117a)) (q (w 0xf3c3ee87e70956 0x1e443808a7f04de 0x366444689d90782 0xcb43f887fb1906) (w 0x3940b3873719fe 0x1f7473087b6879f 0x1e4462c8b250eea 0x223c671826f04ca)))) (q (q (q (w 0x29fc1b382991b32 0x33fc1e783c51336 0xcb43f881670e6e 0xf520b3c07901ca) (w 0x72c39b8079095a 0x59c3f381cd18b2 0x225c29043cf81ca 0x1a4431d88bf11ce)) (q (w 0x2f1c34c868f0d26 0x73462c870100f2 0x134a1eac0e50fce 0x53c3db883b1152) (w 0x39422284190946 0x1edc28e89f48a43 0x18ec35c84c70a86 0xa9c2908679117e))) (q (q (w 0x1fec2eb853b0f22 0xf5425384b90d7a 0x31643f383cf0fba 0x72c0e687370e02) (w 0x59e03c80e502ce 0x2e6c1e7c1c911a9 0x14ec04c8293019a 0xf7405887010532)) (q (w 0x39459883d912b6 0x1c740b387c706a6 0x1f9a066c7e71332 0x13454a43d588ae) (w 0x312432944c78532 0xf3a2cdc95b0a43 0x82c3fd84810f0e 0x2cc41ec80b10132)))))))) (q (q (q (q (q (q (q (w 0x1f9c2cd870106a6 0x59c3e380cd0fba 0x1c7407283d500f2 0x3343ee80790a42) (w 0x7143f3407987aa 0x36b44ec8d98819b 0x6e4380873719fe 0x3343e387e70386)) (q (w 0x1c7419687f100f2 0x2f546e3407981ca 0x153c42388fb08ca 0x14dc26b8ca7058a) (w 0xcb410e85cd0a16 0x33603c87f701ca 0xb1c04c8d4711f5 0x135c65380cb0e02))) (q (q (w 0x268437783a30f6e 0x6043bb87d10956 0x1fdc285853701ca 0x1f1c0e2832d00f2) (w 0x59e3fd871d019a 0x134a08cc0990231 0x217c08c820b90a6 0x329c37787590cb6)) (q (w 0x1f742d684d70f6e 0x7141a987fb02ce 0x14dc2ec80cd0f8e 0x39403c87f7065a) (w 0x149c68740e58e3a 0x106c20284031326 0x169426b87dd1536 0x7143f880e50233)))) (q (q (q (w 0x14dc2ec80cd0f8e 0x39638e80790fee 0x1f1c0e287f10231 0x1fdc29b85d9019a) (w 0x2f9a066c71d00f2 0x39406684d714b6 0xcb403c87f70a6e 0x200c3ac40798fce)) (q (w 0xd3414c8d70819b 0x3961ed8cd107b2 0x111208cc3b11a45 0xbc463e41678a26) (w 0x2e5415287c6843b 0xbc63f380790f4a 0x16821e7c08f088d 0x29cc18e819f1ae6))) (q (q (w 0xa6431883df17e6 0x84c6378df7068a 0x1f9c5ca80b10fe2 0x1e43d287c706c2) (w 0xb141b08c6e87ab 0x2e5405883d50fee 0x1f9c03c87a50f8e 0xf7e080869687ab)) (q (w 0x2d52231c42b08c5 0x4241ef44819196 0x144e26b8aa087bf 0x1e94290c53b0426) (w 0x1e43d28b1100f2 0x17263f884028b37 0xdc408b8e130ea5 0x235451786530c8a))))) (q (q (q (q (w 0x34c2e488e10e6e 0xb8c19f822f01ba 0xd341ea83d30fce 0x1c741b1835d16b2) (w 0x1edc03c87a50b36 0x1e941ef834a8b93 0x17242f0c21300f2 0xf722e4c0790f4a)) (q (w 0x25c380461197c6 0x184414c82b5051e 0x281c34b87f708ae 0xee42d3838b15e2) (w 0x2d641a685c90496 0x1c740e2836306ba 0x1f9c03c87a50b36 0x14ec30d428f87aa))) (q (q (w 0x2d6400483b90b4e 0x1e942cd836306ba 0x379439b45c980f2 0x12c42981d51982) (w 0xf4c3f380750126 0x1e942cd835d07aa 0x18463a9800f00f2 0xf743fb885317c5)) (q (w 0xd3414c82bb0572 0x7141b1835d16b2 0x1e43d2859b0e3a 0x220a30dc3d50fce) (w 0xd8c1ae8b59049a 0x14ec03c87a50b36 0x1e9230dc28f0c36 0x1842318c07911a2)))) (q (q (q (w 0x1f7431880510136 0xa3c126861b0b4a 0x166c1b1835d16b2 0x1d4a308c0790f4a) (w 0x234403a809b1b36 0x28bc39b86530c26 0x1edc308838f0792 0xd34147824d0b92)) (q (w 0x7141b1835d16b2 0x1e43d2859b0e3a 0x2342147c3d50fce 0xd8c1ae8b59049a) (w 0x93603c87a50b36 0x25b41ec81690e6d 0xf543f3871d038a 0x26c0ea88531332))) (q (q (w 0x93404980510096 0xd741a683d3001e 0x1e942cd871d038a 0x1fec1ea87e700f2) (w 0xad43fb4169851e 0x1c740e2820a849b 0x196c42f83d50fce 0x114425a86268417)) (q (w 0x2643a98815099e 0x1f9c0e287d10fde 0x1fec32d885f07aa 0x82c03c871d051e) (w 0x172617c8c6a8417 0x25c5b8824d0e01 0x92c2e48697005a 0xa6439b87b7071e)))))) (q (q (q (q (q (w 0xf744b6875907b2 0xd745ac834d0416 0x166c38e81c506c6 0xf543f380790f4a) (w 0x18c40b4828f0ff6 0xdbc17185e0812f 0xe5c3ac86530c8a 0x25c120824b0f6e)) (q (w 0xd3414787fb02d2 0x7141b1835d16b2 0x1e43d2859b0e3a 0x319204bc3d50fce) (w 0x349c0c44169828a 0x9360e2871c8417 0x1d4a147c3d50fce 0x166e03c87a5020e))) (q (q (w 0x9fa2e4c3570e39 0x30c33045e1843e 0x23c3c840c388fe 0x189a23fc59b012e) (w 0x121470e461180f2 0x1fec3ee87370286 0x199425a84a90966 0x114422684cf0c22)) (q (w 0x1f9c3e887ef09a6 0x1a3c03c87a507be 0x3c423f81890c26 0x96a147c59b051e) (w 0x314023801f043e 0x6240c382830502 0x87e187861d0c76 0x1fbc1ee83db011e)))) (q (q (q (w 0x1e441ea87770fa2 0x134c34c865d012e 0x104401d425b8fce 0xd541ec83130226) (w 0x17cc560860101f6 0x8402485db000e 0xf3c2228187018a 0xa8c14e808f1a96)) (q (w 0x187430388bf04b6 0x134c34c868f0cba 0x1e43bb87d10fde 0x25c3c883d50fce) (w 0x3ee10382848077 0xa64089c53712ed 0xea212dc03b0896 0x17a435084b71a2a))) (q (q (w 0x1acc18785b10fce 0xf541ee83db043e 0x1f443bb80970f22 0x17241ea43138fde) (w 0xe4c63f87b687bf 0xf6c1a683df0626 0x1e43d287f107ba 0x1e44047828f07aa)) (q (w 0x12a40994313812e 0x179c3058667096e 0x31400f8047000e 0x61c14182811076) (w 0x194c30988131a96 0x1f443f785290626 0x1e4404787e70eee 0x179a003c51d012e))))) (q (q (q (q (w 0xa04062801f008e 0x204c6a581870506 0x274a00fc08f0c26 0x194c1ee83db0b92) (w 0x1c3fd84b1003e 0xf543bb87d10fde 0x113422880970f22 0x272412d87e70076)) (q (w 0xf72003c03b0896 0x254c34c865d043e 0x23c12d8007099e 0x1f9c3bb87d10fde) (w 0x1e04b879107aa 0x28f426b89b716b1 0xee4e4850b0a52 0x44a003c0070ea5))) (q (q (w 0x398212dc9c904e2 0x112c23087dd1552 0x1e943f8803b1172 0x14dc04b879100f2) (w 0x196c22887888077 0x1fec3778a3f096a 0x189c42382990076 0x1fc428584030ef2)) (q (w 0xf543f387d10fde 0x65a01dc7b700f2 0xf7e09c83138392 0x10461d184b91341) (w 0x32a23fc3d50fce 0x1c0462d87dd0956 0x1fec23f873707be 0x1f4401d836b1c1e)))) (q (q (q (w 0x60414787e70eee 0x178a003c537000e 0x8a4130803b8b2e 0xf741ed8543061e) (w 0x1a64349865d11ce 0x1ddc3f78a8909a6 0xbc41ea87e700f2 0x25c3c880070fee)) (q (w 0x25e1148a4680f3 0x6a147c5a70ba1 0x115c03c401b8bc2 0x1e00387f70fce) (w 0xf6a03cc20111dd 0x87e32e83dd043e 0xbc632e863b1aed 0x1f9c1ea824d000d))) (q (q (w 0x18409b8176800f 0x13c35b817c849b 0x504007838b0712 0x11fe047873c87ab) (w 0x174a254c4571185 0x239c1ed89af071e 0x134c34c86930cba 0x334225bc457054a)) (q (w 0xa944a9459b8746 0x2e0a2e9c4ad0b93 0x12ac24745e1829e 0x17ce33884468bcf) (w 0xd1a300c4ab0f7d 0x116427b460786c6 0x182e109850489ef 0x2fa1c1c3830339))))))) (q (q (q (q (q (q (w 0x1c6a139c26d04e6 0x2df420e461186a6 0x18c62d185768c37 0x1122326c5a512d5) (w 0x10fa330c505080a 0x2152027c04f00b6 0x19963d18b110b3e 0x2c234bc0d70ec9)) (q (w 0x45439e46b784fa 0x169424e8af70832 0x14a62948a0c8d7b 0x20da380c8cb0891) (w 0x322238ec12b134e 0x225464847378296 0x253c21087ac8ea7 0x14d60d585348843))) (q (q (w 0x150a3bac2a51431 0x77c28d4777856a 0x1014692478983b6 0x1c362d5870c8f17) (w 0x2d92173c5ad05cd 0x106c4e24791875e 0x1ede329882c8f4b 0x1d22286c50d17b1)) (q (w 0x1d0c3a587510c7a 0xc7c61b47d18e42 0xf74198827e8fbb 0x23ba198c65d0c76) (w 0x23c6be88d90672 0xeb415b8b668fcf 0xd946c547ef8496 0x12ac4d18d928fef)))) (q (q (q (w 0x20a61b283e48ff7 0xa94416808f1575 0x211e2558bc69083 0x186a429c45f09a1) (w 0x169c1328271176a 0x22a625684929107 0x2ee418e864f1925 0x16445dc48cb8496)) (q (w 0xad440c48d583f2 0xc161828c989033 0x1b461c486d1070d 0x2cba363c6c70f2d) (w 0x23661418285048a 0x199e229844f0ccd 0xfa41f382331b2d 0x22a609088a891bb))) (q (q (w 0x2ac26985f70d25 0x127439f84a08bef 0xe941d385e28e7f 0x6960d286ce874f) (w 0x23861da83b91b05 0x23b609e81410d35 0xa445bf826d1b05 0x84c29d88f1863e)) (q (w 0x198247fcb1104a2 0x1f6c329841b117e 0x6bc2d683dd09ae 0x2d7437f8aaf0f8a) (w 0x1d404980510532 0x1fb429d82970522 0xd340078009128e 0xd2c17788b50ea2))))) (q (q (q (q (w 0x84c1288b1111fe 0x14ec50288d0835f 0x360c125894709ae 0x1a6c1778b1106c6) (w 0xd2c10981af05f2 0x392c71841af8426 0x6bc07e81030d36 0x175c028838c8cc3)) (q (w 0x8cc1288bf1170a 0x14ec01e8b7e916b 0x6bc1a0833f116a 0x24c17048b59b06) (w 0x23fe1288bf1052e 0x7c412880510709 0xcfc1a0802b131e 0x2df2481c31f035e))) (q (q (w 0x7d412888ff0bae 0x2df42eb82969237 0xd6c481891b007a 0x6bc19f8341116a) (w 0x4540d58a0086b7 0xe1c1c68751071e 0xcfc1a680f10cc2 0x1f141ad824b035e)) (q (w 0x3112330c71b06c2 0xe140c988ed00a2 0x16b46fa88f1042a 0xcfc1a087ed0bae) (w 0xd6c12581f9035e 0x84c53042158cc2 0x404084869a86b7 0x6ba45ac1af0cc3)))) (q (q (q (w 0x121c6a248f1820e 0x106c38084c49207 0x10143ed86ff1c86 0x316c3e280750126) (w 0x14ec6fb88d10a0a 0x6bc07887ed09ae 0x23c43a888b504a2 0x6be109821514c2)) (q (w 0x8563ed812b0f69 0xfaa380c2a504fd 0x22d61b08a731a46 0x332443cc8791b89) (w 0x45c0c542e985d2 0xfcc28a418b9b8a 0x147c5fa48f187de 0x17ae2f589ae9237))) (q (q (w 0x22e24a7c65319a1 0x1b54479495b8a76 0x27fa4b2c00f02a2 0x17ac668497781ae) (w 0x25ee1a98b508bd7 0x8624ccc3bb1bbd 0x866016822d067a 0x32ba4cfcb550fd1)) (q (w 0x253428949a39272 0x994634809f00a2 0xbec366879318ae 0x2394015834305de) (w 0x121c692409f867e 0xbec04f850f0f27 0x21d4375409f8686 0x21d63a287550e42)))))) (q (q (q (q (q (w 0x239c2a28d431871 0x23a443a81890c32 0x2d2c2d68de50a0e 0x9b40d78c0103aa) (w 0x31bc18288ff0532 0xac03a80f10a76 0x26c352804b00a2 0xbe417d89030126)) (q (w 0x27c1a1833f05de 0xaec36640938136 0x6be28786cc813f 0x32cc3408c6907d5) (w 0x4246964305833e 0x23fe152893290eb 0x135c481c5371679 0x31924a6c34305f6))) (q (q (w 0x94446849a78282 0x296c64449b790ea 0x135c4db80510126 0xbec19f88e510ea) (w 0x41c18240938162 0xf52182c33f11ca 0x169c47284030986 0x26de2cc8d2487ab)) (q (w 0x27162d384bd1656 0x121c4e289b70b9d 0x1f6a4dbc5a70806 0x1f524e2c7510d0a) (w 0x2714310874b0d0a 0x1d44310874a8d0b 0x26da342c685011e 0x21d41a182fb07aa)))) (q (q (q (w 0x271a1eac33f11ca 0x175c63249b7890a 0xd0c11b8d970a0a 0xcfc17d8aa511ca) (w 0x271643a814105de 0x6bc13cc24f04f1 0x10e44db84c9138a 0x100c243842d0876)) (q (w 0xcfc55288e510ea 0xbec1ea84d705de 0xbbc17c8550938b 0xbbc19f8c62938f) (w 0x18fa4ffc2fb07aa 0xf9413c81d304ee 0x13447486850532 0xe2c08a805102a6))) (q (q (w 0x141c24385050bae 0x9de26b8aa5049e 0x9dc0a08067138d 0xbec4e289ff0d9a) (w 0x253443a834305de 0x24c19f88e5020e 0x1f22033c3d5060a 0x132213bc7f9054a)) (q (w 0x143c64489a7136e 0x171c2d08403085a 0x38d4201430591ca 0x15d43a243d591ca) (w 0x1f6a216c7510e96 0x15d63f2873512be 0x171e152808f10b1 0x15d42e38b5702d9))))) (q (q (q (q (w 0xe3c078847d085a 0xddc18283d511d2 0x24c033837906f6 0x141c43a894d020e) (w 0xbbc19f82fb154a 0x5b44a581ae82db 0xdec1bb88e5154a 0xbbc19f806706f2)) (q (w 0x253c3df416d85f6 0x15d46a58d3b0c26 0x1c842e98748835f 0x6bc3a8874b0e8a) (w 0x3c40b683b108fa 0xddc18283d5071e 0x24c033837906f6 0xcfc43a894d020e))) (q (q (w 0x318c632409385f6 0x239417780930776 0x19c1bb837906f6 0x1d2a033c2fb067e) (w 0x2d243df409397ba 0x6be3a787e282db 0xc166a18c390fc9 0x18e00480631529)) (q (w 0x1e9219fc41b0e45 0x23946ab43798956 0xe3c66d437b86c2 0x1fa4235873087ab) (w 0x10b647487af0faa 0x312a235c47f0161 0x116c223447f86c6 0x150420980968aeb)))) (q (q (q (w 0x8b447e8c928827 0x174e1ae8d888b8f 0x1036206840f0a7d 0x1a1653983b11169) (w 0x1d3e243853b1371 0x378243acaeb0ff9 0xb3c1648a7306da 0x2fa41b08aeb039a)) (q (w 0x3784136836c916b 0xd845f58a7307d6 0x162c54f48fd97d2 0x21e44c1494b8b46) (w 0x2536474892e90f3 0x253e16782c918a9 0x269e1e182c914dd 0xdc4734855d1a31))) (q (q (w 0x185443b88c5112e 0x157625588370256 0xd22471c5a711c5 0xd845f489b780ce) (w 0x2716278832a9373 0x99c2e38c4f1141 0x8b417d85ab1292 0x25dc0f145c7863e)) (q (w 0x1c32450c5ab188e 0xbec1a3834b0b8e 0x8343c98c7e8b8f 0x1c361b181f30a1e) (w 0x153a3c9c5390a9d 0x26dc1a24977858e 0x14462888792936f 0x373a270c4e709c1))))))))) (q (q (q (q (q (q (q (q (w 0x37e23c9cb0908e2 0x52c70a49c78a72 0x2f62d580bc93ff 0x2442485c5a71215) (w 0x162c31849118b5a 0x26662d389988c63 0x3802503c53717f9 0x16b471a4a0d826a)) (q (w 0x287629d8ad49433 0x2282126c1c90499 0x14ec56d48a1817a 0x229e00488a6945f) (w 0x5a222ac4af08a9 0x3c52841698b5a 0x25ee0d5897a946b 0x18a4d1cc191345))) (q (q (w 0x1a1447e406383e6 0x25e6719897891fb 0x27ea51bc89b1789 0x16b44b249fb8362) (w 0x220e136888292cb 0x398a520c14b1c59 0x16ac6c74a518a72 0x21d614c887494e7)) (q (w 0x26aa23fc47f0e19 0x1c36287820d06c6 0x68a453c5ab114d 0x14dc5f341a383f2) (w 0x1b7e25586de9357 0x32a465c5a71195 0x20240c340cb8f4a 0x23ea404c07f0546)))) (q (q (q (w 0x12040c44a8d8a16 0x52420581e68903 0x11c44b08cbf0916 0x2a860908730953f) (w 0x139c3f88031130d 0xefc54b47f189d2 0xec46388ba6952f 0x2aa60258de4954f)) (q (w 0x1254247811519c9 0x143c4d6849a955f 0x2aee1bd849b86c2 0x269c05880830df5) (w 0x1bfa569c36117de 0x271462d4ad58106 0x2fa4179874e938b 0xdca3a7c3610692))) (q (q (w 0x16a44494adb9b5e 0x29bc1d5837a95e3 0xf0c55d4afd97ca 0xd845378c0f179a) (w 0x84c3a7837a94df 0x1d3e24d836117de 0x1d2c3ea808f1969 0x304c0cf81cd0ea6)) (q (w 0x23942c88cb9077e 0x1ebc537829906c2 0x1d4e3a780b1172a 0x1f542d288950ba1) (w 0x9c461c8ad31cc2 0x1d4c1bd83c3134e 0x2c45ca87e50f5e 0xd84472849b0e9e))))) (q (q (q (q (w 0x37ca24dca6f0532 0xdec13889f50932 0x19c1d88c4714a6 0xa2c4718d97193a) (w 0x8ac47285a70bb2 0x126c5378361136e 0x1bec0e788fc84e3 0x23c0c587311c7e)) (q (w 0xb8c3d780f10e96 0x2fa44dc83491676 0x2e543f487e506c2 0xcaa0c5c2710162) (w 0x9c41a182fd1c06 0x1dbc63e836101b6 0x2c45ca818b042e 0x306c2c940db86c2))) (q (q (w 0x30fc58889b91602 0x62e1b082130a76 0x36a145c4570619 0x4ac4f440db8316) (w 0x1cc20c5c7d51936 0x3c40e7874b10f2 0xd2447e88b505c6 0x67c3d7836117d2)) (q (w 0x3702195c9b911fa 0x1f943f4832b0ffa 0x26e413880b1172a 0xadc1b685128657) (w 0xcac637853b06be 0xcae1b08be90692 0x84c0588b951ba5 0xbb21a1c2710656)))) (q (q (q (w 0x16dc08d84bb0ab6 0x23ac64f8cdf125e 0xe7443b8925112e 0xbb6047874a8237) (w 0x18d413f828510ea 0x1cc472d82450236 0xcb43d7834311f2 0x3c004836111ca)) (q (w 0x1f94106820101b6 0x84c0588b950fd2 0x271208dc2710656 0x277466c87d501e2) (w 0x67c3f48201011e 0x84c0588b950d0a 0x46405e829904e2 0x36c195820d15fa))) (q (q (w 0x20c53540bd8236 0x290437d8c391936 0x396c34287e5039a 0x84c0588b950fd2) (w 0x2bf408c829904e2 0x46c06d832b041a 0x1ae461c89328233 0xa0c398881311f2)) (q (w 0x4643a5808f017a 0x1fa408d8afd0532 0x84c0588b950fca 0x3c1958201041a) (w 0x239413880db0012 0x2f5454640bd86c2 0x17340c140db8a6e 0x62c37d40bd817a)))))) (q (q (q (q (q (w 0x2f7c0d087168233 0x1c5407b879a8237 0x62e6c381788307 0x686517823715d9) (w 0x1bd43818ab70df1 0x1e3c2e542718de6 0x67c5dd8dbc8657 0xd0c5dd867c8687)) (q (w 0x20f40c34343833e 0xbfc2bf435f992e 0x8ac4d9436188ea 0x56e028815a86db) (w 0x4663a581190f5d 0x2821bdc0550849 0xfa2212c00b001e 0x106c3ef44999bce))) (q (q (w 0x144e3fc899f0937 0x156e2e8892b07c9 0x19f63a5833f0fa9 0x1a163a588410fc9) (w 0x1f9437d8c3913d1 0x1d3e3ea841b0e96 0x1d4e5a1863f1155 0x26f23c7c44b04b5)) (q (w 0x1d6241ecd0904ea 0x2d5461c48758666 0x350c1384879888a 0x25ec38b48b58df6) (w 0x6241a980cc91c7 0x1eb40c187150f7a 0xe5c29a40cd8f36 0x23f66ea80b091f3)))) (q (q (q (w 0x1d42495c2451881 0x1d141cb86df0dde 0x1d2c3aa80930e86 0x1c7a4cfc6810e92) (w 0x1e724bdc7a712f6 0xcc435948e391c6 0x269e04787508663 0x1ee247cc8f90f7d)) (q (w 0x26ce46987290746 0x5f21e3c58f078d 0x1ef20adc04b02b6 0xb0404f49b99886) (w 0x15c62b88c08813f 0x1d924e2c1c90a5d 0x2a624f4c14d0292 0x115c3e24a2f9272))) (q (q (w 0x2a3622b87b494df 0x215a288c2c10a21 0x1a6254cc0df01ba 0x11442584abb9c46) (w 0x178a258c4cf09a6 0x88c2dd8abf04be 0x174212fc3db07b2 0x2b4e51484030a4e)) (q (w 0x2bb61c2831b02e9 0x25e257ec5990af9 0x17062eb85490b82 0x28ba4bcc0310b5d) (w 0x1d22591c50b0a6e 0xd4c3de4b259cc2 0x34c0bb4b2d8e2a 0x2cbe6bd879a81a7))))) (q (q (q (q (w 0x280257acaf50f35 0xd161a280f1069a 0x150a3bbc45b0eed 0x39f41c54b33854a) (w 0x2cf649880309677 0x47412c827d0491 0x1464499801d023e 0x1b944738b8d177a)) (q (w 0x1a3c34988bf10de 0x1bfc182851f178e 0x106c37d84b90dee 0x2f1c31e868f1892) (w 0x1bec25c86ff060a 0xe2c17a88dc823b 0x47208fc5ab0712 0x1c2d58779195a))) (q (q (w 0x2f437886fb0b2a 0x153428e89d4823b 0xa4c03a8b8f0896 0x1a1c29c82c50cea) (w 0x21ec5de80b10dfe 0xe740908241048a 0x106c08e86f308aa 0x10d4089411d895e)) (q (w 0x584055424997a6 0x117c2fc885f10a6 0xbd643080e482c3 0x1d543e4808f12f5) (w 0x7141988c408a9b 0xcc638f80d90f4e 0x1f7a429ca071b49 0x211472243318662)))) (q (q (q (w 0x6fc38948dd87ba 0x1cc24bdc7050e2e 0x9d46504b41836e 0x10540614b49863e) (w 0x10562ca87968187 0x2494247855f1881 0x180431a841b118a 0x2c451a87c9050a)) (q (w 0x78c4c78201051a 0x2b9c03a824100a6 0x6742468553082a 0x1efc36f87c496a3) (w 0x1f243de838f17aa 0x175c2d385ad16da 0x8b41c2838d063e 0x1efa5accdf105f2))) (q (q (w 0x1ef420d86010cf6 0x18fc63c4601833e 0xe3c13680db0f8a 0x18042f08a41094e) (w 0x1f0c0f98c890f92 0x1d9402a8107032e 0x1bd45b780b1005a 0x36e4218b59174a)) (q (w 0x16b41c6833d18fd 0x1f222f0c1070f86 0x1784300820d1912 0x2e9405886f501b6) (w 0xb45ac876516de 0x210c08381970f86 0x1f241b18736805b 0x1f0c57386010eca))))))) (q (q (q (q (q (q (w 0x2e9437a8b6f0162 0xd8c0b481d681b7 0x236c1a48ba501b6 0x65c42187c3005a) (w 0x1d92016c1070b8e 0x12fc0be40db80aa 0x2e940eb80ed0806 0xbe4177837704d2)) (q (w 0x16b45cd86d313c2 0xb40298b510f7a 0x210c2e381970f8e 0x329a016c7c3020e) (w 0x9a64818bd30456 0x74022846d0cdd 0x2e3c2218bbd091e 0x7620d88bf10de))) (q (q (w 0x1162d485a31371 0x11b609d8ccf1319 0x17863e2863f1265 0x1fe151807f043d) (w 0xd241a5823b18a1 0x200c405460189ca 0x2c60347378eb2 0x200e1528a888f8f)) (q (w 0xcae2e7832b0795 0x26364c489e3091d 0x364a4dcc5670d39 0x2184307480d901a) (w 0x16f24f0c82d10c3 0x3d41ac49e39b4e 0x7ac30f85e50c86 0x16da1acc0c70612)))) (q (q (q (w 0x176c2f183111a36 0x1e643ad879f072e 0xc4615482af0532 0x91c1ac808112d1) (w 0xabc3cc875b0f3e 0x3cc38742a98552 0x61c03b807b0622 0x192c32285ed0db2)) (q (w 0x1de1cb82a906e6 0xd642ef83570bfd 0x61c1b8807b018e 0x91c12186130c8a) (w 0x1dc1ed8ac30ca6 0x1e643ad879f072e 0x194c30989cc80ef 0xad403b87a280f7))) (q (q (w 0xe5c03d8a3f07b2 0x142c0d188fa80ef 0xd3429c86250aa6 0xad430f87a30b62) (w 0x90c1848299055e 0xdcc1b88a3f07b2 0x185430988770ca6 0x1e7c3ad8077030a)) (q (w 0x1de1cb88090162 0x1dc68586e10309 0x53c5864077872e 0x1ee65f8a9f0292) (w 0x652063ca91000d 0x1a0cac1370122 0x90e2ca81a3958e 0x2a2154c53b0d95))))) (q (q (q (q (w 0x1bec02f8197033e 0x12ac2578115008e 0x105c237848f092a 0x1a8c28483fb07fa) (w 0x1a7c32f85f50cfe 0x14640ff822504b2 0x147c4b98a131266 0x231449286b90b2a)) (q (w 0x19e433988bf0bf6 0x14f4060830510f2 0x22fc14c8608808f 0x14ec2228b6309fe) (w 0x7840f781ed08b6 0x1dc45c981e716e6 0x24ca023c0a3008e 0x1ba202fc6b9054e))) (q (q (w 0x23fc2f0811d0396 0x17e35c853d00be 0x39d4149809b008d 0x146426a82990482) (w 0x39cc29d89731266 0x16c435c8673124a 0x111445f805f0162 0x67c423853d060a)) (q (w 0xc1422288bf0d1e 0x12ac4b840478a7a 0x2314074849280bf 0x14f418284450ce6) (w 0x223465040a9808e 0x1efc52d87f701d3 0x1ddc26a85070ffa 0x23a42df8a131266)))) (q (q (q (w 0x14f418286fb1ce6 0x16c42ca8007091a 0x19cc49280470152 0xc1422288bf0d72) (w 0x29aa023c05f0a7a 0x224c054c51d0ffa 0xc143f485a3137a 0x1c24680310a7a)) (q (w 0x224c3ff42258b2a 0x342428e83c514d6 0x32dc6ed85a3137a 0x14f41828b4712e2) (w 0xabe2ca80070062 0x11e2468047044a 0x1fa2112c48d055d 0xaa62ca80070552))) (q (q (w 0x165400380a91379 0xaa43f4853d060a 0x1c2468031044a 0x1ff449940a98b2a) (w 0x284a112c53d060a 0x121c29d897311ae 0x1ae43398925044a 0x14f41828445117e)) (q (w 0x2c840e18014844b 0x892154c0ff020a 0x11e02380a900be 0x1f445f886f1319) (w 0x3264190817e80bf 0x1cac3ee858d0392 0x191c627898108aa 0x2c44d58461048a)))))) (q (q (q (q (q (w 0xb5416682c706d2 0xa6429b850b05a6 0x1c196848d0062 0x33fc42940a98b2a) (w 0x20ec6c98d59196e 0x1acc358863b10be 0xa6412286471882 0x1332112c4d50152)) (q (w 0x1efc02286f508b2 0x1ac432e885f11ba 0x17c27b42af8d66 0x1c4c26681c30d1e) (w 0x1efc02286f50f76 0x44202fc595000e 0x804078833b0072 0x1f420282970916))) (q (q (w 0x1f342228b8d00ea 0x22fc30186fb0e2e 0x194c32b85fd0c82 0x112c02f88450382) (w 0x148c12082471392 0x146c3c4851d09be 0x32641a682af0a2a 0x302416285650ade)) (q (w 0x16540038ac70a6e 0xe626a841b0532 0x8942168a270f7d 0x2b1c01c80b10c8e) (w 0x123414c8595000e 0x4d40f040398152 0x6740cd81d7026e 0x2a1401a8487058a)))) (q (q (q (w 0xe427f84fd1356 0xcb429b850b0152 0x23244e787c88073 0x1a3c32e88bf100a) (w 0x30440e184d30d32 0xcc202fc2990e06 0x1f2405889ab09aa 0x1fa402f82d5058e)) (q (w 0xdac20d80390e3e 0xc411f82990a7a 0xcb42ca8007091a 0xb1c42f8ba28073) (w 0x191c51f80b10cb6 0x17e14c87bd1056 0x281c3fb82cb1b7d 0x1f5411f87df00be))) (q (q (w 0x142c01c8a4b0062 0x100a01cc595000e 0xe402fcc190492 0x14dc02f40398a6e) (w 0x314c627890280bf 0x23c65a80cc80fb 0x1a042a68a91133e 0xdac2ca8007065a)) (q (w 0x1fdc42940a98162 0x28bc11f82990152 0x17c2858537025a 0xcb42ca80070072) (w 0x2a465184fe8153 0xcb402f850b0a6e 0x13f4241857c8153 0x1143d286f4819b))))) (q (q (q (q (w 0x4b62d483dd0f7a 0x4b432d885f1b19 0x4ac03b412d8b52 0x1f543f486fb0f7e) (w 0x15ec2d4899f025a 0xd3418b80cd1c5e 0x1f411f858d1932 0xb146598369145e)) (q (w 0x2a416382c10576 0xcb4285805f0532 0x14dc1b58595000e 0x330c00340398072) (w 0x2a61cb8d0a80ef 0x202c19b8333109d 0x25f2066c3970152 0x11d417b412d81ee))) (q (q (w 0x15e423a8a7c844b 0x8fe2c585a30c62 0x41434d8e5f1629 0xb7c298424781fe) (w 0x12c2018467087e 0x25e41bd82470122 0x64403a85a30b52 0x21fc01889d6848f)) (q (w 0x16740f3896301da 0x2c0c42b84030b1a 0x64c42682470af6 0x3fc08284850322) (w 0xabe59f887e848f 0xe74222841b0e5d 0x1a3c45f85131492 0x376216fc8e9099e)))) (q (q (q (w 0x1b9416f82f79256 0xc1447484cf0d1e 0x7340c689630623 0x16042ce82af0396) (w 0x1fdc180857b10ae 0x2c426a84eb03ce 0x224c2ec8b030806 0x91c07f8105090a)) (q (w 0x1654003836b0072 0x24ac3ed418d865a 0x72c5d742af9236 0x143c2cf8a0b055e) (w 0x236428982010a06 0x175c1b580b105ee 0x1b9445f86990c76 0xabe18284d30d1e))) (q (q (w 0x14c4277804f052d 0x351444581f90fee 0x13540f38403055e 0x91c07f8105090e) (w 0xdac2d489790bae 0xe4233818d0b46 0xabe1968595000e 0x2b6a198cafd09f9)) (q (w 0xa641c780b10a8a 0x13bc54a83e7052e 0xdac283850f0b3e 0x16f44a78062866f) (w 0x239c19b87f70a06 0x112c34c86930bde 0x250c08a8057099e 0x3174032819911d2)))))))) (q (q (q (q (q (q (w 0x79c1578403039a 0x3fc08284870aca 0xcb41b58039048e 0x6342d485a30bae) (w 0x1cd2031c595000e 0x34c43fc87db0d92 0x1a6434985ef11ce 0xb0c67f830509a6)) (q (w 0xb8c14f83010532 0xcc4283850f0b3e 0x16a403184fd162e 0xdac0c685d70b46) (w 0x12142ca80070072 0xcb407f8105090e 0x13a4180857c80c7 0x3fc03181fd09c6))) (q (q (w 0x1654003832d090a 0x12ac4f6406386d6 0x1fd447388970396 0x1fc4349869112aa) (w 0x36fc30784570c7a 0x13a40fd87ed15e6 0x7820c6c1fd03ee 0x120c2eb8505140a)) (q (w 0x4d4180857d0af2 0x72c0cb819b026e 0x11d406e857c848f 0x65c0cd805102b2) (w 0x67403a8446853f 0x15f4202830101ba 0x1654003832d0916 0x22cc0f742af86d6)))) (q (q (q (w 0xcc60c78a051486 0x27ac0ac888b162d 0x143c6298331033a 0x15e42eb84fd0a0a) (w 0xa7c23a84830602 0xaba198c07b048e 0xcc4269868f117e 0xdac0318039031a)) (q (w 0xc142ca8007065a 0xdac123829f039a 0x18c01c818d00f6 0x91e1968595000e) (w 0x16d4524839d1b91 0x1d40ce81151cba 0xc14437889705be 0x133c0e6868f0d22))) (q (q (w 0xabe1b588e910fe 0x14c421f80b308cd 0xfac1bd83c102d6 0x72c0cb819b07ce) (w 0x16042c5859d055e 0x1ec0188403048e 0xcb40318039031a 0x10fa059c595000e)) (q (w 0x10fa123c37b1546 0x674039815900b2 0x168c54b4073848e 0x73423380730a62) (w 0x163467f8225053e 0x100c01880b303f2 0xe41b5818d00f6 0xcb42ca800700c6))))) (q (q (q (q (w 0x122c2b785d880e7 0x111a059c4ed09d6 0xdac12a80b105ee 0x35020c6c6e5117e) (w 0xc14223807505ee 0x1262112c1cd160a 0x111c2258d4304e6 0x1b94112819b00ea)) (q (w 0x23a4267868f117e 0x66c09b80a2844b 0x72c44689d9032e 0x102c27c8975044a) (w 0x122c2d085bd080a 0x175c2d1856f0aca 0x138c54f84d50072 0x1c03180730166))) (q (q (w 0x1c44a242258b2a 0x216c40d40718396 0x91c2d98c9e848f 0xbdc28988d9066a) (w 0x18ec2f788bf0dca 0x1a6434783050622 0x23a44e584cf039a 0x3b42de883d00e2)) (q (w 0x13d424584750ad2 0x89444985d90162 0x100c01880b30fee 0x1cc26a84e3153e) (w 0xdac2ca800700c6 0x48438240638072 0xcbc596835306e2 0x1a6432e85ef07b2)))) (q (q (q (w 0x23a460a84cf11a6 0x1b945ed40738072 0x20ba059c4cf0d1e 0x2c428380b31502) (w 0xcac449851d0fba 0x168c2c589bd1a12 0xe41b5803100e6 0x165400384d500c6)) (q (w 0x3fc0a681e68167 0x11c403d8963020a 0x387a0a6c4e30b52 0x293a112c30114fa) (w 0x9c402e868f0106 0x18fc1e6826709a6 0x5f40588191060a 0x3b4449818b049a))) (q (q (w 0xe442b857b0b1a 0x4dc112848500c6 0x3fc08281e700d2 0x100c0a680b30062) (w 0xdac2ca800709c6 0xbdc222418b865a 0x174112c0b10832 0x5f41e682671242)) (q (w 0x89202ec36b01da 0xb84027843f0526 0x1740fa81f90a62 0x134c34788bf0dca) (w 0x33c23383050322 0x62c2eb85a318ba 0x3fc0f38069026e 0x13540318039020a)))))) (w 0x100c0a680310166 0x1654003832d09c6 0x9f 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,282277834196421956409000976398),(2,3874194599633979097127),(3,1982578),(6,1026919682631073927),(8,1026919682631073931),(9,1026919682631073939),(10,657604719695413264),(13,50180385222982426264936842372453842978),(14,1022573232461648808769395114018),(15,1022662087549966119252370128927),(17,7674638260567306018956),(19,1368201),(22,7084391998050771615808),(24,16309264602),(25,109413756493959),(27,59848654113911427862478983),(28,16173719607),(29,34458075451054643522895906),(30,6752310067930112245898),(32,453138950417373309717425946650),(34,9261360005271272529984),(35,48060114500931528683872270),(39,68612407007842519308754976),(47,1974448),(49,7121159338122912653344),(51,102816619585687),(55,626473225306158197038409457805),(56,66498484113164672034906260),(57,623987673341252995015791534112),(59,16980516978),(60,50475051297868320851886094),(61,8966144560946620915862),(62,1085492866602860712),(63,8782530966338704681682979587874833),(66,122406174417886809864421391),(68,950361788171845811),(73,1135026963468754974),(75,3874140545991747928098),(79,8892357563211104788655),(84,86745039536134485736423450),(88,1425454),(89,562090670159498872406004916256),(90,4169401050507298209823),(94,1581239),(97,136128400686889749762659555718424179056646),(99,15973703794),(100,842269349062525062),(101,1967621540026938168771480431853585),(102,309512515282083773737479692314),(104,8117414168128933568652),(105,66497524733845255006347404),(108,1135009369000632363),(109,7490242865328479584320),(114,11806740428032691372064),(116,58337312412494697623429216),(117,8117409665079062012051),(125,747804641768571413518958575622),(133,9335147001362890719400),(137,16174940336),(140,65893320069440622379532320),(141,86871887847455),(142,7121091799523812155408),(143,73450656126184428645122202),(150,29319402852422124786892825),(151,27808651491859996669722653),(152,1022417731935420554),(166,8966140057348537237663),(173,36558191914900458220800452084559372427),(175,1445708812069117983),(176,8701433523733667265032464413892622),(179,1504262204294520846),(180,68916852234211894783967389),(182,864776898751496253),(184,237502095695904),(185,8892357570357997478059),(193,981884780364947479),(198,562186019493735814010149086661062037127227),(202,5903674262249538723979),(208,124256559382697),(209,16174768242),(210,11806208973589243486237),(215,125906967576609),(221,9335178533706638016542),(224,9664208929),(238,869298094524981393),(240,91819019944070),(241,94018043199622),(242,98416089710726),(243,124804368777350),(244,1657522582549143597),(245,14905419600110310195234),(246,92918531571846),(247,95117554827398),(248,99515601338502),(255,23757471843),(259,1324087979945549830),(261,14508844018487257410486286),(266,8855419042361449373723),(268,833264349032538255),(270,101167352160403),(271,71946493676246668789299004826024402958),(279,1089973376486105234),(282,37783101241484723941138464),(286,8597119583838905966732),(287,9335147000263983186102),(289,16174768183),(292,16174915760),(297,95669055742090),(301,16174940333),(303,64475265903537215234865257122017591328),(308,1085497267736461486),(315,9298239982621621100591),(316,71333560175304735051579531),(325,4612194978515554402333),(327,1139540462862303419),(340,5866744738157469376545),(366,1080969475564880016),(370,11585118260682304167978),(371,986391685037818015),(372,37783174879836731571675161),(373,139102986395829),(374,86867861430287),(376,1072111387911702669827462397966),(378,13024225536897521778720),(379,109415830104112304046333967),(385,1089971177462849682),(386,16107307089),(389,4169401060405855649818),(390,37783101264010968347967517),(393,716158662750683281),(415,3357667726979594665998),(417,96768365936673),(418,3712121714298234006444545384112154),(429,1094477526137757871),(431,86446239720617418101612558),(432,1126033512673534099),(436,15369502902),(438,100617193595030),(444,563003285842419729),(445,14631395471),(449,71937986137575208193802382),(456,104581381537565557044248668),(467,117270416639030957860732957),(468,2515266397298923014271456770277404),(483,9335178534809303949469),(487,1504246260704862239),(490,106115220611105),(495,842260552030011537),(511,14499591248083033849922),(515,98416962232458),(516,179225227747334),(518,1657386792527667271),(520,8891893646812101476381),(521,7464206541236678970823413623783458),(522,105565331021888),(526,75566792796825545340256426),(528,86446239720617418101612566),(530,86871284777103),(534,9298140900133431935023),(554,562999985160142877),(558,1585329197751541792),(560,132506453680273),(561,16107839691),(565,6419800242508404088858),(566,986376289995956359),(573,1080983763846643793),(574,105563720744993),(575,125356876423337),(576,34155733405747540530479118),(587,9224439510927440191642),(589,138553095848011),(596,508960088904695822),(600,123323420671525002857168928),(602,122408351372412926619615298),(603,5132068673496107380241004566536224),(610,1288047087694561297),(611,415996215951816120403678511153),(619,1982691),(620,53328394534929),(624,130304208887976),(635,3579082722149448949774),(644,197919140020264),(646,132505111232681),(648,132505111224489),(649,12323560080300103925774),(656,133053189316759),(658,824246703410618513),(660,9335178533709792256157),(661,1085495067303846033),(663,824246703410520199),(664,138554573168812),(665,131957301805228),(666,2398346975798534291481),(675,1139543208419901470),(680,66497856865310574325678220),(685,7464553207369674281036537576431696),(686,2535585955985303143781221217329166),(691,986376289995858059),(693,828762947421618314),(694,8855148785700870299673),(696,1094507215837356207),(697,9298140900131283918875),(698,1504264402646474766),(708,1837532977048485940),(713,8781487944834846146698),(715,26106282038),(717,96718677764131256539545629),(734,1099005867662516396),(735,1630371792168960091),(736,1130536013192208592),(737,119857371242526),(739,1094477526070411414),(740,34155733486830477711368224),(742,16980517057),(745,133606837510325),(749,14351864145614343323654),(750,106114214789265),(751,14499438098204019736582),(752,911196411547415071451892940847),(753,14315123789751604543522),(754,14942159955973048975366),(755,12765709902292852555850),(756,15089887040847405711394),(757,34156139337718097458356256),(758,3514655),(759,3547451),(760,986375739971518560),(761,202865264607246),(763,29319402820896926455676940),(764,3514641),(766,37782510941170765541015584),(768,8597025012095827361942),(769,3449113),(770,3514649),(771,100617260703894),(773,1071980969417171119),(774,3318043),(775,193521630584864),(776,1080925487582617655),(777,3383583),(781,75566792796825545541599402),(782,3547423),(784,4169432588352093552672),(785,1135036860281618544),(786,26307608630),(787,27112914998),(788,27381350454),(789,3186983),(791,2028448957264014187361745860968463),(792,139104530219218),(793,4169256924873861890079),(795,3481903),(797,3547439),(798,4169401059853952352285),(799,1080969473349263407),(802,3383611),(803,4611978784842451386415),(806,1139531666702352588),(807,106115489980585),(808,80273610948675),(814,3547457),(815,3187043),(816,1080964526017429616),(817,213859844022278),(818,8855455065113705185334),(819,15053052125886106181698),(820,3219811),(822,3318087),(823,21763284487978060213207046),(824,3023183),(826,3481935),(827,3514703),(829,3579082722150455705617),(830,65892286772514129080172558),(832,12886196257),(833,12802603372845937917984),(834,594258974968924936721473552416),(836,3514715),(838,711649014735487006),(842,3023201),(843,7084247865269100265536),(845,1080944184179867760),(846,702641815480746012),(850,105563720646689),(853,4612194975768184848432),(854,2973999),(855,3615976219646072799274),(858,103916131229862),(859,95660800303119),(862,5132014196880787449167304770969614),(863,3394610781114079592462),(866,289712427452904645289872523298),(867,111230030706492458335535158),(869,16980533486),(870,1026919683100868776),(871,11806208973589243494429),(872,9224218816401005461676),(873,9224214307853307166858),(874,1126015917870137491),(875,13355929138811495735323),(877,1878069771338743868),(878,34156139261156903793066016),(879,8781213191168085155900),(882,3383659),(886,1080950778497736734),(887,72842392754699580916326432),(894,810742502202146832),(896,11142342363015744405542),(901,80273610948632),(902,15168102569),(910,27506087995559712257204238),(913,2951812335760220307470),(914,139104530235611),(923,309512515282083774287235506198),(926,2730433392477196206094),(927,619036518643388704525888225426),(935,72543592668941800251326490),(937,4868253721609369236536256702439450),(939,1657393389933232225),(940,11806479192865622130720),(942,819735405792378934),(944,837749804301860922),(946,864771402066083904),(947,132504104542368),(949,981864992377716826),(951,80273610948704),(952,125903880405126),(954,34155991687204313848209440),(955,1657386792527601681),(956,2048241),(958,1135006073687965820),(960,601707171482019217629267410998),(963,16980074671),(965,133056477577287),(966,133604757168309),(967,16174653521),(968,477901379161649354257208656018),(969,1094495117921018006),(987,15200626059232449781792),(995,8929061901823173116039),(1000,72543592795050290425626654),(1006,15570804917),(1011,2398324453953180532767),(1015,9224443999681512857773),(1016,139103590629490),(1019,133606233612469),(1021,4612208495364301086752),(1022,783705507583754289),(1024,1504264404458881094),(1025,34155991763773754454695968),(1026,100954603745421208274419759),(1027,1585320400517603353),(1029,10551947470165694996502),(1030,37782510941170765339688992),(1031,1292568830941724704),(1032,837722313356206107),(1033,3383599),(1034,1585320400517603359),(1035,1589788262728417302),(1036,13577366650332568363025),(1038,8855148803293056737310),(1039,3579082717203525926941),(1040,19647258394225192691089440),(1041,1059731987518848873676346228762),(1042,15302533323),(1043,1139536064748863690),(1044,106115490029744),(1045,981890278393331745),(1046,11806425149669892284448),(1047,8855419025868775497821),(1048,2482463),(1049,8855301932278463569979),(1050,10551785325185745502233),(1051,10551947470165694996494),(1052,86441775180659589822799886),(1053,1360119526280519694),(1054,139104530170029),(1055,8892199938323725557814),(1056,34154552733070276901994527),(1057,100615985512590),(1059,12987070839973862924320),(1060,1364608281359892494),(1061,10551974489564368805902),(1062,7121280982050149761170),(1064,34154552733070276633559054),(1065,9298244505467333542065),(1066,127558516924591),(1068,19647258394216945615552526),(1070,55011991514685236757053486),(1071,3514721),(1072,176479200354336),(1073,1445708812874547232),(1074,29319845686888028321480733),(1075,2744623),(1076,1292586425543950368),(1077,10551785333982039891993),(1078,1932159145617358880),(1079,3383643),(1080,65889999304173803878563857),(1081,76472675527300427052908684),(1082,96718677547955176427749399),(1083,3416379),(1084,1504281447962853390),(1085,4612194975768923045914),(1086,1134987379708313724),(1088,106115020226720),(1089,9334894776144392233133),(1090,86447051359343367692869664),(1091,112159985057926),(1092,139105000005852),(1094,869290946961080477),(1095,1139516820342284448),(1096,100617260753046),(1097,2048175),(1098,139103523545307),(1099,3416445),(1100,109413756493990),(1101,139105000005820),(1102,788217906391629963),(1103,1071980968410489001),(1104,8965964399369407094918),(1105,137455262802098),(1106,9335178507319298637978),(1107,1094477526070452363),(1108,12765583798203610259485),(1109,14508844018487257410519054),(1110,824241204979908742),(1111,842260551895662682),(1112,1126030213669077197),(1113,788217356300238987),(1114,5111761497232619485836952142610448),(1115,139104530219186),(1116,16980492507),(1117,19647258394225192422604814),(1118,120407261962387),(1119,3383631),(1120,1508759207657734176),(1121,436893149017931790),(1122,3416411),(1123,138554102481008),(1125,5132043909858622607816467296936107),(1126,1085473624679514269),(1127,127556637876399),(1128,100617059385486),(1130,1139548160785875125),(1133,842273746773524627),(1134,96721149956632892974497840),(1135,8781492448984833335435),(1136,9335133469124001595504),(1137,6715047224131853737998),(1138,1876152),(1139,3481969),(1140,138553096110173),(1141,11585118260681767100442),(1142,8855279414832968810608),(1143,19647110820272602746191886),(1144,24294293571),(1145,1126020317459988618),(1146,3121515),(1147,720663362091008147),(1148,475406757559489587491872391193),(1150,52592479420745180185362463),(1151,13577366650331427512367),(1152,720663361889640587),(1153,16175087782),(1154,1360119526213337102),(1155,19647258394225192691040270),(1156,237499880882190),(1157,1139544860908855483),(1158,19647258443765338347929626),(1159,6863008486290155315225),(1160,990912328639144095),(1161,37783101241481424533692442),(1162,14020088509751603503133),(1163,1126020314104586387),(1164,120960977428627),(1166,3984830019282997207066),(1167,1139548160517701813),(1168,1071960626908471438),(1169,1630362444843409455),(1170,3416427),(1171,1139548159443050557),(1172,1950091627960090666),(1174,1080943079768596527),(1175,1711436585461579836),(1176,133605361270938),(1177,1657393389933035568),(1178,7084252354570109820987),(1179,14094229639),(1180,15302631633),(1181,120407194755214),(1182,7084401006900703273116),(1183,100615380688935),(1184,864793387331870763),(1185,7674714816812162318475),(1187,1094477526070509718),(1188,1094477526070542490),(1189,1139544312495177905),(1190,114857251004273410274369596),(1192,1139548160517701693),(1193,3579082717203525926944),(1194,810742502202245148),(1195,1099011914909311159),(1196,8154384215269987958920),(1197,16980336815),(1198,157786428899360),(1199,436899193714614294),(1200,133605360918667),(1201,1126020317460406426),(1202,120409074024595),(1203,1558298803491299357),(1205,1126020867820241100),(1206,11806479192865420607517),(1207,8892402627795620307104),(1208,508960090381434894),(1209,1630371792168960074),(1211,8892402627796626956433),(1213,105563585519640),(1214,3579028655864109285398),(1215,3579028655864109285390),(1216,9298244511517264969869),(1217,10551803340134145040406),(1218,16309403835),(1219,1139544862452711644),(1220,12765709902292852490266),(1221,12886081569),(1223,102816619479187),(1224,194069171617862),(1225,436893149286678560),(1226,1126002722589589565),(1227,1657386792527921249),(1228,1139513521471742109),(1229,1139516820946149533),(1230,11584965138294637977631),(1232,72842392754699580916334624),(1233,132507124867248),(1234,563003284097794077),(1235,1080950779504091151),(1236,4169450606599229636688),(1237,1135039612416606382),(1238,139104530268344),(1239,13577312604388260847663),(1240,1562802403186180128),(1241,1135009371148263485),(1242,1071980968544755881),(1243,102816686727334),(1244,542266100106548402828392579100),(1245,1135039612551143632),(1246,139104530301148),(1247,12214755424),(1248,1080963973643771961),(1249,3579082725450802528270),(1250,824246153520488583),(1251,1085468127255666827),(1252,16175169744),(1256,9335178535360402260172),(1257,123617277192009961460531234),(1258,4612172457219889520669),(1259,8117288055794293702795),(1260,106114483200145),(1261,309519165813032273038830600224),(1262,4612095863587745275918),(1263,11843593371688433352735),(1264,4169401045560099987488),(1265,9335151504413634830508),(1266,626473226486808365650958237870),(1267,626473225859619067144833482926),(1268,8080538682834816122944),(1269,981886983818403975),(1270,940945658153457411926734372944),(1271,3579082731496304541713),(1272,1094475876803010707),(1273,1094495670428213395),(1274,1139540462862344379),(1275,86867928686625),(1276,14094090375),(1277,436899743470403601),(1278,124526480584163924321730640),(1279,842260551895662620),(1280,19647258430245742634549270),(1281,9335178535359059812509),(1283,138554639917225),(1284,720663361621205127),(1286,824246153520504977),(1287,1445724207648178236),(1288,1085473625619144864),(1289,1657393389933232208),(1290,1022614038431003756020789370922),(1291,4169450602747650113553),(1292,990912328303599755),(1293,12765709898993713274909),(1294,96768768483463),(1295,14094033031),(1296,9224398977979896799386),(1297,130857454813223),(1298,5570617367),(1300,139103523545245),(1301,2744641),(1302,436899197003284512),(1304,1711436585663078492),(1305,1085473625686147217),(1306,9334894775044343546003),(1307,1139548160517611708),(1308,123616834470152191827386402),(1309,869298093987963025),(1310,139103791669429),(1311,11806479192865622065184),(1314,14094360711),(1315,3874140543242431954978),(1316,4612208489316651335712),(1317,16309428443),(1318,111230178284951948858630252),(1320,8892267494516890919078),(1321,1139516821147566234),(1322,3579082717203458818077),(1323,75566792792319196128297106),(1324,29319845686869884500394006),(1325,15168037033),(1326,828762947421692051),(1327,75564800543957036943392939),(1328,1094477526137757862),(1329,7121235940555579719776),(1330,125359158419613),(1331,14020354227077420752956),(1332,6752292045284460085382),(1334,8929061901822569136274),(1335,1080969470195408960),(1336,1089973376687267975),(1337,8965959888621007880326),(1338,436893149286367246),(1339,15302631627),(1340,1094495119531794579),(1341,9298244511517264969931),(1343,869298093987979421),(1344,508966138500882464),(1345,2028404386283927206967234424619014),(1347,16376062121),(1348,4169432588351288246304),(1349,133605360787591),(1350,1080966171660525626),(1351,824246703410593939),(1353,16980492475),(1354,53198934889708114599313542),(1356,1139548160986931347),(1357,138004884373702),(1358,76473782548160516921622733),(1360,702614324535320603),(1362,1135040162575089844),(1363,9334921798841533825192),(1364,465519862336850895075680575627),(1365,1071980967940710535),(1366,87421510336647),(1367,856711332602670283501880361034),(1368,6715331001493094449206),(1369,563003284097728541),(1370,111228296676484996410474557),(1371,309514329630138468605683433504),(1372,37783101187441528345460753),(1373,13023910258534991126560),(1374,123615100291544634567647238),(1375,114859759342597481028821024),(1376,117269494144196338226946082),(1378,122407096840658888262115334),(1380,3579078213603831447581),(1381,11806208973589042167833),(1382,122105197422654854925770786),(1383,1126002723327918234),(1384,819754099772031030),(1385,9335178533710329249949),(1386,1080943082922696719),(1387,1085463728873414798),(1388,8892402629996925550791),(1390,1589821252104241226),(1391,3579082731498653696032),(1392,6899902026121131114550),(1393,1094478076094660755),(1394,133605830910133),(1395,133055537864839),(1396,7121294492848293650486),(1397,869295894964723857),(1398,465521978731857021866966466700),(1399,7121294495598012334134),(1400,16309248175),(1401,134156727894235),(1402,708167595643264569336741994510),(1403,1139536064748863642),(1404,1094498968963309715),(1405,1657454962584191024),(1407,716155363678830688),(1408,98416425255046),(1411,8781487944834846253198),(1412,133605831172274),(1413,133605831172277),(1414,8966135553747634798738),(1415,75566792792319196463841419),(1416,101167352111254),(1417,8781438389294415822982),(1419,8781668101465398689926),(1420,106694824744848143994814544),(1421,1130523909436071979),(1422,599229174824033439647664390290),(1423,102815075917971),(1425,16175104221),(1426,539789612650045368271395602446),(1427,1130512370671730834),(1428,37783101264017566827151392),(1429,9335178535358925602972),(1431,8043618185727237677083),(1432,96718234826095207838384153),(1433,13577312604387119996975),(1434,85222285762590),(1435,986391685037899935),(1436,1139531115805270173),(1437,109417010893940339705135195),(1438,133605495488666),(1439,720663362090942603),(1440,702614322790277145),(1441,86871082655759),(1442,1657386792259026961),(1443,508960089173131278),(1444,1067457027952148576),(1445,138004280074406),(1446,8855274911783164182555),(1447,1585335794820972573),(1449,1139540463667871925),(1450,1504264404458881038),(1451,864777994169081871),(1453,1126020867820241035),(1455,837768498281513018),(1456,986391134678106271),(1457,71939498793112749145948328),(1458,56826413423925238221193362),(1460,810742502202261534),(1461,4612194975218428936206),(1462,864790096045736000),(1466,7084391984856363483200),(1467,986399381686542483),(1469,100066162270238),(1475,869293696008462448),(1476,716157561896435770),(1477,4206303533759142887458),(1478,183624549400646),(1479,183624549400590),(1480,87971601817747),(1483,96217939001479),(1484,1126020313701834890),(1485,986391134476787871),(1486,824246152782233734),(1488,1026926830329102471),(1490,824246152782291087),(1492,109412078534791),(1493,52594139911488624389079174),(1494,7121217923957510086752),(1495,1135026963334570077),(1496,819734300642893839),(1497,6936818046562083356826),(1498,139104530301116),(1499,869297544769216672),(1501,106114684625056),(1502,190221686366234),(1503,1139544861982433437),(1504,1071953480082710663),(1505,8892141388779454971934),(1507,1585329197751697440),(1508,1071958978312134825),(1509,8892141388778314014750),(1511,990912328639144093),(1512,837769589873303595),(1513,16175169712),(1514,16174784685),(1515,133053122068510),(1517,1630362445313171503),(1518,9298140884736309698590),(1519,86871888371745),(1526,5866771760855215292512),(1527,1139516820946280621),(1528,1071953480082833547),(1531,869296444452093982),(1532,71937543343651597648478342),(1533,842273746303697030),(1535,8781492448984833450123),(1536,75564800543955386132258950),(1537,1080963972637270070),(1538,7121262966551994310710),(1540,16779190447),(1541,837701420219359255),(1544,1134986279256858705),(1547,1139531666702287002),(1548,132507124932784),(1549,101167351849095),(1550,1878069771674288188),(1551,4612194978517769224224),(1552,824246703410618515),(1553,1094475325906346131),(1554,601696894284332867983982583872),(1555,4929100957977402469016370397888576),(1556,1630371792168960042),(1557,508960090314293280),(1558,7084252339176946802713),(1559,869297544030838929),(1560,788217906391654539),(1561,1099011915781652647),(1562,869295895300268189),(1564,79172421288017),(1565,133606300934298),(1566,127555631227030),(1567,101167352135855),(1568,199018182041642),(1571,1094478076094898346),(1575,124806650757288),(1576,8412557571359201657000),(1577,1026919682631073959),(1581,15973703867),(1582,87421711687819),(1583,1012654900665982928595003260938),(1584,990912328102273181),(1586,619038935314314707081465405594),(1587,6899906541816393212058),(1590,1094477526137757831),(1591,101167352119471),(1592,139103590383803),(1593,6641625096034969722911),(1597,8855148803289835233310),(1600,101167352037511),(1601,138554707026089),(1602,101167352111263),(1603,194069909864462),(1604,76472970648196653763477643),(1605,133605361016971),(1606,98967590600728),(1607,986394431937814670),(1609,1026919682631098536),(1612,16376537272),(1613,14630518859),(1614,1139516821147631786),(1615,1414163272303001647),(1616,98967590600800),(1619,1085491767225467048),(1620,1071952929722081323),(1621,16175194158),(1625,10604380193),(1627,85771571437601),(1629,2951812344557387202574),(1630,132506722255014),(1631,133605965389978),(1634,34155733486824979280683033),(1635,1504242962169978911),(1636,10551803352778528759833),(1637,869298093987979409),(1638,833264898989719648),(1640,11806425149670160719904),(1642,11806208974138932191257),(1643,197919140020263),(1647,13356005721448120803375),(1653,6863017558368784269427),(1654,37783101264002722010882080),(1655,1094495670428459155),(1656,788217906391629969),(1657,106390084321065885076029457),(1658,97318457401482),(1659,1126006022265364637),(1660,117570471193471488694116358),(1661,9298244511517264707755),(1662,7708172398800109184398200809152538),(1663,106115020087453),(1664,869298093920854161),(1665,309514329630138465305336471574),(1667,10588723865274101784601),(1668,139104530170044),(1670,8892168412026620747834),(1673,1080950782457413665),(1675,106115490029728),(1676,14020088509750865256508),(1678,11584821020907001929754),(1679,1360184397399375886),(1680,7121294487350735511648),(1682,133056477839526),(1684,5387097863744825712655),(1687,2048046),(1688,1657386792259428400),(1689,10551947470166701637663),(1691,1360113478899417105),(1692,6973711533059362496566),(1693,4169401035662884593686),(1694,623997344747949569275357003930),(1695,14206428078128464511811598),(1697,131951059804241),(1698,13288988841),(1700,819741997224288271),(1701,1288055334098952214),(1702,1139514622124294240),(1703,8892357563211104788625),(1704,137454323122290),(1705,2398346971401226027025),(1706,828762946549137542),(1708,864770297587687439),(1710,34156139337732941200875552),(1711,4169450606599229636640),(1712,91280983642259673844105254),(1713,1558314197057232922),(1714,9298140877039728304144),(1715,14832771216),(1716,9298239962829606625341),(1717,8855419025868774957083),(1718,34155733486830477442932768),(1719,1585388571379499040),(1720,101167352119342),(1722,8929296112644034846889),(1724,792357796324418850233786949664),(1727,301758769300455438),(1728,1957934),(1729,1080962878159519856),(1730,9298244511517264814256),(1736,139104395854029),(1737,1585335794821455904),(1738,4612208498112744611866),(1739,1026919682966642856),(1740,8929251052458102587560),(1741,10551803340134145040398),(1742,58337533795946528882434106),(1743,436899193714614286),(1744,1080959577744998449),(1745,1288112509710237727),(1748,1288114707726852113),(1749,9335178535360402038965),(1750,106114214764689),(1751,1080966172666880043),(1752,43525941701104616088141871),(1753,837756396002205711),(1754,133603213631623),(1756,58337459954917691727519774),(1757,1080969471202172961),(1759,981883686357368922),(1761,133605428519114),(1763,869298093786652817),(1765,6641602578040792817697),(1766,1139516820207952017),(1768,9298239962829606887517),(1770,34457743432180414600708127),(1771,86871083065377),(1772,981863889644150799),(1773,9298140877039728304161),(1774,1080949679992872993),(1778,56826155070416369027793036),(1781,8043649714780571410522),(1782,13356005721447651041327),(1784,102816686727315),(1785,131405733748886),(1790,7084198295981418356761),(1794,235852828254240),(1795,8929174493463661822102),(1796,131954281152545),(1797,5718927555996428787734),(1798,1504264404459020358),(1799,16980517051),(1800,75564800543959784178663558),(1801,7084337941660902310038),(1803,13614206068893428342816),(1805,986388934379659398),(1806,1139531116342124698),(1808,824254949747802251),(1810,1085468127255675049),(1811,837748702038335546),(1812,1126033512673271955),(1819,13577312604388730609711),(1820,39548995546995263852230228404205830286),(1821,14093967383),(1823,563012079788089361),(1824,87971601719431),(1827,14020088508101262057501),(1828,176478864818250),(1829,8855279415932480438384),(1830,1080950780377014302),(1832,11677196303),(1834,1022419930287661190),(1835,16107798640),(1836,14161445013),(1837,131949784834144),(1838,12766281925968196763674),(1840,3357667741824142663694),(1842,1134975279509528599),(1843,12323406931515232796736),(1847,106115020095645),(1849,138554572120160),(1850,15168036999),(1853,183624549318670)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2546959 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x134c21f818d0d1d 0xb74233830506f6 0x4dc4598c5d033a 0x102c27c81e700d2) (w 0x175c2b7848b080a 0x2cc26a80630072 0x138c201814d0062 0x13c2ca8007065a)) (q (w 0x1b9417b883a80bb 0x134c34c868f0c76 0x33e01c83050c7e 0x2c406781c90329) (w 0x135403181371166 0x138c201814d0166 0x13c2ca8007065a 0x33c0e48a088317))) (q (q (w 0x1740f388930162 0x13c05984d500c6 0x138c201814d0316 0x1761968595000e) (w 0x13540318313019d 0x100c0a680b3026a 0xcb4027805d09c6 0x230a059c595000e)) (q (w 0x164c03a8099060a 0x13e427a80b30162 0x17423a848b080a 0x1654003804f0316) (w 0x1c0a027c03906d6 0x1d641ee87f9056a 0x1c7c55c86e680bb 0xe402e83530e36)))) (q (q (q (w 0x1f0c03d8e6680bb 0x24ec09a807280f7 0x13c3188063033a 0x1654003847501fe) (w 0x22fc02e807a8167 0x134c34c868f0cba 0x10140598099060a 0x11d407f848b0c62)) (q (w 0xcb401c8595000e 0x1b7a03dc04f00c6 0x147c20d89890dae 0x1743e287c90f7a) (w 0x1a3c32e886f0dca 0xe418284d30d32 0x33e11f8d088167 0x1d9443e83970dbd))) (q (q (w 0x2cc62e869b0ed6 0x2c3401880cf00e6 0x1c29d8e7500f6 0xcb401c836b0b2a) (w 0x1d9203dc04f00c6 0x2ce43e869b19da 0x390458b848711ee 0x15fa0c5c1c918ba)) (q (w 0x1b423a813501a6 0x39041b484030166 0x7240c585d718ba 0x1654003803100e6) (w 0x13c031832d0072 0x23ca039c07b0162 0x11c45868149001e 0x33c03940b38b52))))) (q (q (q (q (w 0xdac02780b30062 0x1ce1968595000e 0x239c02e85e10f91 0x134c34c86930cba) (w 0xc40678073060a 0x13c03d80b10166 0xdac2ca800700c6 0x3282027c32d0072)) (q (w 0x33fc02ec9d91b5a 0x197459887bf00c7 0x38fc6f686fb0d66 0xc406787e9085a) (w 0x1c5c01c87e50162 0x1c1b580b30faa 0x1ce196804f0b2a 0x72462e8bf90335))) (q (q (w 0x72c074407b8132 0x1bec55c87bf19fe 0x2754398807b060a 0x326c06787e91ce6) (w 0x14ec73a8a5b0062 0x1c05987d500e6 0xe43f2836b0b2a 0x1fa2039c04f065a)) (q (w 0x248453f40d38d96 0x159428385bd0532 0x1efc44989330a7e 0x1bec02380751572) (w 0x25cc37286b9060a 0x147c4ea873109aa 0x326c3ea80390fca 0x1f8c2018073029a)))) (q (q (q (w 0x1654003853b01a6 0x1ea074c04f065a 0x1cc407481c91c82 0x14ec069851f13aa) (w 0x1f5464d80390fca 0x1f8c2018073029a 0xcb40278595000e 0x10b403186fa80f7)) (q (w 0xdac06986cb1c7e 0x10b402e86fa80c7 0x1761b585b11c7e 0x1fa42c5883d0b79) (w 0x18c27587f700ba 0x1acc32e8b310f7e 0x1ec05882450a36 0x13540a680311936))) (q (q (w 0x1f942ca800700e6 0x1f8c20187170072 0x2e2a027c32d009e 0x91461482e503be) (w 0x1b9436185ef0b2a 0x14ec305405d8d72 0xa243c5844680c7 0x22345af407380ea)) (q (w 0x6740e589ea80f7 0x2e42074c1050336 0x19c45a2418b8396 0x284411d8b62831b) (w 0x14e460c83eb1102 0xdd449f82848323 0x185430c88770c6e 0x77c28b4195830e)))))) (q (q (q (q (q (w 0x169c45241df83b6 0x8fe0e68198844b 0x268a0bac32102e9 0x129c4e142478532) (w 0x93625284a10832 0x10643478d6f0939 0x4540c387230c26 0xc5c448424d849a)) (q (w 0x99e2858cfa84ab 0x236a138c5a71811 0x2dd401642738426 0x14434b402d817a) (w 0x2aac11d8c268513 0x84c05e8c6f0522 0x167c637429f8a76 0x1e0c26b8855050e))) (q (q (w 0x14843c14287817a 0x3c53682af817a 0x14ec10982870b26 0x2f02143c0bd0f06) (w 0x31443008c01113e 0x92c1bf837706fa 0x14ec10987c3050e 0x2f43c184d710aa)) (q (w 0x365c5f8803c850f 0x26d410987c306ba 0x14ec26b8287187e 0x15d2143c0bd0f06) (w 0xae43e286f5031a 0x224418b8b6d013e 0x1d414c82af1622 0xa1c46882910342)))) (q (q (q (w 0x21540318507080a 0x14ec10987c309ae 0x1caa0c6c0bd0f06 0x1f243de815b13ba) (w 0x6a43658c3b167a 0x4435a83210e26 0x14c02a82bb1292 0x1d1421280a117e2)) (q (w 0xac14486f50f86 0x2f4612402b817a 0x27c2b8829e82b7 0x8ec0158891062e) (w 0x6340ad853b0f86 0xae05e87830426 0x4417984871121 0x2844e38bf10576))) (q (q (w 0x1f0c01588cf005e 0x84c0c6815b0a76 0x27a015c0bd0f06 0x27e61f8c6f05e6) (w 0x6343c187c30056 0x167c467402b817a 0x84c5f88765005e 0x28605e87830a76)) (q (w 0x1ae449986cb0f91 0x233c2028575117e 0x63429d82990b3e 0xac3e2845b0f06) (w 0x109405080bd0dea 0x1e0c109818d02b6 0x24c43de40a1817a 0x1a94240841b0343))))) (q (q (q (q (w 0x3c414480550f7e 0x2845888c1b1aaa 0x1d14212802b0f8a 0x6343c1821302b6) (w 0x31040d0402b817a 0x10142ba8673124a 0xcc580805700b6 0x8cc26a88cf187e)) (q (w 0xb8444f836d046e 0x90437a818d0f8a 0xac14a88d104ca 0x2f43c1853b0426) (w 0xb042e98b6c8143 0xa5446882650142 0x63429d82130056 0x1d12015c0bd0f06))) (q (q (w 0xdb4050c1070102 0x84c03a8295017a 0x284448415b8a76 0x9940ad8b6d05e6) (w 0xac03a88d1052a 0x1e0c29d82130dea 0x30fa015c18d017a 0x2db40c682f306ba)) (q (w 0x2f43c182b9057e 0xbf401e40a18056 0xa445f88a1d0eca 0x14ec0c6802b0142) (w 0xae05e87830426 0x66201ecbd50799 0x14dc45c40a19552 0x6361718c3e82b7)))) (q (q (q (w 0x16ac0d0c595000d 0x24c40d041a99126 0xa1e4c884cc8477 0x31747208b910e15) (w 0x25ec4fb819f0513 0xa7e0e0871707a6 0x3232157cb09000d 0x67c68b42b99b5a)) (q (w 0xfa215fc29f0e26 0xafc0cf8dad18e6 0x1c4c0cf82890e0e 0xae215fc717053e) (w 0x1c4c15f83c1077a 0x15411d42bf853e 0x22f4647813b0e16 0x1c3c15f8cb308da))) (q (q (w 0x67c14f8713017a 0x390445e870a8477 0x8ec5ef8cb70ace 0x133211dc717033e) (w 0x1a3c01c871b08ae 0x2f43878bbd10de 0x45438b8715095a 0x2440cc814b0e22)) (q (w 0x1c3a15fce410e16 0x1afa160c0bd0072 0xb0438d84570836 0x1c440cd812100ea) (w 0x12b415f8b1f01fe 0x1c4c0cf870517be 0x8ec38a8717053e 0xb0604086f0857f))))))) (q (q (q (q (q (q (w 0x1e743cd89ef0efd 0x1ff443842df8de2 0x2c418286fb0fca 0xbce2d5800685c3) (w 0x135a17bc00f19e9 0x2f428589ab0fee 0x169c1d886d085fb 0xc4663887b28603)) (q (w 0x3272189c6cb000d 0x252c003432b94be 0xcae2d3832a865f 0xcc62d1858f1b55) (w 0x361219bc0311379 0x2ec20c8c3e90322 0x2d8219dc0bd180a 0xd662d688f301c2))) (q (q (w 0x1c2a1bbc29f0e25 0x9b4068437b8386 0xe5c1b8437d84de 0x21a4262437f8256) (w 0xb246ec43bd88b2 0x347413f43c19b7e 0x37b4359863b0bde 0x66459f887d022a)) (q (w 0x323c0e58b9101d2 0xf36122836b00ea 0x2d7c04182cf0de5 0xc0a1e9c3b10786) (w 0x252a17bc41d05ee 0xc440a58a5302e6 0xc4684417387a6 0xbdc0b98cf5166e)))) (q (q (q (w 0x2f41e985a70656 0xb3c553417384f6 0x5ce0b98b430592 0x36cc04181cd0de5) (w 0x371c6ce417382e6 0xf4c6d980830de6 0x8cc4418aa685ef 0xf4c0b982f707ce)) (q (w 0x4140cd4173817a 0x47c0a3814b1a52 0x36620d0c1a100ea 0x371c36686d10b56) (w 0xcec05e827b0342 0x24cc22b87e28343 0x12bc249868711ce 0x7ec08a813912aa))) (q (q (w 0x2e1c0cc841b0fea 0xb9c04183c10dfa 0x1d414c81a103f6 0x1aac22b8ca08343) (w 0xe3c1d78955095e 0x2e1c0e682990342 0xb3c1e082c90efa 0x27541e689548343)) (q (w 0xf0420d81a116be 0x2e1c28f833b0532 0x68616482cf0efa 0x247447384411265) (w 0x2d7c475839d0c92 0x25540cc8115029e 0xa6428f81a1191e 0x1df45c381cd00ea))))) (q (q (q (q (w 0x2da40d0c2c9059e 0x5cc041808f0dfa 0x80c13f417386d6 0x914361805d0c76) (w 0x33dc08e86e880bb 0x1bcc59b85ab0782 0x1c0c182893300ba 0x1654003894b0106)) (q (w 0x99412b81f30532 0x2d0c0fc833b04da 0x17616482cb15aa 0x4763978cff0125) (w 0x25aa0f9ccdf1b65 0x13542d481f3029a 0x4742388b0b0f1a 0x129c05e84b90956))) (q (q (w 0x6e467f8738823b 0x133408e871f0eaa 0x1ae436086e510be 0x23c22b8d311512) (w 0x13a08ec7f70a0e 0xeac3da81f39bba 0x1e8c67f81cd07ce 0x9ec16d811d0ea2)) (q (w 0x23c02e8299017a 0x142c198836503ea 0x17c4216411d8fee 0x6641f38e410756) (w 0xd943a58cff039a 0x1fdc28582db0662 0x1d413d81f5023a 0x328208ec08f00ba)))) (q (q (q (w 0x20c37d805d059e 0xf542db4257823a 0x1aec42f889709a6 0x1c0c499851f0d82) (w 0x26b46a18ad50b02 0x8dc11982d10b42 0x20c02e82990dfa 0x68211bc257023a)) (q (w 0x2da40598031019e 0x8dc1678c4f02e6 0x17405e808f023a 0x1e740dc8a8880bb) (w 0x13428389430896 0x1c3c06b875d0fba 0x664720819b07ce 0xb540e687270f46))) (q (q (w 0xd943788bd7186a 0x165419d8083011e 0xa6405e805d000e 0xd945db405d80ea) (w 0x5ce2388006823b 0x1a0d0c553045d 0x1634003422f8b52 0x95e2c78006846f)) (q (w 0x1a13fc579000d 0x15ec00342e78aee 0xcae2a984d685ef 0x11e2181c5530605) (w 0x168c003433b8aa6 0xf362c580068783 0x1a1e9c477000d 0x154c2d743d588ea)))))) (q (q (q (q (q (w 0xbee17d800687f7 0x1a17fc2ff000d 0x261400344179262 0x11164de8006884b) (w 0x1a233c987000d 0x27c4003446f928e 0x11d62a98a7088e3 0x1a23bc725000d)) (q (w 0x27cc003447994f2 0x123e58680068903 0x29b2249cb0b000d 0x2b9400344998aa6) (w 0x13162a98b1c893b 0x1a26bc553161d 0x2b8c00344ed8f02 0x13e645b800689df))) (q (q (w 0x1a281caf3000d 0x255c003451798da 0x148e62380068a43 0x1a29eca61000d) (w 0x154c641453f976a 0x15964d680068a9b 0x1a2b4cc8b000d 0x3424003456f997e)) (q (w 0x15de67780068ae3 0x1a2bcc5531b31 0x30cc003457b92c2 0x15fe57c80068afb) (w 0x381a2c5c55315cd 0x154c6ba458d8aa6 0x168e45380068b1f 0x1a2d4ce29000d)))) (q (q (q (w 0x36d400340318062 0x16be6e180068b57 0x34922d9ca73000d 0x252400345b58aa6) (w 0x17d62a9861a8bc3 0x1a20ec5530839 0xd6c00345fb8c62 0x17fe3fb800686b7)) (q (w 0x1a2e9c5d3000d 0x154c552460195e2 0x171e2e380068c13 0x295a305c8a1000d) (w 0x1e4c003461b8aa6 0x18c645180068c3f 0x1a320c83d000d 0x42c00346439532))) (q (q (w 0x192659e80068217 0x1a1e3c3c7000d 0xd84003411f823e 0x33e067800686c3) (w 0x1a059c0b3000d 0x34c003464b9496 0x116022800681a7 0x1f1a039c55300e5)) (q (w 0x53400345538aa6 0x195e6118006829b 0x1a338ca8b000d 0xcc4003409f813e) (w 0x1e19b80068663 0x1c0219bc8330f69 0x19fe3d687db048a 0x1eba34bc1c51bf9))))) (q (q (q (q (w 0x1cc234fc0390346 0x13c4ea819f1722 0x34c1798e730f5e 0x1a7c29d88930626) (w 0x1aae04e80e88d4b 0x2c9a35ac1cb1861 0x2c2ec8383006a 0xe0e29d809d020a)) (q (w 0x64629c82c50321 0x153c2a5843508c9 0xb1429c8191039a 0x892138c2710a16) (w 0x294c1d8889b1196 0x224a2a5c2710b4e 0x135c1ac454f85e6 0x2f45cd85ad098a))) (q (q (w 0x2c7c0d4875c86b3 0x131605e8383113a 0x7426bc40f1719 0x147c3478d5f117e) (w 0x1e6c3d187a709a2 0x16543cc875b0f3a 0x2f41ac88e90d7f 0x73418281cb033e)) (q (w 0x153c138854b098a 0x2f42ca8ae084e3 0x36521acc2710706 0x9fc43e8581095e) (w 0x392c06481e5193a 0x79c1ac82f31812 0x51c0a589ff115e 0x9c61c18271022a)))) (q (q (q (w 0x9fc1c383cd07a1 0x79c09c827105e6 0x7bc0f881e50192 0xd660a3814b0706) (w 0x4e4138878707a1 0x52c1c181ef03e2 0x22b42bc43d1828e 0x1dc42eb8b130326)) (q (w 0xe0c0f781ed03e2 0x64e1ac81470296 0x7940c983d1070d 0x52c1c181470192) (w 0x64e0b988f28193 0x38c0b7832501dd 0x2c7c17f84ef07aa 0x2e743ae40e381fe))) (q (q (w 0x5be27b879c81df 0x106c0b784ab0f39 0x1e1c2d687a70f36 0x1bc403a819f1126) (w 0x3fc064819d0132 0x3bc07f8273163e 0x1e8a0b7c3830352 0x195444b89a1125e)) (q (w 0x1e9c3ce83db0956 0x67c0d487970f36 0x388413885a7113a 0x2ffc14c85ad0192) (w 0x7b60b788930bae 0x1c9c62e80cb0de1 0x1e9c3ce83a30956 0x1e643ad87970f36)))))))) (q (q (q (q (q (q (q (w 0x22740cf827106d6 0x7b444985a70b5a 0x16540b780c91c42 0x33f2064c89305e6) (w 0x32e09084af073a 0x1caa0b7c1371165 0x19fc05841ed88aa 0x80405e82130f7a)) (q (w 0x9c6209854283e3 0x1f5217fc5950781 0x167c27f43259056 0xd661e0832b0bae) (w 0x84c40987b70161 0xd34192835903e2 0x2f43de87db0b4e 0xd662d282ff0f36))) (q (q (w 0x217c192860f0fa9 0x169c3ed81f10c72 0x169417f879b017a 0x7c444c850483e3) (w 0x175c17f879b06b2 0x7c61e0832b0b4a 0xa7a192c52d177d 0x2db4650829f838a)) (q (w 0xe0e7208bec86b3 0x1e8a1e8c4571325 0x7c417fc2ff1856 0x32821eac3c1137e) (w 0xefc1e183c51b96 0xf561ea819f07ce 0xf044df829f0829 0xbfc4df83c08827)))) (q (q (q (w 0x121c1a483d50826 0x1414287859f080a 0xf0419585d709fe 0x38343d142ff83e2) (w 0x30a412085f487ab 0x104e2c08555149a 0x391c518838f0f2e 0x27243d1851f125e)) (q (w 0x24e426487a70b5a 0x1b943d084030872 0x225c34988e70d1e 0x1c3c0dc84cf0d22) (w 0x10563ce84a70e4e 0x224c31086b71881 0x7456f840f0abe 0x1d6c1ea8b8f0836))) (q (q (w 0x1a3c37288bf0f32 0x763d18457099e 0x12f42d3879b1392 0x10e43ce81b9082a) (w 0x24e425384030e1e 0x1e6a20ac7270f42 0x287450d875d1232 0x1bc42ab886f11be)) (q (w 0xa6415a8a490d1e 0xe8c55984b9169e 0x1c9c29d87870f4e 0x3243a0811b082a) (w 0x1e1c3d344558f3a 0x1c9c22a87a30822 0x1e7406487410236 0x193c270841c88ab))))) (q (q (q (q (w 0x169c1d889f505d6 0xd940ee81d0883b 0x1d457a41d1823a 0xadc3f782930b5a) (w 0x2bbc0e88ad10496 0x1a6429d854d0c3a 0x1e5c20e87a7169e 0x46c20a872708aa)) (q (w 0x7463ce80c90e82 0x169c1d889e513e9 0xc0c2d389e683bb 0x1e8420182eb1232) (w 0x171425b87a28527 0x83c2da44558a4e 0x11542e585990816 0x1e5c14983b915a2))) (q (q (w 0x2864181875d03ba 0x169c3ce80b11232 0x7763d0840305d6 0x334414c82490f45) (w 0xe3c1d8879712a6 0x83e26786990cba 0x83c14785270039 0x169c0ee879b095a)) (q (w 0x100c0e880b1082a 0x1c3c3ce81b90f42 0x15542df401d8e4e 0x104c51841dd9462) (w 0x7743cd85ad0a3e 0x776058859b0f2e 0x9243cb82fd107d 0x100c0e887a30822)))) (q (q (q (w 0x6e400e87a70f42 0x83e393870f0f3a 0x7743cb854d15dd 0x239c44b820f0b36) (w 0x1a4c348865d0dca 0x12e45a786990d1e 0x1e740dc801d0f4e 0x74405887270e1e)) (q (w 0x7462938268803b 0x33420eec7a70656 0x6fc0ee87a310c2 0x743ca8727072a) (w 0x1e6a0eec79d0162 0x83e39384ad12b6 0x1e8c449863d03e1 0x83c40f82990492))) (q (q (w 0x1e543938395037e 0x1e9c0ee879d003a 0x83e3d0840283bb 0x10443488c1d0f45) (w 0xe540df84b9169e 0x77400e87950e4e 0x2f6a0eec79d041e 0x1b942d28a15124e)) (q (w 0x45424b85d08527 0x15841b78375071e 0x1a6434785ef0526 0x16940588bd10c1e) (w 0x1e543d0889512b6 0xa4c14587a68527 0x1e740dc801d0f2a 0xa4e3d084030e4e)))))) (q (q (q (q (q (w 0x173412482c51355 0xa4c31e879a86df 0x1e54195836f0f46 0x1c9c3ce81b9003a) (w 0x7743cb87a10806 0xc6c1c4401d8e1e 0x5140bc80d501da 0x100a06ac5ad003a)) (q (w 0xecc72c81770862 0x1e846308bcf01aa 0x1e84532801d028a 0x10f406840d5803a) (w 0x100c261828f05d6 0x5de00e87a10776 0xcac0348e750eb9 0x1a6075832902fe))) (q (q (w 0x1e8a0bccda902f1 0x5e41908c991032 0x1bc403f80b100d2 0x1e9c3cc875b0f3e) (w 0x1a608e87970c3a 0x5040c28e3b0eb9 0x1a4036817b022a 0x187400e80eb0676)) (q (w 0x364c34988e70d32 0x3543cd87a70806 0x1afa034c7a10f3a 0x10dc03689c9060a) (w 0x7403480d1087a 0x1e9c3d084030956 0x1e6c38781ad02ee 0x1e8a034c79d01aa)))) (q (q (q (w 0x16ec3cb89a10a3e 0x225c255838f075e 0x1afa03fcd930d22 0x1a459187a308ae) (w 0x5dc3d384ab00fe 0x3543cd870f035a 0x1d043ce801d0f42 0x1c9c0dc879c80d3)) (q (w 0x3563d08a2900ff 0x39040c58c5d0eb9 0x35606a870e81d7 0x14ca03fc07f0e1d) (w 0xc842ea817f087a 0x332c5198c050646 0x5de1e28dcd1336 0x5dc3cb81c50f39))) (q (q (w 0x1fc38780d5033e 0x1d040d6879c81ab 0x1e7206ac70f01aa 0x354378870f0386) (w 0x24404a875c81ab 0x5e617182f682ef 0x1d040e180eb0de1 0x7143cb819f035a)) (q (w 0x1fe03f870f0f3a 0x5ee283850b0d8d 0x73c0c5c3af023d 0x7ec44a864083bb) (w 0xb8e55087d48527 0x46e08d8bdf0e95 0x35605e859501a9 0x1d92175c3651941))))) (q (q (q (q (w 0xbde5c88c5d1c82 0x1a041bb87bf0d2e 0xaa43b7431b833e 0x3a60cf80e90336) (w 0x1fa191c0ff15fd 0xc6c0e085950a4a 0x7060cf80d50d02 0x1efa18dc1c51681)) (q (w 0xc6e1bb831b185a 0x1dba0e0c0d50382 0xca67208567117a 0x15ba1b7c3bf1941) (w 0xe26117848f0b52 0x1e8c3788d4f0175 0x104e3d0845708b2 0x2d3a20ac1730bf5))) (q (q (w 0x1d0420a87a7102e 0x12844888727022a 0x3c4117807f179e 0xe243ce81730916) (w 0x1e842b744158f42 0x2ec60281d288ab 0x122c01482c10172 0x6140c380f100ea)) (q (w 0x53c309874100fe 0x10cc21d84cf0d1e 0x5140a984cb09da 0x5cc03f8455022a) (w 0x129c3d083890926 0x11563d0879d112a 0x1e7421884131325 0x19c401488250806)))) (q (q (q (w 0x10640a9840509da 0x11542d784a1082a 0x1fc15784930712 0xabe0b9822f0f42) (w 0x27e2209c22f12d5 0x183c3d1441582e6 0x112c20988b11392 0x184c3ce868f12fa)) (q (w 0x3c40828741030a 0x128408a807f082a 0x1dfa209c173045e 0x13d403a8d490b26) (w 0x122c202861f0e7a 0x52406b80dd0e82 0x164209875d0aee 0x16bc2508419022a))) (q (q (w 0xabc0b9822f00fe 0xdc42c0817880b3 0x1fc3ca839d1492 0x38ec52c41798f4e) (w 0x54c0a781e70e82 0x192408a817908f2 0x299444a8a770e4e 0x129c1578173045e)) (q (w 0x183c34c85ef08ae 0x1fc3d080590f3a 0x26aa02cc64b0f46 0x5e619587a30b62) (w 0xea2157c5a51539 0x200c1308229061e 0x115c4d7882d19a2 0x1a4c47386990cba))))))) (q (q (q (q (q (q (w 0x4544bf42298c1e 0x2ce451087411a92 0x9862d287a100fe 0xf143078abb0f2d) (w 0x27242e887a3071e 0x130c03f842b085e 0x115c0e887a2873b 0x74195839d04c2)) (q (w 0x16943bf820f0f3a 0x321c26941d18f4e 0x1dfc03f84590106 0x115c6c887a284c3) (w 0x112c107879d073b 0xe3c55743a98f4e 0x31042b0855f193e 0x2dec0e48bd10836))) (q (q (w 0x17bc43786e51a66 0x134c34c868f0c3a 0x984378806d0752 0x1fc3ca81d10f36) (w 0x83c00e877f0f3a 0x1e5c473855a80db 0x115c30782290d26 0xdac03f875b0f3e)) (q (w 0x280c2ce87a70b4e 0x1dfc3d08ad30f46 0xeec2d3815d0f3a 0x1e9c00e84c300da) (w 0x5e60bc806d841e 0x1bc42a68ae91475 0x23fc14c82a70f2e 0x183c34988e71266)))) (q (q (q (w 0x7403f817908ae 0x1b42d8877f0f3a 0x5e6261841c80db 0x1e6a0e8c5071425) (w 0x1e7444985ad06f2 0x73c37881790f4e 0x8a6163824882f3 0x1e6c20c8d3916ed)) (q (w 0x237c1ea89930eba 0x24cc27e8299080a 0x296c28f8a810a0e 0x115c29d832b1cea) (w 0x1a4c473868f117e 0x8a403f87a30c1e 0x5e40ea87870f4e 0x1b4107879d003a))) (q (q (w 0x8a437841798e82 0x98622b84590f46 0x1d72034c17900d1 0xf420bcc13f0286) (w 0x1a3c4378495144a 0x25f403f841b0c1e 0xb0411487a308ae 0x1a43ca812b00fe)) (q (w 0x1b43ce820f0e82 0x364c1ce87a68453 0x25fc309844b0d1e 0x1fc0958229106e) (w 0x1e543a0820f0f3a 0x28fc3cb422980d2 0x9243d38299058a 0x7425f807f055e))))) (q (q (q (q (w 0xabe036853b041e 0x167c27e84050ae9 0xf9419586f10582 0x742a68ae91a02) (w 0xb063d1806d0a76 0x239c3ab851f14cd 0xd3434888970d26 0xb043cb83970eb2)) (q (w 0x1d043d389330532 0x1a4c473868f117e 0x1a6432e82af0f46 0x83c036826109a6) (w 0x8a43cd879d00fe 0x1b44ad80690f2a 0x2b42034c2290f36 0x28dc24183c91a8a))) (q (q (w 0x1e842d2891f104e 0x13f40e887a2855f 0x5e424f84831536 0x7425f832b1cea) (w 0x134c34988e70a76 0x1fc107806d04c2 0xabc3d388930f3a 0x1b403484350856)) (q (w 0x1e6c107801d097e 0xcec4fc40698452 0x4145cb813b02f3 0x7403680690016) (w 0x121c19584fc8453 0x98c04b4261833a 0x1ddc20783dd0bee 0x9243d186c7056a)))) (q (q (q (w 0x98403a8073088e 0x22fc4738acb02f6 0x1a6434786930cba 0x1d6c29d845909a6) (w 0x3243ca879d00fe 0x2ac4107806d0e1e 0x1e5c0e486f10452 0x1ce034801d0396)) (q (w 0x1cc6188b9101dd 0x1b4034801d0452 0x231c4bb87f880db 0x1f22039c44b1822) (w 0x221a04bc9b3126a 0x2154058417b98ba 0x8a626083ca841f 0x1e82130c5ad0ef1))) (q (q (w 0x1394271859510aa 0xa7c14c880c84c7 0x1f8c5b684e717a6 0x7f40fd81f70efa) (w 0x2392130c2610fb2 0x3542130c261069a 0xabe0fe86310112 0x152460c82c708c9)) (q (w 0x201c38c42c18a72 0xd341eb865b10be 0x2db41cb87e311ca 0x7f40fd81f70efa) (w 0x152460c844b0532 0x9843d984e709ca 0x71441042618a6e 0xa6465e87190402)))))) (q (q (q (q (q (w 0x2c412285371832 0x7dc5b684e509c6 0xb043f181fb03fa 0xb0627384e50802) (w 0x13f40e084051459 0x1f6422584e509c6 0x1ccc26085d70b82 0xe3c1ca85d51136)) (q (w 0x139c27284e90582 0x7ec0fe81f716da 0x1fc2160c2610fc6 0x119c44d83cb0982) (w 0xdac16083c1073b 0x139c0fd84e903fa 0x383c3d942c184c2 0xaba130c2610582))) (q (q (w 0x7f41ce42af8782 0xf0427381fb09d2 0x226c11488888583 0x154a114c1fb03fa) (w 0x7dc1ac439d8212 0x2f1a1acc1fb03fa 0x98c16043a9894e 0x1c044338b8c8797)) (q (w 0x13f4100840508ae 0x139427187d909fe 0x7ec0fe81f716da 0x91413087ed0fc6) (w 0x1ecc1e582290162 0xd340e08d6c8453 0x7f40fb8b6d11ca 0x9843f687e303f6)))) (q (q (q (w 0x222416080b1094e 0x30aa0e0c2290a76 0x138c27e829f080a 0x7f40fb8b6d09ca) (w 0x9843f687e303f6 0x9840e085d703e2 0x138c42a83688383 0x14bc0bd422989ca)) (q (w 0x1e8439986fd1842 0x67c0df81c7035e 0x2c41528ced0c8e 0x1ecc0e0877d0452) (w 0x7f40fb8b6d0802 0x9843f687e303f6 0xe3c18887f482f7 0x19744738cd111fe))) (q (q (w 0xd6430786990d26 0x5ec1b587e308ae 0x7ec0fe81f716da 0x35720d7c2610fda) (w 0x2c20e0c4ab0a3e 0x14841b441af835e 0x13a427181af04c6 0x39640be417b82f6)) (q (w 0x2a9c2ca82ae835f 0x1e840fd81f703fa 0xa1a114c17b017a 0x106c3f6840508ae) (w 0x1f6401c84fd0956 0x1654179822f0f66 0x2f43d084e509c6 0x7dc114877d02f6))))) (q (q (q (q (w 0x9862eb81fd03f6 0x12ac20d8add0999 0x11a428187d908ae 0x13a427185951aa2) (w 0x1df40bd80bd0f42 0x7f40fd81f70452 0x11920fbc7ed04c2 0x10042a48c1905aa)) (q (w 0x5ec0fb84e709ca 0xfa20bdc1f70a6e 0x5ec3f141f7875e 0x7ee56e84d082f7) (w 0x25e04b89b30f51 0x13420c5c17b0315 0x1fa0fec6fb1aca 0xc343e442298b2a))) (q (q (w 0x1cac3df87c50f52 0x24cc34a8cf284c3 0x5ec201426388be 0xabe0bd8894850f) (w 0x4a160c17b1375 0x5ec008401382f6 0x360bd800c8023 0x2992188c17b08ed)) (q (w 0x5ec514435982f6 0xf2e0bd86cc86d3 0x2bda1eac17b104d 0x5ec5d043e582f6) (w 0x100e0bd8b628803 0x15ba209c17b18c9 0x5ec649441d82f6 0x11560bd8a20885f)))) (q (q (q (w 0x353a232c17b1911 0x5ec230446782f6 0x11de0bd86bc88c3 0x365a0b4c17b02d1) (w 0x5ec23f447982f6 0x120e0bd8c5288ff 0x47a085c17b0215 0x5ec03e411f82f6)) (q (w 0x27e0bd809e80fb 0xe220eec17b03b9 0xe43ce417b82f6 0x100a1c4c7af017a) (w 0x100e44083eb1792 0x27543b786b50e61 0x1aac3ea80d30d4a 0x1ebc29d8595018e))) (q (q (w 0x106c05e879d0192 0xc4c3ea869f1ce6 0x1e742ca853b018e 0xaf41b7448f817a) (w 0xdbe5f783eb07ce 0xfac1f382bd1a41 0x2f241754493911a 0x32c398888d0926)) (q (w 0x17643ea82f30f5e 0x225c2ca853b018e 0x1ae435d85ef10de 0x1fa405e879d0d86) (w 0x32c06387d485d7 0x21dc46288970a76 0x1ebc1748cc90c2a 0x22341f48731075a))))))))) (q (q (q (q (q (q (q (q (w 0xd9c38b8ca1056e 0x32e05e879d06ca 0x328428385950bfd 0xa6415e82b70a82) (w 0x39cc17580cb07d6 0x1d2c05e879d0fd2 0x3282065c7e5091e 0xdbc447836506ce)) (q (w 0xec40c840cb8196 0x2f4a0c8c2c507d2 0xfac0c88bc91692 0x32c29c82c507d2) (w 0x646162805e8197 0xade37d808110f1 0x6a605e81a90f39 0x27543a781cf0e61))) (q (q (w 0x396c3ea8c9b0256 0x67c3a580d3018e 0x1e740d487af0b2a 0x644065848f017a) (w 0x10e414340cb8a76 0x6462b880d38a7e 0x10a408780c30221 0x1eec4ca8cd08187)) (q (w 0x9143d585a714a6 0x1f4c08a851b0482 0x17b43298973030e 0x18d431c8813124a) (w 0xd220d4c3f307de 0x2b3c1dc83cb06c6 0xce43cc838b071a 0xba62d3820101e2)))) (q (q (q (w 0x1eec174899510b1 0x35fa174c5a714a6 0x1eac14182e9022a 0x6a414082411076) (w 0x150419c80048503 0x1b9430e86b90312 0x1f4c28f89730d66 0xfbc0d482830502)) (q (w 0xfe41fa83f707e6 0x2f4c17e88528353 0x223420142819356 0xbae01c87aa85d3) (w 0x14dc17585950849 0xfc41f785e685d7 0xce640087cc85fb 0x1a1a4c3ef07da))) (q (q (w 0x249428a851d0622 0xfcc1f783490ce6 0x1ac433b83388693 0x16541a487d312e6) (w 0x1f3c1f983ef07da 0x6fc46042eb85d6 0x1f34396880108ae 0xfbc1f684a70982)) (q (w 0xd261e088928673 0x1d1a1b3c3951219 0xce42508e1b102a 0x2f43dd89730fa6) (w 0x19cc4928457045e 0x200452288bf0d1e 0x1f3c1f683ef0f9a 0x5cc175879907e6))))) (q (q (q (q (w 0x23c56b87848673 0x1444fd86f70e7a 0xce41f783ed022a 0x2f43dd87470366) (w 0x10743e682eb0f32 0x129c5ad436f8ad2 0x5cc117857b06de 0xbac522879886df)) (q (w 0x10ac56c43b982e6 0x14dc211848b1162 0xee432881010afe 0x8bc17587990b5e) (w 0xee61b781730672 0x1eac396824714a9 0x10740a8813f0a6e 0xbac3cc80bd0f76))) (q (q (w 0x91e25383390f9a 0x11bc14384bf02a9 0x194449b8109083a 0xdbc0b982eb0f32) (w 0x5561dc82470772 0x2ec157806f0c99 0x264c23387d30896 0xc5c0df81d7134a)) (q (w 0x1cb41a5819b069a 0xd4014802f0066 0x122c70d814f0276 0x5cc0aa8107083a) (w 0x2f43dd83ef07da 0x1f3411782eb0f32 0xfbc0fd40298672 0x44328403387e2)))) (q (q (q (w 0xf1c2948013001a 0x12b43e9872d0782 0x71c01984a70956 0x1eec23087cd0dee) (w 0x1f2c1758799017a 0x1eaa006c44b0052 0x38942f08785048a 0x125428d81150482)) (q (w 0x2e3433988c5124a 0xfc41f983ef07da 0xa43e582eb0f32 0x1abc25587cc8027) (w 0x1f4c1f883f307de 0x904019c0290f96 0x1d45fd8746806b 0x19d42d58449198e))) (q (q (w 0x178408a84950d0e 0x1e1401982450f56 0xfbc1f680351812 0x1f2c175879907e2) (w 0x91401940358052 0xd417987ab0f0a 0x21bc17e87cc8067 0xd3414c83d70ca6)) (q (w 0xcc109809f14a2 0xd417987ab072e 0xbac3cc80bd0f76 0xa601487cb0fa6) (w 0xa42258013001a 0xa7c1e8400d80ee 0xfb400687cf0f9a 0x1e6405e87bb07de)))))) (q (q (q (q (q (w 0x11644c9400d85d6 0x65c0cf81c90dee 0x1e6408383ef07da 0xcec49b401385d6) (w 0x4dc09a84990ca2 0x41c006813b0272 0x1f3400982eb0f32 0xfbc1f683d08027)) (q (w 0x182410c88428053 0x142c70783811696 0x32401487cf0ef2 0xbac3cc800d05de) (w 0x28c05782488067 0x210c0cb8e13050e 0x30f40d0800f01ba 0x41c00980bd0a16))) (q (q (w 0xbac3cc800d08ea 0x200451580e4806b 0x1eac1ca80350f9e 0x6fc1f783ed0066) (w 0x2f43dd80130e5a 0xce3e682eb0f32 0x1f3c70784110fa5 0x2f43dd81bf0052)) (q (w 0x1f3a014c2eb0f32 0x22fc40084430f1e 0xa43d586cf0ca6 0xd34116835d0906) (w 0x41c01983470696 0x1cb40df83ef07da 0x1e6405e87bb0026 0x6a2009c7cd05d6)))) (q (q (q (w 0x4c3a381b3054a 0xbac3cc80bd0f76 0x347c5e940298f9a 0x23c4481851d0402) (w 0xa431d89250f9e 0x331c04786790ce6 0x341f783ed0656 0x1512009c0130e8e)) (q (w 0x249435c851b1952 0x200422b8673117e 0xfbc1f689030f9e 0x14ec10987cd07e6) (w 0x3419588550a0e 0x4c3c282eb0f32 0x4e265896a801b 0xa60438129030d))) (q (q (w 0xce00680f318bd 0x1d9201ac32b05e5 0x21e50689c518ba 0x9140f680070f91) (w 0x22a43df409f891a 0x147449186b10d12 0x27e395841b013e 0x2be28783630c11)) (q (w 0x8420780490cdd 0x34ec254897f018a 0x3422b808f016a 0x8c13682d88093) (w 0x22b40d583448047 0x1a343b2870b03c2 0x4e40a0813d022a 0xe3c2d582fb017a))))) (q (q (q (q (w 0x203c0c340b58a46 0x6ac683886a8283 0x6a60a78aac82ab 0x14920d5c0950339) (w 0x243c38841bf8392 0x1a6432e85fd07ba 0x28345d541c79b26 0x3f409a800f0016)) (q (w 0x7b6418835e826b 0xeec3e28d6b0a69 0x15c20fdc38f0762 0x1e8c0fd82198062) (w 0x4143a8871b0b56 0x1f940d6888483f7 0x1d4438d853b0162 0x364a116c5ab084a))) (q (q (w 0x184c34787e5035a 0x1d440fd87f9045a 0x7ee3ed81050e36 0x377438d8cf70ad9) (w 0xbcc2558adf1b76 0x36ec4178ade845b 0x1f6c1e6890b1406 0x8b43fc824785e6)) (q (w 0x102c0fd848b08d2 0x1f9401887db0836 0x8646c987f883f7 0x554309838f0d1e) (w 0x1c6c3ed8751110a 0x5566dd87c50f46 0x19ec39a8c5d0dfd 0x392210cc4ab134a)))) (q (q (q (w 0x147417383d909aa 0x1c1e68469071e 0x8643fc82470ae2 0x5541a98e4b0b66) (w 0x1c6c17987c51b76 0x106c01880b10f46 0x24411f41558fb6 0x3774417867b0dfe)) (q (w 0xbcc7258cf70b66 0x8663ed841b0162 0x1cd418288ed03b9 0x269c0d68d9f14ea) (w 0x106c0aa82190ea2 0x2c438d81fb0fb6 0x5440a9869a82ab 0xdcc1118a828433))) (q (q (w 0x17bc0d283db1596 0x11aa0d2c00d0cba 0x37441ea84191122 0xcdc0d28699099e) (w 0x3d43d180bd0f8a 0x1fac3b980c101ee 0x37c06e80d7022a 0x1cd40d381510f6a)) (q (w 0x3760a48751027e 0x3744259862f08ed 0x113434784cf094e 0x6144be861308a2) (w 0x304245840501ba 0x35c08a87eb0ee6 0x4fc39a81a701be 0x1f9400681490ea2))))))) (q (q (q (q (q (q (w 0x35e20e80c18e36 0x2c46d7808f0329 0x35c330832b0cca 0x3763da800f0f46) (w 0xf4c20b89630845 0x3742ca80df845e 0x120206ec0c1001e 0xa64483413f86b2)) (q (w 0xc1405d8daf011e 0x264c01f80b1014a 0x10c4215858f0cca 0xe5c24f832b0832) (w 0xd643f285d7080a 0xa1c479848b0ff2 0x11cc33087c51c3a 0x4fc2ca87a3017a))) (q (q (w 0x2c3da80dd169a 0x2960c080c1001e 0x376060800f1731 0x1564494413f8b5a) (w 0x37445a78a490d32 0x2c409a8daf0e6a 0x1f1433283970fca 0x2f4083832b0ff2)) (q (w 0x165406e87a303e2 0x1234052875101ae 0x1a02052c13f0f6a 0x16543d180bd151e) (w 0x37c052819f0182 0x190a052c0c1001e 0x84c32b40c18782 0x20bc6ee84ce81af)))) (q (q (q (w 0x37e0e48cf081bb 0x4fe25588630eb1 0x2e4203cc34d00f1 0x1fe20a4c04f033e) (w 0x360c143859d064a 0xd341ae8363027e 0x2943ed8135190a 0x5243d180bd0f8a)) (q (w 0x72418287e5033e 0x3743f241499722 0xcdc0db882310be 0x1c6c05e80fd0f8a) (w 0x52439a812106d6 0x1f920a8c0a50fb6 0x5240a887a303e6 0x51c2ca80e28293))) (q (q (w 0x3842071c1490f6a 0x2c1c78d690b4e 0x5243da8147001e 0x196c42f80dc82a3) (w 0x18fc506815107b2 0xb41a6820111de 0x1e8c05e8df1131e 0x2c40cf807501c6)) (q (w 0x3fc0648b1f033a 0x1ed40a380a50016 0xca06ec7e50292 0x21ca071c1850052) (w 0x14d43e241498986 0x1fe42b8838f078a 0x1a3c2678d93094e 0x6144af86130e6a))))) (q (q (q (q (w 0x54638d81ad01ee 0xffa0d2c00d0bc9 0x342ed41a7801a 0x7ce00685de836f) (w 0x2af2116c00d1589 0x3425a423f801a 0x2160068084848f 0x87a14fc00d19f1)) (q (w 0x3400f421f801a 0xb660068666803f 0x30a175c00d0961 0x14f44e0400d801a) (w 0xf641a685a10462 0x1f1426786990cba 0xeec47083b1105e 0xc2061c3cd071e))) (q (q (w 0x1fe40618571091a 0x18442cb40c3891a 0x1dcc3f5825f07b2 0x176427585bc8463) (w 0x160411887c5075a 0xbbe179838f0b72 0x2cea0aac0bd02a9 0x35a472a86e505e6)) (q (w 0xbbc0aa87c50462 0x12ac2d8848d03f6 0x7743e2415589aa 0x197c1d389d30e6a) (w 0x10bc0ff821b0d42 0x1fac120824f0a36 0x1b94179838b0ee6 0x12ac20d867b0dfe)))) (q (q (q (w 0xe3c4c481150162 0x11a417385811a32 0x7ec34d841b15be 0xbcc0aa849d06c2) (w 0x1a6432e84ab091a 0x1a4444b868f10de 0xbcc44980c31b26 0x67c0fb8ddc8187)) (q (w 0x4e46eb41558186 0x377408e818b170e 0x5560aa80c3033e 0x107205ac0b50bc1) (w 0x5543f2418b8432 0x7760c581558fb6 0xc443fc41f7882a 0x184c34787e5169e))) (q (q (w 0x344c0fb80f1030a 0x2c004873502ae 0x7de0c0811503ba 0x7740fb814503f5) (w 0x1d440a781fa83ef 0xa1a0eec1dd03ee 0x10740aa41f792c6 0x58c267415583ba)) (q (w 0x184c301868f021e 0x3dc29a88350c2e 0xd2a0b1c1b306a6 0x1c6a0eec2fb0212) (w 0x4540a2873502c6 0x1f940aa87c5083a 0x5cc49b81dd0f46 0x58c0d4875082c7)))))) (q (q (q (q (q (w 0x5cc0fb41638ce2 0x58e0b1818a8353 0x1f940b180c30fb5 0xef2061c1551c12) (w 0x2f404341558362 0x58e05e884c810f 0x99a0c5c1f906f9 0x6f40b041b18a6e)) (q (w 0x28600780a082c3 0x12620dec1810ea5 0x121c61e41dd842e 0x1e9c55c86f083f7) (w 0x8663d187970f2a 0x8c611781730941 0x1262133c2a31a6d 0xd8c3be42e78212))) (q (q (w 0x504042862685df 0x2f4c38f827701e6 0xcb43bd834d1402 0x9da042c0bd0f92) (w 0x184c32983db0ef2 0x2141a380f1030a 0x9d41368d3d022a 0xbec17981f9076e)) (q (w 0xe3c05880bd0f92 0xc9c2be8424810b 0xbec29e820d0efa 0x9b418f82ee84db) (w 0x182c1a34085810a 0x188a136c2fb0a2e 0x2c405e87c91082 0x138423c834d0482)))) (q (q (q (w 0x9b41ae83630a46 0xbbe1ad8085810a 0x45450080f11121 0x92c1c385e1071e) (w 0xd341ae83630efa 0x1f2417d82f305de 0x1482042c085017a 0x52c0a381310b3a)) (q (w 0x2143aa846f0b8e 0xedc0a58d3c85df 0x3f4081860b10fa 0xbbc17d80bd05e6) (w 0x1d541ae83630efa 0x68c13b42ef810a 0x90412880b11042 0x21f41c7814b071a))) (q (q (w 0x14f428b826d0402 0x2143aa82ef08e2 0x2f43e482fb05e6 0x1c7c0e287e8810b) (w 0x21604280bd0f92 0x32128cc090161 0x133c26980190252 0x217c08881851096)) (q (w 0x3dc0d686050bda 0x561bd8014801b 0x1d0a00cc1b70bc5 0x932088c7a90366) (w 0x147c6af412988ae 0x12ac43488368367 0xbbe347860e84ef 0x143212ac2551621))))) (q (q (q (q (w 0x3cc0d242d385a6 0x39ec23d844685fb 0x1ef409587a8862f 0x8a605e8228863f) (w 0x390443e84ab0ed5 0xc965c88d6518ba 0x12940bd805503cd 0x4ec647846d19ee)) (q (w 0x22f40b9822f017a 0x390445e89b8864f 0x32cc4ec8bf6866f 0xd166d68db88673) (w 0xce66598bdf0672 0x1ca4617811d1b95 0x1e4208ec19f0bba 0x27642178b5f0272))) (q (q (w 0x2f408e8cff1722 0x4760cf85dd0372 0x2b653f80ad1bc9 0x360c49788f51bd9) (w 0xc9c3b583250072 0xe3c1e2887d0b2a 0x66406f80b1015a 0x317467f85dd13b2)) (q (w 0x27f206fce411722 0xc9422b8bbd10de 0xe40858d8310fa 0x2e443b58cff0b2a) (w 0x37c08a813b0697 0x2f403f89d918ba 0x67c2ee8e410386 0x23a44b8435b823a)))) (q (q (q (w 0x66c0cb80750182 0x174730435f81fe 0x2a5414c82c30162 0x1a740488199009a) (w 0x1cd422b841b06be 0xcdc39785950072 0x39042ee811d06b6 0x6e405e807f033e)) (q (w 0x66c59f82a880bb 0xb4403e411d833e 0x11c37f805f119a 0x165419386f90836) (w 0x32dc08e807519fe 0x2f403f819f00ba 0x2fdc1a240478386 0x11c19c405d93b2))) (q (q (w 0x39ba023c19f035a 0x32cc15c8bdf033e 0x32cc4ec804717be 0xafc65b41ad97be) (w 0x1a3c43784908373 0x52438a8ddb099a 0x11a41f3811502d6 0xaa450f8401032e)) (q (w 0x3b44eb8071002a 0x8a40188cff050e 0x2e4408e84590476 0x67c0dc82890dce) (w 0xe0a00ac047035a 0x5d405040479722 0x65c0cc83230096 0xcba038c3c51336)))))))) (q (q (q (q (q (q (w 0xf141f4858b0712 0xe2471f87e48143 0x2843f4811d8f5e 0x1dbc074809d0162) (w 0x2e4409c813b026e 0x540cf80470df6 0x11c08e86fa8143 0x30c405880710fd2)) (q (w 0x67c05081970646 0x2bb45b24071802a 0x14c0258071075e 0x2840cb81990646) (w 0x5405e819f1722 0x2e24480876e80e3 0x286720836b163e 0x1f5439884af1225))) (q (q (w 0x2caa074c7af05c6 0x1fa406a83c104ae 0x67c51987e501d2 0x1c5c39881b50df6) (w 0x2a5416180b1002a 0x6d437d819f03ea 0x35600a87170e62 0x37346658ccd07cd)) (q (w 0x1f9406a80e90fd2 0x2841948e411466 0x67c0488199009a 0x6d437d80cb0162) (w 0x5438b80710e62 0x3a41df87e881ab 0xb3c16487e51942 0x8e457540e985aa)))) (q (q (q (w 0x3540748a95016e 0x66402680cb0162 0x2841948e410122 0x1c439881b50df6) (w 0x2de0cf80150e2e 0x2c42ca80c10859 0x1dbc0cd81970132 0xca405080b70646)) (q (w 0x1cc40da86fb1c82 0x2f403f819f00e2 0x298a038c0150e2e 0x26600a819f13b2) (w 0x26604c80710685 0x26416782c91759 0x1c408d8015033e 0x115200ac0711966))) (q (q (w 0xd2c0ac4071883e 0x390405381150ec2 0x2de19d848a8133 0x1a02060c1110f5d) (w 0x8cc23c40d5802a 0xc6a074c295052e 0x71417b4111802a 0x4441bb898b008e)) (q (w 0x560cf801501aa 0xc946b682430d35 0x266406480b1002a 0x3561a98b1f03c6) (w 0xa22088c40716c1 0x29c0df875d01aa 0x72458f81e30222 0x35662e83df020a))))) (q (q (q (q (w 0xebc0568bb307cd 0x6640f180d505ee 0x4e4050810518ba 0x2b60e483df163e) (w 0x36b406f80b30131 0x1d740f380a70b2a 0x39045c88761037e 0x2664ec8c5d0392)) (q (w 0x31743ae804f0ec1 0x72400a8e411722 0x19f2053c0ad037e 0x1440be40ad85da) (w 0x3c01f80ed0176 0x92c05840b38012 0x37e0a9846481ab 0xfa2088c5071005))) (q (q (w 0x1f5208dc3c3065e 0x29434d41399022 0x76c0ec82848293 0x5ae0748b1082b3) (w 0x1e54393828b0f45 0x84c12a816a82eb 0x6b66b187ae82d7 0x6320dac0f10081)) (q (w 0x21dc39b837f069a 0xe5c0da880b0c2a 0x14ec0b5418d8256 0x1c8c058807502d7) (w 0x4ac196841b1baa 0x1d4078816a836b 0xd542f482ea8373 0x81c56688ba8387)))) (q (q (q (w 0xbaa0e4c35706aa 0x7243ac865b10be 0xcc0f981a50c5a 0xa1a0d2c39701ea) (w 0x1632038c14300e2 0x70c3ac41c98912 0x164a0f1c6530d1e 0x265a0f9c8d100b6)) (q (w 0x260a0fac4dd09be 0x12e4020895d01e2 0x2412020c397022e 0x2a40c241178d5a) (w 0x23442b48592830b 0x36cc058853b0426 0x6040b9824d00ea 0xa9410f4207845e))) (q (q (w 0x2572114c0b1011e 0x1cd439f8d9b094e 0x23c1268457014a 0x1804058423b8302) (w 0x3e607c81888487 0x178a097c4ad025d 0x92e095829f0fae 0xc7a12aca0f07b1)) (q (w 0xbf212bc115182e 0x1a3c6c9428981ea 0x61a14ac6130517 0x15cc26c429792ba) (w 0xa0a14fc7e90e06 0x7545a180d103da 0x120c5ea82bb0162 0x10dc14c822b16a6)))))) (w 0x9246c885270866 0x8042858181050e 0x1ed9206 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,282277834196421956409000976398),(2,3874194599633979097127),(3,139104060391538),(6,8701401337294232373236341236031513),(8,98967590600843),(9,9298285033467074412700),(10,33),(12,247603725516224686323537100806),(13,50180385222982426264936842372453842978),(14,100066028052534),(15,124836680528061379620634655),(17,4868293345968156614422465818534028),(19,1368201),(20,1288079523354763275),(21,12281446446),(22,842273746303631424),(24,14832844914),(25,15089589791725851959306),(26,16846184635),(27,59848654113911427862478983),(28,16173719607),(29,34458075451054643522895906),(30,9298244486225611669684),(32,3712114274264516394752436561240093),(34,9261130278809323151424),(35,720663362090967136),(36,34156028657243757851443231),(39,87415134281760),(44,120408737988662),(46,7121163875264222076958),(47,1974448),(49,124258102993071),(51,102816619585687),(52,100066162270262),(54,12214755382),(55,626473225306158197038409457805),(56,137453651599499),(57,76171108074098835780804689),(59,16980516978),(60,55918980662457585532928014),(61,477901076856384955207629643834),(62,132503232151720),(63,12214255649),(66,1135009922716500082),(67,824246153520488512),(68,950361788171845811),(73,1135026963468754974),(75,1135012671697158205),(76,7121280969404289523809),(79,58034195239113587360751663),(80,842261101920002144),(82,131956093378672),(83,10671595665),(84,86745039536134485736423450),(86,65892286772514130086854682),(87,1135007723492286579),(88,1425454),(89,36557989090802608979499121865464578187),(90,842273747042017394),(91,981893580485443699),(94,1581239),(96,864793393640194081),(97,131953945624688),(99,15973703794),(100,12550791327),(101,12953444448),(102,309512515282083773737479692314),(103,9335070435771581644914),(104,8117414168128933568652),(105,139103053512818),(106,102815948431406),(107,824254949747744882),(108,1135009369000632363),(109,7490242865328479584320),(110,131952066846832),(111,9335038892432046751883),(113,1012721393689004072250210730009),(114,11806740428032691372064),(116,8781483443984602022030),(117,58337386131912050047328310),(119,716152614362857526),(124,10551785325735635435527),(125,747804641768571413518958575622),(133,1139509673315336306),(136,70424098393605956467810336),(137,16174940336),(139,1634839103482937358),(140,65893320069440622379532320),(141,9335133471322085261426),(142,7121280950708497408017),(143,7121289991996908454002),(148,619036216079455509441243504654),(150,29319402852422124786892825),(151,29319808766378283138105373),(152,1022417731935420554),(154,824254399992012947),(156,981886979790856219),(159,309514329630138468605683499040),(160,19647110820264355939172366),(164,1080984316354281584),(166,8375808210494687535218),(168,594245677375349120589323558938),(170,436899743470370833),(172,166029410197518),(173,16980517083),(175,1445708812069117983),(176,1062186709440144928164131512334),(177,869296994677686418),(179,1504262204294520846),(180,8080516178031825715357),(181,100617059221646),(182,864776898751496253),(183,788217356501565579),(184,237502095695904),(185,14698569842),(186,594267440622912085306336788512),(187,6715330995445109481526),(188,981867191937851507),(189,1017933924792713330),(193,981884780364947479),(194,309504657042877322720369131542),(197,990889236411711645),(198,453138949495153202371039068191),(200,16980082802),(201,1126020313701761138),(202,3712052357313431324092304363569166),(208,837768498751094899),(209,16174768242),(210,766322608177854302261748564770995401035094311258843889674),(211,1769969634775760968),(212,137453651574898),(213,716157013214765191),(214,12765984637263284748314),(215,66498705451579406569128076),(216,138554639777963),(217,4612194982366395727904),(218,453131393302952249563424227359),(219,1751918947952836614),(220,100617058181135),(221,9335178533706638016542),(222,594269252609198019654694723610),(223,100615985537169),(224,37783101264017016064696352),(225,479138343840596636246881671159805177495577),(227,460568705351076845513307717664),(228,7785422317698141175923),(232,1657452764366512208),(238,6863013036624933085299),(239,24294293539),(240,91819019944070),(241,560806111901621867478165363919724386451481),(242,98416089710726),(243,124804368777350),(244,1657522582549143597),(245,14905419600110310195234),(246,5132046385135160623987234389098527),(247,95117554827398),(248,139105067204698),(249,71938576482934509723238542),(250,202317723639905),(251,137453652033690),(253,127556704985269),(254,106394770266964405961097232),(255,23757471843),(259,4442308272206892526217949239050271),(261,14508844018487257410486286),(263,127558516924462),(266,8855419042361449373723),(268,5111761489374380279398581630582816),(270,101167352160403),(271,8782530966035846037480816169443342),(274,1139516821147631770),(276,1072108666463707110789246877727),(278,14942272545964605792262),(279,16846119026),(280,120960977158258),(282,37783101241484723941138464),(283,16443154546),(285,340322248203179705176583837316338891882527),(286,8597119583838905966732),(287,15089702383366206349318),(289,14697775150),(291,14942425704640249831496),(292,16174915760),(293,4421711386238358975924283461820422),(294,619036216079383442501356740622),(296,16779190318),(297,95669055742090),(298,37783211994006760236449824),(299,626464158251830622869556289563),(301,16174940333),(303,64475265903537215234865257122017591328),(304,623994322433396015902075912224),(305,37783101264017014923722769),(307,1360122824748253201),(308,1085497267736461486),(310,846779546632380530),(312,911158025053197449290488053794),(313,842273747377504403),(315,309514329630138465305336471566),(316,71333560175304735051579531),(319,1126034062429274226),(320,9298244510415135883438),(323,204),(324,14942015839136175546378),(325,1855551772463685664),(327,1139540462862303419),(329,139102919172210),(330,1292601819042373664),(331,3579082699059637731342),(335,9298140900132626858015),(343,16980353243),(347,12323073621713171857439),(352,138554640146640),(361,132505111175313),(364,1837530777085706321),(366,1080969475564880016),(367,65893172567545626472398880),(368,8855419035766527623210),(369,981870487116668955),(370,11585118260682304167978),(371,6863013045421026107507),(372,71938207548049187241459869),(373,15054128499942016950304),(374,86867861430287),(375,226506979418144),(376,1072111387911702669827462397966),(377,16845856882),(378,13024225536897521778720),(381,102816619585650),(383,139105067204774),(384,9334921798841399623852),(385,819754100241612915),(386,16107307089),(389,4169401060405855649818),(390,37783101264010968347967517),(392,16980336754),(393,16980492402),(395,12323506025001826959374),(397,12886179873),(399,8043645209524696244251),(403,8080543186984467931250),(404,986376289995858016),(405,1859699),(408,1139542660073562226),(413,119860928594035),(415,3357667726979594665998),(420,16979976306),(428,14832853149),(435,19647221500734295821754394),(436,16980353181),(438,100617193595030),(443,12885172248),(444,563003285842419729),(456,104581381537565557044248668),(462,837770147750010995),(468,1585388572453380128),(480,16980598898),(485,98968060395688),(486,16980549746),(487,1504246260704862239),(498,139102919475354),(509,1135045109437907059),(513,71938207548049187241558176),(516,179225227747334),(518,1657386792527667271),(521,75564763632450092364177562),(523,120410080493682),(526,14698102898),(528,86446239720617418101612566),(534,9298140900133431935023),(535,98967590625448),(546,139104060407922),(558,1585329197751541792),(560,16174948497),(561,16107839691),(562,9334894775043940892811),(566,986376289995956359),(567,842273746773524594),(570,837770146676269171),(573,1080983763846643793),(574,105563720744993),(575,12550856873),(577,98967590600871),(588,6863013045421294633075),(589,138553095848011),(590,124257364779122),(596,508960088904695822),(603,5132068673496107380241004566536224),(611,415996215951816120403678511153),(619,1504260006009765961),(636,139103388975218),(644,197919140020264),(648,132505111224489),(649,12323560080300103925774),(656,1099002566443196530),(661,1085495067303846033),(663,824246703410520199),(664,138554573168812),(666,2398346975798534291481),(670,842274297670320242),(671,139104060145778),(675,1139543208419901470),(678,138551418495091),(679,12550791282),(680,66497856865310574325678220),(686,2535585955985303143781221217329166),(690,139103791677554),(693,828762947421618314),(696,139102986403954),(708,1837532977048485940),(709,119856365101171),(710,7785363769252576936051),(713,8781487944834846146698),(721,842273746303672434),(727,120960977551474),(729,6899865994574192230514),(730,127556637737075),(734,1099005867662516396),(735,1630371792168960091),(736,1130536013192208592),(737,119857371242526),(739,842273745968218226),(740,34155733486830477711368224),(742,16980517057),(745,132503433551986),(752,842273747041992818),(756,15089887040847405711394),(757,34156139337718097458356256),(758,3514655),(759,3547451),(760,986375739971518560),(761,202865264607246),(764,3514641),(765,139103389237362),(767,127556302315634),(768,14698274930),(769,3449113),(771,100617260703894),(772,1135034661795692659),(774,3318043),(775,193521630584864),(777,3383583),(781,75564763627946491797192819),(782,3547423),(786,26307608630),(788,27381350454),(789,3186983),(793,4169256924873861890079),(795,3481903),(797,3547439),(798,4169401059853952352285),(799,1080969473349263407),(800,139102986281074),(802,3383611),(805,16175030386),(814,3547457),(816,1080964526017429616),(817,213859844022278),(820,3219811),(822,3318087),(826,3481935),(829,3579082722150455705617),(832,12886196257),(833,12802603372845937917984),(834,594258974968924936721473552416),(838,711649014735487006),(845,1080944184179867760),(866,289712427452904645289872523298),(873,9224214307853307166858),(874,1126015917870137491),(877,1878069771338743868),(878,34156139261156903793066016),(879,8781213191168085155900),(882,3383659),(886,1080950778497736734),(887,72842392754699580916326432),(902,15168102569),(910,27506087995559712257204238),(926,2730433392477196206094),(939,1657393389933232225),(940,11806479192865622130720),(942,819735405792378934),(946,864771402066083904),(947,132504104542368),(949,981864992377716826),(951,80273610948704),(954,34155991687204313848209440),(955,1657386792527601681),(956,2048241),(1000,72543592795050290425626654),(1006,15570804917),(1011,2398324453953180532767),(1021,4612208495364301086752),(1025,34155991763773754454695968),(1026,100954603745421208274419759),(1029,10551947470165694996502),(1033,3383599),(1034,1585320400517603359),(1036,13577366650332568363025),(1038,8855148803293056737310),(1040,19647258394225192691089440),(1041,1059731987518848873676346228762),(1044,106115490029744),(1046,11806425149669892284448),(1047,8855419025868775497821),(1049,8855301932278463569979),(1052,86441775180659589822799886),(1053,1360119526280519694),(1057,100615985512590),(1059,12987070839973862924320),(1060,1364608281359892494),(1064,34154552733070276633559054),(1066,127558516924591),(1068,19647258394216945615552526),(1070,55011991514685236757053486),(1071,3514721),(1074,29319845686888028321480733),(1077,10551785333982039891993),(1078,1932159145617358880),(1079,3383643),(1082,96718677547955176427749399),(1083,3416379),(1085,4612194975768923045914),(1086,1134987379708313724),(1097,2048175),(1099,3416445),(1108,12765583798203610259485),(1109,14508844018487257410519054),(1110,824241204979908742),(1112,1126030213669077197),(1114,5111761497232619485836952142610448),(1116,16980492507),(1117,19647258394225192422604814),(1119,3383631),(1123,138554102481008),(1126,1085473624679514269),(1128,100617059385486),(1130,1139548160785875125),(1133,842273746773524627),(1134,96721149956632892974497840),(1136,9335133469124001595504),(1137,6715047224131853737998),(1139,3481969),(1140,138553096110173),(1148,475406757559489587491872391193),(1150,52592479420745180185362463),(1151,13577366650331427512367),(1153,16175087782),(1154,1360119526213337102),(1155,19647258394225192691040270),(1156,237499880882190),(1158,19647258443765338347929626),(1162,14020088509751603503133),(1163,1126020314104586387),(1170,3416427),(1174,1080943079768596527),(1175,1711436585461579836),(1177,1657393389933035568),(1182,7084401006900703273116),(1184,864793387331870763),(1190,114857251004273410274369596),(1192,1139548160517701693),(1193,3579082717203525926944),(1196,8154384215269987958920),(1197,16980336815),(1199,436899193714614294),(1201,1126020317460406426),(1202,120409074024595),(1203,1558298803491299357),(1206,11806479192865420607517),(1207,8892402627795620307104),(1209,1630371792168960074),(1214,3579028655864109285398),(1215,3579028655864109285390),(1216,9298244511517264969869),(1220,12765709902292852490266),(1221,12886081569),(1223,102816619479187),(1225,436893149286678560),(1230,11584965138294637977631),(1232,72842392754699580916334624),(1235,1080950779504091151),(1236,4169450606599229636688),(1237,1135039612416606382),(1239,13577312604388260847663),(1240,1562802403186180128),(1243,102816686727334),(1250,824246153520488583),(1252,16175169744),(1256,9335178535360402260172),(1257,123617277192009961460531234),(1260,106114483200145),(1261,309519165813032273038830600224),(1262,4612095863587745275918),(1263,11843593371688433352735),(1264,4169401045560099987488),(1265,9335151504413634830508),(1268,8080538682834816122944),(1269,981886983818403975),(1270,940945658153457411926734372944),(1283,138554639917225),(1286,824246153520504977),(1289,1657393389933232208),(1290,1022614038431003756020789370922),(1291,4169450602747650113553),(1295,14094033031),(1297,130857454813223),(1304,1711436585663078492),(1306,9334894775044343546003),(1308,123616834470152191827386402),(1310,139103791669429),(1311,11806479192865622065184),(1314,14094360711),(1315,3874140543242431954978),(1326,828762947421692051),(1332,6752292045284460085382),(1335,1080969470195408960),(1341,9298244511517264969931),(1344,508966138500882464),(1347,16376062121),(1350,1080966171660525626),(1353,16980492475),(1354,53198934889708114599313542),(1357,138004884373702),(1369,563003284097728541),(1370,111228296676484996410474557),(1371,309514329630138468605683433504),(1375,114859759342597481028821024),(1376,117269494144196338226946082),(1380,3579078213603831447581),(1382,122105197422654854925770786),(1386,1080943082922696719),(1392,6899902026121131114550),(1405,1657454962584191024),(1411,8781487944834846253198),(1420,106694824744848143994814544),(1421,1130523909436071979),(1423,102815075917971),(1426,539789612650045368271395602446),(1427,1130512370671730834),(1428,37783101264017566827151392),(1431,8043618185727237677083),(1432,96718234826095207838384153),(1433,13577312604387119996975),(1434,85222285762590),(1435,986391685037899935),(1441,86871082655759),(1443,508960089173131278),(1446,8855274911783164182555),(1450,1504264404458881038),(1451,864777994169081871),(1453,1126020867820241035),(1458,56826413423925238221193362),(1460,810742502202261534),(1461,4612194975218428936206),(1478,183624549400646),(1483,96217939001479),(1484,1126020313701834890),(1486,824246152782233734),(1490,824246152782291087),(1492,109412078534791),(1495,1135026963334570077),(1501,106114684625056),(1502,190221686366234),(1505,8892141388779454971934),(1507,1585329197751697440),(1509,8892141388778314014750),(1511,990912328639144093),(1512,837769589873303595),(1514,16174784685),(1517,1630362445313171503),(1518,9298140884736309698590),(1528,1071953480082833547),(1537,1080963972637270070),(1540,16779190447),(1541,837701420219359255),(1551,4612194978517769224224),(1564,79172421288017),(1566,127555631227030),(1568,199018182041642),(1581,15973703867),(1582,87421711687819),(1587,6899906541816393212058),(1597,8855148803289835233310),(1600,101167352037511),(1602,101167352111263),(1607,986394431937814670),(1613,14630518859),(1615,1414163272303001647),(1616,98967590600800),(1619,1085491767225467048),(1621,16175194158),(1629,2951812344557387202574),(1630,132506722255014),(1634,34155733486824979280683033),(1635,1504242962169978911),(1640,11806425149670160719904),(1642,11806208974138932191257),(1643,197919140020263),(1653,6863017558368784269427),(1654,37783101264002722010882080),(1657,106390084321065885076029457),(1659,1126006022265364637),(1663,106115020087453),(1664,869298093920854161),(1665,309514329630138465305336471574),(1670,8892168412026620747834),(1676,14020088509750865256508),(1678,11584821020907001929754),(1687,2048046),(1688,1657386792259428400),(1689,10551947470166701637663),(1695,14206428078128464511811598),(1697,131951059804241),(1700,819741997224288271),(1701,1288055334098952214),(1702,1139514622124294240),(1705,2398346971401226027025),(1708,864770297587687439),(1710,34156139337732941200875552),(1712,91280983642259673844105254),(1715,14832771216),(1718,34155733486830477442932768),(1720,101167352119342),(1724,792357796324418850233786949664),(1728,1957934),(1729,1080962878159519856),(1737,1585335794821455904),(1743,436899193714614286),(1744,1080959577744998449),(1745,1288112509710237727),(1749,9335178535360402038965),(1750,106114214764689),(1751,1080966172666880043),(1752,43525941701104616088141871),(1753,837756396002205711),(1768,9298239962829606887517),(1770,34457743432180414600708127),(1781,8043649714780571410522),(1784,102816686727315),(1785,131405733748886),(1794,235852828254240),(1797,5718927555996428787734),(1798,1504264404459020358),(1799,16980517051),(1803,13614206068893428342816),(1805,986388934379659398),(1811,837748702038335546),(1819,13577312604388730609711),(1820,39548995546995263852230228404205830286),(1823,563012079788089361),(1824,87971601719431),(1830,1080950780377014302),(1832,11677196303),(1835,16107798640),(1837,131949784834144),(1838,12766281925968196763674),(1840,3357667741824142663694),(1842,1134975279509528599),(1849,138554572120160)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2546959 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7b4115c3fb0bb1 0x329a0f6c32b0a6e 0xb4c03e82c7147a 0x1184285825b0226) (w 0x25c4a9842c8553 0xe5c45d42b991d2 0x7b4154822a8577 0x1b6a0f6c5370656)) (q (w 0x5fc32a88e9012e 0x16841a6832111ba 0x2c20bfc2370fba 0x1f406885110572) (w 0x96c0ea817f007a 0x44c14c89810582 0x1dc29b89c90a3a 0x1dc0c0829f0a16))) (q (q (w 0x1bcc1bc87ac81a3 0x92432e8299147e 0xa7c40a82870d32 0x1dc068844b0232) (w 0x3522068c1ed0302 0x4540a08db30072 0x17044c082b902fa 0x1de4189834d0642)) (q (w 0x174c11b87dd0b42 0xa64163807d0162 0x60412d811305a6 0x3440f6850b0a6e) (w 0x25c4d0842c8233 0x118408c417f91d2 0x165403640d181a2 0x84c17f88928233)))) (q (q (q (w 0x18ec0ac821e83ab 0x8ae195885483db 0x1c7443b85631339 0x269c699841b0c2a) (w 0x8de22b81810f6a 0x92615282451155 0x754058823708f5 0x4e412487e4846f)) (q (w 0x2c411b82ed0f5e 0x464068818103aa 0x2b609c80ac846f 0x60410a89a712fd) (w 0x137404781ec842b 0x1a6410a82a51006 0x2c40568215902a 0x8dc08c818103aa))) (q (q (w 0x39442ae40ad81a2 0x1fe43da8397031a 0x39211bc47b08ae 0x1f941cb818d13be) (w 0x9263d787d50fd2 0x8aa14fc2b107b9 0x1a4c473822903a2 0x1ed425584d10d32)) (q (w 0x1ec43af87ad0f72 0x9dc0c68e508453 0x25fa13bc7db0ff2 0x6e6095897d0372) (w 0x2c4699861305dd 0x22c0c441b98372 0xce093823f0066 0x8fe1cb815f01c9))))) (q (q (q (q (w 0x8a413b81b90fbe 0x92a0dcc249046e 0x6e408c4229869e 0x23f2056c0d1015a) (w 0x2a3419683c11126 0x37543ea41b988f6 0x85211bc32d0f5e 0x224c05882370372)) (q (w 0x115c0a841b98782 0x300c23d8a8d0256 0xe3c29a871682a3 0x85609c879d0322) (w 0x14541a9800d0d61 0x33c28e871109aa 0x1d7c3d88031000e 0x363d6841b0f2a))) (q (q (w 0x964184879f0075 0xdc4111833303b6 0x17bc1ed83d906e6 0x20544be86990cba) (w 0x4ac0188571071e 0x57c66a400d801a 0xc42b88715071e 0x8540a8800d0f36)) (q (w 0x63447e400d8372 0x2a3422b832d0ff2 0x1b942df403b88f6 0x1344334868f03fe) (w 0x1ee43da84ab0c4a 0x3c44be4151865a 0x5460a881b50256 0x1eb43ef823f0fb5)))) (q (q (q (w 0x34124803b02a2 0x262201dc0d1015a 0x202c22083330d06 0x115c3fc80a91072) (w 0x300c23d8a8d0256 0x5461a8829e8153 0x1a9c0f581e904bd 0x49455f822d036e)) (q (w 0x22e04580f8824b 0x54404581250359 0x21bc47388970052 0x1a4c348865d0c3a) (w 0x12ac26886990d1e 0x1d7c3dc87b50f2a 0x12ac43d40298f62 0x4ac3d387a3072e))) (q (q (w 0x4fc1998d0281f3 0x3994095897c824b 0x2a401480f9024a 0x22c1144029801a) (w 0x1a6432e861d0eb2 0xac41558185102a 0x1f6c3b4851f0dba 0x1e6c0c187ad072e)) (q (w 0x3405480290fbe 0xa601d80d1015a 0x4e43f480cd0f39 0xec01487af0faa) (w 0x3606880ad001a 0x7b2014c35d0439 0xf3c33c805f0532 0x7ec241825b0896)))))) (q (q (q (q (q (w 0x2154058870d1206 0x142c19584fd080a 0x2c46d9803b8a6e 0x1ec40c0832b10aa) (w 0x3434713408b8a16 0x2a62e9805f040e 0xf341498a8700f9 0x22c05440ad8ba6)) (q (w 0x87c34c88148117 0x224c0588db3054a 0x1d7c3d881810b4a 0x74420285f28153) (w 0x1b0a066c85500c6 0x2c415288ff043e 0x3363af87b1019a 0x15c0d984a7093d))) (q (q (w 0x7cc2c985070392 0x84c42a806311a2 0x1d46d980b10a76 0xcac05487b9019a) (w 0x22c54687b50302 0x22c5468207001a 0x45c5ed4057801a 0x23c01d84db09be)) (q (w 0x240c42a82010162 0xee02b850b0656 0x2084045c29900bd 0xa640e9823c8153) (w 0x1984105807100ca 0x22e4278849901e2 0xc1422b80a51b5e 0x224c058808f0896)))) (q (q (q (w 0x1960c085a5050e 0x1440268a950379 0x1c42518b4d03a6 0x6046d7869b083e) (w 0x34645c800c819b 0x34427884850931 0x23c032824d08e6 0x342d288930162)) (q (w 0x2d3414b40658076 0xf240e9802281a3 0xa1c037852d0ba2 0x112c18284571b06) (w 0x33408481948047 0x17441e4893d169a 0x2c46d78d830a5a 0xabc1438a3d0e1a))) (q (q (w 0x1be0c085a51126 0x2542066c4fb0391 0x80424188bb0a5a 0xa942ec80cd0a02) (w 0x8c126847300de 0x19451e82af050e 0x2c4047832b0e1a 0x340c085a51126)) (q (w 0xbd2011c03b00ae 0x129c1ac8bc7012e 0x1fcc0f686c280cb 0x23c15289db0a8a) (w 0x127c03a81f280df 0xa640a1835910b2 0x1045f880f10e6a 0x231c34d8499072e))))) (q (q (q (q (w 0x336109853b014a 0x1d446881f31c71 0x72406680650952 0x84c1ce8063080a) (w 0x342031c32b0a76 0x3360c084a706b2 0x6045a68dd1052d 0x52433081dc81a3)) (q (w 0x7e405940a5814a 0x395c21f853104ea 0xfc03080bb00aa 0x724282403f8012) (w 0x2ce07981a480c3 0x127c03082011a7e 0x175c38d803f08c6 0x29402180710286))) (q (q (w 0xa6431f80cd01a2 0x231c6d78397120e 0x1c3419687730fd6 0x18c058808f0656) (w 0x3402b803b0046 0xfc22b806e807f 0x3428380630162 0xfe011803b00ae)) (q (w 0xa6c6a5861303c5 0x10c48380b3053a 0x1fe4052871b072e 0xcb43b987eb1b5e) (w 0x7b40b84061811e 0x115c152806f09ba 0x2154058808f00c2 0x34011803f0656)))) (q (q (q (w 0x2c2011c03b00ae 0x1cd411d87f90082 0x5cc117835900ca 0x84c0f9403b8622) (w 0x1d404780b10a76 0x16bc5ad81490252 0x2914117864b0076 0x3402b802302e6)) (q (w 0xee285822a8047 0xbb4122808b120d 0xe5c01d80b1007f 0x340c0815b0fd2) (w 0x6201dc0230f5e 0xe4c093812301ea 0x22ac105835506ae 0x1c5c1228685120e))) (q (q (w 0x224c05882ed054a 0x1f843b681810b4a 0x28e416c40198fca 0x160c2c28a130a82) (w 0x39cc42a85b70a0e 0x225c3f0876d0656 0x39432c88e70caa 0x3400c87e9072e)) (q (w 0x8c01d87e50f5e 0xbb4152883a8083 0x194c40980410162 0x643f4839701ca) (w 0x340c0803b0fca 0x44a00cc0230f5e 0xe5c01f403b88c2 0x2b460487e90162))))))) (q (q (q (q (q (q (w 0x16ba01fc22f0302 0x25cc4978419094e 0x19a4372889703fe 0x39431286530caa) (w 0xcb418887e9072e 0x1ebc01f87e50f5e 0x6600680230032 0x462011c32b0551)) (q (w 0x3dc705403f8032 0xa1c388804192c6 0x1640b9822f151a 0x258c08a853480af) (w 0x1fe41cb82870e36 0x1861888173045e 0x8bc14380410e3d 0x25f2020c31102e6))) (q (q (w 0x1a6408a865d10ea 0x104143860f12c6 0x5cc117806108ae 0x3402c864b00ae) (w 0x92a020c03f0032 0xdd464f82e50736 0xcd410282030a26 0x34fc43b867503b2)) (q (w 0x23c12286150c32 0x11ea030c0391a96 0x144c031c4d31b26 0x186430986750d1e) (w 0x36b46f540658312 0x202c21086f91a02 0x183c031807280df 0x1bc309868f09a6)))) (q (q (q (w 0x14ec06580650102 0x18601c80610162 0x33c2b8864113c5 0xc2a031c0bd079a) (w 0x1c7c38d812b0956 0x3dc05e81830e2e 0xc4031803900c2 0x14ec16182e880c3)) (q (w 0x73c30e8d4b0162 0x257c6c987290d32 0x1eb425581550de6 0x1ebc01880630f72) (w 0x1c3a030c0611816 0x18c3d3829501c6 0x2cbc3cd80310c52 0x2f43ce80bd0eb6))) (q (q (w 0x1b42ca806180c2 0x1c6a030c0bd00c2 0x101414087170952 0xc44143848b1162) (w 0x2f407880f702e6 0x8bc44980b1011e 0x2f6a031c59500c2 0x1963d787e91cb6)) (q (w 0x15c6d78d1d1209 0x45414080650252 0xa1c26a89631162 0x18dc0b9817b0622) (w 0x185430c8877124a 0x2f404780630312 0x18411788930162 0x2f403640578b2a))))) (q (q (q (q (w 0x15c02c805700c7 0x16d202bc0bd00c2 0x5402b4061880a 0x14741408e4c80af) (w 0x58a032c755017a 0x1be27c85fb01c2 0x1bcc3dc8cf30f69 0xa6413140738f5a)) (q (w 0x29615382628117 0x1f41b287dd07cd 0x2b63b3850b12de 0x16f2059c2c50805) (w 0x1bc1e684eb0236 0x1654037c3c10bb2 0x1bac71f8d2e819b 0x1d54186872100ba))) (q (q (w 0x15c3a187510dda 0x53400940cf845e 0x2f4193817b02e6 0x3342ca80cf045e) (w 0x1bac04583e88027 0x1d5460f805d071e 0x1d443a48bdd0fa2 0x13c3dc405d80ae)) (q (w 0x1eb405286f28117 0x1ea067c04f014b 0x22c06780b1009e 0x2c405287b880f7) (w 0x1ec5dd82bd009e 0x1ed203dc09919fe 0x1ee03d808b809e 0x239c44b89ed0721)))) (q (q (q (w 0x1a3c349869110de 0x22c5d78457178e 0x334009805d00f6 0xca4023842c8027) (w 0x1fa4058811d0df6 0x334009874b0196 0x14dc056401380ae 0x381435840138026)) (q (w 0x1760098062808f 0x21740bb8e3f0de1 0x8bc48b8c8f08da 0x2c645e34063817a) (w 0x5d4031879b0956 0x1e8c601806f0f4e 0x15c3a0879d0f2a 0x1be03b8063817a))) (q (q (w 0x233407580b305bd 0x1ee05e80570e82 0x1c9c454886f0515 0x106c3ca853700f6) (w 0x2f43ce879b0956 0x18c03787a70c96 0x4e05e801300ba 0x17627c80890bf5)) (q (w 0x16f41f080d30c81 0x17418984eb0aca 0x4c05e8331079a 0x1bb418640638b2a) (w 0xff42c4406f8ea2 0x24bc1cc86c480f7 0x18043a48bdd0ff6 0x239c44b80b11426)))))) (q (q (q (q (q (w 0x1a4463d82b3055a 0x20742698a170d26 0x1bc39081cf0dd6 0x1d0c3a887551c9a) (w 0x1be02b874d0e76 0x1b12044c04f0e51 0x24bc15982ad074a 0x225c5098933122a)) (q (w 0x1344349869111ce 0x1bcc28f84b908be 0x13c3d8875f0f72 0x1bc0e681cb0112) (w 0x22c2ca80630026 0x1654009806300de 0x18c6d887e880df 0x32c0e680b11b42))) (q (q (w 0x1bc3a587af0fca 0x1734031c01300ae 0x17c165807c80df 0x281c28585950bfe) (w 0x2c2031c06300de 0x844058406f8412 0x22e04e80b08113 0x2c204cc27b0145)) (q (w 0x9ec129409d8522 0x29613d82d68147 0x2c2056c2130161 0xa34058409b8136) (w 0x32e13d82dc8167 0x1b52066c27b05b5 0x2f0c05840cf84f6 0x34e64280b081a3)))) (q (q (q (w 0x26aa070c27b14d1 0x9ec36940e384f6 0x3ce13d85b281d7 0x259207ac27b1469) (w 0x256c05840f984f6 0x44e2a780b08213 0x2c208bc27b04d1 0x9cc058411b972e)) (q (w 0x48e13d82e0823b 0x2c2092c27b0601 0x5bc05840c98192 0x4ae58380b0824f) (w 0x4d209cc3490161 0x35c058413584f6 0x4fe13d8da081af 0x2c2074c0e90161))) (q (q (w 0x8ac058414383aa 0x19613d80648293 0x18a058c16b0161 0x5941b94063802a) (w 0x217c0b080ab178e 0x18d431c88770bf2 0x20c3d182a71076 0x1764084853717a2)) (q (w 0x1e540e587270b4a 0x4c0e686f108b2 0x1e7402b874100fe 0x192a055c0bd00c6) (w 0x2ac3d38175003a 0x1d0403f80130396 0x2f4031879d00ae 0x2ae4d88bbc803b))))) (q (q (q (q (w 0x743cd8121095a 0x73439386f108b2 0x1d043ce80130396 0x2f4031879500fe) (w 0x165409c401380ae 0x129c1c78570803b 0x1ea401f874280af 0x4c06080638026)) (q (w 0x42625586ee8183 0x1eba030c20100c1 0x48600987a90082 0x53628f83a104e1) (w 0x13e402e831911a9 0x1762ca83c1065a 0x1ca409dc13b0461 0x1b7c25384b90f5a))) (q (q (w 0x197446e4151983e 0xad43bb83530d86 0x25c05386f30e22 0x1ebc090874302a2) (w 0x147c00987a90b2a 0x36043da801d0f72 0x217c1d4844482a3 0x33442f5865b0a3a)) (q (w 0x129c28e8d5c82ab 0x5541c785710a7e 0x4c3d4859502ab 0x57e3d781510f6a) (w 0x129c255813b0f59 0x1d0c2f58d5d012e 0x57c3dc851f0242 0x4c3d485950f5e)))) (q (q (q (w 0x59a090c1510f6a 0x99c3bb808308b6 0x48600a81208277 0xc7a0a8c0130081) (w 0x29bc5ab897f0622 0x4c00e818102a2 0x914342415f8b2a 0x15941a6815f0f7e)) (q (w 0x4c0c0831309d6 0x7402e81210b2a 0x1d2c0aa875080bb 0x174027815f8e8a) (w 0x742ca81210026 0x4b4389401d802a 0x4c1ac8231022a 0xc7c25580aa80bb))) (q (q (w 0x29bc130805d0f7a 0x4842ca804f0e8a 0x4c3df801d0f92 0x1043aa405d802a) (w 0x54402e40ab8026 0x10640238972825b 0x24c0bd85af09aa 0xe5c0968c1f094e)) (q (w 0x17400e85950156 0x11e1968121009e 0x13c02380410ea1 0x11e02e81210026) (w 0x1c5c4b1811511f1 0x341178173050e 0x11c3f4804f0e96 0x7409085950026)))))))) (q (q (q (q (q (q (q (w 0xc4a006c01500ba 0x760068cab0b2a 0x11e08b8527050d 0x74023832b00ed) (w 0x1ea200ec00d065a 0x13e00680130072 0xa640e380c70f59 0xe43dc87af00be)) (q (w 0x3429b801d065a 0x3600a8595009e 0x760f381e11205 0x86201cc8190df1) (w 0x1e8c00986f108be 0x27144f5404f801a 0x250202ec1030356 0x317439840ab8026))) (q (q (w 0x53208bc98b0ede 0x79413f4121861e 0xfc3a0412d83ce 0xfe00680130f2e) (w 0x1e5c3a080410f39 0x111a0a6c00d0026 0x4a2030c28300c2 0x144263415182e6)) (q (w 0x95c25188ab037a 0x1d94038841f03a6 0x1f1409484730156 0xa1c15787bf16ae) (w 0x1c600987450b4a 0x11cc038821705cd 0x1c345ab85a50252 0xfc3df802b0f8a)))) (q (q (q (w 0x1c619580130e8a 0x4c18f833f0f79 0x1260248a8082c3 0x1c43e481638a3e) (w 0x29bc0158b5702c2 0x1d8c3e287450f7e 0xfa038c03f0026 0x167c6b841438286)) (q (w 0xe5c36e8299041e 0xcac0a187551c9a 0x1d443a5845700c6 0xfc00980710032) (w 0xd342c88cea8287 0x169415789e1096e 0x44428041658402 0x5943a48b8d080a))) (q (q (w 0x204c45f8d610402 0x914676875505de 0x1d443a584570286 0xfc03180710032) (w 0xaa01fc0130656 0x18e0a680130032 0x1d22038c03f0271 0x1d541cb86df0486)) (q (w 0x1d0c01f8d8100e2 0x1d443a580130e8a 0x8bc0a8406380c6 0x1efc5378b5702c2) (w 0x53400980190f8a 0x1d52038c063007e 0x1d443a58ced02be 0x18c03887430e8a))))) (q (q (q (q (w 0x1e5a01fc013007e 0x18e00680130056 0x1e9c02780a702e9 0x1b2027c03f001a) (w 0x167c1074071801a 0x1c401f80d30223 0x158450a40d38656 0x1e6c0f88c9f094e)) (q (w 0x1c9c31e839510ca 0x13c13386f1014e 0xbbc409864517a2 0x300c152803f0f2a) (w 0x1e8c009879701a6 0x11cc06d4143801a 0xabc42183e50946 0x32ea06dc9e90b4a))) (q (q (w 0x1cac043863f1ab2 0x36c3de863d0836 0x4c53787a90156 0x38fc04386f481b7) (w 0x11d406d87c904c2 0x34c00987a914de 0x3ba06dc143007e 0xf94251847300aa)) (q (w 0x134a02ac5a5055e 0xbc434c8ba5060a 0x41c70d884300ea 0x36c152803f08ea) (w 0x22ea0a6c0d30286 0x2e6404b85d71446 0x141c0a6800f026a 0x1b0c02a832b1a62)))) (q (q (q (w 0x386c421807505e2 0x11d4152800d0026 0xfc08380d301b6 0x22fc706414d8286) (w 0xd1c1a6882d0ca6 0x7ec2ec81a103e2 0x2dc20284f309f6 0x27820a8c1070932)) (q (w 0x5c20b2ca5d069a 0x594421807505e2 0x546152810702a2 0x17220b2c2f11211) (w 0x25e00988e9012e 0x1014421807502c9 0x3bc05b8305026e 0x54404b8135037e))) (q (q (w 0x36c1528475029a 0x50c069800d020e 0x18fc17840db807e 0x5360838075174a) (w 0x15431f82bb0ff1 0x386c4218075174a 0x1ed400987c5001a 0x21b405d415181ba)) (q (w 0x20bc08a804d1046 0x2e940df88431066 0x3743e28299125a 0x2b540b2404d820e) (w 0x2b2439a4167860a 0x9c0268167037e 0x5443ed80b7080a 0x126410084750d36)))))) (q (q (q (q (q (w 0x4c3e280d3020e 0x36c01f80dd0f6a 0x16340fb40278286 0x22ec48382011636) (w 0x1d402a87e9072e 0x1efc3d785f11086 0x343ce81070026 0x1bec0418164809b)) (q (w 0x1563f282a5060a 0xb8c1ca82451219 0x101402a40db8e62 0x36c09a81bf016e) (w 0x1ebc0838475009a 0xa9401f800d0f3a 0x9c3f280130f7e 0x4e4027402781a6))) (q (q (w 0x26c456404d804e 0x41c06b80b10116 0xfc013804d00ab 0x10745228e1a809b) (w 0x3564730409b82e6 0x1ef404f80870c7e 0x1ea43cb8a6f0136 0x13a058c00d0026)) (q (w 0x9c02680b102aa 0x2adc01c404f807e 0x1a64361851300e6 0x22d404182f10cf2) (w 0x115c0aa8097037e 0xa9402781070136 0x13401f80130162 0x2b547304039804e)))) (q (q (q (w 0x1cd40df83050c7e 0x1f6c6d7841b025e 0x1f1400687a30136 0xe401387b50026) (w 0xfa01cc04d007e 0x3401c879d00aa 0xb8c1b3404d804e 0x91409181bf0e62)) (q (w 0x1343f282a50136 0xe43ce87af0f7e 0x34009803f004e 0x1bd40408160804f) (w 0x2e7201cc0130e8a 0x27c3de403f8236 0x2d5c00187bc809b 0x3400987a90e8a))) (q (q (w 0x9e00a80268007 0x283404381c5022d 0x14bc1bb831b02ba 0x1fc009898b033e) (w 0x524036404f801a 0x1b6013850b001a 0x1bd422c815b0071 0x4c3df80270046)) (q (w 0x61c01982ea8073 0xa1431c85ed10be 0xcac05589030402 0x2d5c01c87c90e26) (w 0x4c3b187c10f7e 0xce03680c1004e 0x4c02080190f39 0xce0198019801a))))) (q (q (q (q (w 0xa01cc01900c5 0xcc01c80190c96 0x16945924003804e 0x2d0c22581bb0546) (w 0x151c011825b0dd6 0x4c3a28743004e 0x240c10080a88033 0x1d541cb832b048a)) (q (w 0x1d0c013806d0032 0x6600180130e8a 0x34418981b10139 0xce2e98537015a) (w 0x354c3758bcb0075 0x91403b8755072e 0x1d1400c85d30066 0x4c00187410e86))) (q (q (w 0x4c3408027001a 0x2f546b385508007 0x30f4025807d04b6 0x4dc285820d033a) (w 0x29c0838b9d0932 0xc0388135004e 0xc038847500da 0x66c00780988033)) (q (w 0x41c00981d701c2 0x2bc166807c8067 0x41c61e802300be 0xc03880270a16) (w 0xc03884750066 0x4aa00cc06d0032 0x8e01f808b0112 0x9c29b8019018d)))) (q (q (q (w 0xc00c80548067 0x4c02687a88073 0x126c06c812e8077 0x9a01fc7390fbe) (w 0x1e9a020c01900ee 0x9c12883c10212 0x1e5400987970032 0xcc3cd879d00fe)) (q (w 0x15c267404d801a 0x1ac432e885f07b2 0x13541a68c410d66 0x4243d380470aca) (w 0x1e6c0268bd10a16 0x1e5c00c80270066 0x1e7403f87950026 0x11433d404d801a))) (q (q (w 0x106c04387790dea 0x18c01987bd0076 0x6402680130f7e 0xee001804f004e) (w 0xc006802301dd 0x35c0138cab009a 0x13400c8107024e 0x317400e400d8006)) (q (w 0xc026802700ba 0x102c10b8036803b 0x63c09b88ad0ad6 0x9bc076818b02fa) (w 0xc402f836d014a 0x104009803d020e 0x7401380190ba6 0x134001800d026a))))))) (q (q (q (q (q (q (w 0xe4026400d8066 0x5fc01f87b88033 0x340208019085a 0x4c027803b0066) (w 0xdac001c0270006 0x4e5498002801b 0xa00cc3ab0005 0xecc001401d876a)) (q (w 0x9e0a980028047 0xa019c1450005 0x52c0014037829e 0xee0a380028073) (w 0xa01ec3af0005 0xe1c001403f827a 0x1161c580028083 0xa026c5a70005))) (q (q (w 0x34099404f870a 0x1562d68002801b 0xa02bc2f30005 0x354001405d85f6) (w 0x1b61d8800280c7 0xa038c3ad0005 0x93c001407385f2 0x2061db800280ff)) (q (w 0xa043c46f0005 0x2b840014089819e 0x25e0d180028117 0xa04dc49d0005) (w 0x2c9c001409f966e 0x2a65b28002814b 0xa055cbcf0005 0x2c7c00140af91b6)))) (q (q (q (w 0x30663380028163 0xa063c4130005 0x14f400140cf8a42 0x34e6a6800281a3) (w 0xa06ac4650005 0x33dc00140d79be2 0x36e075800281b3 0xa075c0f30005)) (q (w 0x263c00140ed9c1e 0x4262f0800281e7 0xa08bcc5b0005 0x3d4001411b82d2) (w 0x48e147800281eb 0xa07cc0f90005 0x44c001412788fe 0x4ae4db80028227))) (q (q (w 0xa033c0670005 0x9e4001412f8b8e 0x4d630d80028267 0xa08fc11f0005) (w 0x168c0014137844a 0xb601680028273 0xa08ec11d0005 0x3240014125824a)) (q (w 0xd601a80028193 0xa05ac0b50005 0x214001413d91c2 0x30e0618002810b) (w 0xa0a1c26d0005 0x28400140df81be 0xd8c037812a8007 0x10bc1ae812a80df))))) (q (q (q (q (w 0x18e03780630166 0x46c0118081085d 0x1c603880a88143 0x8e04080230905) (w 0x1d72034c59500d1 0x1a408940a98b2a 0x424195811080d3 0x4ac1ae80e900c6)) (q (w 0x2ce0348d81015a 0x1d40a0858b0d19 0x2d408d803f0d02 0xd34037802b017a) (w 0x454031809d0532 0x360407480b300a2 0x1a4056812b06ba 0x47408b8156807f))) (q (q (w 0xfc23e8141166a 0x2f4059811500a2 0xa6403a834d0056 0xd740748063013a) (w 0x360403480ad0256 0x27641e5402b8192 0xc746d5403f9b5a 0x1460fc804d024a)) (q (w 0x7aa00cc0191051 0x182031c6a703d2 0x194c2838813117e 0x186152882d0eea) (w 0x1a62e18b550e95 0x1be15283a30db9 0x404057807901ad 0x2762cf85b480f3)))) (q (q (q (w 0x1d9410b840b1902 0x61c08a80f501aa 0x49c05e81710c3a 0x2b605e8b570f7e) (w 0x2ce143852d0245 0x235465080b5855e 0x102064c04d01a6 0x122c0f7806700fe)) (q (w 0x331c202833b148a 0x235465080c91936 0x19e434c860f01a6 0xa9403c8127009a) (w 0xbc203cc02b011e 0x23c03c861d1b46 0x3ca03cc02b054a 0x22608080891be6))) (q (q (w 0xac08c80790159 0x235405a8d8280f3 0x2ca056c04d027a 0x1a2c4b3873506d2) (w 0x9ac02240b38fb6 0x61c1b481150246 0x2cc6cf861d0e6a 0x23546c180ad0fb6)) (q (w 0x464093804d027a 0x1e43f2802b134e 0x1d8c0b187be808b 0x18e203cc0bd0f92) (w 0x4ac10082831c0a 0x23c22b8061069a 0x4844284061854a 0x952056c2a51176)))))) (q (q (q (q (q (w 0x160c354834d13a6 0x1466b82210256 0x114c22780ad0402 0x7b43618b331c6e) (w 0x1db43f08e730fd2 0xcb403c82a500c2 0x1140158119011e 0x1f943f582ea800b)) (q (w 0x28403581ae80c3 0x16e42538dd10156 0x17a418385851b06 0x184c0c3811500c2) (w 0x1dcc3f583d90ca6 0xa7414d863f024e 0x1b8c01580bd0f8a 0x1ae3fc87e50d32))) (q (q (w 0x1ac2c28d190fb5 0x1b8c03089d30bd2 0x1fe43b987eb0d32 0x1f1414e829b0fca) (w 0x3ea035c02b017a 0x46c00682410002 0x8b2000c32d091a 0x43ed83170042)) (q (w 0x1834315868f117e 0x3145668ac100c2 0x6240c3839f13a6 0x18744b683d91af2) (w 0x1fac035865d0c76 0x49c3f287f90ee6 0xac05e87c5053a 0x187414481888003)))) (q (q (q (w 0xd540e18acd0d32 0x85c34d80430e36 0x41a6812b01ae 0x1fac015829b053a) (w 0x2f43e287f90ee6 0xd5c38d40018fca 0x194c1ed83dd13a6 0x7b434c8061003e)) (q (w 0x1dcc3f5802b0002 0x269c05e87c50ff2 0xac08c8045000a 0xcec033848a8003) (w 0x78403f80df0082 0x4ac5b4821709f6 0x20b41c7834d11aa 0x2240b8865d01ca))) (q (q (w 0x1d14015804d0026 0x4640938751017a 0x20b4120801a800b 0x1c8432e863b0236) (w 0x1b0c049839f0742 0x23fc6ae85eb00de 0x49c00287550a3e 0x1cec196874b0dda)) (q (w 0x2f43a282a50e9a 0xac00087510232 0x1600e88d48003 0x13c14181151091) (w 0xa6416682651686 0x18245ea833d00be 0x2a6c10081fb00fa 0x3b42858903024e))))) (q (q (q (q (w 0x408c832b0ef2 0x2d0c0b2400d8056 0x17c2258299059a 0x18245b4834104b6) (w 0x2a6c65e840503f6 0x1de42858127006a 0xac00680bd0e8a 0x608c800101da)) (q (w 0x2006c33d009d 0x16540454001802a 0x6e0bc8b9c8027 0x4d418181f90145) (w 0x3fc054401d81b6 0x40158099033a 0x1a6c423876e803f 0x372010c76b10fa))) (q (q (w 0x41c178814d054a 0x2bec0b3403580ea 0x29404084050266 0x75c06080c70022) (w 0x32c31f83050d86 0x244029804b006a 0x210c01680e1173a 0xb201ac127020e)) (q (w 0x80403a834d10a2 0x3f40578843068e 0xb601a807301ba 0x15ac421802f0139) (w 0xb4004800b042e 0xb608c80010056 0xec00081070035 0xb400dc039006e)))) (q (q (q (w 0xb600a80010232 0xbe01b803b02f1 0x38a01ac0550ef1 0xcac021c02b008e) (w 0x2ea405b4045805a 0x1540058105008f 0x76000802b003a 0x182201ac0350059)) (q (w 0x75c61e8023001a 0x49c481850b00a6 0x210c19680ef174a 0x1f2006c107032e) (w 0x264303850b0a56 0x3c0398029050e 0x41c016802b001a 0x3b419580011086))) (q (q (w 0x11a006c02d008a 0xd4006800b0206 0xba006c001008a 0x6c0064023820a) (w 0x4da006c0450002 0x6e05e80510606 0x15340668019085d 0x6642ca81768053)) (q (w 0xa2016c0bd039a 0x7e4038402980fe 0x64008402f817a 0x1534014802f019a) (w 0x2f400d802d003e 0x10c00680010056 0x46006832b017a 0x2c40ce81cd0131))))))))) (q (q (q (q (q (q (w 0xac008800f01fe 0x72007c00d0002 0x2c004800d017a 0x2f40094009801e) (w 0x2e0008009001a 0x22006c1cd1c81 0x600580010046 0x61c0788115025d)) (q (w 0x23c000802b1a96 0x29bc26940098056 0x184c347800100ee 0x1e5c3a2886b0017) (w 0x1a043df802b0e26 0x364c2d787bc801f 0x14dc28582c114f6 0x1f24269844b14de))) (q (q (w 0x1a3c3df8001001e 0x1e5c3a2886b0c26 0x3e340802b0e26 0x30c152815511c5) (w 0xac047800100ee 0x4e00083108023 0x4600786810021 0x1646018b6b0f35)) (q (w 0xa9431987a70f3a 0xac04780010186 0x1e6c34c8d928033 0x1e9c3ce805903da) (w 0x17c14c87e70f3e 0x64015808f0002 0x46008800f0d02 0x4015807702bd)))) (q (q (q (w 0x30c70b89ae8033 0x6e000802b1c9a 0x10740198ab30e41 0x746c98748803b) (w 0xa641ee865b10be 0x643aa801b00be 0xd4c3a586810002 0x44383800f0e82)) (q (w 0x4603b80c2801f 0x3c3df800b0011 0x804068400b8d02 0xa944168283069a) (w 0x4200ec0010056 0x194c005801d0002 0x23c30c86130c6e 0x1a04007802b0012))) (q (q (w 0x2c34080188017 0x134c3bc8a6e8017 0x1a3c00080570f7e 0x3c34080090c26) (w 0x6600080968023 0x194c00e80970185 0x2430c86370c26 0x1a04000802b011e)) (q (w 0x50a004c00f0022 0x6c2f5834d071e 0x40158e4d0186 0x4042874b012e) (w 0x1a0400580090e8a 0x198c3514009801e 0x2a042078509011a 0x42c4c9821b168e))))) (q (q (q (q (w 0x1c320841b0a3a 0x1400980310f7a 0x30c00a802b00ae 0x307a005ca6f0002) (w 0x16c253809f071e 0xdc20b82310326 0x24ca007c01500ae 0x2d54008c51904fa)) (q (w 0x1a4c45f86e511ce 0x1ef420d88470d1e 0x2c3e4851f001e 0xac00080c314de) (w 0x240008097002a 0x254075400b8f7e 0x2fc05d818f0122 0xc142b282390466))) (q (q (w 0x10f421a86dd0a1e 0x19044e8838f0216 0x1c018851d0b9e 0x15c1e680050026) (w 0x406182a5002a 0xdc0d440058056 0x7f2003c00100ae 0x239c42f80a70276)) (q (w 0x196c5d78813117e 0x20b46b686530cb2 0x17aa007c457002a 0x1e9c314851f13a6) (w 0xd4c1ab875b0f3e 0x406180150056 0x1c7c0e087148027 0xac003800f0026)))) (q (q (q (w 0x1400080c3002a 0x23a401b8230801f 0x29c0b68235094e 0x22fc473813b0df6) (w 0x2cc432986591026 0x3c38b879d0fd2 0x406180150056 0x64004800b000a)) (q (w 0x4c42ce80ce800b 0x36c04383470076 0x15c0158139020e 0x14004800100ba) (w 0x1b40008190800b 0x2ad2005c0050013 0x28c449780b907c6 0x16bc253843b12b2))) (q (q (w 0x1cf41e784190896 0x3e015808f0002 0x43c2c3822700c5 0x39c518892f021a) (w 0x19ac33681a70976 0x30e2009c40d0812 0x9400983cf001e 0x5c2058a1f0916)) (q (w 0x109c3f087e91ce6 0xa1c09487310ede 0x5cc08a8033004e 0x185444b841d01f2) (w 0x19d447386170c06 0x352c30c863702b2 0x15c2ec85370186 0x14005802b011e)))))) (q (q (q (q (w 0xa84284400f8002 0x117412385430d4e 0x33140fa84570eae 0x184c347861911ce) (w 0x4e28f80f71a96 0x26c01e803f0081 0x277426a82410e62 0x1f5415b89730a32)) (q (w 0x144c28f80131936 0x14dc00580c3001e 0x23c00080570bb2 0x186433a8615124a) (w 0x1407b802b1a96 0xac3848048801f 0x1c7c38d851f0e2e 0x176429b800b001e))) (q (q (w 0x28c2007c00100ae 0x225c52385e900f6 0x1a4412e83a50542 0x183c4d48c1f1652) (w 0x107401987210972 0x1d3439d80010056 0x4e22b800b0eaa 0x1b94473801100d1)) (q (w 0x211c3478693117e 0xac00987490b86 0x1d2c22b800b0eaa 0x2c01580650ea2) (w 0x15c00285d90a6e 0x12401540118002 0x1e8c28f879d0eb6 0x14dc008800f0f4e)))) (q (q (q (w 0x142ec800b017a 0xa005c00100ae 0x25342894003839a 0x66408f8075071e) (w 0x4624d8804801f 0xa9c52384d70df1 0x77c18a825d0542 0x24bc51889331426)) (q (w 0x73418280110a3e 0x1b944738897001e 0x1a3c3498691117e 0x25c061802b099e) (w 0x15c06c800711d2 0x350a007c0090002 0x462688021001a 0x11a415384910df1))) (q (q (w 0x102c182848b1266 0x1604096800d020a 0x239c44b8e5d1462 0x1a3c349869110de) (w 0x45401c803b0022 0x25c061802b001e 0x15c06c800711d2 0x2daa006c0090002)) (q (w 0xc1409f86fb0106 0x343f487d50006 0xac0618009000e 0x140058001012e) (w 0x2a 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1.H4 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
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
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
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
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1716 := (m.upC 33 0 [32, 41] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h39 h53 h59 h76 h95 h97 h107 h108 h111 h115 h117 h124 h128
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u43 := (R u107 Z2170 107)
  have u44 := (R u108 Z2223 108)
  have u106 := (R u124 (R u108 (R u107 Z2252 107) 108) 124)
  have u112 := (R u124 (R u108 (R u107 Z2255 107) 108) 124)
  have u100 := (R u124 (R u108 (R u107 Z2257 107) 108) 124)
  have u51 := (R u115 Z2594 115)
  have u123 := (R u59 Z3018 59)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2546959 := ⟨⟨⟨⟨⟨(R u1 Z8 1),Z917,(R u98 Z1740 98),Z3427⟩,⟨(R u39 Z309 39),(R (R Z1153 u31 31) u55 55),(R u34 Z2137 34),Z3706⟩,⟨(R u107 Z554 107),Z1282,(R (R u115 Z2644 115) u123 123),Z3915⟩,⟨Z724,Z1492,Z2965,Z4018⟩⟩,⟨⟨(R u1 Z103 1),(R u18 Z974 18),(R (R (R Z1899 u97 97) u103 103) u117 117),Z3489⟩,⟨(R Z348 u103 103),Z1189,(R Z2325 u111 111),Z3774⟩,⟨Z628,(R u82 Z1328 82),(R u53 Z2757 53),Z3940⟩,⟨Z778,Z1515,(R (R u124 (R Z3119 u123 123) 124) u128 128),Z4043⟩⟩,⟨⟨(R (R (R Z193 u66 66) u76 76) u100 100),Z1023,(R u39 Z1962 39),Z3572⟩,⟨Z406,Z1215,Z2365,Z3831⟩,⟨Z652,Z1375,(R (R Z2881 u55 55) u64 64),Z3964⟩,⟨Z794,Z1540,Z3211,Z4071⟩⟩,⟨⟨Z275,(R u18 Z1094 18),Z2053,Z3632⟩,⟨(R u65 Z452 65),Z1234,(R u34 (R u18 Z2561 18) 34),Z3878⟩,⟨Z680,(R u124 Z1427 124),(R u59 Z2927 59),Z3986⟩,⟨(R u82 (R u65 Z859 65) 82),Z1644,Z3321,(R Z4133 u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z948,(R (R Z1770 u43 43) u51 51),Z3445⟩,⟨Z317,Z1161,(R u107 Z2211 107),Z3739⟩,⟨(R u107 Z558 107),(R u18 Z1290 18),(R (R Z2671 u51 51) u60 60),(R Z3920 u76 76)⟩,⟨(R (R Z749 u31 31) u47 47),(R Z1496 u95 95),(R Z2989 u60 60),(R Z4025 u112 112)⟩⟩,⟨⟨(R u65 Z118 65),(R u18 Z985 18),(R u34 Z1916 34),Z3496⟩,⟨Z375,Z1196,Z2330,Z3800⟩,⟨Z633,(R u82 Z1334 82),Z2794,Z3945⟩,⟨Z782,Z1525,(R u127 Z3162 127),Z4050⟩⟩,⟨⟨(R u1 Z212 1),Z1044,(R (R (R u39 Z1984 39) u47 47) u55 55),Z3594⟩,⟨(R u1 Z423 1),Z1222,(R (R Z2378 u106 106) u112 112),Z3850⟩,⟨Z657,(R (R Z1392 u95 95) u123 123),(R Z2906 u128 128),Z3971⟩,⟨Z805,Z1546,Z3223,Z4078⟩⟩,⟨⟨Z282,(R u82 Z1108 82),Z2064,Z3642⟩,⟨(R Z484 u2 2),Z1248,(R u98 (R u82 Z2587 82) 98),Z3896⟩,⟨Z701,(R Z1441 u76 76),Z2946,Z3997⟩,⟨(R u18 Z890 18),(R (R Z1656 u95 95) u128 128),Z3328,(R Z4140 u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z960,(R u34 Z1803 34),Z3458⟩,⟨Z328,(R Z1177 u95 95),(R (R Z2299 u47 47) u61 61),Z3759⟩,⟨(R Z590 u44 44),(R u18 Z1303 18),(R u124 Z2691 124),(R Z3924 u76 76)⟩,⟨Z755,Z1501,(R u124 Z3004 124),Z4031⟩⟩,⟨⟨(R u65 Z128 65),(R u82 Z1000 82),(R u98 Z1938 98),Z3524⟩,⟨Z388,Z1200,Z2341,Z3808⟩,⟨Z639,(R u59 Z1350 59),(R Z2801 u117 117),(R Z3952 u112 112)⟩,⟨Z786,Z1530,Z3177,Z4057⟩⟩,⟨⟨(R u65 Z231 65),Z1063,(R u39 Z2016 39),Z3613⟩,⟨(R u65 Z437 65),Z1226,(R (R Z2459 u47 47) u64 64),Z3857⟩,⟨Z663,Z1399,(R Z2911 u128 128),Z3977⟩,⟨(R (R Z825 u76 76) u112 112),Z1552,(R Z3227 u128 128),Z4097⟩⟩,⟨⟨Z293,(R u82 Z1115 82),(R u107 Z2102 107),Z3680⟩,⟨Z512,Z1264,(R u115 Z2627 115),Z3901⟩,⟨Z713,(R (R Z1470 u31 31) u61 61),Z2956,Z4004⟩,⟨(R u82 Z903 82),(R u34 (R u1 Z1668 1) 34),Z3341,Z4148⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z964,Z1852,Z3464⟩,⟨Z334,Z1182,Z2309,Z3764⟩,⟨Z622,(R u82 Z1319 82),(R (R (R u53 Z2724 53) u55 55) u61 61),(R Z3933 u76 76)⟩,⟨(R (R Z774 u95 95) u111 111),Z1507,(R u124 (R u108 Z3111 108) 124),Z4036⟩⟩,⟨⟨Z158,(R u82 Z1010 82),(R u98 Z1948 98),Z3542⟩,⟨Z401,Z1211,Z2345,Z3826⟩,⟨Z647,(R u59 Z1361 59),(R u127 Z2841 127),Z3960⟩,⟨Z790,Z1535,(R (R Z3200 u61 61) u64 64),Z4064⟩⟩,⟨⟨(R u65 Z238 65),(R u18 Z1077 18),(R u39 Z2020 39),Z3617⟩,⟨(R u65 Z446 65),Z1230,(R (R Z2539 u97 97) u117 117),Z3873⟩,⟨Z669,(R Z1418 u60 60),(R u59 Z2916 59),Z3982⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z1629 u31 31) u64 64),(R (R u127 (R (R (R Z3263 u95 95) u111 111) u123 123) 127) u128 128),Z4126⟩⟩,⟨⟨(R u39 Z304 39),Z1126,(R (R Z2115 u97 97) u106 106),Z3688⟩,⟨Z529,Z1273,(R u115 Z2636 115),Z3908⟩,⟨Z720,Z1479,(R Z2960 u123 123),Z4012⟩,⟨(R u82 Z910 82),(R u34 Z1716 34),Z3397,Z4164⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z922,(R (R (R u98 (R (R Z1745 u66 66) u97 97) 98) u100 100) u106 106),Z3434⟩,⟨(R u39 Z310 39),(R (R Z1154 u31 31) u55 55),(R u108 (R u107 Z2198 107) 108),Z3733⟩,⟨Z555,Z1285,(R (R u115 Z2645 115) u123 123),Z3917⟩,⟨Z726,Z1493,Z2971,Z4019⟩⟩,⟨⟨(R u65 Z115 65),(R u18 Z981 18),(R (R (R Z1901 u97 97) u103 103) u117 117),Z3491⟩,⟨(R Z349 u103 103),Z1190,(R Z2326 u111 111),Z3793⟩,⟨Z630,(R u82 Z1329 82),(R u53 Z2762 53),Z3942⟩,⟨Z779,Z1516,(R u127 Z3151 127),Z4046⟩⟩,⟨⟨Z194,(R u53 Z1032 53),(R (R (R u39 Z1979 39) u47 47) u55 55),Z3582⟩,⟨(R u1 Z411 1),Z1216,Z2375,Z3832⟩,⟨Z653,Z1381,(R (R Z2883 u55 55) u64 64),Z3965⟩,⟨Z795,Z1541,Z3220,Z4072⟩⟩,⟨⟨Z276,(R u18 Z1095 18),(R (R (R Z2058 u100 100) u103 103) u112 112),Z3633⟩,⟨Z455,Z1235,(R u98 (R u82 Z2577 82) 98),Z3879⟩,⟨Z690,(R u124 Z1429 124),(R u59 Z2928 59),Z3987⟩,⟨(R u82 (R u65 Z862 65) 82),Z1649,Z3323,(R Z4134 u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u115 Z950 115),(R u115 (R u107 Z1792 107) 115),Z3446⟩,⟨(R u39 Z318 39),Z1162,(R (R (R u107 Z2222 107) u111 111) u123 123),Z3741⟩,⟨(R Z559 u76 76),(R u18 Z1293 18),(R u124 (R u115 Z2678 115) 124),(R Z3921 u76 76)⟩,⟨(R (R Z750 u31 31) u47 47),(R Z1497 u95 95),(R u124 Z2992 124),Z4026⟩⟩,⟨⟨(R u65 Z125 65),(R u82 Z997 82),(R u98 Z1932 98),Z3498⟩,⟨Z377,Z1197,Z2332,Z3801⟩,⟨Z634,Z1337,Z2795,Z3946⟩,⟨Z783,Z1527,(R u127 Z3163 127),Z4051⟩⟩,⟨⟨(R u65 Z221 65),Z1051,Z2011,Z3595⟩,⟨(R u1 Z424 1),Z1223,(R (R Z2381 u106 106) u112 112),Z3852⟩,⟨Z658,(R (R Z1393 u95 95) u123 123),(R Z2907 u128 128),(R Z3972 u112 112)⟩,⟨Z806,Z1547,(R Z3224 u128 128),Z4083⟩⟩,⟨⟨Z287,(R u82 Z1109 82),Z2070,Z3644⟩,⟨Z491,Z1254,(R u115 Z2621 115),Z3897⟩,⟨Z705,Z1447,Z2947,Z3998⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z1657 u95 95) u128 128),Z3335,Z4145⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u115 Z961 115),(R u34 Z1811 34),Z3460⟩,⟨Z329,(R Z1179 u95 95),(R (R Z2300 u47 47) u61 61),Z3761⟩,⟨(R Z591 u44 44),(R u18 Z1305 18),(R u53 Z2710 53),(R Z3925 u76 76)⟩,⟨Z761,Z1502,(R Z3016 u106 106),Z4033⟩⟩,⟨⟨(R u65 Z129 65),(R u82 Z1007 82),(R u98 Z1942 98),Z3536⟩,⟨Z389,Z1201,Z2342,Z3809⟩,⟨Z643,(R u59 Z1351 59),(R Z2802 u117 117),Z3954⟩,⟨Z787,Z1532,Z3195,Z4058⟩⟩,⟨⟨(R u65 Z232 65),(R Z1072 u117 117),(R u39 Z2017 39),Z3614⟩,⟨(R u65 Z440 65),Z1227,(R (R (R Z2460 u44 44) u47 47) u64 64),Z3861⟩,⟨Z664,Z1400,Z2912,Z3978⟩,⟨(R (R Z826 u76 76) u112 112),Z1606,Z3228,Z4101⟩⟩,⟨⟨(R Z294 u66 66),(R u82 Z1119 82),(R u107 Z2103 107),Z3682⟩,⟨Z513,Z1265,(R u115 Z2630 115),Z3902⟩,⟨Z717,(R (R Z1471 u31 31) u61 61),Z2957,Z4009⟩,⟨(R u82 Z906 82),(R u34 (R u1 Z1669 1) 34),Z3351,Z4151⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z970,(R u53 (R u39 Z1866 39) 53),Z3465⟩,⟨Z340,Z1184,Z2319,Z3765⟩,⟨Z624,(R u82 Z1322 82),(R (R (R u53 Z2726 53) u55 55) u61 61),(R Z3936 u76 76)⟩,⟨(R (R Z775 u95 95) u111 111),Z1509,(R u124 Z3112 124),Z4040⟩⟩,⟨⟨(R Z164 u2 2),(R u82 Z1011 82),(R u98 Z1949 98),Z3543⟩,⟨Z402,Z1212,Z2348,Z3827⟩,⟨Z648,(R Z1362 u31 31),(R u127 (R u115 Z2850 115) 127),Z3961⟩,⟨Z791,Z1536,(R (R Z3201 u61 61) u64 64),Z4065⟩⟩,⟨⟨(R u65 Z239 65),(R u18 Z1081 18),(R u39 Z2021 39),Z3618⟩,⟨(R u65 Z447 65),Z1231,(R u34 (R u18 Z2551 18) 34),Z3874⟩,⟨Z670,Z1421,Z2921,Z3983⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z1630 u31 31) u64 64),Z3317,Z4129⟩⟩,⟨⟨Z305,Z1129,(R u34 Z2125 34),Z3697⟩,⟨(R Z536 u43 43),Z1274,(R u115 Z2639 115),(R Z3909 u112 112)⟩,⟨Z721,Z1480,(R Z2961 u123 123),Z4015⟩,⟨(R u82 Z912 82),(R u34 Z1719 34),Z3399,Z4166⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z934,Z1746,Z3437⟩,⟨Z314,(R (R Z1155 u31 31) u55 55),(R u108 (R u107 Z2200 107) 108),Z3735⟩,⟨(R u107 Z556 107),Z1286,(R (R u115 Z2646 115) u123 123),(R Z3918 u76 76)⟩,⟨(R (R Z747 u31 31) u47 47),(R Z1494 u95 95),Z2972,Z4020⟩⟩,⟨⟨(R u65 Z116 65),(R u18 Z983 18),(R (R (R Z1904 u97 97) u103 103) u117 117),Z3493⟩,⟨(R Z352 u103 103),Z1191,(R Z2328 u111 111),Z3794⟩,⟨Z631,(R u82 Z1331 82),Z2779,Z3943⟩,⟨Z780,Z1519,(R u127 Z3153 127),Z4047⟩⟩,⟨⟨(R u1 Z205 1),(R u53 Z1038 53),(R (R (R u39 Z1982 39) u47 47) u55 55),Z3589⟩,⟨(R u1 Z417 1),Z1217,(R (R Z2376 u106 106) u112 112),Z3847⟩,⟨Z654,(R (R Z1389 u95 95) u123 123),(R (R Z2884 u55 55) u64 64),Z3966⟩,⟨Z796,Z1542,Z3221,Z4075⟩⟩,⟨⟨Z277,(R u82 Z1103 82),(R (R (R Z2059 u100 100) u103 103) u112 112),Z3639⟩,⟨Z459,Z1236,(R u98 (R u82 Z2583 82) 98),Z3881⟩,⟨Z691,(R u124 Z1433 124),Z2943,Z3988⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R Z1654 u95 95) u128 128),Z3325,(R Z4137 u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u115 Z952 115),(R u34 Z1800 34),Z3447⟩,⟨(R u39 Z319 39),Z1167,Z2276,Z3756⟩,⟨(R Z587 u44 44),(R u18 Z1297 18),(R u115 Z2680 115),(R Z3922 u76 76)⟩,⟨Z751,(R Z1499 u95 95),(R u124 Z2995 124),Z4027⟩⟩,⟨⟨(R u65 Z126 65),(R u82 Z998 82),(R u98 Z1936 98),Z3500⟩,⟨Z382,Z1198,Z2333,Z3803⟩,⟨Z637,Z1341,Z2799,Z3947⟩,⟨Z784,Z1528,(R u127 Z3166 127),Z4055⟩⟩,⟨⟨(R u65 Z225 65),Z1052,(R u39 Z2013 39),Z3596⟩,⟨(R u1 Z426 1),Z1224,(R (R (R Z2456 u44 44) u47 47) u64 64),Z3854⟩,⟨Z659,Z1394,(R Z2909 u128 128),Z3973⟩,⟨Z811,Z1548,(R Z3225 u128 128),(R Z4085 u112 112)⟩⟩,⟨⟨Z288,(R u82 Z1113 82),Z2083,Z3649⟩,⟨(R (R (R Z509 u66 66) u76 76) u106 106),Z1259,(R u115 Z2623 115),Z3899⟩,⟨Z707,Z1455,Z2948,(R Z3999 u112 112)⟩,⟨(R u82 Z901 82),(R u34 (R u1 Z1663 1) 34),Z3337,Z4146⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u115 Z962 115),(R u34 Z1812 34),Z3462⟩,⟨Z331,(R Z1180 u95 95),(R (R Z2302 u47 47) u61 61),Z3762⟩,⟨Z618,(R u18 Z1306 18),(R (R (R u53 Z2721 53) u55 55) u61 61),(R Z3930 u76 76)⟩,⟨(R Z772 u111 111),Z1503,(R u63 (R u59 Z3031 59) 63),Z4034⟩⟩,⟨⟨(R u65 Z130 65),(R u82 Z1008 82),(R u98 Z1943 98),Z3538⟩,⟨Z399,Z1202,Z2343,Z3817⟩,⟨Z645,(R u59 Z1356 59),(R Z2804 u117 117),Z3957⟩,⟨Z788,Z1533,(R (R Z3198 u61 61) u64 64),Z4061⟩⟩,⟨⟨(R u65 Z233 65),(R Z1074 u117 117),(R u39 Z2018 39),Z3615⟩,⟨(R u65 Z441 65),Z1228,Z2488,Z3866⟩,⟨Z665,Z1406,(R u59 Z2914 59),Z3980⟩,⟨(R (R Z828 u76 76) u112 112),Z1620,(R Z3229 u128 128),(R Z4124 u112 112)⟩⟩,⟨⟨Z300,(R u82 Z1120 82),(R u107 Z2106 107),Z3684⟩,⟨Z517,Z1268,(R u115 Z2632 115),Z3903⟩,⟨Z718,(R (R Z1473 u31 31) u61 61),Z2958,Z4010⟩,⟨(R u82 Z907 82),(R u34 Z1714 34),Z3378,Z4152⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u18 Z971 18),(R u53 (R u39 Z1868 39) 53),Z3467⟩,⟨Z343,Z1187,(R Z2323 u111 111),Z3767⟩,⟨Z625,(R u82 Z1323 82),Z2753,(R Z3937 u76 76)⟩,⟨(R (R Z776 u95 95) u111 111),Z1510,(R u124 (R u108 Z3113 108) 124),(R Z4041 u112 112)⟩⟩,⟨⟨(R (R (R Z189 u66 66) u76 76) u100 100),(R u82 Z1012 82),(R u98 Z1950 98),Z3553⟩,⟨Z403,Z1213,Z2363,Z3829⟩,⟨Z650,Z1369,Z2859,Z3962⟩,⟨Z792,Z1538,Z3208,Z4069⟩⟩,⟨⟨Z244,(R u18 Z1087 18),Z2028,Z3619⟩,⟨(R u65 Z449 65),Z1232,(R u34 (R u18 Z2557 18) 34),Z3875⟩,⟨Z671,(R u124 Z1424 124),Z2922,Z3984⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z1631 u31 31) u64 64),Z3318,Z4130⟩⟩,⟨⟨(R u39 Z307 39),Z1132,(R u34 Z2126 34),Z3703⟩,⟨Z550,Z1277,(R (R u115 Z2641 115) u123 123),Z3911⟩,⟨Z722,Z1490,(R Z2962 u123 123),Z4016⟩,⟨(R u82 Z914 82),(R u34 Z1720 34),Z3417,(R u82 Z914 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z941 u51 51),(R u39 Z1753 39),Z3439⟩,⟨(R u39 Z315 39),Z1158,(R u108 (R u107 Z2205 107) 108),Z3738⟩,⟨(R u107 Z557 107),Z1288,Z2647,(R Z3919 u76 76)⟩,⟨(R (R Z748 u31 31) u47 47),(R Z1495 u95 95),Z2984,Z4024⟩⟩,⟨⟨(R u65 Z117 65),(R u18 Z984 18),Z1905,Z3495⟩,⟨Z353,Z1192,Z2329,Z3799⟩,⟨Z632,(R u82 Z1332 82),Z2793,Z3944⟩,⟨Z781,Z1520,(R u127 Z3154 127),Z4049⟩⟩,⟨⟨(R u1 Z211 1),(R u53 Z1043 53),(R (R (R u39 Z1983 39) u47 47) u55 55),Z3591⟩,⟨(R u1 Z420 1),Z1218,(R (R Z2377 u106 106) u112 112),Z3849⟩,⟨Z656,(R (R Z1390 u95 95) u123 123),Z2901,Z3967⟩,⟨Z797,Z1545,Z3222,Z4076⟩⟩,⟨⟨Z281,(R u82 Z1107 82),(R (R (R Z2062 u100 100) u103 103) u112 112),Z3641⟩,⟨Z472,Z1247,(R u98 (R u82 Z2586 82) 98),(R Z3895 u76 76)⟩,⟨Z694,(R u124 Z1438 124),Z2945,Z3991⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z1655 u95 95) u128 128),Z3327,(R Z4138 u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u115 Z953 115),(R u34 Z1802 34),Z3452⟩,⟨(R u39 Z320 39),(R Z1176 u95 95),(R (R Z2297 u47 47) u61 61),Z3758⟩,⟨(R Z588 u44 44),(R u18 Z1299 18),(R u124 (R u115 Z2682 115) 124),(R Z3923 u76 76)⟩,⟨Z752,Z1500,Z2998,Z4030⟩⟩,⟨⟨(R u65 Z127 65),(R u82 Z999 82),(R u98 Z1937 98),Z3521⟩,⟨Z387,Z1199,Z2339,Z3806⟩,⟨Z638,(R u59 Z1345 59),(R Z2800 u117 117),Z3951⟩,⟨Z785,Z1529,(R Z3175 u117 117),(R Z4056 u112 112)⟩⟩,⟨⟨(R u65 Z226 65),Z1057,(R u39 Z2014 39),Z3602⟩,⟨(R u65 Z434 65),Z1225,(R (R (R Z2458 u44 44) u47 47) u64 64),Z3856⟩,⟨Z660,Z1395,(R Z2910 u128 128),Z3974⟩,⟨Z817,Z1551,(R Z3226 u128 128),Z4095⟩⟩,⟨⟨Z289,(R u82 Z1114 82),(R Z2088 u43 43),Z3651⟩,⟨(R (R (R Z511 u66 66) u76 76) u106 106),Z1262,(R u115 Z2624 115),Z3900⟩,⟨Z709,(R (R Z1469 u31 31) u61 61),Z2955,(R Z4000 u112 112)⟩,⟨(R u82 Z902 82),(R u34 (R u1 Z1666 1) 34),Z3339,Z4147⟩⟩⟩,⟨⟨⟨Z88,(R u115 Z963 115),(R u34 Z1815 34),Z3463⟩,⟨Z332,(R Z1181 u95 95),Z2308,Z3763⟩,⟨Z621,(R u82 Z1316 82),(R (R (R u53 Z2722 53) u55 55) u61 61),(R (R Z3931 u76 76) u112 112)⟩,⟨(R (R Z773 u95 95) u111 111),Z1504,(R (R u59 (R (R Z3042 u43 43) u51 51) 59) u60 60),Z4035⟩⟩,⟨⟨Z139,(R u82 Z1009 82),(R u98 Z1944 98),Z3540⟩,⟨Z400,Z1210,Z2344,Z3823⟩,⟨Z646,(R u59 Z1357 59),(R u127 (R u115 Z2837 115) 127),Z3958⟩,⟨Z789,Z1534,(R (R Z3199 u61 61) u64 64),Z4062⟩⟩,⟨⟨(R u65 Z237 65),Z1076,(R u39 Z2019 39),Z3616⟩,⟨(R u65 Z443 65),Z1229,(R Z2512 u51 51),Z3868⟩,⟨Z666,Z1411,(R u59 Z2915 59),Z3981⟩,⟨(R (R Z829 u76 76) u112 112),(R (R Z1628 u31 31) u64 64),(R u127 Z3254 127),Z4125⟩⟩,⟨⟨Z302,(R u82 Z1121 82),Z2109,Z3686⟩,⟨Z518,Z1271,(R u115 Z2633 115),Z3904⟩,⟨Z719,Z1478,(R Z2959 u123 123),Z4011⟩,⟨(R u82 Z909 82),(R u34 Z1715 34),Z3395,Z4162⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u18 Z972 18),Z1887,Z3488⟩,⟨Z347,Z1188,(R Z2324 u111 111),Z3773⟩,⟨Z627,(R u82 Z1325 82),(R u53 Z2755 53),(R Z3939 u76 76)⟩,⟨Z777,Z1513,(R u124 (R u108 Z3117 108) 124),Z4042⟩⟩,⟨⟨(R (R (R Z191 u66 66) u76 76) u100 100),Z1021,Z1955,Z3561⟩,⟨Z405,Z1214,Z2364,Z3830⟩,⟨Z651,Z1370,(R (R Z2880 u55 55) u64 64),Z3963⟩,⟨Z793,Z1539,Z3210,(R Z4070 u112 112)⟩⟩,⟨⟨(R Z272 u2 2),(R u18 Z1089 18),Z2031,Z3620⟩,⟨(R u65 Z450 65),Z1233,(R u34 (R u18 Z2560 18) 34),Z3877⟩,⟨Z677,Z1425,(R u59 Z2926 59),Z3985⟩,⟨(R u18 (R u1 Z840 1) 18),Z1643,Z3319,Z4132⟩⟩,⟨⟨Z308,(R (R Z1151 u31 31) u55 55),(R u34 Z2135 34),Z3704⟩,⟨(R u107 Z551 107),Z1280,(R (R u115 Z2642 115) u123 123),Z3914⟩,⟨Z723,Z1491,(R Z2964 u123 123),Z4017⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 (R Z1729 u2 2) 34),Z3424,(R u82 (R Z916 u66 66) 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
