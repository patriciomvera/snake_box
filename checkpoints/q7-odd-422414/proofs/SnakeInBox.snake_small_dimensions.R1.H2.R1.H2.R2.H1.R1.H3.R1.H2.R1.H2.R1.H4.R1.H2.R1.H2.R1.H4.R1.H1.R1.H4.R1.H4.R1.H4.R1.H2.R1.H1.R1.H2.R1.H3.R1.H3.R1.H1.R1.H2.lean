import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s2577122 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 86871619387416) (lf 155655) (lf 155655)) (lf 35736342732825) (lf 680003) (lf 1941613)) (node (node (lf 25840603766799) (lf 15704809578) (lf 25840603766799) (lf 25840603766799)) (lf 11342766217) (lf 1679437) (lf 205616728391734)) (node (node (lf 117108525703317) (lf 1876163) (lf 117108525703317) (lf 117108525703317)) (lf 106114751733905) (lf 14967054547) (lf 3490079)) (node (lf 120407194837147) (lf 106115288604825) (lf 14967070927) (lf 3391835))) (node (node (node (lf 4764803079) (lf 10469269532) (lf 4764803079) (lf 4764803079)) (lf 106113677861009) (lf 1679561) (lf 16175194319)) (node (node (lf 96217938927759) (lf 11677769774) (lf 96217938927759) (lf 96217938927759)) (lf 58827831861259) (lf 1504245711217672206) (lf 1711436585663037500)) (node (node (lf 100615985504407) (lf 133054732320846) (lf 100615985504407) (lf 100615985504407)) (lf 837769598262853778) (lf 8120901717) (lf 3408175)) (node (lf 8043618172539877081226) (lf 103916399648923) (lf 893029) (lf 3359083))) (node (node (node (lf 7305658333200028598407) (lf 138548935098396) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 827433) (lf 1630343) (lf 132506990739632)) (node (node (lf 97316511015049) (lf 131953610063926) (lf 97316511015049) (lf 97316511015049)) (lf 7315365933) (lf 925713) (lf 3227907)) (node (node (lf 84626873552489231146975240) (lf 16644874360) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 3825655831) (lf 1558295504352788506) (lf 3277117)) (node (lf 121508719730829) (lf 35738221912093) (lf 130857454813382) (lf 3252619))) (node (node (node (lf 11476770955) (lf 136350046027806) (lf 11476770955) (lf 11476770955)) (lf 12282306727) (lf 99739700883462732043010058) (lf 68727597867123)) (node (node (lf 5570453523) (lf 12885450816) (lf 5570453523) (lf 5570453523)) (lf 1450033) (lf 5973385299) (lf 3162391)) (node (lf 1269787) (lf 35737953558581) (lf 8389369933) (lf 3342663)) (node (lf 122606218043535) (lf 1441187618913452080) (lf 9150666052578913616040) (lf 10939924496)))) (node (node (node (node (lf 1204359) (lf 102264782405656) (lf 1204359) (lf 1204359)) (lf 2214797329) (lf 1728707) (lf 110016382146554406048989228)) (node (node (lf 43432789794827) (lf 16241680498) (lf 43432789794827) (lf 43432789794827)) (lf 15637815465) (lf 630797) (lf 8120901689)) (node (node (lf 1237015) (lf 16107724912) (lf 1237015) (lf 1237015)) (lf 864788446912512144) (lf 14967054487) (lf 3227941)) (node (lf 120407060603019) (lf 864792845495894168) (lf 14966972575) (lf 3318163))) (node (node (node (lf 4764917767) (lf 102265050841116) (lf 4764917767) (lf 4764917767)) (lf 864779649745617040) (lf 1876173) (lf 16040943791)) (node (node (lf 113810124955787) (lf 133052584837166) (lf 113810124955787) (lf 113810124955787)) (lf 102816082649227) (lf 1071978770998050958) (lf 139104664527037)) (node (node (lf 12282175639) (lf 15369715802) (lf 12282175639) (lf 12282175639)) (lf 4094074931) (lf 8120901657) (lf 3326257)) (node (lf 103914654638235) (lf 103366643761306) (lf 1941733) (lf 3539307))) (node (node (node (lf 110512261111943) (lf 100066161770526) (lf 110512261111943) (lf 110512261111943)) (lf 10773348927599370633250) (lf 598025) (lf 64329148424243)) (node (node (lf 792713258540826760) (lf 105565599039546) (lf 792713258540826760) (lf 792713258540826760)) (lf 26941189349391) (lf 63228026183699) (lf 3350935)) (node (node (lf 88520954929289) (lf 133056611369066) (lf 88520954929289) (lf 88520954929289)) (lf 11437233557518980268054) (lf 8191345281055680184474) (lf 3408193)) (node (lf 8117414157133615939724) (lf 68723570745373) (lf 130857051930790) (lf 3449251))) (node (node (node (lf 13624270987) (lf 12215148598) (lf 13624270987) (lf 13624270987)) (lf 11745419399) (lf 129207314784459) (lf 112434528969722038816768052)) (node (node (lf 14161191059) (lf 12885729344) (lf 14161191059) (lf 14161191059)) (lf 62126769446959) (lf 6241820693) (lf 3424537)) (node (lf 50029859676187) (lf 35737953542169) (lf 121510733455517) (lf 3408207)) (node (lf 999887088878043278) (lf 106115557171377) (lf 1630362445917274154) (lf 105562780467216)))) (node (node (node (node (lf 1335435) (lf 119856968712216) (lf 1335435) (lf 1335435)) (lf 88521357631633) (lf 696387) (lf 139104127639757)) (node (node (lf 43433863667727) (lf 16912769148) (lf 43433863667727) (lf 43433863667727)) (lf 8560118009301034123400) (lf 15906480331) (lf 136904835801273)) (node (node (lf 30238247673863) (lf 16644595832) (lf 30238247673863) (lf 30238247673863)) (lf 1466419) (lf 14161600663) (lf 3162407)) (node (lf 102815008776331) (lf 1531963) (lf 193520221224992) (lf 3514795))) (node (node (node (lf 11208302727) (lf 113260167282716) (lf 11208302727) (lf 11208302727)) (lf 417827) (lf 1468213065706651654) (lf 1974385)) (node (node (lf 113811198828687) (lf 105565330604086) (lf 113811198828687) (lf 113811198828687)) (lf 837765199679471754) (lf 647241) (lf 139104597409980)) (node (node (lf 100615985488007) (lf 136354072559706) (lf 100615985488007) (lf 100615985488007)) (lf 3825639445) (lf 16711885001) (lf 3424567)) (node (lf 103914386186381) (lf 35738222026805) (lf 15638225063) (lf 3375473))) (node (node (node (lf 900812294652502150) (lf 13087522846) (lf 900812294652502150) (lf 900812294652502150)) (lf 1368103) (lf 15638143177) (lf 134706483585203)) (node (node (lf 1204243) (lf 119859250413626) (lf 1204243) (lf 1204243)) (lf 1360113478899384334) (lf 14295916691) (lf 3547567)) (node (node (lf 119307280490633) (lf 136355548954736) (lf 119307280490633) (lf 119307280490633)) (lf 100617327796375) (lf 1810525) (lf 3547567)) (node (lf 1288047087694594070) (lf 139100906021021) (lf 16175145161) (lf 3391869))) (node (node (node (lf 7453250302387237781643) (lf 1335363) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 3288670247) (lf 120410416439435) (lf 139104933028053)) (node (node (lf 12013756563) (lf 133053792796736) (lf 12013756563) (lf 12013756563)) (lf 62126769446929) (lf 16443416787) (lf 3375389)) (node (lf 50031738724379) (lf 66524816023577) (lf 139103053717661) (lf 3211601)) (node (lf 18144022470681) (lf 869298094524989600) (lf 130307900334251) (lf 119856431841296)))) (node (node (node (node (lf 873787397950750854) (lf 133051108442136) (lf 873787397950750854) (lf 873787397950750854)) (lf 106113677910161) (lf 11953940565911115726914) (lf 1135037413930598604)) (node (node (lf 113809185431691) (lf 11677491246) (lf 113809185431691) (lf 113809185431691)) (lf 58827831877675) (lf 15906480269) (lf 1121530463204868280)) (node (node (lf 87421443301523) (lf 13825253454) (lf 87421443301523) (lf 87421443301523)) (lf 102816619585683) (lf 118761350283414) (lf 3162411)) (node (lf 120409073868939) (lf 1414163272303001626) (lf 8929278099347788546210) (lf 3342691))) (node (node (node (lf 13355835527) (lf 128653330300956) (lf 13355835527) (lf 13355835527)) (lf 1466531) (lf 13490512007) (lf 1085498367919587504)) (node (node (lf 7600842271574581174410) (lf 119858981978166) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 4094009387) (lf 925773) (lf 1949918)) (node (node (lf 6715326495144419672198) (lf 16108003440) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1499191) (lf 1794139) (lf 3391803)) (node (lf 103914654638221) (lf 68723570860085) (lf 16040878279) (lf 3539313))) (node (node (node (lf 1812062219) (lf 15369224222) (lf 1812062219) (lf 1812062219)) (lf 100617059377319) (lf 1663051) (lf 134156727763122)) (node (node (lf 3422740499) (lf 131953878499386) (lf 3422740499) (lf 3422740499)) (lf 1071953480082866342) (lf 16309182611) (lf 3293453)) (node (node (lf 7969822190145161576596) (lf 138555109113976) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 828762948696850582) (lf 6241869853) (lf 3260741)) (node (lf 88521357615247) (lf 138551150198940) (lf 15638012073) (lf 3383707))) (node (node (node (lf 112710479126669) (lf 14630469667) (lf 112710479126669) (lf 112710479126669)) (lf 3288670217) (lf 8043708269824413548682) (lf 1135043461982748884)) (node (node (lf 15944596496403) (lf 13826023502) (lf 15944596496403) (lf 15944596496403)) (lf 132503030849705) (lf 16443482325) (lf 3359007)) (node (lf 85232590957988797898440714) (lf 136902151184567) (lf 1135028616763703452) (lf 3342675)) (node (lf 2214846489) (lf 106115221553312) (lf 1071986469458690218) (lf 133050571571216))))) (node (node (node (node (node (lf 548871) (lf 10939990040) (lf 548871) (lf 548871)) (lf 2214830105) (lf 811075) (lf 68727060930667)) (node (node (lf 43432789811215) (lf 16107044899) (lf 43432789811215) (lf 43432789811215)) (lf 15637749927) (lf 630859) (lf 2039929)) (node (node (lf 116558434312338) (lf 15704342595) (lf 116558434312338) (lf 116558434312338)) (lf 132504104607913) (lf 14564352199) (lf 3522847)) (node (lf 102814874558611) (lf 136902151184553) (lf 14967070879) (lf 3473755))) (node (node (node (lf 1543626759) (lf 10940022812) (lf 1543626759) (lf 1543626759)) (lf 725166411895472272) (lf 1745097) (lf 16175194287)) (node (node (lf 113810124972175) (lf 15369355310) (lf 113810124972175) (lf 113810124972175)) (lf 90067113590792198824411146) (lf 1071978770998051014) (lf 1711436585662906428)) (node (node (lf 10671562903) (lf 136353267253326) (lf 10671562903) (lf 10671562903)) (lf 1089971177395601554) (lf 5973385241) (lf 3457327)) (node (lf 51131384569877) (lf 846779546229620890) (lf 958565) (lf 3391851))) (node (node (node (lf 22541666164743) (lf 10603487262) (lf 22541666164743) (lf 22541666164743)) (lf 434221) (lf 598087) (lf 1990771)) (node (node (lf 97317584773261) (lf 133053121708086) (lf 97317584773261) (lf 97317584773261)) (lf 7315234829) (lf 12396716463577138528272) (lf 3260675)) (node (node (lf 84628054252200188107210772) (lf 16912449637) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 3691405351) (lf 121510733439179) (lf 3326269)) (node (lf 6936696433977169445004) (lf 68723839311917) (lf 130857454813350) (lf 3277175))) (node (node (node (lf 13624254603) (lf 138549069316126) (lf 13624254603) (lf 13624254603)) (lf 11342766215) (lf 120410416455883) (lf 68727329415221)) (node (node (lf 10134659219) (lf 13087801408) (lf 10134659219) (lf 10134659219)) (lf 35737416622125) (lf 7852433491) (lf 3211543)) (node (lf 17044376608787) (lf 35737953558553) (lf 6241755165) (lf 3162443)) (node (lf 720663361889681550) (lf 1441187618913452064) (lf 1925227) (lf 95667175669776)))) (node (node (node (node (lf 1335431) (lf 105563317338136) (lf 1335431) (lf 1335431)) (lf 4362346521) (lf 1859779) (lf 110016824868412175078228012)) (node (node (lf 25840603750407) (lf 16643981347) (lf 25840603750407) (lf 25840603750407)) (lf 12416524425) (lf 7315628109) (lf 13872496542763149099064)) (node (node (lf 17044108140563) (lf 16241279043) (lf 17044108140563) (lf 17044108140563)) (lf 1080969475564880040) (lf 14564253847) (lf 3260709)) (node (lf 120409073885339) (lf 1116998273120780456) (lf 761945) (lf 3375457))) (node (node (node (lf 79187223900077411688054791) (lf 105563585773596) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 864779649611399312) (lf 1876181) (lf 1958095)) (node (node (lf 113811198697611) (lf 136351119769646) (lf 113811198697611) (lf 113811198697611)) (lf 129205167055019) (lf 1071978770998018190) (lf 139104664395965)) (node (node (lf 100615985488019) (lf 128657491050586) (lf 100615985488019) (lf 100615985488019)) (lf 3557187605) (lf 12691900403601361141784) (lf 3162419)) (node (lf 121506840682651) (lf 846779546229620890) (lf 2007269) (lf 3244397))) (node (node (node (lf 92919001391241) (lf 102265185058846) (lf 92919001391241) (lf 92919001391241)) (lf 1384611) (lf 14564270279) (lf 7718199347)) (node (node (lf 792721505079378060) (lf 12482797626) (lf 792721505079378060) (lf 792721505079378060)) (lf 11142049619144025096206) (lf 12470512450370236071954) (lf 3449251)) (node (node (lf 101715094462601) (lf 136355146301546) (lf 101715094462601) (lf 101715094462601)) (lf 101717107957927) (lf 999920078253867162) (lf 3473729)) (node (lf 8117414155484147122316) (lf 95509714816837451367415836) (lf 1908841) (lf 3187075))) (node (node (node (lf 11476885643) (lf 12482723875) (lf 11476885643) (lf 11476885643)) (lf 12282290311) (lf 120410282221707) (lf 139104933028083)) (node (node (lf 10403111059) (lf 15369502784) (lf 10403111059) (lf 10403111059)) (lf 62125695688721) (lf 7852433429) (lf 3490073)) (node (lf 50029725442067) (lf 66524816023605) (lf 139103053766861) (lf 3457359)) (node (lf 999887088878010510) (lf 106115557171361) (lf 1630361895557480490) (lf 9664225296)))) (node (node (node (node (lf 1597579) (lf 15369175064) (lf 1597579) (lf 1597579)) (lf 106113677910173) (lf 827465) (lf 139104396091597)) (node (node (lf 81605370723237347941498886) (lf 100067235512366) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 1400875) (lf 13758980237) (lf 136905574121688)) (node (node (lf 30238650327059) (lf 16912449603) (lf 30238650327059) (lf 30238650327059)) (lf 32439284441139) (lf 14966907031) (lf 3211559)) (node (lf 120407194820747) (lf 33539064422427) (lf 1859683) (lf 3539297))) (node (node (node (lf 13355786375) (lf 119857237147676) (lf 13355786375) (lf 13355786375)) (lf 811043) (lf 13893181639) (lf 1657386792527921200)) (node (node (lf 6420178585566483398790) (lf 12214362166) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 1053937981793255562) (lf 925775) (lf 139104597278908)) (node (node (lf 10671546503) (lf 138553095848026) (lf 10671546503) (lf 10671546503)) (lf 7852204085) (lf 14564270233) (lf 3522871)) (node (lf 121506572230797) (lf 35738222026797) (lf 16040927431) (lf 3408241))) (node (node (node (lf 1138699) (lf 113260301500446) (lf 1138699) (lf 1138699)) (lf 30239724216359) (lf 14564270217) (lf 133605898215603)) (node (node (lf 1543675923) (lf 12483076154) (lf 1543675923) (lf 1543675923)) (lf 1360112928808026126) (lf 133605361361107) (lf 3383707)) (node (node (lf 119309428072601) (lf 138554572243056) (lf 119309428072601) (lf 119309428072601)) (lf 828762948696850582) (lf 6241869909) (lf 3178821)) (node (lf 1288047087694594062) (lf 139101174472861) (lf 16175145129) (lf 3416479))) (node (node (node (lf 9887797121270329483274) (lf 1597603) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 3825541159) (lf 129206509461643) (lf 1135043461982863588)) (node (node (lf 14161240211) (lf 136352327729216) (lf 14161240211) (lf 14161240211)) (lf 91882494582086001678942224) (lf 14832836821) (lf 3391773)) (node (lf 50029859659795) (lf 94300641405253634983526424) (lf 139103053652125) (lf 3162451)) (node (lf 35736342749213) (lf 106115490054320) (lf 131407411962027) (lf 15369109520)))) (node (node (node (node (lf 1105927) (lf 136349643374616) (lf 1105927) (lf 1105927)) (lf 88521223381137) (lf 1646787) (lf 1135039063399366860)) (node (node (lf 87420906365063) (lf 13087653934) (lf 87420906365063) (lf 87420906365063)) (lf 32438747488267) (lf 1062970472097464460) (lf 136904768684216)) (node (node (lf 100615582834835) (lf 15369617486) (lf 100615582834835) (lf 100615582834835)) (lf 133603213631667) (lf 122060287819926) (lf 3244331)) (node (lf 6862900449933387776138) (lf 1414163272302936090) (lf 1876069) (lf 3178857))) (node (node (node (lf 11208417415) (lf 131951865233436) (lf 11208417415) (lf 11208417415)) (lf 1859747) (lf 1695943) (lf 1085498367919587504)) (node (node (lf 7600842271574581174406) (lf 12214640694) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 4094042157) (lf 630801) (lf 3162371)) (node (node (lf 1253401) (lf 16241279077) (lf 1253401) (lf 1253401)) (lf 3825655859) (lf 1558296054712647754) (lf 3473723)) (node (lf 121508719763613) (lf 68723570860061) (lf 16040878247) (lf 3309941))) (node (node (node (lf 2885902347) (lf 128653464518686) (lf 2885902347) (lf 2885902347)) (lf 96218610196615) (lf 50033081294923) (lf 1099011914909499570)) (node (node (lf 5570224147) (lf 133053390143546) (lf 5570224147) (lf 5570224147)) (lf 1071953480082866318) (lf 133605361344659) (lf 3162383)) (node (lf 7969822186296669536392) (lf 101167352037526) (lf 68725718605853) (lf 3293509)) (node (lf 88521357582479) (lf 138551351550108) (lf 136905372803241) (lf 83572547584016))) (node (node (node (lf 112159850864778) (lf 14631067738) (lf 112159850864778) (lf 112159850864778)) (lf 7046897705) (lf 8634004080183119200394) (lf 991347)) (node (node (lf 10182981059645284720658) (lf 14630469699) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 106114751783057) (lf 14832803989) (lf 3408159)) (node (lf 87421711769747) (lf 101717107875993) (lf 1135028616763637916) (lf 3211609)) (node (lf 35736342749201) (lf 1597507) (lf 1071986469458493610) (lf 136349106503696))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 95667712540696) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 2214830097) (lf 1630403) (lf 68726792478797)) (node (node (lf 43433863553039) (lf 16107462768) (lf 43433863553039) (lf 43433863553039)) (lf 12416589993) (lf 761933) (lf 8121131097)) (node (node (lf 116558702747794) (lf 15705071722) (lf 116558702747794) (lf 116558702747794)) (lf 132503030800529) (lf 14564352151) (lf 3178789)) (node (lf 120407060603027) (lf 136902151184537) (lf 1827023) (lf 3490139))) (node (node (node (lf 2617368583) (lf 95667980976156) (lf 2617368583) (lf 2617368583)) (lf 864779649745649816) (lf 1876169) (lf 1958123)) (node (node (lf 113811198713999) (lf 128654538260526) (lf 113811198713999) (lf 113811198713999)) (lf 90068884478223274941366282) (lf 999912930287337614) (lf 1711436585126035516)) (node (node (lf 100615582834823) (lf 138552290541646) (lf 100615582834823) (lf 100615582834823)) (lf 1089973376418857106) (lf 8120901705) (lf 3506479)) (node (lf 85837127663781805736280084) (lf 103366643826858) (lf 1876195) (lf 3457387))) (node (node (node (lf 84122371432583) (lf 10940039198) (lf 84122371432583) (lf 84122371432583)) (lf 827437) (lf 729161) (lf 7852679251)) (node (node (lf 6493974569610265067656) (lf 136351656640566) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1433647) (lf 1728595) (lf 3293443)) (node (node (lf 84628054252200188107210760) (lf 16913309820) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 3691405335) (lf 121510733373595) (lf 3350935)) (node (lf 8117288054694580748428) (lf 68723839311901) (lf 127558517047462) (lf 3309943))) (node (node (node (lf 10403045515) (lf 11678277678) (lf 10403045515) (lf 10403045515)) (lf 100617059360903) (lf 129206509478091) (lf 68727597867093)) (node (node (lf 10403094675) (lf 113262583201856) (lf 10403094675) (lf 10403094675)) (lf 35737416622121) (lf 7852466261) (lf 3277079)) (node (lf 17044376608779) (lf 66524816023607) (lf 8389369885) (lf 3244363)) (node (lf 8191075032088930599054) (lf 1441187618913386528) (lf 1630362445917470794) (lf 100065222246416)))) (node (node (node (node (lf 1597575) (lf 13087473688) (lf 1597575) (lf 1597575)) (lf 4362346513) (lf 598083) (lf 139104396091627)) (node (node (lf 43432789794823) (lf 16644333688) (lf 43432789794823) (lf 43432789794823)) (lf 15637881001) (lf 7315496973) (lf 136905641238745)) (node (node (lf 17044108140551) (lf 16241942642) (lf 17044108140551) (lf 17044108140551)) (lf 1080961229026295952) (lf 14967005383) (lf 3309861)) (node (lf 102815008776339) (lf 1116994424628641944) (lf 761889) (lf 3408225))) (node (node (node (lf 9597689991) (lf 10469531676) (lf 9597689991) (lf 9597689991)) (lf 319523) (lf 1026937276964864194) (lf 1958063)) (node (node (lf 113810124955783) (lf 138550143057966) (lf 113810124955783) (lf 113810124955783)) (lf 129204361715851) (lf 8781650092016033906830) (lf 139104127525053)) (node (node (lf 10671546515) (lf 131956025983066) (lf 10671546515) (lf 10671546515)) (lf 7852171315) (lf 16711885013) (lf 3309875)) (node (lf 86322065875085) (lf 102816283967642) (lf 16040927459) (lf 3309933))) (node (node (node (lf 110511187435657) (lf 105563719991326) (lf 110511187435657) (lf 110511187435657)) (lf 1876137) (lf 15638012103) (lf 134706483716307)) (node (node (lf 792721505079378056) (lf 13087752250) (lf 792721505079378056) (lf 792721505079378056)) (lf 1360113478899417126) (lf 14698586323) (lf 3482023)) (node (node (lf 119307280507017) (lf 138554169589866) (lf 119307280507017) (lf 119307280507017)) (lf 101717107957911) (lf 999920078253801626) (lf 3506497)) (node (lf 8117414157133615890572) (lf 106115557187741) (lf 13282196222757233557544) (lf 3219847))) (node (node (node (lf 13624369291) (lf 12483584058) (lf 13624369291) (lf 13624369291)) (lf 6715398561535624495238) (lf 129206375243915) (lf 136905641320661)) (node (node (lf 12013723795) (lf 128655746220096) (lf 12013723795) (lf 12013723795)) (lf 62126769446957) (lf 14564368595) (lf 3522841)) (node (lf 32437539397643) (lf 35737953443865) (lf 121510733389981) (lf 3490127)) (node (lf 999886538786652302) (lf 106115557105825) (lf 131407546245291) (lf 13087408144)))) (node (node (node (node (lf 1335443) (lf 128653061865496) (lf 1335443) (lf 1335443)) (lf 88521357598865) (lf 827469) (lf 1135039063399416036)) (node (node (lf 87420906365067) (lf 102266258800686) (lf 87420906365067) (lf 87420906365067)) (lf 32438747504683) (lf 15906611405) (lf 136905574121656)) (node (node (lf 30238650327047) (lf 16913031292) (lf 30238650327047) (lf 30238650327047)) (lf 63225878470707) (lf 122060287918278) (lf 3309863)) (node (lf 120409073901723) (lf 11584825526706189451290) (lf 13060808269526108487714) (lf 3162467))) (node (node (node (lf 10134610055) (lf 10469810204) (lf 10134610055) (lf 10134610055)) (lf 1368227) (lf 13893181639) (lf 132507057856689)) (node (node (lf 7600770206283894702214) (lf 13087719478) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 1053944578863022218) (lf 647185) (lf 139104060407996)) (node (node (lf 12282224791) (lf 15705350250) (lf 12282224791) (lf 12282224791)) (lf 4094074901) (lf 16711884953) (lf 3211577)) (node (lf 121508719730843) (lf 35738222026781) (lf 16040927399) (lf 3457393))) (node (node (node (lf 1006739467) (lf 119857371365406) (lf 1006739467) (lf 1006739467)) (lf 10846928735012546469922) (lf 15638012041) (lf 134156727894226)) (node (node (lf 1812111379) (lf 15369453626) (lf 1812111379) (lf 1812111379)) (lf 97318524510375) (lf 16309248211) (lf 3457287)) (node (node (lf 6789122479188201341064) (lf 136355683172466) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 101167352135846) (lf 6241869901) (lf 3195205)) (node (lf 1288047087694561294) (lf 105565801365660) (lf 16712016073) (lf 3506557))) (node (node (node (lf 86321394720907) (lf 13825064995) (lf 86321394720907) (lf 86321394720907)) (lf 7046766631) (lf 129207314768011) (lf 1117027414004498644)) (node (node (lf 14161436819) (lf 138551351017536) (lf 14161436819) (lf 14161436819)) (lf 106114751783081) (lf 16443449557) (lf 3490077)) (node (lf 50029859659787) (lf 106115288719529) (lf 1135028616763703500) (lf 3277139)) (node (lf 2214846493) (lf 106115490054304) (lf 129207851638955) (lf 128652524994576)))) (node (node (node (node (lf 1006706695) (lf 138548666662936) (lf 1006706695) (lf 1006706695)) (lf 106113677893785) (lf 1679555) (lf 16175194347)) (node (node (lf 96216999387271) (lf 113261375242286) (lf 96216999387271) (lf 96216999387271)) (lf 58827831894059) (lf 1695823) (lf 2072701)) (node (node (lf 10268893331) (lf 128656685744206) (lf 10268893331) (lf 10268893331)) (lf 133602945163411) (lf 122059885166742) (lf 3326251)) (node (lf 8043492070650799079562) (lf 1414162721943142426) (lf 827491) (lf 3211625))) (node (node (node (lf 13355901063) (lf 133051376877596) (lf 13355901063) (lf 13355901063)) (lf 434211) (lf 13893165191) (lf 132507124990128)) (node (node (lf 1187857) (lf 15369420854) (lf 1187857) (lf 1187857)) (lf 3288702989) (lf 925769) (lf 3187075)) (node (node (lf 31337759301653) (lf 16242221170) (lf 31337759301653) (lf 31337759301653)) (lf 31339772698647) (lf 1558296054712647706) (lf 3506491)) (node (lf 103914386137229) (lf 35738221977629) (lf 15235342503) (lf 3342709))) (node (node (node (lf 9597722763) (lf 131951999451166) (lf 9597722763) (lf 9597722763)) (lf 11745435815) (lf 58829979639883) (lf 133605831098546)) (node (node (lf 3422773267) (lf 136351925076026) (lf 3422773267) (lf 3422773267)) (lf 1071953480082833550) (lf 8929206032956583854226) (lf 3178773)) (node (lf 7969822190145161576584) (lf 100617260679318) (lf 8389369941) (lf 3342661)) (node (lf 122606352326807) (lf 1581121) (lf 132506789159081) (lf 85771570872336))) (node (node (node (lf 1171471) (lf 1335397) (lf 1171471) (lf 1171471)) (lf 11879653543) (lf 8634058123378647646346) (lf 991287)) (node (node (lf 10182981059645553156114) (lf 14631329882) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 132504104607919) (lf 16443416725) (lf 3440927)) (node (lf 87421711769739) (lf 136901614297257) (lf 1135028616360984732) (lf 3277145)) (node (lf 2214846481) (lf 581699) (lf 1062978719843958954) (lf 138548129792016))))) (node (node (node (node (node (lf 1138823) (lf 100065759117336) (lf 1138823) (lf 1138823)) (lf 4362346525) (lf 1663171) (lf 68726792478765)) (node (node (lf 25840603750411) (lf 16241279011) (lf 25840603750411) (lf 25840603750411)) (lf 11879653513) (lf 893005) (lf 8121131065)) (node (node (lf 116558702772373) (lf 16107044931) (lf 116558702772373) (lf 116558702772373)) (lf 132504104607889) (lf 14967054535) (lf 3195173)) (node (lf 102814874558603) (lf 136901614182553) (lf 1826975) (lf 3539291))) (node (node (node (lf 2617434119) (lf 100066027552796) (lf 2617434119) (lf 2617434119)) (lf 864779649745649808) (lf 1745101) (lf 16040943823)) (node (node (lf 96217938911371) (lf 131953073193006) (lf 96217938911371) (lf 96217938911371)) (lf 90068884532266470469812234) (lf 1071970524325265550) (lf 139104664527069)) (node (node (lf 10268893319) (lf 14630559834) (lf 10268893319) (lf 10268893319)) (lf 3825639475) (lf 5973286937) (lf 3522863)) (node (lf 85837127663781805736280076) (lf 103366643826842) (lf 1908965) (lf 3506539))) (node (node (node (lf 92919001325703) (lf 95668115193886) (lf 92919001325703) (lf 92919001325703)) (lf 827445) (lf 860233) (lf 7852679219)) (node (node (lf 720655664502898824) (lf 138550679928886) (lf 720655664502898824) (lf 720655664502898824)) (lf 26941189349415) (lf 63228026200147) (lf 3326211)) (node (node (lf 84122774184073) (lf 131957099724906) (lf 84122774184073) (lf 84122774184073)) (lf 3691307031) (lf 999920078253867210) (lf 3375425)) (node (lf 8117414157133615939732) (lf 68723570810909) (lf 130857454583974) (lf 3424633))) (node (node (node (lf 11476787339) (lf 12214255651) (lf 11476787339) (lf 11476787339)) (lf 12282355879) (lf 113813212455051) (lf 68727597867061)) (node (node (lf 12013707411) (lf 119859653066816) (lf 12013707411) (lf 12013707411)) (lf 35737416622097) (lf 5973385237) (lf 3375385)) (node (lf 32437673631771) (lf 66524279136281) (lf 139103053766869) (lf 3359055)) (node (lf 999887088878043286) (lf 1441187618644951072) (lf 1630362445917470762) (lf 102264245534736)))) (node (node (node (node (lf 1204363) (lf 113259898847256) (lf 1204363) (lf 1204363)) (lf 88521357631641) (lf 630851) (lf 132507057873101)) (node (node (lf 43433863536647) (lf 16912449571) (lf 43433863536647) (lf 43433863536647)) (lf 15637749897) (lf 14832738507) (lf 136905641107641)) (node (node (lf 30238650343447) (lf 16643981379) (lf 30238650343447) (lf 30238650343447)) (lf 1080969475564830864) (lf 14967005335) (lf 3326245)) (node (lf 120407194820755) (lf 1116998273120665752) (lf 729121) (lf 3490145))) (node (node (node (lf 10134560903) (lf 13087506460) (lf 10134560903) (lf 10134560903)) (lf 352291) (lf 1630279) (lf 16040714415)) (node (node (lf 113811198697607) (lf 102266795671606) (lf 113811198697607) (lf 113811198697607)) (lf 129205167022219) (lf 647245) (lf 139104597410012)) (node (node (lf 12282159251) (lf 133055537627226) (lf 12282159251) (lf 12282159251)) (lf 4094107701) (lf 14564368537) (lf 3326259)) (node (lf 103914386186389) (lf 1548349) (lf 15638225095) (lf 3285391))) (node (node (node (lf 900812294115631238) (lf 10603749406) (lf 900812294115631238) (lf 900812294115631238)) (lf 15302197410) (lf 13490512009) (lf 134706483716275)) (node (node (lf 792721505079361672) (lf 113262180548666) (lf 792721505079361672) (lf 792721505079361672)) (lf 1360113478899417102) (lf 16309199059) (lf 3514795)) (node (node (lf 119307817394325) (lf 133057014022256) (lf 119307817394325) (lf 119307817394325)) (lf 101717107859607) (lf 999919527894007962) (lf 3522881)) (node (lf 1302559) (lf 139101174472891) (lf 16712081641) (lf 3375485))) (node (node (node (lf 13624500363) (lf 12886237248) (lf 13624500363) (lf 13624500363)) (lf 1384489) (lf 129207314800843) (lf 139104664576213)) (node (node (lf 14161207443) (lf 131954281152576) (lf 14161207443) (lf 14161207443)) (lf 62126769446953) (lf 14832804051) (lf 3277083)) (node (lf 50029725442059) (lf 66524816023593) (lf 139103053766813) (lf 3539279)) (node (lf 1318945) (lf 106115288670369) (lf 130307900334283) (lf 113259361976336)))) (node (node (node (node (lf 1597587) (lf 131951596797976) (lf 1597587) (lf 1597587)) (lf 106113677910169) (lf 827477) (lf 1080994218402152652)) (node (node (lf 96216999387275) (lf 105564793733166) (lf 96216999387275) (lf 96216999387275)) (lf 58827026571307) (lf 14832738445) (lf 136905573990584)) (node (node (lf 10256632912558071889926) (lf 119860592590926) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 92487031301390908245950482) (lf 122060287918230) (lf 3326247)) (node (lf 120409073868947) (lf 1414163272303001642) (lf 16309379299) (lf 3309923))) (node (node (node (lf 11208351879) (lf 15369207836) (lf 11208351879) (lf 11208351879)) (lf 1400995) (lf 1646791) (lf 132507124990184)) (node (node (lf 7600842263877932630150) (lf 113261912113206) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 3288703019) (lf 7583948817) (lf 1958111)) (node (node (lf 12282159239) (lf 16107044965) (lf 12282159239) (lf 12282159239)) (lf 7852236853) (lf 1117012018828214424) (lf 3359035)) (node (lf 103914654638229) (lf 68723839311931) (lf 15637995687) (lf 3482023))) (node (node (node (lf 2885787659) (lf 10604027934) (lf 2885787659) (lf 2885787659)) (lf 10846928731713944436742) (lf 1044953874296258696) (lf 134156727894194)) (node (node (lf 1812127763) (lf 128655343566906) (lf 1812127763) (lf 1812127763)) (lf 792729753094504590) (lf 14698569875) (lf 3244301)) (node (node (lf 7969714099905612644488) (lf 138554706460786) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 101167352135830) (lf 8389369947) (lf 3227973)) (node (lf 1288046537603203086) (lf 138551351550138) (lf 16712016041) (lf 3539325))) (node (node (node (lf 112710479093899) (lf 13825761358) (lf 112710479093899) (lf 112710479093899)) (lf 3825606697) (lf 8634058124478226456770) (lf 1135041812513980628)) (node (node (lf 7748434236364146507923) (lf 13825065027) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 97318524493969) (lf 14564368533) (lf 3522845)) (node (lf 50031738740763) (lf 106115288719513) (lf 995415378645057692) (lf 3293523)) (node (lf 35736342749209) (lf 106115489988768) (lf 1071986469458690250) (lf 131951059927056)))) (node (node (node (node (lf 2617319431) (lf 86871887822876) (lf 2617319431) (lf 2617319431)) (lf 106113677893777) (lf 1745091) (lf 1974511)) (node (node (lf 113809185431687) (lf 119858445107246) (lf 113809185431687) (lf 113809185431687)) (lf 58827026554891) (lf 5302214671) (lf 1711436585663037532)) (node (node (lf 87421443301511) (lf 131955220676686) (lf 87421443301511) (lf 87421443301511)) (lf 133603213598867) (lf 1777753) (lf 3359023)) (node (lf 8043618171440365453450) (lf 103916399648939) (lf 860261) (lf 3342697))) (node (node (node (lf 13356032135) (lf 136349911810076) (lf 13356032135) (lf 13356032135)) (lf 434217) (lf 13893165191) (lf 132507124957360)) (node (node (lf 88520417992841) (lf 128655075131446) (lf 88520417992841) (lf 88520417992841)) (lf 7315267629) (lf 598033) (lf 3195139)) (node (node (lf 48932092846089) (lf 16643981413) (lf 48932092846089) (lf 48932092846089)) (lf 3825655847) (lf 1558296054712582170) (lf 3522875)) (node (lf 121508719730837) (lf 68723839311925) (lf 16040648871) (lf 3162487))) (node (node (node (lf 10403029131) (lf 133051511095326) (lf 10403029131) (lf 10403029131)) (lf 100616656707719) (lf 50033081278475) (lf 2007157)) (node (node (lf 5570256915) (lf 138550948364346) (lf 5570256915) (lf 5570256915)) (lf 1071952929991475342) (lf 1744981) (lf 3326229)) (node (lf 7969822190145161560200) (lf 1515577) (lf 6241820701) (lf 3211591)) (node (lf 87421577519247) (lf 35738222010417) (lf 136904835670185) (lf 86871082516496))) (node (node (node (lf 17043571204107) (lf 15704342563) (lf 17043571204107) (lf 17043571204107)) (lf 12416524455) (lf 8634058124478159274122) (lf 942135)) (node (node (lf 86321931657363) (lf 1597541) (lf 86321931657363) (lf 86321931657363)) (lf 132503030849681) (lf 9003002018649834406036) (lf 3473695)) (node (lf 102815008792731) (lf 136901614297241) (lf 1827035) (lf 3359067)) (node (lf 4362346527) (lf 614467) (lf 1071985919098699946) (lf 85772107743256))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x225a4adc4d50a29 0x1fa24aec2eb05e2 0x25764ae87e305d2 0x25444afc4b31245) (w 0x258e3ec86f892c3 0x259e0e889658e8e 0x205a4b4c7d90e8d 0x7424b5c9510a52)) (q (w 0x1b443a7496d82ee 0xf9c367874c8e9f 0x5841d3496f8e02 0x1f1e3e487c692e3) (w 0x17024b9c0350955 0x14cc21649758b2e 0x25e63ec871e92ef 0x7544bdc9630f15))) (q (q (w 0x1cde3ec873692fb 0x9243ad87890e19 0x1c7a4c0c41912ff 0x102c2fb498392d2) (w 0xd7c1ab4985880e 0x262621d84a2930f 0x10b24c5c2830bc1 0x194254498d8936)) (q (w 0x1c0e3688702931f 0x182c3ab87c10f55 0xaac16f460b8832 0x264e14983a89323) (w 0x1c7c0e982cf02c2 0x1fea37cc6d30df2 0xba41f349958982 0x24b42ac883a932f)))) (q (q (q (w 0x1c8c3db86fe9333 0x26761da883a9337 0xd724cfc10906ad 0x5dc0e949a184a2) (w 0x23024d2c1ff1347 0xa7416749a784c2 0x26ae423884b1353 0x26b611c831f0031)) (q (w 0xc5c38287cb0e55 0x4d40f6472b8492 0x26c61db83e0935f 0xee633383b90d41) (w 0x146a4d9c03100a1 0x74a4dac6b90b7e 0xebc4b849b79336 0x1d1c37f83e303a6))) (q (q (w 0x1c7c39186d30d9a 0x7e408781d48da7 0x25c639b87468e3f 0x7fc1db83e3072e) (w 0x26ee30686369373 0x173c4dec2670b85 0x23bc44b88b10c3e 0x14d434d49bf91e6)) (q (w 0x270e33586589383 0x27161f2896503a9 0x271e3e887d30f19 0x1e3a4e4c12303d5) (w 0x272e3a6878f8f22 0xfe23b5c7b70ed5 0x1e443b649cd8606 0x1b2e36587308edb))))) (q (q (q (q (w 0x1cc63e887d30e91 0x1e2c4e7c7d90efd 0x274e367873c93a3 0x1bec4eac7d30e71) (w 0x274e4e9878493af 0x21ee47e887b0031 0x624ecc9cf0f9d 0x624edc891122a)) (q (w 0x62437c8e310de 0xfd2436c8cd10da 0xa7442d49dd87b2 0x27861c0824e93bf) (w 0x278e2b584630a99 0x1c8a4bbc52f12ed 0x1d2c16887238d9a 0x4c00b819a93cb))) (q (q (w 0x101c204854693cf 0x27ae188839893d3 0x27b62d485ab0d5d 0x248c4f7c67d116d) (w 0x22d4434801893e3 0x1c9e368872690d3 0x10b24f9c26706b9 0x1f4c3e849f58ad6)) (q (w 0x1b3e367870093ef 0x1c1a380c283049d 0x1cd612487350f9a 0x27824fcc0a903d1) (w 0x27ee1e789451122 0xe924fec7530831 0x1ac24ffc2370472 0x2784500c5a90b56)))) (q (q (q (w 0x224412749ff93fe 0xe044ff8891928a 0x212433e88609407 0x924364870e940b) (w 0x1064198897e8d93 0x25fe08c81e68e1f 0x19ac34b4a07831a 0x282e2d586569413)) (q (w 0x28361d3806b0749 0xf92507c0670759 0x2a44374a119396 0x2a4053889c9427) (w 0x8d411c835c942b 0x284e50988e4942f 0x286620284090a39 0x7b250dc2ab0bf5))) (q (q (w 0x23c250ec0b10b12 0x23ca50fc8f30cf6 0xfca510c8b10cfa 0x19ac32b4a2385fa) (w 0x289e2cb85f8944b 0x79a514c9e507c9 0x99c16e4a2b831e 0x1d9e3ec8766945b)) (q (w 0x254a517c7d30f01 0x10ec2554a318b9e 0x28d633586929467 0x18f251bc76b0dfd) (w 0x174c2e34a398c26 0x6fc0824a3b84ba 0x1a40594a3d89f6 0x151a059c4ab0946)))))) (q (q (q (q (q (w 0x18b42e34a3f88e2 0x99c16f4a4184ce 0xedc1da88409487 0x101420585c8948b) (w 0x29264b781d4948f 0x24fc1b9c73506e5 0x219444d80188e6b 0x286450b80189497)) (q (w 0x23e443b8018942f 0x16942d5865490ef 0xb444cd81d4949b 0x14bc2688516949f) (w 0x2946141863e89a3 0x294e12c82f505b9 0x29562d385ab0d29 0x295e08d831906ad))) (q (q (w 0x1e8252cc4510c7d 0x10fc2554a5b8fb2 0xeec14e839a94bb 0x298617383e694bf) (w 0x312531c9e507cd 0x18f2532c06100ce 0x83c0f34a678c02 0x1e82535c12314d3)) (q (w 0x1cc41f147a192d2 0x29be146845694db 0xf8a538c5a90c31 0x25c41cc4a738e8e) (w 0x1f2c35d4a7587c6 0x924002870514ef 0xa5e14b829f14f3 0xb4a53dc3af074d)))) (q (q (q (w 0x3040aa4a7d853a 0x114e229804e94ff 0x260e167898307c9 0x121a9c31106a5) (w 0x1eca35dc6bd0d76 0x1f4c39046bd93ee 0x206a39cc7390f67 0xf8a540c36306ca)) (q (w 0x25c41cd4a8392e2 0x237414e88aa92e3 0x224c1b28896950b 0x2a261b188ae950f) (w 0x264a545c1950a95 0x1b4439f4993875e 0x1cfe1dd86a28da3 0x7aa546c7370f9d))) (q (q (w 0x1b42ff4a8f815a 0x1a42ff4a9180d6 0x13043f74a9380ce 0x2a5e1b283e6952b) (w 0x1d2a54cc4c1123d 0x2172366c7b50d9a 0x159c4fa474b8982 0x247a3dac5470acf)) (q (w 0x13d433a49f5952a 0x2a6e0cb854a952b 0x1cec54ec7b70f49 0x2a8618a8398953f) (w 0xe6a551c29d0bd1 0x1e8a54fc5e9153e 0xdd41f94aa58fa6 0x2aa62e88636954f))))) (q (q (q (q (w 0x18fa3d1c7b30f45 0x13e435a47b385c2 0x101c204854e9557 0x1d4c3e58772955b) (w 0x1d4c3e587628ee7 0x1aca3b1c41908c2 0x18fc42e4aaf879e 0x2ace31f88ee9563)) (q (w 0x2ad645382e70fed 0x2ad255bc2c505d2 0x180c3524ab592ba 0xd9e1b388f29573) (w 0x153a55dc4b711dd 0x10ec2564abd89aa 0x18ac4c44abf8c56 0x2b061dd882a9313))) (q (q (w 0x2b0e01d803f0a39 0x284a562c4f30859 0x1fa2509c8e5015a 0x2b264778ac7896e) (w 0x1472565c18f03d9 0xc441ae4acd887a 0x2b4633b8692959f 0x1a6a569c5cb0d35)) (q (w 0x2c42564ad58512 0x200c00c44ad8c5e 0x29dc3a94803901a 0x19e23a9c419000a) (w 0x92c00c480d8d56 0xfd4142838c8497 0x2540f44a7787ee 0x2b6618d83ac95af)))) (q (q (q (w 0x227256dc4f50d5d 0x2ad431087ef05ce 0x2846508859095bb 0x15e62bc84270af5) (w 0x93a2bdc31b06b9 0xc6c1ab835d04fe 0x2b8626a851695bf 0x1a4a571c4f90ca9)) (q (w 0x1a5a2efc5df0a62 0x145a572c693051a 0x289a573c51d0896 0xb0c4c04a278c4a) (w 0xdac1b784eb091a 0x6940d386a30d4a 0x1d1c37887cf07c6 0x2ba64bd85908de3))) (q (q (w 0x5842a88aeb83a2 0x123c2a54aed8a8e 0xc6c32e4aef8a9e 0x2bce3e986fa95e3) (w 0x2bd622d845f0ea5 0x7cc1e281690de1 0x2bde4eb839a8de3 0x152c2a3806d08f5)) (q (w 0x2bee1e283e295f3 0x186257ec6510ce9 0xc0c31c4619892a 0x2c0630185e495ff) (w 0x113e019844f00a1 0x1adc581c5cf0c7d 0x2c1e10e83f4960b 0x1e02584c3b7118d))))))) (q (q (q (q (q (q (w 0x14fc4b6878195e6 0x5a429f4af382ee 0x186431b4b0b88ba 0x1e943db8782961b) (w 0x1e9622e85eb0a76 0x11e2587c16703a1 0x2c46203842d099a 0x33c065802d00a1)) (q (w 0x161421d851c805b 0x2c562ab853e9627 0x16424c7c06d131d 0x2c6629e8b1793a2) (w 0x195a58dc21503d5 0x6040f44b1d8636 0x2c8625988a6963f 0x21942e087010b91))) (q (q (w 0x1c062cb86b71146 0x225c54381ef07c5 0xea41e681c5075e 0x5a444a882515be) (w 0x1d243bf8b1502ee 0x1f443e787d30fb2 0x22ac45685570d3e 0x19b433784fd09f2)) (q (w 0x211c32a842d0cbe 0x161c28684370a26 0x1b4300889f0e02 0x116423a846d00c6) (w 0x228c43285ff0bf2 0x1c062cb86b71136 0x1c0432e82af0641 0x1c0600788650b2e)))) (q (q (q (w 0x1f4604a821503c5 0x170a3ecc3af0751 0x2c8e1308adf8ba6 0x1954337824f0c36) (w 0x109c45188650b2e 0x14a42c84b258d6e 0x2ca603a80c6964f 0x129a595c3d307e9)) (q (w 0x2c9438044a78d6e 0x2c963c685908e03 0x19742ff89ad0561 0x226c38085970d6e) (w 0x19f44494b2d90ca 0x22ac4328019063a 0x17bc32a865d0cda 0x17be3808b2d1136))) (q (q (w 0xd6a380c3d11049 0x2cbe12f8b2d86f6 0x1062598c3cd160d 0x2cce257875d8eba) (w 0x2b7a59ac3d3160d 0x19bc127861b04c6 0x17bc21385970caa 0x17be45188650d6e)) (q (w 0x201256fc6270d71 0x1cc43524b378252 0x2cee15789ac9673 0x2cf6190800f0561) (w 0x7424f0c9e107f1 0x1d3c57d4b3f92f6 0x12cc44e4b418f26 0x1cce3a887329687))))) (q (q (q (q (w 0x2d1628a803d0a2d 0xfca5a3c3bb0731 0x17bc35c4b498606 0x147c2c845ef8c4a) (w 0x98459d8b3c9697 0x175c2e085c3007e 0x19742ff824f0cf2 0x18442cb86250caa)) (q (w 0x21942f7842d0922 0x2d0a2f7c89b1146 0xa141ad4b3d8b0a 0x201418389e0969b) (w 0x7f40fc88970fc6 0x228c43281ef03fe 0x2d3e1ba835493c3 0x1a6a5a8c6250d71))) (q (q (w 0x2d4e2eb85c304fe 0x175c5aac2610b85 0x229c59e8b5096af 0x1d5e3ab8418967b) (w 0x1ebc3ac84b90831 0x2d6e21f85c896b3 0x262e2e0898b0b91 0x10b25aec5cf0d25)) (q (w 0x228c59e860f099e 0x1aba2f7c5ef1136 0x2d0c4534b3d8cd6 0x2d7e34783569687) (w 0x14fa5b0c1770739 0x4a429b4b6382ee 0x10625b2c5150a3a 0x19e432a475b8eb6)))) (q (q (q (w 0x2da630e86b896cf 0x5dc0b487011129 0x1dce3b984188e03 0x153a3c2c7910f09) (w 0x25a43bf48958332 0x40427f477f87c6 0x2d065a0859092d3 0x17e42fb806f08f1)) (q (w 0x2a1c1b88b3696d7 0x1abc4564a87912e 0xe9a59bc5510aae 0xa341f94b6d879a) (w 0x2dc61cf82b096df 0x11e45b9c57f0d71 0x2dd6213806f1136 0x1ae25bbc43b0a29))) (q (q (w 0x289c5ba8b798b0a 0x18942f785970bee 0x2a3654686a296eb 0x228c43285d7049d) (w 0x2d4c18e826c96f7 0x170c01f85070032 0x1ad45b38b7b0b82 0x289c32e806f16e2)) (q (w 0x2dd4216848f10ca 0x165c2fb88a31136 0x189435c86250bde 0x2dc62e7863690cb) (w 0x1adc0f3806503d5 0x2dee04181d296eb 0xd525bec36307cd 0x26825bfc3570076)))))) (q (q (q (q (q (w 0xde434b49a18212 0x26ce14089b29703 0xc925c1c0e70209 0x8d413643258472) (w 0x19d62d5867484db 0x166233bc5ab0ced 0x8e419145998476 0x137620484dc8647)) (q (w 0xad2158c2370561 0x8dc15942b5846e 0x11e620384788567 0xc82339c5ab0ce5) (w 0x16ac33c43218472 0x11f6203847c8cf3 0x11ea30bc5a90c2d 0x101c23b447b880e))) (q (q (w 0x11fe203847e88ef 0x186a2f0c5a70bc1 0x16a430a461b8b52 0x278e2c089e28c2b) (w 0x262255ec57f1579 0xf7455a49898b0a 0x2a562d58a94956b 0x2bf2256c5890959)) (q (w 0x13e44064afd8b56 0xa9611782a4901b 0x1182218c3fd0861 0x8bc153446187fe) (w 0x17362cf85cc854f 0xc5a334c5a30cd1 0x168430443178462 0x132e20084ca8c13)))) (q (q (q (w 0x95a151c22f0545 0x8b412a4257845a 0x8ce119859484ab 0x28fa268c11d09a1) (w 0x161456645958b02 0x2b361ee8adc947f 0x280a092c125165d 0x8c439549fb93f6)) (q (w 0x1cd644587348e57 0x2bd214bc22f052d 0x1b140024a0387fe 0x1b1e36380048d8b) (w 0x1235fc6bf0009 0x1b0c00246c18d82 0xae36a802a800b 0x922361c7050491))) (q (q (w 0x1c2412446d58e0e 0x1c1e38582488e0b 0x1062124c70d0491 0x1d6420c47098eaa) (w 0x1c2e3e186808833 0x1a02386c7c50d01 0x1f4c37946818f7e 0x1ba63e486e88de7)) (q (w 0x1baa015c7b70055 0x1e4437a46eb8f22 0x1bb63a886ec8deb 0x1e5237bc7510ded) (w 0x1f2c36d47518f96 0x1b863e586e08db7 0x1c62388c7cb0e21 0x1f2c34047198f96))))) (q (q (q (q (w 0x1afe3e686be8d03 0x1c2236ac7cd0da9 0x1f0436047098f9a 0x1c163e087048d83) (w 0x123aac7c10ead 0x1ebc38340058f5e 0x10663d784188e0f 0x1dda36cc7890db1)) (q (w 0x1e2436247578f12 0x1d663c4875a8d8b 0x1c5a36fc7450dbd 0x1d1438e47178e8a) (w 0x1ca63a287288e3b 0x1d0a397c7450e5d 0x1d1436347438e8a 0x8d611a80188d8f))) (q (q (w 0x6211dc23b0031 0x8e400c4237846e 0x1d1643880188473 0x623adc87d0031) (w 0x222400c4777908a 0x1e4644280188f13 0x623cac8230031 0x220400c47af911a)) (q (w 0x663f080188f6f 0x93a005c00b049d 0x5412740118022 0x93e439824e802b) (w 0x8ce2ce84030465 0x2bf22ccc5a50b31 0x16ac40647bf89e2 0x8ee205823a8f83)))) (q (q (q (w 0x1d6a3a2c3fb0e89 0x2404127475b91fe 0x1dde4288776849f 0x1e423c4c90d0f11) (w 0x20bc3ca47919212 0x1ebe48887ae8f2b 0x623dbc9050f6d 0xf3c4ff40198fda)) (q (w 0x1f160b88b468f87 0x8e23e4c34d0641 0xf8a3e5c0110016 0x125431e47cd876a) (w 0x1f8603582b28fa7 0x1fb61d3806b0339 0x3cc406c2b30759 0xe4c2f44823801e))) (q (q (w 0x21163c081d2905f 0x1972438c4ef15c5 0x74a439c65709e2 0x1ae243ec4a1146e) (w 0x187c35c48818b5a 0x128c034847c910b 0x18ac35c447d8956 0x1ae2444c89d0947)) (q (w 0x18da446c5150b72 0x1e042a0490194e2 0x2b761e186c893ff 0x14fa571c4590951) (w 0x156c0b886a513b2 0x9ac11a4af58776 0x7a402e81c495fb 0x156c585405d82fa)))))))) (q (q (q (q (q (q (q (w 0x2d1e2c985e4965f 0xf925c2cb6714b6 0x164c32e4b879672 0x2e2e03382b29713) (w 0x1a825c6c29315b1 0x2c52546bd8d7a 0x19625c7c011002a 0x2e4e1888b91898a)) (q (w 0x1f861d387e10749 0x15ec1ab8261071d 0xc442628b88972b 0x2e5e2e78b0c9713) (w 0x2e1a5ccc311130d 0x18dc31f860105c2 0xf3c35a4b878b9e 0x2e7626c851c9737))) (q (q (w 0x280a5cfc4410a39 0x1d3c1f144c98992 0x2e8633d88aa9407 0x1a925d1c7810a79) (w 0x1dac2504ba594ce 0x1f14324853c974f 0x25941f147c58d46 0x1aca5d5c1d11753)) (q (w 0x42428d4bad87a2 0x2ec601b8234975f 0x1eb24cfc311133d 0x7aa3d6c6090eb2) (w 0x9840274bb38136 0xc341fc4bb582b6 0x2ee64fb86a0976f 0x145a5ddc6170d5d)))) (q (q (q (w 0x5c43e24bbd898a 0x156c29e47c58ab6 0xdd41864bbf82d2 0x2f0e1bb8b069783) (w 0x7340e480e50205 0x2f1e01c851c978b 0x2d1a5e4c6750d5d 0x228c5c74b478c02)) (q (w 0x2e3c2e98636971f 0x2f3630f86131797 0x1ea410583711405 0x4042f28897100a) (w 0x18041d783d30b26 0x2cdc359865509fe 0x2f34216866f099e 0x226c2a88559104a))) (q (q (w 0x81c50844ff9146 0x2f2e30f8bca9407 0x12bc3b9c7730995 0x14ec29f80df0962) (w 0x18042f287a70f0a 0x133c32a85931796 0x2f3421684df0cde 0x228c44d845d09fe)) (q (w 0x2f3e45488991142 0x2f3c45285ef1795 0x14ea5e7c8a91156 0x2f3c5a14bd188ba) (w 0x2f3e456889f113a 0x1d4a5e9c5870d71 0x19ec5e74bd5811a 0x48c28b4bcf9156))))) (q (q (q (q (w 0x15cc2164bd78b0e 0x2f6e35a8bd98ae2 0x18da5eec305171d 0x2f6c4124bdf8b5e) (w 0x228c44d81690e02 0x1c045eb88468e03 0x1c0629d853f098a 0x13142fb84590a75)) (q (w 0x2f8643285970c4a 0x2f84452845d0e01 0x2f862c388848e03 0x25a633784cf12d1) (w 0x2b6a5f1c28f02b9 0x141c4424adb89e6 0x2e3c2e982610b8e 0x22ac33e88930c3e))) (q (q (w 0xf8a5a1cbcf1686 0x14344c54bcf8416 0x145407784dc97cb 0x1eac3044be78a36) (w 0x187c2e885c08c13 0x278442347ab886e 0xc1c1fb48478b0e 0x2fa62cb87aa93c3)) (q (w 0x132a423c8470d71 0x48c28d4beb81be 0x17be5f485ee97db 0x14642de8b2d171d) (w 0x10b433784cf0caa 0x4a4451889b0c26 0x132c3ab8796965b 0x14ec2f280df0466)))) (q (q (q (w 0x1f3c4e78a5b162a 0x9845c747578d3e 0x2cb42e884370b8e 0x229422e8757115a) (w 0x187c45486010bde 0x110413585c8965b 0x11b426c8a4b17df 0x2fa42fb8b6b10ca)) (q (w 0x11b630f889b0b2e 0xb8418383e7112d 0x1e1c31e87e30e9e 0x1c042c7c58f096a) (w 0x187c34488a9115a 0x1a1433e8893165a 0x148429488051642 0x1c065d0851f1156))) (q (q (w 0x163c58a8beb0a75 0x1d5c30284190eea 0x117430f88991142 0x163c55487008b1f) (w 0x187c596846d114a 0x19f434486851126 0x149428f8539093a 0x20145d088a90a42)) (q (w 0x163e59088ab0a52 0x25d2380c2e107cd 0xc1c31f47578c4a 0x1a7c30988ac90cb) (w 0x226c26f84e3085a 0x11b24bac6011146 0x184c5c2446d8bde 0x137c4ba842d0f9e)))))) (q (q (q (q (q (w 0x14ec06f84c50ee6 0x2284451889b0a7e 0x25d630088a91132 0x2d0c3ac86650d3d) (w 0x1f3c2f282330f2e 0x25d43c189cf153a 0x229445588991142 0x180429c88a908da)) (q (w 0x1e3c42385909143 0x1eac2c985e50f4e 0x180425884af1142 0x229422e861f0b1e) (w 0x22ac33e889308da 0x2e8445484b3114e 0x229c5e5849d0a72 0x165c2fb446d8966))) (q (q (w 0x1952423c6250b1f 0x25d627a88a1899e 0x164c3d584ff085a 0x17bc452845d0bca) (w 0x2f34451889b0c02 0x171a27fc557115a 0x22822f7c43704c2 0x1340ae48a18cde)) (q (w 0xdc440285330436 0xf9c1af8897150e 0x18fc1708307112e 0x1f8c5a1861f0ba2) (w 0x156441284b50b1a 0x1d3c24e85390aae 0x22a423684ff0f52 0x17ba27fc8ab1742)))) (q (q (q (w 0x19bc5c7842d0ba6 0x2f3430f84ff166e 0x155c45688a31136 0x224c5d088a908da) (w 0xd6a236c8ab0cfa 0x11b459044ff84c2 0x16361b7824888db 0x17da2f7c21f07ed)) (q (w 0x26ea402c60f08d2 0x4dc5cf48258c3a 0x1e7e364879e9137 0x1642451c4370a29) (w 0x22b635188a5938e 0x16424ddc57f1109 0x2a1e1f189cb9396 0x11b444f89bb1641))) (q (q (w 0x227e135835c88db 0x170a4ddc04b0521 0x15ea596c5c9089a 0x1c0c0e84b3784d6) (w 0xf3c1d44b438212 0x2e861da8a02970b 0x165c2c7848f16d5 0x2f2e220851a96d7)) (q (w 0xea25e6c4511049 0x2fc61578beb830e 0x1bc25f9c0f106ad 0x3d441146f18ab6) (w 0x108c21b8be69047 0x187c2e8890097cf 0xc6c1aa4bf58842 0x57c071810497ef))))) (q (q (q (q (w 0x2e8c0e840e382ba 0x2fe636487bc9747 0x10b25fdc35f07c5 0xa925fec56d0ad2) (w 0x2f2a152c7050e36 0x160c442471b8266 0x30061bc83f297ff 0x9b2601c3070c79)) (q (w 0x184c3574c05807e 0x170c60285c0980f 0x3026192835c980b 0x2e5a098c13104d6) (w 0x14c428d4b978c3e 0x147c34b4c0b886e 0x14c4296842c981b 0x304609b8bca981f))) (q (q (w 0x2f52609c38507f1 0x13e45684bd58112 0x30562e78b5d15a3 0x10b260bc38507e9) (w 0xe1434d4c198c22 0x30761db83e29837 0x307e28d85b706b5 0xf92610c1850a95)) (q (w 0xd3c1364c23876e 0x146c2e2803b04fe 0x309e18c835c984b 0x13c4614c5b70a31) (w 0x4a434d869706b6 0xdf434d4c2b86fe 0x1a6a617c5d7185b 0x18742ed8639050a)))) (q (q (q (w 0x12c0ae4c318c1a 0x11b42e78b209867 0x2c8630f863e88db 0xd6a264c4c70991) (w 0x2f7431f45b18b62 0x12d445387e30c3e 0xedc50847e38966 0x11b623687e2914f)) (q (w 0x17022d8c6910b61 0x5840f347e38a0e 0x2d7e5af865697bb 0x3012536ca6d0d45) (w 0x136c32e4c3596a6 0x112c2288756986f 0x30ee2ea86929873 0x2e1a3bfc3b70efd))) (q (q (w 0x43c0e84c3d876e 0x12542488546987f 0x310e2b58b3c9883 0x13542bf8c41181d) (w 0x311e18d83a6988b 0x310e6078c451885 0x2cf435883d10aed 0x1c09c4c458cd6)) (q (w 0x1f161dd87c49893 0x2622444c46d1111 0x10ec2e04c4b88c6 0x25cc28d4c4d8c56) (w 0xdfc61a4973887a 0x2ff42a64c358d36 0x314633086a2989f 0xfd2629c4230aed))))))) (q (q (q (q (q (q (w 0x1eec3344c55843e 0x123c56247bb8eb2 0x3166381896c98af 0x1eea5fccbf90cd1) (w 0x145a19bc33709ca 0x195262dc4d9025e 0x317e2678c5d8cda 0xcde35283370d3d)) (q (w 0x318626d81970a9d 0x10b2631c4d90a2d 0x2b6e3068bcd15b6 0x7a25e6c43b08f9) (w 0x174c57f4c6580da 0x31a63c081d698cf 0x30d2635c1770a7e 0x222261ac6b70b9e))) (q (q (w 0x11b6236889d0b0a 0x1792444c5cf1899 0x9ac5ad446188c2 0x308626d8c2096b7) (w 0x31b6135843f0b8d 0x2dda637c4ed09b9 0x10ec2c2851b01de 0x3cc0758b1298e3)) (q (w 0x1704228898a98e7 0x109c3098bc898eb 0x175c1c3869a98ef 0xa861508a7898f3) (w 0x1a5263dc5810945 0x185a63ec5d706fa 0x25dc5f64c7f884e 0x32064d683a697db)))) (q (q (q (w 0xe6a641c12b03cd 0xc441aa49d393a6 0x2cbe4228b2e990b 0x321e21684950c6d) (w 0xfca644c3830d35 0x13d433b4c8b85c2 0x14f2647c695191b 0x165c4c54c9182e2)) (q (w 0xec07782349927 0x325e09981ec992b 0x1f9264cc4b5116d 0x155c4534c9b8982) (w 0x327625988b6914f 0xaf424484e70e1d 0xaf60d381a504ee 0x2302387c17b10d1))) (q (q (w 0x15945a04c9f8966 0xf142b28a109683 0x328e25a87e49943 0xeb2652c3711189) (w 0x165c2ff4ca78556 0x32ae17d82dc9953 0x3ea656cc9d1181 0x1c3a07dc6bb0dba)) (q (w 0xdc454346dd82fa 0x14844c0470f8a52 0x32c61df83e2995f 0xefc1f183330d45) (w 0xb8c17286c28667 0xedc4b88c229967 0x5cc0ba86c4996b 0x32e62ac8ba0996f))))) (q (q (q (q (w 0x32ee1d8836907c5 0x32f617182e50491 0x22f400a801110d1 0x33061b786c8997f) (w 0x2c62661c4d91625 0x2c65f4cc58ab2 0x331e1e883a8997f 0x25d2664c09d05b9)) (q (w 0xad416f4ccb8b2e 0x15340798546999b 0x334612e85c2999f 0x14ea669c5510b21) (w 0x11e266ac59113a2 0x335e2ff85f90922 0xfe265fc8bd197d 0x336e1808cd98702))) (q (q (w 0x113a66ec31f074d 0x113e06380cb050e 0x33c14784550059 0x27c04c886888ab) (w 0x163e30d858e99bf 0x22d443489ad186d 0x7ac01c851a99c3 0x339610c83f899c7)) (q (w 0xe92673c25d05b1 0x712674c3a901e2 0x5c452f407b80f6 0x33ae1c08cbe94bf) (w 0x18f2676c16903a5 0x18bc2554cef85fa 0x33ce102881e99e3 0xb4267ac5670a95)))) (q (q (q (w 0x2b443494cf784a2 0x1d2e3a587de95a3 0x33e628a8c950a35 0x33ee07680350471) (w 0x152a67ec727059d 0x2b2a67fc42d09e6 0x25c41f24acb825a 0x340e637851a9a03)) (q (w 0x1972682c0ed0471 0x4b45154d078642 0x342626a865c9457 0x341a685c2b914f1) (w 0x2bbc67f4d0d89aa 0x343e133835a99ff 0x344611b823505bd 0x12b620284070959))) (q (q (w 0x17042e4828304d9 0x28fc276851a9a27 0x18ac52e4d15887a 0x345e39c839694bb) (w 0x17a268cc2b10bfd 0x4b40f34d1b8f46 0x347e22885c69a3b 0x1722690c12d1005)) (q (w 0x64c0f44d238876 0x349e21b842c9a4b 0x15da694c43b1a25 0x34ae35986b1092a) (w 0x18ca1d0c6570742 0x1a5c2e5865f0d7a 0x29544a046bd8d36 0x16942d38c4c9a5b)))))) (q (q (q (q (q (w 0x2df61748b7c9a5f 0x171a698c62b1465 0x1b5c0394d338876 0x187468c46c18d82) (w 0x2b941f583888daf 0xe42e443eb8d2e 0x10dc67f4d35806e 0x33fe50c851d0a2e)) (q (w 0x236269bc4370a35 0x9446424d398c7a 0x34ee2e785c2990b 0x347e31584351a3d) (w 0x7a2567c251159d 0x3e40d24d3d82fa 0x19ac58e40f982d6 0x17f41cf83209a7f))) (q (q (w 0x184435786b1091e 0x150c1cf85fc9a83 0x303a2a1c6af0d62 0x195407a8d410812) (w 0x31122fec66b0cae 0x17f42d483210a86 0x195407a8d4112ea 0x1f2a2a1c66b0cae)) (q (w 0x17f657286930b4e 0x195420480f50a86 0x17fa2a1c66b0cae 0x2392622c5f90922) (w 0x12d43fb4d418966 0x21404887de9a87 0x214c04087ee9a8b 0x12cc4774d479a8a)))) (q (q (q (w 0x352e6a088ee9a93 0x353642681fd0fd1 0x246a6a7c4b310a5 0x59c4184d518966) (w 0x20ea6a9c8cf10a6 0x355646c885d02ce 0x2d426abc5650b21 0x29226acc6550a02)) (q (w 0x353c42e4d5b821e 0x3d46ac85fc9abb 0x17f632b86550812 0x18cc25982e911c9) (w 0x311430d85f89ab3 0x2394048884c9abf 0x4400587889ac3 0xbd40054d63927a))) (q (q (w 0x44005886c9acb 0x8d416c4d6791aa 0x93c008800b046e 0x35ae25987909ad3) (w 0x12cc49c4d6d90ee 0x21726b8c91b1adf 0x1945d84d738966 0x1f9a5d8c2db05b2)) (q (w 0x35de4678d75896a 0x2a3a6bcc0151acd 0x12cc4674a8f8b12 0x35f66748bb09af7) (w 0xea26b4c0151ad1 0x443bb4d7d9afa 0x216400a88590016 0x4400a886e9aff))))) (q (q (q (q (w 0x19e26c0c8eb0016 0xb626c1c65710e6 0x12d44724d858c46 0x6444374d878fd2) (w 0xd2c1c54d89831a 0x13043f4434b84fe 0x36362cb85c89b17 0xb626c7c5970b85)) (q (w 0x2eca6c8c28504fe 0x2aac33a4d93842a 0x125431186169557 0x365635986b10566) (w 0x1ad430b86230565 0x36566ca842709f2 0x24826cbc0f106b9 0x9fc16b4d99896a))) (q (q (w 0x2aac33942d7850a 0x2a6625a8a988ce7 0x2aae2ab85591081 0x67a6cdc4c10fcd) (w 0x12cc4964d9d89aa 0x1ffa6d0c9171b3f 0x20426d1c83f0a52 0x20a26d2c9310a52)) (q (w 0x183431c4da78ab2 0x36ae0bd8d1c9b53 0x34762c3818d1a39 0x36b6561803f1a05) (w 0x11ea6d7c4b30fed 0x1e0a6d8c54f15de 0x2e9e29d842f174e 0xd726d9c135142d)))) (q (q (q (w 0xe0c0054db584ca 0x25404d8a169b6f 0x226a6dcc1350b0e 0x65450b80391a06) (w 0x6541d44d038322 0x36f631285c69b77 0x1fc26dfc0b703d9 0x12d43fd4dc1896a)) (q (w 0x20cc2b289329b87 0x12d448b4dc59556 0x372626087f89b8f 0xea26e5c99512a1) (w 0x37360c881e900ce 0x33ee0f48cfb074d 0x33ea6e7c66b0d61 0x1a455e4cfb9b9a))) (q (q (w 0x185e24a86169ba3 0x5526e9c4b5101d 0x18a44c84dd5850e 0x2e4632f8b909323) (w 0x2a646ebcdaf0fdd 0x37661c183f89533 0x1aca6edc60310b5 0x4e230bc6b10c2e)) (q (w 0x33226eec517168a 0xec16e425b84b6 0x341435b8ddf806a 0xad26f0c35b06aa) (w 0x36446f1c2dd00ce 0x35fa6f2c28504fe 0x1340ab4de7860a 0x37ae1e783f29bd3))))))))) (q (q (q (q (q (q (q (q (w 0x37b631f827d1afd 0x18e2554c61f1551 0x66a6f7c5cf0c3e 0x187c31e4df180da) (w 0x176c1428b209be7 0x37d625a87de9643 0x18846f38df790a6 0x1a5435386370c82)) (q (w 0x18fa590c5db1642 0x184c6074df98bb6 0x37ee42c88510d5e 0x21246fec67f10bd) (w 0x1a6c335837d1bff 0x38066bf8ae50bb6 0x170a590cb211afd 0x19ac2cc861f1bda))) (q (q (w 0x380442888251bf6 0x2152412cb210b9e 0x117429f4b2188ba 0x37ee0c5854a9bdb) (w 0x1a4414684510bc1 0x95c11f83168d23 0x37436287150e5a 0xb3c1cb839b004a)) (q (w 0x1d1c4bc8737059a 0xe6a06ec29d07c2 0x25e439b82cf00b2 0xf8406e87471c03) (w 0xa7470040dd853a 0x380e14e85e69c03 0x3462702c55710a9 0x98412e8321001e)))) (q (q (q (w 0x214432e8b3b1afe 0x170a68cc5970c4a 0x3c36b4e078bae 0x170c130825d0642) (w 0x163c59d8d7f0ba6 0x165c31288510bfe 0x38262bf8cfe8daf 0x1dda705c31d1409)) (q (w 0x382e0378e0b0882 0x383622084d90eed 0x165c0378e0b0cba 0x170c1308a049c17) (w 0x22846bf861b0ba6 0x17e46228437085a 0x189442c88511c16 0x228436b4e0b8b2e))) (q (q (w 0x1b5e2cb842710e6 0x1b5c216860f1ae5 0x214c42c8851000e 0x383e70588470876) (w 0x383436b8c1916cd 0x165c42c88510882 0x1b5e7078e0b108e 0x3243ef84b71561)) (q (w 0x1b5e21b86d69563 0x175c2e1803f1a31 0x1b5c2cb86251afe 0x12445b88d5c9833) (w 0x21442168c451832 0x19b421d862510b2 0x383421b85970dae 0x306470686549833))))) (q (q (q (q (w 0x2d5c6bf4c198b2e 0x34662cb86250dae 0x10b42258b531afd 0x19b41908b3b188a) (w 0x165c312885910a2 0x1b5c60c800f000e 0x1b5c2cb85fd1a32 0x9f41408ab09677)) (q (w 0x2ac642980611afe 0x21644288c451a4d 0x165c59d88730c4a 0x2a4c21d8ab09677) (w 0x2cec6bf85d70b86 0x18942cb86d71832 0x2a4e26c865c8daf 0x18942e482831afd))) (q (q (w 0x1b5e36b87570b2e 0xd52252c4a70949 0xde434d44a786f2 0x2cee1ba83f89563) (w 0x30660958d971905 0x194468cc0f50649 0x290e3168a429b2f 0xb62705c4b3102d)) (q (w 0x3b41924e0d80ce 0x38461ad83551c1f 0xb72709c6290d71 0xc0c6bf4e0d9c1a) (w 0x385e2e78a049c2b 0x19ec70cc6d710bd 0xa2414182dc9c37 0x6440c68a169c3b)))) (q (q (q (w 0x30fa70fc135135e 0x9746b441f183e2 0x18b435c4c3f8b4a 0x1c2400182569c43) (w 0x17343cd879d0e22 0xfd2001c59f04ea 0x1f7a13ac385079a 0x32fa3cdc1ff041a)) (q (w 0xc0465f479d8606 0x389604888b69c47 0x389e08c811f10d1 0x1e4714c3d50d69) (w 0x102c2cc4e2b8932 0x32562048c948b33 0x256a30cc5a90c31 0x1874402495b8afe))) (q (q (w 0x286e3148a1a900b 0x26ba5b8c61f16e1 0x161455f49af8b0e 0x38b61bb8cea957f) (w 0x336a3cdc79b1a99 0x101c62b4d4d8442 0x319e30f8c6698af 0x389a13ac21d04e9)) (q (w 0x16145bb4e278242 0x28ee30f8a3a96ef 0x2b2a58fc583163d 0x161c5154acb8b0e) (w 0x1f2e00a87ca9457 0x339a68ac5851a29 0x47c6c94ce78c5a 0x36a630e8da89b27)))))) (q (q (q (q (q (w 0x36d2691c62b1a45 0x14bc4b44db5826e 0x25ce2c2897292d3 0x2d9a57cc9e915f1) (w 0x10043b94b67949a 0x2f362c28bcc8ee7 0x1eea098c0090261 0x161c5f647bb8b46)) (q (w 0x38be2c28a3297db 0x3282694c62b1a51 0x14b46154ca1840e 0x38c62c484aa9857) (w 0x2e1a719c6230d71 0x1c05d4b878c3e 0x1bc23c40b98172 0x1f2a05dc5f70bf2))) (q (q (w 0x15c44b447cb849e 0x2f363158bcc92d3 0x163a717c62b1c5d 0x161c70f458f8c4a) (w 0x2dae3128b6a9c3f 0x324a387c20b0e1d 0x125c7154c938c4a 0x35e646a8d789c57)) (q (w 0x29b25e3c035178d 0x1e3c2c84e35878a 0x249425a87fc9c6f 0x1f7425a88309c73) (w 0x38f66f182d89c77 0x2ea71fc45d15e9 0x390e2148e418b52 0xdd45c74e458b4a)))) (q (q (q (w 0x169c2d486389c8f 0x392e01a835a9c93 0x8d2726c17b1905 0x20aa727c011049e) (w 0x2cb42f04e518406 0x12dc3fd4e538b86 0x2fcc6414e559246 0x160c35c4bf38256)) (q (w 0x396609081e69caf 0x17dc72dc06f0561 0x396c4234e5d8bf2 0x84c5954e5b944e) (w 0x17363cf85cc9657 0xd523cfc5bb0cad 0x546884e5f84ce 0x93c6b280111cc3))) (q (q (w 0x543d74d6585ea 0x2504731c00b0022 0x4d42c38a189ccb 0x39a622e85ea9ccf) (w 0x672677c62319dd 0x3ac1d34e6b81d6 0x2a9e1818aa69cdb 0x18f2737c12906ad)) (q (w 0xc6c6c14e718c3a 0x39d61308bf69ce7 0x8ea2eec5dd0c7d 0x16940058011002a) (w 0x39e600a82349cef 0x19da73dc24f0022 0x1c1c3a04e7d89e2 0x39fe17a83f28e83))))) (q (q (q (q (w 0x286c45f4e818706 0x195250dc6010c06 0x13545a24e8389aa 0x5940b186c69d0b) (w 0x3a2608686c69d0f 0x35fa745c18b0a99 0x8143ef83f90602 0x3a36103884d03de)) (q (w 0x3a3e31182ff05b5 0x17ea748c7cb0759 0xc043e54e938c4a 0x3a5e18d83a49d2b) (w 0xd5a74cc03d06b5 0x3a6e18d8bf70076 0x97c74ec7cb06ad 0x19cc3584e9f8076))) (q (q (w 0x28642258ac49d43 0x19d2562c5170a3a 0x31fe30b8ea118fe 0x3a8e31684410b8d) (w 0xb7a01bc0371c95 0xbac3ef4e4b84ca 0x3a96075877685d7 0x1f2a753c12f06ad)) (q (w 0xd5c1ad8ea984c2 0x3ab61308d7e9d57 0x2e4629e8b910d45 0x271e2c889c718a1) (w 0x35fc1ba8ead06a9 0x3abe6478ab09d5b 0x21842eb8c8f185d 0x323e42f83750cf6)))) (q (q (q (w 0xc0c758c5d30c7d 0xc6c6478d7e9d67 0x18fa647cead079e 0x35fc1818c8f1c2e) (w 0x3ad633382489d5b 0x216a756c61f1d59 0x2d2c34d4eb78dae 0xe0c2eb8e8d1697)) (q (w 0x2ae43ea878f140a 0x37f42b286d710b6 0x207c1d78ead10ba 0x35fc1e78863079a) (w 0x1a6a647cc8f1092 0xe0c2eb8695191a 0x37f61c18694991b 0x39da746c1351a1d))) (q (q (w 0x1a6c2e085c704fe 0x173c30f85090a26 0x3ae66c88e769d5b 0x39da75dcdfd1ced) (w 0x17b41594ebd86fa 0x1bc55e45ed8c5a 0x4cc6904ebf80d6 0x3b064f283e09a43)) (q (w 0x204c00880151005 0x1962761c8130016 0x2c3db4ec59046 0x3b1e49a80150022) (w 0x3b261bd825906b5 0x3b2e00a800b046d 0xdd4766ce771b05 0x161448b4ecf86f2))))))) (q (q (q (q (q (q (w 0x2c43b4ed18afe 0x3b4e48d80150022 0x20ca76aca390859 0x74c4d18ed782ce) (w 0x3b6e2e786949db3 0x346e14e8d1b1351 0x1e8e2f287a305a1 0x301276ec3550f39)) (q (w 0x19fc76e4edf8b9e 0x2c6b1824f046a 0x19ac3e580150022 0xfcc5a48edb0b56) (w 0x289433f8d629693 0x34b400a8e770f96 0xd5465f4edb8d06 0x5400582351db6))) (q (q (w 0x1a0c69680110f96 0x16a431b4edb849e 0x1aa43204edd8b4e 0xc0c5a485db0d2a) (w 0x19ac34a4b499db6 0x2a7e14e8a9e9db7 0x2bca76bc1771dad 0x187c6024ee188ba)) (q (w 0x3b961e783a49dc7 0x3b8a773c3cf0d61 0xde41628ee98b9e 0x3bae5a483831cee) (w 0x188c776ce491ad1 0xe0c7758b8f05fa 0x38344364b499692 0x22bc14e88be9dd7)))) (q (q (q (w 0x1e542ac887a9ddf 0x3bc600880150016 0x3bce10282030fb5 0x3bd60b88177103d) (w 0x268a77bc1691051 0x6277cc2cf1336 0x546b14efb8022 0x3bf633d88dc9ac7)) (q (w 0x1c9277fc0811df1 0x19ec41e4f019c6e 0x24bc33d89309e07 0xa740fe8efe9e0b) (w 0x3c1e30f85c29dff 0x33fe2bf84d519fd 0x1136226845112b5 0x315c43885af12b5))) (q (q (w 0x2ab455e844d085a 0x13542bf854b15de 0x3c2e04884a09e13 0x19e2786c21907ed) (w 0xd40f34f0f89ea 0x3c4e17483e49e23 0x3c561b181f707c5 0x293a644c5d71911)) (q (w 0x2045244f178122 0x1cbc3de4f1985ce 0x19a619683170cd2 0x1a8c2c8865f1819) (w 0x16ac2d386928e5f 0x2adc4ae88ee8f7b 0x2ce659c89b092bb 0xc2a606c2850615))))) (q (q (q (q (w 0xc2e06580c7050e 0x2d9a78dc2fb07ed 0x3c762058409083e 0x196278fc3871da5) (w 0x3b428b4f218636 0x18b42f982b29e47 0x18743068c028be7 0x274e4e9853e9e4b)) (q (w 0x19f41d8836b01b9 0x2040e940dd8cf6 0x1d3c5e74f2782ee 0x3cae2ae87589e53) (w 0x2b72796c371179d 0x33ec0f34add877e 0x15842ae875c99f7 0x3cc627287ba9e5f))) (q (q (w 0xb32795c5611e55 0x190c7084d179a2e 0xb3c01282569e67 0x14843ac4025859a) (w 0x157425987629e6b 0x2ae425e85570ac2 0x1d8e1f2874913ee 0x25fa79bcb2d0859)) (q (w 0xa4c1ce497f82f6 0x3cee26d8a9a9e73 0x10c2245c48b0c15 0xee4364460b8ec2) (w 0x1d865dc87488773 0x325256bc17d15ad 0x1a2471b4bb988e2 0x1a8c53687d5192b)))) (q (q (q (w 0x1a1c3428a868fab 0x84c67d46878faa 0x381a3eac3cd02fe 0x1c143044a8784ba) (w 0x183c23285fa8c13 0xa4c17082da8e0b 0x3cf622287729c0f 0x120c27084450f75)) (q (w 0x14f435185910626 0x27dc3c58399162a 0x1bec4b189d5145e 0x28bc5c843138aae) (w 0x378c6734b9193ee 0xe6c4eb81d69bc7 0x3cfe2e8863e83af 0x1d4a7a0c1150d75))) (q (q (w 0x34c0118f43888a 0x1a8c244805509d6 0x6940e981d10b22 0x1b3c3c787cf034e) (w 0xe6439e87370dea 0x13ae1dd81670aca 0x1d722f7c2fb0bdd 0x1e045854f458a42)) (q (w 0x74a7a4cb7b1e8f 0x1d1c78a4f4b92c6 0x15646484f4d92c6 0x3d463068dee9e9f) (w 0x3b6a7a9c1670731 0x1b245994f558bae 0xa6614c82a09667 0xe62150c66b0d65)))))) (q (q (q (q (q (w 0x37927abc3e30676 0x36a614686231b52 0xe5a66cc21719b1 0x2dc27acc2cd0686) (w 0x1cdc7ac4f5b8c1e 0xcfc68b4f5992f2 0x3d643a389b10676 0x125421649b1876e)) (q (w 0x3b8a68bc63d14b2 0x165c72d8ee38c6a 0x3d060898f409cb7 0x1cec1a3872305a5) (w 0x1a8a0ebc39b03ae 0x18347384f598aae 0x3d76309842c9ce3 0x1e9a2a1c5970a85))) (q (q (w 0xb841684e379c6e 0x3d862eb8eba9ebf 0x3cda7b1c0f50641 0x3cde31285970cde) (w 0x171268bc4f31a2d 0xb3a7b2cdbd0b32 0x5dc5c84f679336 0x3da60bb89eb0aae)) (q (w 0x3dae3a387490e6e 0x1c2a7b6c45d16c5 0x1dec2954f6f8832 0x1d8c2f4477b8e12) (w 0x296c14e86031c02 0xedc17483e50e8e 0x7544d082d28ec7 0x1d1c188896312f2)))) (q (q (q (w 0x7fc1db83e31372 0x25e467b835a9343 0xf944e287470212 0x380614e839699ef) (w 0x3dc63a489f71749 0x1a8c25884af1e61 0x25b2798c5910666 0x377c6824f738212)) (q (w 0x99c68783551c1a 0x25b44cf83989bbf 0xf943a389630e6e 0xbe46d4499f82ee) (w 0x16362c683e69b53 0x2d526f0ce0d1bc1 0x184479b4b55851a 0x3dd634485909e6f))) (q (q (w 0x1ad27bbc21b0391 0xf9c300868919a6 0x2a943c787471c06 0x94390872512f2) (w 0x1b543cc87130466 0x3de6321829d0d92 0x2f6a7bdc2e11ce1 0x2a942f54f7d9552)) (q (w 0x3e0604889a29eff 0x2a8a7c1c55b1721 0x9647084aa388ba 0x944084835a9f0b) (w 0x12545b84f8783aa 0x26a439c839a9f13 0xb0c3604739853a 0x42c086848d00ae))))) (q (q (q (q (w 0x2c3c0d3839b0d4a 0x1c0c37b86d113ee 0x59c1dd87930f1a 0x20f4330884080af) (w 0x231c1b283e28587 0x155c498448d91ea 0xb9c54b466192b2 0xf944c982ce8d83)) (q (w 0xa4c12882ca9327 0x58408483a906b6 0xf940e981d5075e 0xb2e3a787270e06) (w 0x2a5e00682651bc1 0xd725f5c2a917d5 0x540058011046a 0xe9a7c5c7cb049e))) (q (q (w 0x121c3524f8d87b6 0x121e1b08cbd0eb2 0x266e0ea899b05a5 0xeb412881090526) (w 0x3ea7c7c35506ae 0x694333866500aa 0x1bcc1e28a6d034e 0x230202acafb0e92)) (q (w 0x1cba07dccbf0bb6 0x258c3c586fb13ee 0x351c2c087f08ccb 0x1d041e546678102) (w 0x1d06687846c8e5f 0x31127c8c0811389 0x2e1c64f4f938b2e 0x3e5e259894e9f2b)))) (q (q (q (w 0x251a7ccc3c51061 0x3e7648e8f9b8966 0x1a6a7cfc2ff1605 0x1644259851f1462) (w 0x3e8e05782de9f43 0x32227c8c2e71f21 0xc0c6fc4fa58a3e 0x3ea6141835a9f4f)) (q (w 0x3eae49084b50ff1 0x171a575c16915d5 0x22c65b4fad8bae 0x3ec625d87529f5f) (w 0x3ece0dd81ab074d 0x2a627dac5d70d29 0x155c6e34fb78bb6 0xc1431f4dc78b22))) (q (q (w 0x341368a469f73 0x3ef625989249f77 0x38944244fbf92a6 0x3f06705880e9c4b) (w 0x32965408ca5100d 0xd9e54083671015 0x752380c35f0e01 0x96416e4fc38122)) (q (w 0x447654fc585ee 0x3b40ad4ecb849e 0x282433883231706 0x1f2c025838715ca) (w 0x2b9473b43238f7a 0x3f1e3358a251707 0x3f2600a80110339 0x2f6421686130d69)))))))) (q (q (q (q (q (q (q (w 0x3f3619f82d09f97 0x1b343194fcf94c2 0x45c35f86e29fa3 0x3f4e18287ca8dc7) (w 0x1d3c165835f14c1 0x18344a54fd585ce 0x18343fa4fd792a2 0xdec7c54fd98fee)) (q (w 0x2baa7eec3571fb7 0x14947d84aeb8ab2 0x74c2c881750a42 0x45408989630f1e) (w 0x1b0478c87470e9a 0xf143434fb18102 0x3f8625c87529fbf 0x3f8e00684051a25))) (q (q (w 0x17e26b1c93d1ac5 0x17e635b8e771d96 0x260a7f2c8251ae5 0x2542042c2e7010a) (w 0x8d41aa4fe78966 0x3fae00580111fd3 0x10a4215857713d9 0x3e3e0488f8e9fdb)) (q (w 0x3fbe45b867f1241 0x29b4332834103a1 0x22dc4728831078a 0x24b27f8c92510a6) (w 0x1fc27f9c9530aae 0x89a7fac7fd0aae 0x5a47f84ff78b0e 0x3fc676888531062)))) (q (q (q (w 0x254c7fcc3c50cc9 0x217441d809119da 0x3fee6a484b3125a 0x218a7fec1d31be9) (w 0x12d47fa4e059c0a 0x25e41a382d09fff 0xf144a950018e8e 0x5a449650039076)) (q (w 0x173c54c50059076 0x1f2c76583aca00f 0x401e80389c0a013 0x3b2c1d281a90759) (w 0x1ef480383870f96 0x3fde7fb85850a6a 0x3c7c34b865f1fe1 0x2e1c6b94ff18a6a))) (q (q (w 0x218c40f9007878a 0x40363e58f8ca017 0x3fee4e085cf1ff5 0x3fec1c38fc92019) (w 0x371429a87bd1fe2 0x3fdc10d82150afe 0x3fc6236858503de 0x1fbc2ab83651f61)) (q (w 0x248c47b88751232 0x249442988b711ca 0x1fea7d8c5871da2 0x328c25a8ff78cfa) (w 0x3ec60f78fb11ff7 0x59408a84af0ea5 0x258c0e981d502c6 0x2d043a385210a4a))))) (q (q (q (q (w 0x44c02a411595f6 0x258c0e981d10116 0xd940b48afb0e8e 0x248c47b88751062) (w 0x249442988b711ca 0xd9408a40559da2 0x249c43c88fb1066 0x1e2c79841139262)) (q (w 0x1bec4b189f70e8e 0x20fc1e28ced0cfe 0x44c33e8091121e 0x3f7c46241138122) (w 0x32ba089c113104e 0xb9408ac3bd095e 0x1234258859105c6 0x258c3a3878b07ce))) (q (q (w 0x231c420836519da 0x250c44789591266 0x44e04881131226 0x218c4308fdf103d) (w 0x154510811302c7 0x85402ac57f1b8a 0x4ec7f88fb10436 0x44e236858503de)) (q (w 0x2484246c66b16b9 0x32be45b8a990cfe 0x123633f848d0ff1 0x32bc6518a99096a) (w 0x328e08985850a6a 0x328c657cffb13e1 0x1be43a34ca38b0a 0x3fbc78f8a088df3)))) (q (q (q (w 0x15647a34fb18a6a 0x24b44a3809103a6 0x3fbe41d885d200a 0x15647a3cf4719d9) (w 0x40362598fee9fe3 0x403e460867f129d 0x40467658fc90759 0x27042ed84b3201d)) (q (w 0xc8c7e39011070e 0x15fc29a8fed1f62 0x265a191c2150436 0xf9a7d8c2e91f9a) (w 0x12bc7a246f98df2 0x12c42c88e871e8b 0x1d344b1878f03a6 0x157c3ae4e878e8e))) (q (q (w 0x3d142c845638ac6 0x12c408a85909e8b 0x1e2c17182e507c6 0xd944b186f90e8e) (w 0x24dc4a881d30ab2 0x241c802892d1106 0x456048883b1182 0x39927e3c67d107d)) (q (w 0x252c7388fcd860a 0x33b437d8a2f1616 0x403e04889310ab2 0x403a809c4b10ac5) (w 0x15fc2368fc70cfa 0x39c41828cbea01f 0x1bec5178b0b117e 0x22e4413855919da)))))) (q (q (q (q (q (w 0x2442598115201e 0x2884502846d0afe 0x74c1b28ba8822b 0x403e460900512a2) (w 0x139c17184b11665 0xf8c1f285910662 0x1bcc3a3878b034a 0x33b413786fb12c6)) (q (w 0x3994198c55902d2 0x24fc445883f1262 0x32fa599c091121e 0x22cc45c88270662) (w 0x2ccc33e88bb10ce 0xebc5108a050122 0x456236857f022a 0x86c10a832313e2))) (q (q (w 0x16140f781131946 0xc8e26e8c288227 0x270418d835b1856 0x15fc73785350252) (w 0x2cce2e7869a8663 0x44c1bf8a570661 0x1e4c2588f448663 0xd7c1b782cb0d92)) (q (w 0xebc1de83c10df2 0x9c1684c2b8122 0x27143a38e8712f2 0x30ae0488c2b07ca) (w 0x1be41b786c92025 0x2441d783bd0782 0x9c36385629947 0xb4425880d702ca)))) (q (q (q (w 0x1d1c4b1897903a6 0x24465183e5138a 0xebc34486f882cb 0x3f543c98dc70d0e) (w 0x214c49282e70aae 0x15fc49187ef1da2 0x3dd2651c5871a8e 0xb2e1af82cb0f26)) (q (w 0x1be41d786871c71 0x3a1e2c38d470596 0x1b4c149825105a5 0x1b4e18d8e970af6) (w 0x1b4c7a2c67b0ff1 0x1ff434383af07be 0x351c0948e8705ce 0x15fc7ff846d0b0e))) (q (q (w 0x161c6518dc31bea 0xc6c7374ca388da 0x1be433d835f1242 0x248c3f7885305ce) (w 0x3a1e23685871a8e 0x39ba165c2cb0df1 0x4a418d86d306be 0xb2c1738f448da7)) (q (w 0x11b42c38d470da6 0x40401f8bb48597 0x2a5433a85190846 0x4a4737835b0f7e) (w 0xb2c2a886b31fb6 0x161c6a381290da6 0x37d423683d11402 0x370c1e88e870b0e))))) (q (q (q (q (w 0x7bc65183d11d0e 0x161c11383310226 0x89e2c28d870b0a 0x2492165c70319d9) (w 0x371449188311fbe 0x191479847bf8afe 0x1d1c3c58bbf0d46 0x1bec4b18a2f13ee)) (q (w 0x24c441f83c519da 0x2a566e2890f12b2 0x2ed63a381611e95 0xebc1af83e31f1a) (w 0x328e18d86d31cde 0x370e34383c51e05 0x370c743c67b12ad 0x37140488a951946))) (q (q (w 0x37143df81630afe 0x3f720b1c57f0b0e 0x19ec49087bf8636 0x3fb40948923152b) (w 0x18f2651c57f0436 0x12cc4a88fd71f9a 0x33b437d8a2f1616 0x1adc498883f0ab2)) (q (w 0x1efa6e1c46d0122 0x29441ad4f318252 0x3f743e5837b14a3 0x24b47f686b71e8b) (w 0x20cc61582e105d2 0x3d2e493887911f6 0x253c4a48f7b1855 0x12cc443890b1276)))) (q (q (q (w 0x1bec517867b1616 0x3d2c0488f0319da 0xba47a2892c9857 0x23ec419816505c2) (w 0x30ac35b892710f2 0x15fc0948fed1e62 0x5942ac8f0282cb 0x3fb479881291856)) (q (w 0x15fc6e181658afe 0xc145284c2b88da 0x3f72528c6b706f6 0x21745288dc38f96) (w 0x3fb46518c2b0966 0x11b42c281ef02c6 0x4a42bf85870662 0x58e113821b0226))) (q (q (w 0x23cc33d87bf11e1 0xcc4094816311d6 0x173c5a541138226 0x94c1af86c90ac6) (w 0x232c4358a4f1492 0x39c445f416391a6 0xf041398372844f 0xf941f382d1077a)) (q (w 0x24b2129c7250e9a 0xb841748331960a 0x1e2c3328fa0877b 0x5c441843c192c6) (w 0x9847084a51922e 0x1cd419383989697 0x9f431c473587c6 0x328e2c28d769857))))))) (q (q (q (q (q (q (w 0x258c39187471f9d 0x1fbc4d282e70dfe 0x16146a388b71da2 0xedc1894f318b0e) (w 0x25744d487f48627 0xc4c3fe848d0a86 0x1bfc391867f0ff2 0x1fc43f581771f02)) (q (w 0x15fc79884b50fca 0x1a0c2c385851a8e 0x365c614448d8a6a 0x39bc4e0869706b6) (w 0x3cc60948c2986fe 0x12362368535091a 0x1fbc36089651349 0x351c45b89231da2))) (q (q (w 0x1f92360c5870b0a 0x3fec3604f459fee 0x9441af835a8d83 0x1d1c1688a611e97) (w 0xb9c37f89630e46 0x351c76887ef134a 0xf9a530c5870b0a 0x3da27a5c2d11e96)) (q (w 0x3f627bac9d5076e 0x1ff431e86011546 0xb841748ab51eea 0x1d1c33d87f91e96) (w 0x1bfc4b18aa50e46 0x1fc43fd8f810df6 0x1b040948a61096a 0x7bc35b8ca3091a)))) (q (q (q (w 0x11b42c28d470afe 0x58a246c5870226 0xf9415c832f067a 0x58e16782d107ce) (w 0x1c8c0b182e11609 0x258c3c587470dfe 0x39c446f416399da 0x94c1bf82e11ff2)) (q (w 0x4ec3418163115e 0x33b436788d310d6 0xae41978cc082c7 0xb8416783e707ca) (w 0x1bc43ae88df1ce2 0x23640b188dd0a42 0x12cc46b84af0962 0x1d1c3c58b0b0b22))) (q (q (w 0x1bfc4b18a2f0e46 0x2446d38ced0df6 0x234c46788d11052 0xe6a0b1c86b1196) (w 0x1d3439e83e50592 0x34c2448f428593 0x69c4b6859109ce 0x1bd4367878f034a)) (q (w 0x20c41da85590592 0x21d448c8ed114a2 0x22c048808711ee 0x3cf2069c57f0b0a) (w 0x138407084890c96 0x3d3c0d383990b22 0x294441883b50ab2 0x15fc2c289191da2))))) (q (q (q (q (w 0xd7c2e789c0867b 0xed425983e3125a 0x1e2c19e87471066 0x1bcc4ea8a2f12c6) (w 0x15fc0698ed90df6 0x2d744cb8fee8913 0x2824335854306be 0x19fc41e83131082)) (q (w 0x258c3a3882d104e 0x22ec39543138d06 0xb94195864b0676 0xe640d280e105c6) (w 0x15647a783e507c6 0x27543798313076a 0x258c3a386fb145e 0xcf424481771e62))) (q (q (w 0x275437985870a6a 0x258c3c586fb145e 0x15fc23680d31db2 0xa6c25780728627) (w 0x1b642b18395034e 0x39bc65e86c90622 0xb8c172835f06d6 0x19f41f283e31172)) (q (w 0x20cc25883b502ce 0x3b44493887911f6 0x1bec4ea86f31262 0x34c76c89630e8e) (w 0x1bcc19e40738afe 0x1e2c37d8a2f13aa 0x15fc0698ed912c6 0xa6e7e38826834f)))) (q (q (q (w 0x403c170833b044d 0xf941f183991616 0xa6c1da85590966 0x1bec51789d500aa) (w 0x3b640bb89630e8e 0x164422d8f3480ab 0xcae2588b63044f 0xcac2aa85530eb1)) (q (w 0xec41f1432b8962 0x20fc1958cbd06d6 0xcf641688351042 0xe641af83111cdd) (w 0xcf41da839587c6 0x69c02a81291e96 0x1e2c189807302ee 0x275451787230e8e))) (q (q (w 0x3b6437d86ff12c6 0x7bc09d816301a6 0x16142c3811308da 0x123410d80bd0afe) (w 0x1c8c3a38f4a81a7 0x37da189c6ff12c6 0x12262c380d30b0a 0x402a246c82510b9)) (q (w 0x215440f85591fca 0x161c2c288530afe 0xe6464a873c89cf 0x1b061af8e6f0622) (w 0x1cdc1cd8e1b13bd 0x281436083e30e8e 0xed42ac84e710c2 0x122410d881f1dea)))))) (q (q (q (q (q (w 0x7bc069884b10aa 0x15fc2c3811308da 0x12262c28d8681a7 0x1dcc0708f391951) (w 0x14ac341867b143e 0x12c427084190efa 0x5dc47088e90b22 0x23b422c845b0ab2)) (q (w 0x15647a78b0b16c6 0x1e2c244821b1056 0x1bec4b189d5145e 0x23946b088e71346) (w 0x15fc06988c9109a 0x44c23685870b0a 0x34e09d86b703de 0x33da089c8bb06e5))) (q (q (w 0x1b3c676437383fe 0x22ec433882704a6 0x3b2c1d2425383fe 0x170220cca010f96) (w 0x17e222dc40b080a 0x31e420c44898c1a 0x17e658288c089cf 0x1d1c37f87231f61)) (q (w 0xc147dd46c192c6 0xf443068e711efa 0x30bc00846d98d6e 0x163665e858c8de3) (w 0x1bd600380090339 0x20861f189972005 0x21da41ac7cb2021 0x624efc199032e)))) (q (q (q (w 0x175c1484c95896a 0x4247554ca384a2 0xdca67bc1d51983 0x19ec3fd43738122) (w 0x2c00a8efa9e6b 0x3ce625980fa9df7 0x3b7e35b8e771dbd 0x3f8a79ec0790389)) (q (w 0x4040e24f438816 0x3d545a54f7b8ad2 0x3e863e58fea9eab 0x3ec60c4818510ed) (w 0x3127ddc2391fd1 0x2a144a54fc780ea 0x3f3e63c8ed29f9b 0x3f3a7eac5350b0a))) (q (q (w 0x5844c94fcf8a6a 0xd0478b499383a6 0x40045244fd9867e 0x3f767ec83e71fb7) (w 0x32fa7f1c09103fe 0xf0c37c811304de 0x7fc09d83af077e 0xf0e0488fe310ce)) (q (w 0x3e527f4cb871181 0x3f8c45c85570786 0x27021e1c46d03fe 0x1be41af8f399e72) (w 0x22e4463825307a2 0x15fc0ff813b1fc6 0x11b42bf83c30122 0xcc62bf833084a7))))) (q (q (q (q (w 0xcdc2708bd10c11 0x164425784b10eba 0x258c51789f70f16 0x3d021e1c5570df6) (w 0xf0c0ea81d302ea 0x241c56e8cb30c13 0x2440ff89371106 0xefc17282e305d2)) (q (w 0x17e4170867f160a 0x2fea2fcc2e905c2 0xf064b183c10e8e 0xb4c1498ae51d21) (w 0x29b43a3865f12f2 0xd041a3816107c6 0x7fc1e081d503a6 0x3fa434e80910f7a))) (q (q (w 0x14d40ff85570bf2 0x176c76f43c185d2 0x254a2fcc6b70c7e 0x139e29a85f909ce) (w 0x28243548def129d 0x1a5c07d867f1462 0x40222fcc5351382 0x1d1c4b181d302c2)) (q (w 0x17e41af838707c6 0xcc41e084e7075e 0x24429a87bd03fe 0x3f5412982e905c2) (w 0x13f4191425388da 0x270434b81590636 0xdfc1ad835714ae 0x34c29a82530252)))) (q (q (q (w 0x19fc30442538afe 0x7fc1df8add1966 0x244445893f121e 0xb9417182e91246) (w 0xd041e181d48647 0xf8c1b086c90cfe 0x1adc2ab83231ee2 0x222c49f890f03fe)) (q (w 0xb8c17089230122 0xc8e174895105ca 0x184c198c9690859 0x19fc79f8f7d12aa) (w 0x231448889410d6e 0x1fec08a83d106c3 0x254419182e712b2 0x73c7f182e105d2))) (q (q (w 0x248c2bf893103fe 0x94c462846d0b0a 0x1804272869e8783 0x12bc258863d0eba) (w 0x258c4fb878b0b22 0x3aaa1e1c6b70df6 0x2504273cdc306f6 0x94e12983c10252)) (q (w 0x1b8a1e0c35f1d55 0x246c54a45f9804e 0x2482304c1290b0a 0xdec61946e38cf6) (w 0x19f430488b69463 0x3cfc7e546098b0a 0x19f445c4a578d6e 0x94c5fdc57f152b)))))))))) (q (q (q (q (q (q (w 0x1c9c38189929867 0x22fa4c9c1ff0e9e 0xb0415c82330bce 0x231c39787510db2) (w 0x1f94460882713fa 0x12bc2ac85530aae 0x1a242c884b50966 0xdbc1b583910cf6)) (q (w 0x22cc43388bb117a 0x1ea41d786f906ca 0x2444c987930962 0x94a1b5c1ff08da) (w 0x12c411346d98cfa 0x89e3b6878f0942 0xa414982d30e4a 0x58465b80270752))) (q (q (w 0xf0c65e81d303aa 0x7fc2ab83bf15ba 0xb9417083af0122 0x25a47a18a568df3) (w 0x454397c67b1186 0x73c35b86f9118e 0xb841d7868303fe 0x22cc43388bb117a)) (q (w 0x1b643f282e91182 0x1824619836b05ce 0x17e21b5c46d04a6 0x74c168817502e6) (w 0x27143a3896312f2 0x155c34346d987ca 0x4541e8872e8df3 0x73c35b86f9118e)))) (q (q (q (w 0x12cc46088bd0d06 0x1b6417387e505c2 0x7fc04888671166 0x30cc1b5867d0276) (w 0x45623682530c12 0x1b4c33d893d09cd 0x24409483af03fe 0x1efc497436b88da)) (q (w 0x94c08a81290cf6 0xb4a397c57f1252 0x139a4c9c22f045a 0x2443698e871402) (w 0xdac37c846d0252 0x1efc4ab44e783fe 0x592369c129128a 0x139c33d86d307a2))) (q (q (w 0x4541b581ff0df2 0x1cbc129846d0c12 0x11b41de8fe2822b 0x15fc45c857f1da2) (w 0x15fc49885351e62 0x94e63c8ede82cb 0x258c4ea87471ead 0x3f3c491436b8df6)) (q (w 0x2c1446c43bd8b0a 0xedc582895289cf 0x3f8c17082e909ce 0x2c24457460988da) (w 0x150c4a346098c12 0x373c3008b051546 0x253a369c6fb154a 0x139c7c086d304a6))))) (q (q (q (q (w 0x3f8c33f82e105d2 0x18241d781ff08da 0x31e465f42538a6a 0x5941de853504a6) (w 0xd844a84253822a 0x3f8c360895905c2 0x231402a8f81076e 0x4ec1d7825311ba)) (q (w 0x15fc2c281ff039e 0x4540b283bd0122 0xdac7c0425388da 0x3f8c17084e702ee) (w 0x44a1b0c1ff08da 0x1d1c1cc83e3064e 0xb9437d896313aa 0x1b640bb8f8105c6))) (q (q (w 0x24443388b3115e 0xd8625983608227 0x2a142168f931295 0x3cfc4ac89690526) (w 0x255402a817703ae 0x250448889510646 0x19fc170836111ba 0x94c25981131fc6)) (q (w 0x7fc0e7813b0d6e 0xef4048857f0b0a 0x156236811502ca 0x44e09485351851) (w 0x94e4a08a311cc5 0x2564129852f14ad 0xebc1da83b7107e 0x1cd448889410252)))) (q (q (q (w 0xb9c17289510ff6 0x1d1c17082e905c6 0x1bec4b1831313aa 0x248c0bb8f810122) (w 0xce4094811311ba 0x34c09d816500aa 0x4542c281ff08da 0x5962c289ee80ab)) (q (w 0x1632129c67d115d 0x22ec43388b30656 0x28bc3a3878b0cfa 0xecc1d886fb12c6) (w 0x7fc0b282531f02 0xc9c65e416597f6 0x1e2c1cc83e30656 0x258c4ea8a2f0e8e))) (q (q (w 0x1b640bb8f810df6 0x22ec43388b3115e 0x5944f780910cfa 0x5962c281ff17f6) (w 0x592129c96914ad 0x24b20b2c46d0276 0x98449584b30912 0xd7c1b7835b1ef2)) (q (w 0xb3c4bc874707ce 0xce418981d30726 0xebc43c89271252 0xedc49983b10766) (w 0x19ec49781ff0122 0xba452b892c8647 0x24bc4b4832305c2 0xedc41989330cf6)))))) (w 0x24a409483af076a 0xc8e768857f11fa 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,36271648783038509220282407),(2,14794586003383372562438),(5,15302197383),(8,15302197387),(10,15302197395),(12,657604719695413264),(18,91284746309640615218200616),(21,128450951049373550557331463),(22,60452784991338113027678348),(27,101167351849095),(42,67404698776950336813277215),(43,480499473145944359174848778923432426545168),(46,67103500276667713489895563),(57,337597163380388195310536000490967071449104),(61,544755278406032920444406988938),(66,23878683284360327426474001),(89,589326561720673477681269047430),(92,927837191354318991),(93,71939794188743398680805580),(105,1004408281698148505),(110,2454436501159933558788927737159714),(113,65289816507427531120648328),(124,703177750965524787600633831443),(125,1121524412534620214),(137,136901681406105),(138,67404698835508679055777823),(146,100616656593031),(152,1089973376687267975),(177,303568096934999187567477008789883830140959),(178,552177479287290236147832725535),(211,552168408506229415056039477279),(235,148570638399438489150583685134),(248,10551785325185745502233),(275,583991836258036192527577293318682229080078),(281,23757471843),(282,873790146729820294),(283,873792345753075846),(284,873796743799586950),(285,124804368777350),(292,14905419600110310195234),(293,873791246241448070),(295,1597608),(297,42041764588987667771888902395839881369),(298,1324087980348211239),(299,1324087979945549830),(301,8781442908838773792903),(310,819750800968704134),(314,1121502422637977753),(331,2170465435547780508135207559380998),(332,17780452848009533727295386665674227718),(333,136351656935452),(336,1139547611231649980),(337,10994520702001000833034),(338,2150183021712667094620374800023562),(339,10994736881380184383498),(344,102266259726474),(345,128654538793098),(346,128655344099466),(350,25942769225122153478127861994331950864809295323162),(353,9298248970029465772060),(356,1059696320886729280101571313679),(357,15975290212992829071374),(363,833262149740863630),(373,5829819707764255350814),(389,72542633510316360774828172),(393,710632896440371629556918124558),(395,11289920813158069854226),(400,102266796662930),(401,37055942442308223560957611586529648671),(402,133053390676114),(405,551315927461748181688562813870194282463263),(408,626471110534578149721042559129),(409,114859759342597481028821024),(411,517249969341432039186687935647780430217282),(414,263429279627688746100624136271402724017221954812764188),(421,1116998273120755879),(425,828762947891413043),(435,1116998270905163831),(437,86742825904327642453377050),(441,455617245728145641058079203359),(458,6491148554827206998298562014740506),(464,5132053817913626334644123978662043),(476,67964488909674795449303759492183556130),(480,125356607717433),(481,555388513757933245164089834653482496835616),(501,75264635255000071962632344),(524,139100838912168),(536,179225227747334),(550,133606300934345),(551,7342524800849396482188),(553,977373487780929670),(554,8596975459854200217740),(557,15973810371),(560,7343049349592778218679346689310730),(566,1425454),(571,1053962173398221003),(572,981897982156300426),(573,1053955576194228362),(574,71939720343215909902057670),(575,1053962173398212746),(579,284361177655804617240669902433188085618758873109618722),(581,2515288693821595332952751874785324),(582,1139547605526511646),(593,1818831),(594,113813011087502),(595,1121502422369714342),(598,113812541137055),(612,2332724719933924086383570313297926),(613,1522279351851835410),(616,122060086124691),(622,1089990970819895442),(629,2535548808413768843689140559274013),(639,101167352062102),(673,1139547611231772854),(689,15052993575241854238749),(691,9335079443522806939842),(700,138553297944732),(701,1094477526070509718),(711,9298253519816232632522),(714,990912328639307915),(716,16242262243),(728,9187528012229667905686),(742,297137347420929252496962289698),(750,1085498365570318505),(751,136905573867689),(752,1117024664621220008),(758,131407545720970),(759,869298093920854161),(761,131406874632330),(764,163424407123234167112901738506),(766,1121530463943221474),(773,224305204486150),(778,138554573168874),(779,1139544862251368636),(780,138554371817693),(781,138554573168844),(816,1135043460169924701),(818,86749614864629407729287200),(819,67403444263210696227151887),(820,36272091640008663909163026),(825,1117027414004564156),(826,136355885498580),(827,138554908754132),(828,138555110105300),(832,213863065600054),(835,4612231004564197179424),(840,131957033476281),(861,14351864145614343323654),(862,616559428347343398083389521968),(863,14499438098204019736582),(865,14315123789751604543522),(866,14942159955973048975366),(867,15089733908562725388294),(868,15089887040847405711394),(869,3449143),(870,3023169),(871,3514655),(872,3547451),(874,14499591230488700059682),(875,133606434652190),(876,1014773751879205024734923166674259784681848846),(877,3186959),(878,6715331001493094449206),(879,3350805),(880,3186967),(881,133054732378190),(884,3449113),(885,3514649),(886,3547417),(888,1121521666037833867),(889,3416349),(890,981871590655615111),(891,3547421),(892,4612231004014441365536),(896,1441253597462929440),(897,3547423),(898,8892402629445827535018),(899,14794739135668052885538),(900,14499591248083033849922),(901,219910379552822),(902,222109402808374),(903,544986136809275417),(904,3186983),(907,3350823),(908,3186987),(909,122060287500423),(910,3350827),(911,1288059732078305294),(913,3481903),(915,3547439),(916,3350833),(917,282280554095039643588122443794),(920,3121473),(921,3547447),(923,3383611),(924,32340979549718945017839630),(927,14020088509750529450013),(928,101167351906350),(929,3350845),(930,80273610948675),(933,131951999713310),(935,3547457),(936,3187043),(937,2028448957264014187361744988487686),(938,14647165200672710262850),(939,133606435258566),(940,14942313105852063088706),(941,80273610948709),(942,15052993570294320398402),(944,1445724207648178236),(945,2535581007247792619714919440703520),(947,3383631),(949,3481935),(950,3514703),(953,34458075586179676921987090),(955,711649014735487006),(957,297135835857880420980431011864),(959,12802603372845937917984),(960,2842911),(962,3514715),(964,1089951383434608754),(967,3514721),(968,1080944184179867760),(970,702641815480746012),(973,105563720646689),(974,1085473625283633206),(975,1099011915781652647),(976,2974017),(977,267427390867211961919565250574),(978,32342381650910976496230442),(981,16175087817),(982,2271899778577775247328590166507564),(983,1116972981198831736),(985,132507124957233),(986,626466576841461225469628711106),(987,1053922586415644778),(989,297140974714950986839901093940),(990,16711983320),(991,8966144543354501931158),(992,136355885326525),(993,1139516821147689113),(994,940939013525403965817992208413),(995,3449209),(996,837771247530205330),(997,15302287528),(998,11806208973589243494429),(1000,5866758253904959512715),(1001,1085498366912733360),(1002,8191228173170173534365),(1004,102815746965565),(1008,1053945679448522926),(1009,1071984269831430361),(1014,539798683541831705747122258066),(1025,684627416971264024),(1026,1085496717980950733),(1030,8633918497494601515146),(1040,792357796324418850233786949664),(1041,1053958323832209555),(1042,1139547611096924190),(1047,109411771653769707727052827),(1050,8412697185145935085724),(1058,1562766664964194318),(1059,133606502392010),(1074,1085498367650832529),(1076,819735405792378934),(1078,837749804301860922),(1079,864771402066083904),(1080,133605831188693),(1081,133605831123122),(1083,927821796849270862),(1085,981864992377716826),(1086,23879015370781403396653070),(1088,15638225118),(1090,1974494),(1092,136905372745935),(1094,124809469690066),(1096,16912810108),(1098,8191340772507713495179),(1101,122059885043847),(1103,100617260548231),(1104,139104530219221),(1105,122060287918281),(1106,209463139827744),(1107,37782289566731082144284704),(1110,4612208486567603830816),(1152,9298244511517399384268),(1197,133605361385670),(1198,8855301942176215605295),(1199,136353267253361),(1200,136355549659256),(1201,3383583),(1202,2629919),(1203,1445673074652561430),(1204,1139544310682984601),(1205,1117024659184681049),(1206,10551947470165694996502),(1207,1292568830941724704),(1208,1445688469694529562),(1209,130856380915847),(1210,133605831155925),(1211,1026940025743884441),(1212,3383599),(1213,2892063),(1214,1589788262728384526),(1215,8191075032089131950227),(1216,2028448957264014187371642338213922),(1217,19647258394225192691040270),(1218,130857723322563),(1219,100617260548153),(1220,1695946),(1221,74962256325244460224544966),(1222,584376615431939790232647909516),(1223,1071978770997665931),(1224,1058448728514674830),(1225,166029410197518),(1226,136349106503793),(1227,11806425149669892284448),(1228,1080983767806247005),(1229,14206428078128464511811598),(1230,8855139778499468304443),(1231,3732416480631746550397719739105311),(1232,3711990462125298569416914057289742),(1233,10551947470165694996494),(1234,10551947473466041819150),(1235,1080956830509563958),(1236,11142315338119512449038),(1237,747772005199160331514836926478),(1238,8965991420966902775942),(1239,100615985512590),(1240,37781330205429361757511722),(1241,109962371203209),(1242,122060287565974),(1243,1364608281359892494),(1244,37781330205429911647502367),(1245,70124486732194071539032209),(1246,1071984269831102639),(1247,68311392898444385069744174),(1248,136904768422041),(1249,1139547611231568050),(1250,19647258394216945615552526),(1251,37783396492987540009615392),(1252,999887088878035086),(1253,176477790994464),(1254,1085473625417785504),(1255,3383643),(1256,2892123),(1257,27808651491857247890653210),(1258,3416379),(1259,2580767),(1260,3121499),(1261,1134987379708313724),(1262,9298028310144627245212),(1263,8080601748622762098766),(1264,1085473625686147217),(1265,1139531116141191322),(1266,1445681871819423758),(1267,878304192523108507),(1268,122060556427459),(1269,1414228693312036890),(1270,16980418780),(1272,136353267761230),(1273,100617260753046),(1274,131955220938830),(1275,3416445),(1276,8191286701821508403339),(1277,869297544836096124),(1278,14315123807345938333762),(1279,1292583126337929242),(1280,16980418748),(1281,3394597262067920928797),(1282,136351656951838),(1283,8191196629828960985235),(1284,1139547611231617208),(1285,133606032556210),(1286,103366643826827),(1287,842270997189091467),(1288,3394597262067920928800),(1289,7084265876919165763648),(1290,716150965162065966),(1291,8191178609932020826246),(1292,14899765398),(1293,500184299868763656465291255862),(1294,932341340804694166),(1295,136355683762240),(1296,136352328237120),(1297,1085473625686343855),(1298,1139547611231699122),(1299,133606502391978),(1300,19647258394225192422604814),(1301,120407261962387),(1302,1071957328440713358),(1303,3416411),(1304,65288746528717261354746001),(1305,130856783569038),(1306,1139547611231748312),(1307,2744607),(1308,1139543212849471664),(1309,132504440135849),(1310,121508719665298),(1311,115462613680263),(1312,127556637876399),(1313,100617059385486),(1314,1134992872366907451),(1315,15973507238),(1316,19647110820264355939139598),(1317,783706608773414958),(1318,16309330130),(1319,14508844000472858901004302),(1320,8043708243427744768027),(1321,8781519474430888452238),(1322,16711983288),(1323,5132046385739808091311679619858589),(1324,1085498366644265136),(1325,3383659),(1326,122059683381383),(1327,94905289007702009469853725),(1328,37055942434887534205986255185543168031),(1329,19647110820272602746191886),(1330,6494024117452704669832),(1331,132507124498541),(1332,8191070527389791625366),(1333,999886538988011673),(1334,37783211921949166198521888),(1335,7969898772231695442056),(1336,138554371817676),(1337,1855518784631537696),(1338,19647258443769736931311642),(1339,9150454358654328242328),(1340,2028404384168011861222355525255174),(1341,102816283836477),(1342,11142315338119445266446),(1343,455615435328185125307208048783),(1344,1116976274834137143),(1345,1418669620776599584),(1347,1121527164266995881),(1348,6863008486290155315225),(1349,8191345281055680061599),(1350,1418702609883824188),(1351,932333094467453063),(1352,1071985919098314891),(1353,133605830836371),(1354,119858982232154),(1355,71939314343690258917744775),(1356,16107815056),(1357,8191345281055680061587),(1358,3481963),(1359,32644945066126123295170586),(1360,11585073225236054728730),(1361,109411771653779054783848495),(1362,3416427),(1363,1085473625686335657),(1364,16175169737),(1365,138548934844507),(1366,122060489121946),(1367,1139544860908855483),(1368,1121523865061171383),(1369,8781695119764224868416),(1370,1080959577744744497),(1371,1080943079768596527),(1372,14020088508102268911676),(1373,1080969468987310097),(1374,133605361270938),(1375,13893189774),(1376,7084252354570109820987),(1377,122059884912775),(1378,8412715218238961189014),(1379,864770300876283968),(1380,1080969473349509184),(1381,120407194755214),(1382,8818327372738400362545),(1383,100615380688935),(1384,76171514204269013838307544),(1385,136903694680169),(1386,1121515066820534441),(1387,8191075032089131884683),(1388,1094477526070542490),(1389,76473450479740094625972418),(1390,123617277192009961460531234),(1391,15772401871),(1392,1094496769940324502),(1393,1071978770997559371),(1394,136905573990569),(1395,122059885191318),(1396,157786093322272),(1397,3357703755776613654550),(1398,4503237213223936543156828834619414),(1399,999919527894032538),(1400,1094498968359362743),(1401,27808651491856696322809878),(1402,4612172457219889520669),(1403,1292566082363932698),(1404,70730351792736862400528588),(1405,11806479192865420607517),(1406,873798944232194186),(1407,8892402629997260972201),(1408,13356005721448725102666),(1409,136905372844208),(1410,136905372721328),(1411,869298094524833945),(1413,104576031414278396255133725),(1414,76171219038350535756120285),(1415,10551803340134145040406),(1416,68916557171886655438127242),(1417,14094557334),(1418,1558314196654440474),(1419,190771442155552),(1420,3394610785512663023642),(1421,8191070525190499868814),(1422,1099011914909311159),(1423,986376289995956366),(1424,8043492043707663343646),(1425,1085498367248097449),(1426,228704593313824),(1427,1585333595462172697),(1428,5903665248452677296264),(1429,1139516820946149533),(1430,130857051955366),(1431,2535566147130843000300927109513230),(1432,869297544769020057),(1433,136905372663992),(1434,1139516820946133145),(1435,1094477526070378631),(1436,309517654212968340240143417392),(1437,869295345208991904),(1438,1139547611231781084),(1439,1589788262728417302),(1440,4612082370932482768925),(1441,1950141653927059482),(1442,122060287918215),(1443,1630433372470599754),(1444,139104932995265),(1445,1089973376754573481),(1446,824256049930616982),(1447,869295345343209638),(1448,1925342),(1449,1121527164267331753),(1450,1071980968544755881),(1451,1121527164267061417),(1452,14794797708854172385346),(1453,1071980970021150855),(1454,136905574195416),(1455,75264598406563314047271062),(1456,11584965138294637936671),(1457,12765561280205473407007),(1458,74961592125354319019557047),(1459,9298276039463033012434),(1460,16175161566),(1461,73450951463258936370118850),(1462,869297544366366874),(1463,1049444828667314345),(1464,16712081644),(1465,1949915),(1466,1076448282543308939),(1467,14497235151),(1468,1949903),(1469,10551893412126692425745),(1470,96718234826095207838384153),(1471,101167352135815),(1472,1121530462130938039),(1473,136905574080728),(1474,1139516821147566234),(1475,75264524164654729448095776),(1476,133597307232307),(1477,128654538793103),(1478,1094477526070411307),(1479,11678318638),(1480,1032515441575152628765896966170),(1481,134156726722611),(1482,614091708813482203124375683222),(1483,9298280541963685757149),(1484,100615380738099),(1485,1139540462862344379),(1486,1094496768530497683),(1487,122059884773511),(1488,3394597262067853819933),(1489,27808651527870649867649046),(1490,114856845265986776327749692),(1491,60147454136610015368790030),(1492,1292568831210225696),(1493,19647258430245742634549270),(1494,1139544860908806301),(1495,122060287819799),(1496,71938244396500788295458962),(1497,8191075032088662122631),(1498,1445740694684819470),(1499,72542670448848202592682128),(1500,8080624277619236724887),(1501,9335151511563212128460),(1502,122060287426643),(1503,12765709898993713274909),(1504,72542670453356750626472080),(1505,869298094457725081),(1506,66498742345056558871937164),(1507,122059884716167),(1508,9335169527061367455956),(1509,122060287426695),(1510,128657491878092),(1511,1441187618913452057),(1512,12765628834750780817487),(1513,1949855),(1514,16617053865335653605904364094353457167),(1515,118761349963929),(1516,9335079443521531822237),(1517,76473265980758765432438941),(1518,999887088878010395),(1519,1085498367919546567),(1520,1974431),(1521,70427898814747242860322966),(1522,614090803816402618161015972040),(1523,1089993170245845193),(1524,133606837936329),(1525,846779546028187787),(1526,8412634140800210690201),(1527,130857051807879),(1528,1058449279075721355),(1529,8191183131674529751187),(1530,138554640253129),(1531,1094477526137757862),(1532,2434178864865468816020628893401122),(1534,8412710713539151020189),(1535,16175030431),(1536,1121502422705299632),(1537,1085498367919267985),(1538,8781695138456325701800),(1539,1139544862318362829),(1540,8929061901822569136274),(1541,136904097472662),(1542,1080969476101775534),(1543,1121521666105114818),(1544,122060287697031),(1545,1121502421899804825),(1546,76171514204273961640632536),(1547,1121502422705111193),(1548,8191178618729053544595),(1549,1121523865061171353),(1550,11806479192865622130720),(1551,8597182656225532633238),(1552,8966117539901095518355),(1553,11806479192865622065184),(1554,70126036465887686671409326),(1555,842273746773524627),(1557,8892402629997260775591),(1558,1121523865061089449),(1559,136903694672041),(1560,9335174030111171870889),(1562,75264524619590319958507673),(1563,1094498968963268755),(1564,133606435135689),(1565,136905573990601),(1566,616566986125964337928605229088),(1567,1071981517696524455),(1568,1067475172176052429),(1569,76473745663674071132086466),(1570,1071985919098724522),(1571,1094478076094898330),(1572,6715326495144419672203),(1573,14698537165),(1574,15571108047),(1575,564567761377705758646892470426),(1576,14020088512500852293692),(1577,995415378108162204),(1578,869298094524833937),(1579,1026942225639629000),(1580,15975290227836303171606),(1581,1094496769738727571),(1582,1121529913046376658),(1583,136905506963669),(1584,8966117539350199099539),(1585,1094496769738457235),(1586,8191268687422998823051),(1587,132506990420137),(1588,1562766114872803342),(1589,27808651491856696255627278),(1590,1071984268556034183),(1591,1089990971155439762),(1592,14497210515),(1593,13892804755),(1594,74962256325244460224684230),(1595,9335169527061703000269),(1596,136903694557337),(1597,1794255),(1598,136905573720233),(1599,9335169527061636006076),(1600,73449401725068866288173190),(1601,8191178615430451511443),(1602,101167351095335),(1603,596759038582136555363808903362),(1604,136903694753961),(1605,106115490054193),(1606,1135044011536949417),(1607,869298644481982494),(1608,12765561280206010277917),(1609,74962367014719950161510598),(1610,657604719695413327),(1611,999886538786586759),(1612,113261911916561),(1613,100065222729782),(1614,113261912399926),(1615,131953609793590),(1616,562998336295403549),(1617,9187307307807158632487),(1618,1116992773347090489),(1619,1058448728716075162),(1620,1094505567106973866),(1621,8781519470032237764750),(1622,131955221250102),(1623,136353267761296),(1624,11806479192865420779552),(1625,117269494144196338226946082),(1626,37781330205425513064038426),(1627,122407096840658888262115334),(1628,3357703773920434716701),(1629,11806208973589042167833),(1630,122105197422654854925770786),(1631,12215189558),(1632,125356675096599),(1633,133604555538579),(1634,3357703783264471457818),(1635,1139513521471725722),(1636,8781442908838572466311),(1637,133606435135701),(1638,71939720181062681064751242),(1639,999920078253801619),(1640,1071984269831037097),(1641,193528878268448),(1642,3394610785512663367712),(1643,71939757254718455763255434),(1644,869291496448450713),(1645,869287647553724561),(1646,1094478076094660755),(1647,7637771781922016583734),(1648,601707171482019217629267410998),(1649,8191327234218154705031),(1650,869295894964723857),(1651,96768768688297),(1652,103366643761299),(1653,869296445123141686),(1654,10551947455322220896270),(1655,132506990420143),(1656,999912930018713742),(1657,711654505246343185),(1658,626466576841461225469494444186),(1659,86446608646506536444878862),(1660,8191327255111224582282),(1661,67102541172092063523791002),(1662,1950085030084952078),(1663,1094500068474699926),(1664,19647258443765338347929626),(1665,4908892825985181242909744606363791),(1666,873796744135131270),(1667,8966135548799832473746),(1668,133605831172274),(1669,16616688737389691836617105506075492358),(1670,8966135553747634798738),(1671,101167352111254),(1672,71938244391981243870298246),(1673,8781668101465398689926),(1674,117111881121927),(1675,72846562308902719162171568),(1676,133055068455091),(1677,32644945066125572801159182),(1678,102815075917971),(1679,119310904795302),(1680,716155913770188824),(1681,15168299174),(1682,8191340745017036750987),(1683,1026937276964856002),(1684,1017927327454445702),(1685,9335151499467107565724),(1686,15369437304),(1687,1876175),(1688,14899863694),(1689,130857454657702),(1690,130857051480199),(1691,122060287844502),(1692,8781713130864199467066),(1693,1121528814340161702),(1694,8191075032089131860107),(1695,9335174031210079281335),(1696,113262583488576),(1697,131951059927119),(1698,711647911263723535),(1699,927828394320977935),(1700,131954280882240),(1701,131955221332032),(1702,106114214731921),(1703,113260301787166),(1704,15369617521),(1705,7600896314770914394139),(1706,8855274911783164182555),(1707,1585335794216992797),(1708,111228776327857510518947887),(1709,160949132097932079029763121166),(1710,131955221053470),(1711,9298240007917839073450),(1712,7600923336362504347663),(1713,16241721458),(1714,8781677105915538825358),(1715,102265856868410),(1716,1071982067452338344),(1717,1080944184179867727),(1718,1080977170065604742),(1719,16108003407),(1720,16108003534),(1721,131951999180830),(1722,102264245706810),(1723,113262181089338),(1724,12483625018),(1725,113262180835386),(1726,71938244450550581296488618),(1727,11275583518),(1728,12886278208),(1729,1135043461848514738),(1730,1085464278964977830),(1731,113262583742528),(1732,7084391984856363483200),(1733,105562780868672),(1734,1094505567106941094),(1735,1094505567107219622),(1736,1071958427885191337),(1737,999886538719502471),(1738,76473376688251951876759690),(1739,134704335896755),(1740,133054732320785),(1741,102264245985338),(1742,73450028905343130795131018),(1743,131956025802831),(1744,131956026753114),(1745,1116978479696125980),(1746,1117012564556595289),(1747,837755298839748666),(1748,9335137971074227364009),(1749,999887088878067859),(1750,73148203422930330165854343),(1751,131951059656720),(1752,70730351788228314701971594),(1753,8191178614879823151238),(1754,100617260753031),(1755,1121521664494346375),(1756,824246152782291087),(1757,986391685037899935),(1758,129208187142310),(1759,4503205015900996322278172613755014),(1760,119856431841359),(1762,138553096110173),(1763,106393515834313753359548433),(1764,133050571571313),(1765,136355549151352),(1766,8191201148272062488715),(1767,1139547611231781052),(1768,1094495116310208651),(1769,113259898404881),(1770,55617118610871343442477204),(1771,131955220938768),(1772,1121502421899878560),(1773,8633787863964255625246),(1774,67103352927907749632868498),(1775,8781523978580808564911),(1776,589326863472449989976341733542),(1777,71939720181063231424766118),(1778,8781704123665549222057),(1779,1085464827579736094),(1780,65289410570967669760229521),(1781,1139516821147680944),(1782,12765628834750780792858),(1783,136905372827824),(1784,7490215850328657715346),(1785,16175169712),(1786,86871082917918),(1787,113260302041118),(1788,1121528814339752105),(1789,8191345281055680061597),(1790,1121530463204679849),(1791,133053122068510),(1792,11585037196439035723823),(1793,13355929156955920621615),(1794,1135026963468754974),(1795,1071952928111468587),(1796,1026941125657837718),(1797,131951596527640),(1798,1071953480082833547),(1799,133053390676119),(1800,1089973376754573478),(1801,15772401839),(1802,1085473624947933214),(1803,1085495615516033054),(1804,129203220398110),(1805,129203220455454),(1806,1071984816164249742),(1807,842273746303697030),(1808,1818799),(1809,869294795520090166),(1810,7600878300365559554063),(1811,716156463526002742),(1812,9335115471768258035868),(1813,9334975844786243772557),(1814,106115288473654),(1815,1695886),(1816,1071970524056510606),(1817,16175055023),(1818,37783211921949165929889821),(1819,199567535177760),(1820,138552290705532),(1821,113260167823388),(1822,8781704123664945242278),(1823,37782916841612276182507549),(1824,71939757268233653497479372),(1825,8781708650907428405454),(1826,1071985919300157646),(1827,869296445190422574),(1828,132507124932784),(1829,8781474434036232470663),(1830,8191178615430451536019),(1831,1026913085225582726),(1832,864776894657339417),(1833,9150666055327558205606),(1834,1117005966950203505),(1835,15973703839),(1836,8191178615430451511449),(1837,601711705544134079250368413864),(1838,8781713157805590397102),(1839,101167352135855),(1840,589328374629683967617544568966),(1842,16644374648),(1843,13087727775),(1844,13355924648408021327914),(1845,8043492070650799120522),(1846,846779546229465235),(1847,101167352135833),(1848,139104396075184),(1849,9298276039463032807607),(1850,1094477526137757865),(1851,1859752),(1852,8412589088309450457222),(1853,125355601223814),(1854,138554908754131),(1855,869298094524981417),(1856,1121502422705234089),(1857,134156727894235),(1858,1094496769940324487),(1860,1012654900665982928595003260938),(1861,8191345281055143190685),(1862,101167352111263),(1863,1085463728873414798),(1865,129758144315562),(1866,1026926829926490257),(1867,1094478076094898346),(1868,896317493198766215),(1869,1094477526137757831),(1870,1026921882392526998),(1871,1026921882392518791),(1872,1139547061408858300),(1873,127555094233223),(1874,5829869268256850755614),(1875,101167352135827),(1876,125356607955111),(1877,125356675096726),(1878,136905372721303),(1879,76171514204269011489194167),(1880,132507124498601),(1881,132507124637865),(1882,1000293335139089261252850286626),(1883,133601266843678),(1884,1071981518300504234),(1885,1121530463204958401),(1886,136904432885943),(1887,133605361016971),(1888,19647258430254539801411598),(1889,11275534360),(1890,73753441168057331587858579),(1891,15704850538),(1892,824254950418882710),(1893,15302221992),(1894,1135043461848121512),(1895,9298253493974353764530),(1896,14966014030),(1897,13825802318),(1898,626470506440711316869175853232),(1899,981870484633411611),(1900,86446239585456102966550542),(1901,1139547611231748280),(1902,16175186149),(1903,9187564038825314730152),(1904,264946977058585753522872246294),(1905,72846525406385929327067304),(1906,1139516821147631786),(1907,1139544861982597307),(1908,9187564040474582171816),(1909,589315680244495226258423070778),(1910,1085498363892588712),(1911,8633913996085943459883),(1912,1026940573083467869),(1913,83572547657757),(1914,711654509138894875),(1915,6862891406993494630427),(1916,225322920576877649162462814222),(1917,125355601035280),(1918,136351925035066),(1919,32342123247851515010080785),(1920,166582186344480),(1921,133051376934940),(1922,136355683975258),(1923,132506722255014),(1924,1094502817858281626),(1925,12322780866295170981919),(1926,869298093987979409),(1927,138555110105305),(1928,8191075032088930541703),(1929,11806425149670160719904),(1930,11806208974138932191257),(1931,23878056036510077672480790),(1932,19647110815760756311769105),(1933,869298093920878737),(1934,138555110088899),(1935,1121509569329307726),(1936,1099011913835569335),(1937,999917878626377875),(1938,1139543212648046737),(1939,86441553675605619815735313),(1940,1950094376806318105),(1941,14942425704639981224002),(1942,1441218405574606873),(1943,15053106169082238533698),(1945,837770698042949747),(1946,136349106462736),(1947,626471715551038917278355177638),(1948,9187307311104619307062),(1949,8966117539901095764115),(1950,66498483964537087903039633),(1951,132507124703408),(1952,117570471175457090184601610),(1953,130854971424942),(1954,136351656837136),(1955,264946977058585738679398146062),(1956,2170445636063934371261629612638225),(1957,6491118844266153468700924303376398),(1958,10588723865274101784601),(1959,1558295504352665629),(1960,1139547611097555120),(1961,11584825526706189361181),(1962,9335173999871179284649),(1964,1711436585662898236),(1965,136905372819661),(1966,76473450488747293545136322),(1967,1360184397399375886),(1968,1121530462869135529),(1969,116010960470195),(1970,133056477839526),(1971,1292559484488859662),(1972,1032536902406527517464153514015),(1973,97025262704693799339647007),(1974,104576031414278396255363103),(1975,297140067504077441804152619062),(1977,10552217703737335218207),(1978,126039482375444899868139551),(1979,66497856761726133561598092),(1981,66196547657538609962229900),(1983,1878059875062857770),(1984,86441553765684210439553055),(1985,1032515441575152628214060523546),(1986,8929061902373466005673),(1987,86444985328445285539766286),(1988,136905372704973),(1989,125356607864982),(1990,9298023807094353002650),(1991,3793266213132243371076600690114591),(1992,19647258389713345988182033),(1995,133057014022223),(1996,7600761188634916823101),(1997,131957099675727),(1998,131957100494954),(1999,1121528814339743889),(2000,8412589097106617467026),(2001,8781582520427289559175),(2002,136902151053401),(2003,1121528814339891369),(2004,1049439880529387670),(2005,133054732566642),(2006,1121527162387898534),(2007,1002758937318736161087940681743),(2008,8080601732130087682126),(2009,995398333932773533),(2010,136905573728425),(2011,1121524414145699984),(2012,1085498367650635921),(2013,7158165463545855164550),(2014,138552290541681),(2015,138554572914812),(2016,131955221004312),(2017,10551893420373096783894),(2018,8781474434036165386382),(2019,53198639728292136364368008),(2020,8412697174699903516827),(2022,9150639005139001606187),(2023,136903023337550),(2024,1445717610041507888),(2025,1085492866535792785),(2027,9335169524304802873450),(2028,23878388113937700028153887),(2029,6510814431904284138174343830298638),(2030,195614173281016867888986054670),(2031,4612231004564196950045),(2032,2292159898610594674271114376593414),(2034,1139547605526241310),(2035,136355548954703),(2038,139103590629532),(2040,32342123337914710390710286),(2041,1135039062123348061),(2042,1135026962529230864),(2046,86444025922135057408147470),(2048,11843057419692470886414),(2049,9298239962829606625341),(2050,8855419025868774957083),(2051,5050711218144006535416564798439453),(2052,125356876300442),(2054,594281949060922058403997933600)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577122,get4 s2577122 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577122 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3b0412887cb06b9 0x24a41b9835f06f6 0x12c479743618122 0xc741308fa086e7) (w 0xd7c1c9ce6f06b6 0x19ec49788fd1252 0xee21dec57f0252 0x15842ae8f2f0f5a)) (q (w 0x27dc4d08687053a 0xee60ff83e30e92 0xee449989691da9 0x1cc79f83bd0962) (w 0xb8417182e705ca 0x24b433d892f06c2 0x23f404883230966 0x3b44493887911f6))) (q (q (w 0x7fc35b88d11252 0x1ce09486830afe 0xd6c18e82611acd 0x236c094835f1cde) (w 0x17e416843238cf6 0xc8c1f3874712f2 0x74c0ea817502e6 0xce40ff813b0626)) (q (w 0x232c43580730252 0xc8e2c288cf0122 0xa9c22e8a670bc9 0x1adc39287a705a6) (w 0x5d40148027044e 0x75438c8cb70466 0x32cc65e879903a6 0x155c1df8add0786)))) (q (q (q (w 0xb8c170809103fe 0x233452b402985ca 0x236c01488df12d2 0xb8417488d90cf6) (w 0x234c46781630646 0x7fc46a886b1196 0x594039857f0b0a 0x3b4a014c3af08da)) (q (w 0x89e1af835b04c2 0xc8e1668acf0739 0x11e44bb8a310021 0x24742cb8ca9188a) (w 0x1cdc1918293053a 0x89c1f3874712f2 0x15fc35b867b1242 0x16140bb891b11f2))) (q (q (w 0x89e0ff812914c2 0x247c33d82531241 0x249411382e105d2 0x7fc47c891b034e) (w 0x11b403983af0b0a 0xcac65e4227876e 0x223c4a189130647 0x258c3c586fb145e)) (q (w 0xc8a195c1ff1f02 0x258c3c586fb145e 0x24ea191c1ff1f02 0x166c47f893704a6) (w 0xff41ff887c84a7 0xd844c9832286c3 0xba419e832b04a6 0x1d1c3c5867b05c2))))) (q (q (q (q (w 0x258c1898a2f0e46 0x2447c086fb0dfe 0xed41d883b7044e 0x34c1d7802902ee) (w 0x1cc094868303fe 0x11b408a805502ca 0x89e22e82a68053 0x10b2129c6b71471)) (q (w 0x3cfc4b48253119a 0x237c170867b11b6 0x12cc37c86d911b2 0x232c46781630122) (w 0x4ec35b88d510d6 0xce42bf858503fe 0x58e236816500e6 0xc4e4cf837b1da5))) (q (q (w 0x94c4908f3f0661 0xc4c17082e9123e 0x23e448d81a7124a 0x7fc37c85850d6e) (w 0x1d1c1ca41a78cf6 0x3e0437d896313aa 0xa40b18177034e 0x5940ff846d00e6)) (q (w 0x13fa014c11500aa 0x3214169405586f6 0x17545ec4073872e 0xa3413f85c2822b) (w 0x141c63a41638d6e 0x117441c41658d6e 0x1adc66b41a79062 0x21242c188b884a7)))) (q (q (q (w 0x81c10687dc8627 0xcae25988d88647 0x35ca198c26b0475 0x31e46bf433d9c2e) (w 0x161c50285870a6a 0xee633f8e18872b 0xef629f84c90a79 0xb342c98f7f0e41)) (q (w 0xa046bf43c384a2 0x14d41bf815d06b6 0x217a23cc1290b0e 0x11e4430867b0f7e) (w 0x4a42c388591096 0x34e0698029072a 0xe5648e8603123d 0x3b2c0088e7704a5))) (q (q (w 0x248a23cc5830b12 0x1e52244c8b706ca 0x1326008800b002a 0x1f42273c32b119d) (w 0x543c8458d82fa 0x20c22cdc0110016 0x241c4c045f9840e 0x24aa304c883126e)) (q (w 0x3972360c94d0aae 0x3d8c32b46d38d6e 0x217238cc6550db3 0x2d746b9472f960a) (w 0xba439747358cd6 0x1cd443189b105c2 0x14d442d885f053a 0x212450283b90cfe)))))) (q (q (q (q (q (w 0x1cbe2c3858510a6 0x161c42c88510725 0xdec6bf43938252 0x19ec2c3885f0726) (w 0x44c397858710c2 0x11b406983910e5e 0x193c35840298052 0x17941498601074a)) (q (w 0x34e2c985990bd6 0x288429a8c791b01 0x193c34a41138052 0x1cbe0fa882a8727) (w 0x20aa39ac29d16c1 0x7d457547a78ab2 0x1b8637089fc8f5b 0x36023e8c5591615))) (q (q (w 0xa4089812900aa 0x44e4ec869e8053 0x2a6243cc18710dd 0x88454c488f8602) (w 0x249e1448eca91ff 0x544a1c67f0f11 0x25a665f800b0022 0x74a4c0c88f07f1)) (q (w 0x26860fa899f82ce 0x231445b83851e71 0x2766014867b0cfe 0x3e5a4f7c57f1b81) (w 0x19f44aa8535186a 0x276449088c30b32 0x7d4165878693b3 0x28e604882cb8fa2)))) (q (q (q (w 0x235c42d8f270fe9 0x214c79387ee94af 0x20e404889a094c3 0x268646b891d10b6) (w 0x20cc04881f51db1 0x2a16468891710aa 0x93c2e8863517b5 0xfdc1c085ab180a)) (q (w 0x8741e98b350e32 0x19f47324acf8d6e 0x2c26181879d160b 0x38b25b0cb4907f2) (w 0x2d845edc381160a 0x75a5b0c0291692 0x35e465f829d02ce 0xfb431f85d31d8e))) (q (q (w 0x2d2458441d7875e 0x2fee5ed83f29613 0x281414d81d71612 0x2b3c5b082211a8e) (w 0x161c4ec846d0d6e 0x39da567c0291692 0x2d861fc8b098606 0x2d865b083811ced)) (q (w 0x87414d86b703ad 0x75e0148b4916c2 0x28140eb8b0917f5 0x2b3c5b082211a8e) (w 0x161c23680291692 0x301402685e083af 0xfe40718287176e 0x19ac3378bdb02ca))))) (q (q (q (q (w 0x1adc1e987190b56 0x38e0eb89d90052 0x394c2d5800b04d9 0xfd41c283810e32) (w 0x276401486b701c6 0x2a5449840e383ae 0x2b3e2eb8e76952b 0x26025b0c3851db6)) (q (w 0x38c5b08e7717b6 0x276401481d711fe 0x7d40fe87dc81c7 0x1a744fd83f483af) (w 0x1f825b0c3cf1303 0x37aa5fdc3030f96 0x280434e8bfb13f6 0xbac42e49fb879e))) (q (q (w 0x8844fd8a9885d7 0x38e01480e316c2 0x304c4fdc3031dbd 0x20fc52f893096c3) (w 0x297e46e894b12b2 0x30142d387cb1b05 0xfe41818e770d6e 0xa44ec8b6101c6)) (q (w 0x1c642d587ca9853 0x30ce1c08e771b06 0x27640148b611852 0xfb45814b6181c6) (w 0x27ec1f94c298d6e 0xa45b083851852 0x30a66768a8493f7 0x19f4342873f115d)))) (q (q (q (w 0x27dc3c58a5f0b22 0x30a437d896313aa 0x38ec50285650afe 0x85c6a389fb1c72) (w 0x2d840f7821d0442 0x1cfe071846d0052 0x5400580111ad5 0xe1452a888f1da6)) (q (w 0x27ee014873f1826 0x247252fcc3307f1 0x32fa5b0c8cf1352 0x297e52f888f160a) (w 0x2c1646c829d128d 0x276401489fb14bd 0x218a4fdc0e30e7e 0x27ea52fc8df1346))) (q (q (w 0x1cfe014873f11fe 0x240621485a71201 0x325476949fb97f6 0xc1c00a800b0022) (w 0xe1452a8c130606 0x1f2c7664c338052 0x39241fc8381186b 0x24043e54c858d6e)) (q (w 0x32141818e771b06 0x30ce0148c330d6e 0x37e4642c57f1069 0x30d264ac6b71c92) (w 0x392431f8cd78ba6 0x19f44ac4d678d6e 0x32546b34dc1918e 0x27ea64ac217043a))))))) (q (q (q (q (q (q (w 0x1adc6198c9507da 0x1cfc07189d90052 0x27ee6b78ed287db 0x30ce6098bdb07f1) (w 0x15fc4e082891069 0x161c1c28a5504ea 0x35bc61a4c959866 0x3254619888f1da6)) (q (w 0x2764071873f07da 0xa41f688ff0052 0x39bc7f687ca81c7 0x2cd41f6c3030afe) (w 0x20da39fc37707f2 0x46c6bf8fa102ce 0xe5c18883570242 0xd6a447c24f0736))) (q (q (w 0x2441288d7f0242 0x1cec39182cf059a 0x3b1c6bc829d111e 0xfd41d78b351da6) (w 0x1cee1bb83f905c2 0x1cec447ccdb1531 0x547d0473b8e7e 0x524148473f849e)) (q (w 0x1cfc13080550ba6 0x11b439d86b71c92 0xfb4071802906ee 0xa40718377166a) (w 0x38c39d82211532 0xf640a4c02908da 0xddc1fc83f3043a 0x2402148c02901c6)))) (q (q (q (w 0x33cc3ef43ed8d6e 0xfb439f41d783ae 0x38c1bb82910606 0x1cfa0a4c1490052) (w 0xddc1108cdb13f6 0x233c048884a8523 0xa414880e28e77 0x9f41ad48ff8292)) (q (w 0x275414e80729203 0x1ce37f87230df6 0x5260a488ff1531 0xf3c6f58a0117f5) (w 0xa0c094835a91ff 0xfb435b863f0e7e 0xc0c39f49d986ee 0xddc47f83ed13b2))) (q (q (w 0x5260a4802901c6 0x524148c2911531 0x26a2071c02901c6 0x1cc39183af1916) (w 0x16a436940738dfe 0x39dc77186d28293 0xa407183f90606 0xc5472d892087db)) (q (w 0x2494429883109d6 0x23dc43a8919116e 0x1c644a14315919e 0x1aa400580150022) (w 0x388c73b86d30b52 0xa41fa83f919b6 0x23fe1f680e31532 0x357c4a1c5a91d95))))) (q (q (q (q (w 0x223c35b8e770da6 0x23fc1f6802901c6 0x223e0fa8b0e87db 0x18343698b091ce1) (w 0x276610e83d891ff 0x3d121dcc3b91091 0x38e425a83bb0cca 0xee46ba8ed91c76)) (q (w 0xc0c18a857f1b8a 0x351c0f789d907e6 0x88410b88ff08da 0xa407183ed043a) (w 0x19966148828862b 0xc5454c48ff9db2 0xc5601483ed0442 0xfb635b8e4908f1))) (q (q (w 0xc544ecc38517b5 0x19f446e43158052 0xfb259ac8af13f7 0x8741fb43ed99b2) (w 0x1adc7584bdb879a 0xfb45ed8c8517f7 0x20d21f6c6b71c92 0x39dc7214bdb9c92)) (q (w 0x11e635b858308f2 0x30a667e87930b21 0x39dc35b8e431069 0x2cc4645c57f1867) (w 0xc541f6830308f2 0x3b2a64ac02901c6 0x39dc35b82531c86 0x322c5f8857f19b7)))) (q (q (q (w 0xc0c23c8c9507d2 0xc5401480e307da 0x357c6b78eca87db 0xf3c645ced31cee) (w 0x8841864c958d6e 0x38c64a83f507e6 0x32561f683150052 0x325435b87c31915)) (q (w 0xa4071831507da 0x322e6a68a98862b 0xc5601483ed062a 0x39bc73b81490f95) (w 0xa4071831506ee 0x292c78b87768293 0x2834084825113be 0xd5c1aa8b7f074e))) (q (q (w 0x11e45b98c3287db 0x38c35b81491662 0xa6014831506ee 0xc54014812900a9) (w 0x27547b440298b0a 0x205c10588ee81c7 0x7fc0fc880a8293 0x7fc1058800862b)) (q (w 0x20247c0880088f3 0x3b4a4efc80f1022 0x18347638d791546 0x2542525c6b50c02) (w 0x30ce4608b7f8cfa 0x1f8e35b87e316a5 0x87c1fb83011cc9 0x44005887a992b)))))) (q (q (q (q (q (w 0x7e47614cf3802a 0x1cfc1e78f5499fb 0x24c4575883e9acf 0x283473583569b87) (w 0xfd41118e95074e 0x7d43ff4e1987e6 0x80c40f4e3b83f2 0x88a71dce3b1002)) (q (w 0x390e1fa83f3060e 0x166a72dca010e7d 0xc0c5fd459b9272 0xd5c73683ec97f7) (w 0xfb61f982e11d2a 0x398e40785291245 0x3a1e4b58e6b8966 0xdd42bf8fed1069))) (q (q (w 0x1e2c77885909d23 0x3b4c04888ff12c6 0x1f6a760c57f1fda 0x399429488151e4a) (w 0x1f4425984b512d6 0x23fc37d8a2f1b4a 0x3b046d18e630122 0x15fc16280291d22)) (q (w 0xc0439f4e9186ea 0x3b061fa83f30446 0x15fc7f682c50052 0x33045754ed59d22) (w 0x15fc7f688311da2 0x12cc75989989983 0x23fc4b1878b0b22 0xf3c35b8cc10122)))) (q (q (q (w 0x3fb47488ed50e7e 0x14a440a48ff8afe 0xc0c31e8e711fae 0x2447f884b312d6) (w 0x23fc6d18e631b4a 0xa435b8e910e7e 0x23fe2bf8fed058a 0xde42bf8fed1d81)) (q (w 0x3fb447f83791ace 0x23fe16280290afe 0x3572660c3751afd 0x2164660873f17f6) (w 0xb140148e3b11fe 0x359e259859a91ff 0x1062748c21f1531 0x33ca20cc37507a6))) (q (q (w 0x359c7694cf39252 0x16442a88a4a9d83 0x1bec4b18aa50f16 0x3b046bc8cf31346) (w 0x15fc1e98ed30122 0x3b5629488dc9497 0x369473189df1f02 0x2054294894a9dbf)) (q (w 0x3b0c2948e649dc7 0xde41ba84191496 0x106647f82c50052 0x1c9c3818f8705a1) (w 0x396e1e98e5a9497 0x12d43fd85290fb5 0x2a6278bc5911cc6 0xfcc10f8e5b0606))))) (q (q (q (q (w 0x23fc1e9841907ea 0xfd41ba8cfc8833 0xb14014841903de 0x330420cc8ff07a6) (w 0xfd410f8df49983 0x214c47f83d31982 0x12cc55944198832 0xa1414688ff8d6e)) (q (w 0xc142e988fe9567 0x12cc25a88ef0fd2 0x161420c8d8111ca 0x1f2c7658ee48833) (w 0x7744804cc19402 0x24061ba83f507e6 0x1f7272dc7f31df5 0x3bce77987ff0412))) (q (q (w 0x33220cc5870831 0xa3c1ad81dd03c2 0x1fa418288ff0506 0x239425984b511de) (w 0x3e046bc41dd8b12 0x7863c987031afe 0x23fe2c885571121 0x16145304efb83c2)) (q (w 0x3c962c288ce94c3 0x3bec793c5851da5 0x207429489589df7 0x32542948ec29e63) (w 0x78478b4c9586f2 0x398c7988557192a 0xb140148efb0b0a 0x386c4d041e186f2)))) (q (q (q (w 0x3e046f689a190c2 0x273c3c987031dea 0x1cec3324efb8f16 0x3bec76946659096) (w 0x1e4c38185390cca 0x14e46e285850b22 0x3bec38186649e73 0x268277dc5390f26)) (q (w 0x11743eb87031dbe 0x14e41dd8af50d4a 0x20224d0ce631b46 0x300c4b54af59daa) (w 0x268478b84b30c02 0x161473186b71df6 0x3cc4162802915ea 0x14e46e282c50052))) (q (q (w 0xde40f08f391343 0x300e2bf8cf283c3 0x15fc6d241e183c2 0x3b7e2bf8dc49dab) (w 0x249277dc565107d 0x35fa79cc8310aca 0xa40f08cfd99fa 0x386c52b41e1858a)) (q (w 0x351452588611356 0x1e4c3818727058a 0x26ac5308f249357 0x38e24d5c7930e06) (w 0x26ac2c885570b0a 0x26ac2ab8f1694af 0xa452b8f310b0a 0x292c6fb49ab858a)))))))) (q (q (q (q (q (q (q (w 0x1e4c1708a579a8e 0x155c71c4a618b0a 0x173c5584d458b22 0x3c966a2851f1532) (w 0xb844d58a610b0a 0x3d5e2bf885494c3 0x87c4f7c9ef1da1 0x7bc10f8a6107ea)) (q (w 0x29860f083f307ea 0x3d8e4a985651075 0x1cfa7b8cd671da1 0x164428f89a10f7a) (w 0x21d402b49a19556 0x1c0c7c08831124a 0x14f42008d7f0f26 0x2aac4ef86651dea))) (q (q (w 0x273c3c987030a72 0x3dc44d085850f16 0x29847218223017a 0xa40f083f503de) (w 0x26ac76a4057858a 0xb14014851f1562 0x3fd42608ff2817b 0x7862c88a990b02)) (q (w 0x7843c9858514ad 0xc041818289017a 0xfd41f981ef05c2 0xfb202bc05706ea) (w 0x16446e28f391ade 0xfcc18383f5043e 0xfb61f68e18817b 0x2f428f8ed50f7a)))) (q (q (q (w 0xb1401489ef043e 0x3cc205ec3f500ae 0x3c944d0cf170aae 0x298616280291a8a) (w 0x87c1838d711c31 0xa405e853914c2 0xfcc1fa8057058a 0xc1c2cd40bd8b0a)) (q (w 0x3b4c70cc4b314c3 0x2562721c21f07ee 0x390c76f4efb9df6 0xa476a859113de) (w 0x27be05e8379058a 0x2f6a4d0c9a11a89 0x398c259896b14c2 0x14e44d088ff192a))) (q (q (w 0xb1401486b713de 0x161405e837900ae 0x87c01483ec817b 0x24452543ed87ea) (w 0xb141f688591236 0x38521f6c3f305c2 0x351c18682e11496 0x16141f982c507da)) (q (w 0xc6c2bf8f0487db 0x24f47c548ff874e 0x75473981090cf6 0x27be6bf8e771cca) (w 0x27ba371c6e31245 0x1e4c1f683790e06 0x390c6a38057017a 0x74c0488ed093df))))) (q (q (q (q (w 0x23fc0b08f571497 0x1e4c1f683790e06 0x3c0a47fc057017a 0x58441f83a70636) (w 0x19e25edc1d319da 0x19ec79084cb09be 0x1de426289230dc6 0x2bac5df810b0d8e)) (q (w 0x203c43a88f71cc6 0x21c0458831124a 0xb140148bdb0122 0xa4c2c98e6897b7) (w 0x386c74b8e7310b6 0x214c430867b10be 0x1c0c4f788ff17b6 0xde43c58a5b139e))) (q (q (w 0x15c05e879307da 0x161454c40578b0a 0xdd41f983010606 0xdd467e405780ae) (w 0xa402b81ef07ea 0x295439f4057858a 0x1cc4d18c02817b 0x16a404886d31d8e)) (q (w 0x35fc73b8d791da6 0x1ce2c282c50e7e 0x159429489c71279 0x16ac41b8d2d163a) (w 0x1cfc4488ec31cee 0xb140148073079a 0x3e02039c057075e 0x14a4601855715d2)))) (q (q (q (w 0x3b0c6bc8e651da6 0xb140148d7f1122 0x19ec6b143ed8b0a 0x39dc7328e730da7) (w 0x33f4039837907da 0x3762039c2c50052 0x7821f6c301043e 0x24aa47fc6b71f4e)) (q (w 0x303c149829d188a 0x15fc46888fd072e 0x2ac434a8eaf0c9e 0xd6c1ab82830622) (w 0xebc35b81d50212 0x351c1e68375049a 0xbac52b49c787da 0x1c0c36889c71f4e))) (q (q (w 0xdd435b88ff0f26 0xbae03983ed00ae 0x23fe28f8fb71561 0xbae03983ed05d6) (w 0x2e0434a85091f51 0x3d6452f49c786ea 0x1e4c3c6870313ee 0x27bc47f8d4493df)) (q (w 0x351c17589c70cbe 0xf3403983af07da 0x2fec03942eb80ae 0xc0410f83f891ff) (w 0x295c47f81e094af 0xbac76a807306ea 0x13fa0f0c2c50052 0x1e4c38181d50212)))))) (q (q (q (q (q (w 0xdd452b8d4703c2 0xdd452b8df700e6 0x32dc75a41e180e6 0x43443588cb11ba) (w 0x168c0ea81d31346 0x155c35282bf1bee 0x1c0c4fb8a5f13be 0x26843c9878d13de)) (q (w 0x351c0f085391356 0xebc162802905d6 0x295c02b83cd04de 0x7862c2807306ea) (w 0x15fc48b8fa71b3d 0x1642175c0730d6e 0xbac0f08aab1f4a 0x24467644ff80e6))) (q (q (w 0x26ae420892511ff 0x1e3438189f70d46 0x271c32f84ff0f26 0x323c1d782eb1556) (w 0x15c03981e107b2 0x2e9479842eb8b0a 0x258c4fb878b0b22 0x3e3a27fc6b70df6)) (q (w 0x31440b0892f0636 0x24c448b89331496 0x370c57582c2938f 0xa0c1ad8bf70212) (w 0x1a8c352860115fe 0x16443c689f706ea 0x27dc4e389ab1b8a 0xdd435b85910f1a)))) (q (q (q (w 0xc0c27f83d9191e 0x7842bf8dc500e6 0xa402b83af05d6 0x23fc6d149df858a) (w 0x13fc4ef8ed51cc6 0xebc16280290606 0x15c03983d9191e 0x7842bf8dc505d6)) (q (w 0x23fe259896a89ff 0x2e424b5ce870b21 0x20c437181690636 0xd5c18d82c293bf) (w 0x7546768109107e 0x26ac35189df0122 0x1e3438189f7138e 0x371427f896b0f26))) (q (q (w 0xebc16280290afe 0x7841ec8c8f06ea 0x1614175805700e6 0x7f4104880080af) (w 0x1f7c0fc87da83c3 0x38ec52b81e183c2 0xa4039837500ae 0x12cc7694057858a)) (q (w 0xb0e1ca892480e7 0x15a175c2191531 0x80c41840578b0e 0x80c41d44ff901e) (w 0x277e25989c7902e 0x27be49283950d49 0x292e20c80571b01 0x74c555c7811bd9))))) (q (q (q (q (w 0x72427d810295ff 0x2ba44b644fb8386 0x1c0c67b4ae98aae 0x155c47585910f26) (w 0x35225d2c8f511ce 0x14a44798c2d0bb6 0x35845598ba50a3e 0xc542bf858511ca)) (q (w 0x106402b880b109a 0x2e9652582c50052 0x16244728ab303b9 0x106402b8a4b174a) (w 0x77669687ca80af 0x245a20cc4c11fe9 0x2782525c8cf15d2 0x15c4424ab3843e))) (q (q (w 0xf4c62a4ae987ba 0x2f6e3e58a24974b 0x2fee1ee80570945 0x25aa601c8650ff1) (w 0x5842a881d112f6 0x16ec32e4c518a8e 0xe4a647c4a718ab 0x16cc4ad43938b5a)) (q (w 0x16fc28e4c959562 0x142c2e24ced86b6 0x3254346835119ef 0x135464783931d06) (w 0x315662a8354992b 0x3152628cc510a9d 0x135467eca4d0f96 0x35161ee80570d72)))) (q (q (q (w 0x7540e880911aa5 0x370e4ba8b669b47 0x16e433c84f512b5 0x37de26a8d830cb2) (w 0x10dc2dc89750a6d 0x386e1a6851d0a2e 0xde435c84d51bee 0x4ec1ee80571a8a)) (q (w 0x6ec26a854a9a8b 0xfe41f983d90352 0x354a0d4c3750606 0x7440488d4714ae) (w 0x25ac3c9870303aa 0x3414036854b0aa2 0x42464a8c511e3a 0x1ae444d8ced18aa))) (q (q (w 0xf7402b84d506ea 0xf7402b8d450352 0x88a0d4c1f90276 0xf641fa83f30602) (w 0x6a65fd81a894af 0x1c0c332896d1509 0x10943e546658f26 0x19944b544258a6e)) (q (w 0x16d455846659b8a 0xde41ab84a70a0a 0x14142da835a950b 0x2a146cb8b810d2a) (w 0x145264ac3790d72 0x33da2d9cab10b66 0xe4c32a85b30d1a 0x32546768c5506a2))))))) (q (q (q (q (q (q (w 0x371a1c9c6b906f2 0x26847fa89331b4a 0x14a458c49a19e2e 0x35e4732855702ee) (w 0x32560fc8cf31122 0x325252fca5f1265 0xf7402b8393098a 0x1ae467e8c958352)) (q (w 0x145267bc3dd00ae 0x19642dc867909ea 0x4ec67b8e1b1b06 0xf7402b83930d72) (w 0x25f44d04393992a 0x398c525497d9a8e 0x16f428e4a4b924a 0x33de27a865a992b))) (q (q (w 0x295e52b83ed1531 0x254c4968f6911b1 0x1bec1d789d50966 0x24410f81d507e2) (w 0x25f452586650602 0xf7402b888514ae 0xdd4130835b0212 0x25f66cb86948ccb)) (q (w 0x7e409d86650725 0x149c3b941a98352 0x14f42c880e10a46 0x2754517878b0e6a) (w 0x2bcc37d89630906 0x5dc2ab81f912da 0x237c0bb893281c3 0x6a65fd81a88727)))) (q (q (q (w 0x146a332c0990955 0x9845a74a4b98ea 0x2d3e213853694af 0x1ae418d8a85191d) (w 0x323e09b823a950b 0x2a1618d8a851d99 0x2a12647c12f191d 0x15c0d4831b14ae)) (q (w 0x101c4c441a987ba 0x1ae42da8eae94af 0x129c1bc83dd00ae 0x11ac5764a858352) (w 0x383c5424aed95de 0x1b4c7324a858352 0x2a160d48a8519fb 0x126a6a2c3791d5d))) (q (q (w 0x16d435c4da58c2a 0xde41ad8d459a8a 0x26226e3c3dd00ae 0x135c5894df788e2) (w 0x2564275883e9c1f 0x2374487888b127e 0x14dc21587ca9c37 0x390e28e8517086e)) (q (w 0x3ce2757c67b129d 0x33f275ac5910966 0x2a160d48a851b8e 0x292e21d8d2f1495) (w 0x371e46f829d1299 0x2ddc5f38bb91311 0x10ec6978c751316 0x9ac50b4bb99ca6))))) (q (q (q (q (w 0x6a45a54d2f9812 0x129a542ca8506ea 0xf7402b87cb1a8a 0xd526a2c37914aa) (w 0x33f2727c7cb1c9e 0x17026a2c1a91a8a 0x3abc4a84ecd8b4e 0x3b7e37184b31d5f)) (q (w 0x3f0a781c67b12a1 0x3ad43c986e30e06 0xc041f983cd1d5e 0x4242cc8d231532) (w 0x9846468eab16a2 0xdd412683dd00ae 0x6a45428d4515d2 0x13c42d94a8583f2))) (q (q (w 0xde434b86b90cee 0x13c628f83dd00ae 0x4ec2788e6b12a1 0x2ba454285290352) (w 0x13c621d851a8353 0x17fa0d4cbfb0351 0x2c73c45b3855e 0x195233bc011049e)) (q (w 0x16d42d6835b0a0a 0x2a163358edb1412 0x31442a5806d1a09 0x4244f484d518aa) (w 0x2bac4184c51826e 0x2bae4cc84b3122e 0x1e2c2c8855118a2 0x2a645d28da312c6)))) (q (q (q (w 0x1ae454284a30212 0x1092628c3dd00ae 0x16fc2dd851b1142 0x31441ab835b04c2) (w 0xf7402b86b9150a 0x16fe73b8d08884b 0x24439d8177122d 0x3092628c1d503a2)) (q (w 0x1414288868b0b96 0x39dc359865d0cbe 0x1bf43e3835f058a 0x258c3c585910aa2) (w 0x3bc2345c10918a2 0x15444f6868b07a6 0x31444b1878b0b22 0x128c084834d0b7e))) (q (q (w 0x10941ba83dd00ae 0x16e445085368b7f 0x1a2e28b851d0896 0x195c3e3c5ab0021) (w 0xd7413585bb046a 0x1a2c26c8a1906ea 0xf7402b86b906f2 0x3b4c1e9900c984b)) (q (w 0x13546128d970c2e 0xdd44b085bf0d16 0x2d44251842506f2 0x1ae457481f90276) (w 0x10960d483dd00ae 0x145c28e844b0a6d 0x1ae45428e868b7f 0x2a161ee80570946)))))) (q (q (q (q (q (w 0x2a14612c3791d0d 0xf7402b813b0946 0x109657481a9084a 0x2a1655885b51c21) (w 0x303c67a8aed0335 0x27a454285310a0a 0x295409781090d72 0x16442a88aeb1dbe)) (q (w 0x2e946d189630f16 0x42454c83dd00ae 0x2bae1bc8ede9563 0x2ba40d481f91562) (w 0x18ac2554ab1884a 0x15c2518ab095db 0x16d44be4ab187ba 0xf7402b86b919da))) (q (q (w 0x16d6558835b06ae 0x34641ab8b4b1c85 0x109409d83570b6a 0x2bac1ee80571562) (w 0x15c251842515d2 0x2a1435c45b587ba 0x25f609d8e870a3e 0x25f2542c437175d)) (q (w 0x16d4251813b184a 0x109457483dd00ae 0x17e02f80c8884b 0x16fa2dacda711a1) (w 0x23e413582351046 0x74c08480910af6 0x16443c9870303a2 0x36545cd8dcf0aa2)))) (q (q (q (w 0x1ae41628b510bda 0x1ac0b083dd00ae 0xf3c74b831b074e 0x316c60887ae92fb) (w 0x25f46e7851f0a52 0x1ae40fc813b0bda 0xe9c03583dd00ae 0x18ac1e78e970636)) (q (w 0x10941ee80570d72 0xc0472745ed8352 0x3aac09b812f1532 0xf3c50083791802) (w 0x15c5a883cf18fe 0x9f43e5497d87ba 0x28046f5835706b6 0x2ba44be4ab1879e))) (q (q (w 0x2fec2f681a9084a 0x214c5748d728353 0x11f20d4cbfb0352 0x18844c48df30922) (w 0x128c7e044258876 0xf7402b81a9110a 0x11f62518a988353 0x1fca2f6c1fd1cb5)) (q (w 0x19ec40d47f38982 0x19ec6e48eae92fb 0x6143d74aeb9b96 0xf7402b847c9697) (w 0x307c4e04b9b95d2 0x128c1484ba58252 0x2ba41ee80570352 0xa46259891c8353))))) (q (q (q (q (w 0x20ca5d7c3011c31 0x170a5fdcb0f12da 0xb3a612c2610512 0x20dc26449b7936e) (w 0x5f401b8fba8993 0x2a6241bc1e703d6 0x286441b4c558152 0x349241bce4d026a)) (q (w 0x2546324ced812a 0x2e6c10c883698cb 0x20de1ee80570352 0x2e6c41b821913b9) (w 0x4d40f548378352 0xdc50b4d199b72 0x16fc2de8cf69a4b 0x2a8c4184cf78a3a))) (q (q (w 0x38ba551c8331072 0x293467f4d458152 0x17126cac4d50326 0x31cc50b4d978ca6) (w 0x2f1a05bc065016e 0x33dc60c4da389aa 0x346418e84d918b6 0xddc1ee8057026a)) (q (w 0x2e6c10c883706f2 0x2ba45754b9b8352 0x2bae41b83791736 0x7aa67bc17d03cd) (w 0x369e09a81e7016e 0x34640f38c731dbd 0x2bac10c8ae9026a 0x15c41b83791736)))) (q (q (q (w 0x3a1241bc1a907ba 0xb144ae4aeb8afe 0x2e6e0918d2092bb 0x2c8a690c5a71e11) (w 0x18946544b238c3e 0x29861808a609953 0x3cfa4dec62d1379 0x189c3824dcb8c3e)) (q (w 0x1c163178fa28c4f 0x199a54bc6b7152d 0x175c3f14667839e 0x2b5e1088ad68fc7) (w 0x39b2676c58319d9 0x18b475c4dcf81da 0x377e3168dde9c23 0x34626f0c6b71bc1))) (q (q (w 0x167c2e64d198b0e 0x17363168c3e8b3f 0x122a61fc31f1d89 0x16ac79b448b8b42) (w 0x390e0fd8f909c33 0x3d52727c1fb1e31 0x2ab46274e6b86fa 0x37611e80dc989f)) (q (w 0x292a11ec1f509d5 0x178c06944eb8b0a 0x292e2c28bb881a7 0x85c4e4c5871391) (w 0x39b61098b1e9773 0x345a59cc3b71671 0x81c5a04d179c92 0x30f630f8c3c9683))))))))) (q (q (q (q (q (q (q (q (w 0x34740f38d0303d5 0x2ba410c847c9a07 0x11f61ee80570352 0xc6401b8c550469) (w 0x399c09a835b06ae 0x387a62ac219135e 0x4d40ec81951b5a 0xd6c1ab831918aa)) (q (w 0xdd467e4c55826a 0x15c62a837919fb 0x2ba441b81a907ba 0x20dc1ee80571a06) (w 0xd5a574c1a9026a 0x4d4574831b1d9e 0x331241bc1a9106e 0x37341594ae982e2))) (q (q (w 0x2cea62ac3cf1d2e 0x36e45e04b3b8602 0xf3c68e83f507ee 0x16fc21580149783) (w 0x2fcc0798b3b06ee 0x2f040988d2f016e 0x4d40f381eb00ca 0x2cee5a88c54816f)) (q (w 0x7ac0328bf31a49 0xfda5e0c13503ce 0x13540cf83d3061a 0x1946dc8a17178e) (w 0xdd409a81e703d6 0x1364345430d9782 0x2dc35c8b3b061a 0x22145e08377026a)))) (q (q (q (w 0x20dc23e8bc106f2 0xf7416280570352 0x173c30f87b2816f 0x11f62048654861b) (w 0x33023d9c67b1221 0x18b47294b3b879e 0x291c6ef4bf384ce 0x11b462ac2670c5a)) (q (w 0x331673b8bf29983 0x18b42364d0385ea 0x1642697c6b91a4b 0x18b471e4dad8aae) (w 0x38f2681cd0304ce 0x39e617e8dcd84ce 0x107c5b24e8588da 0x39544a84e87880a))) (q (q (w 0xe645c98c909cab 0x67a648c737139e 0x292a75ac1e716ea 0x313469184eb0506) (w 0x13542a344eb8c56 0x3ae61dd8f529497 0x2f1a762c5b90a39 0x367603280091b3a)) (q (w 0x14742de8f0f0cb5 0x136460c8c5b063a 0x7ac0328d9d142e 0xd726cec13503ce) (w 0x9ac22086911b2e 0x7ac50b8bc71796 0x2f0472681e702fa 0x228c2164bc1826a))))) (q (q (q (q (w 0x365e05b846c9147 0x3b3e1ba82f51bbd 0x367276fce211b2d 0x147c5de4bc19782) (w 0x36763818f72977b 0x1cac389800104ad 0x380a000c2310daa 0x9c4000859d0b42)) (q (w 0xe6c16982bb0652 0x614e89a90e6a 0x1bfc4ea8aa50e46 0x195a118c1770df6) (w 0x1ac473b85a90f96 0xca617a83f884e3 0x3baa2cec9d11bd9 0x168609b812f069e))) (q (q (w 0x3e0236ac1711bd9 0x2cea775c0910462 0x2cee1e783f506ea 0xe92753c3191d4d) (w 0x3a1a16ac35505aa 0xb52743c41b0812 0x2ec46e842d58f96 0x357a6e8cebf05b6)) (q (w 0x13d42df4ef1846e 0x316c18e812f0cb2 0x11e44264f0589b2 0x8243f44315862a) (w 0x3340dc80c89e13 0x232410588088373 0x3c661088c829e1f 0x3dda792c4f90cb1)))) (q (q (q (w 0xebc1d14f3180ea 0x3cde0948a168747 0x2c6a79fc23b1ce5 0x22947ac4f538142) (w 0x3d46044f558aae 0x3d4c54c4f5786ba 0x12b62568d109ee3 0x3f2412c82d717ed)) (q (w 0xaa41d6819900ca 0x60c43c4d118636 0x362442681f51056 0x19c663822a90f3) (w 0x331e0f681e7012a 0x10ce21989e30859 0xe9c14983af1305 0xc6411b4f73875a))) (q (q (w 0x1e527bbc3a9074e 0x265a7bcc18d02fe 0x202a7bec7930e9e 0x86c0aa4f7f9e12) (w 0x1cbc4264f8781fe 0x3e3e28f85168e5f 0x16fa7c8c18f1b65 0x132c08b84df0276)) (q (w 0x1b1c00287790dca 0x25b44d1802301b6 0x2c643c984c50e06 0x1b0a372c1770b22) (w 0xec401180930db6 0x12cc17882ef05da 0xf9c1f1896d1346 0x14f43c3874f0e06)))))) (q (q (q (q (q (w 0x133c32c409382ee 0xbc60978c2685df 0xe3a36dcf371005 0x1b6c7dd824b0276) (w 0x1e9c47346db9d0e 0x81c0ff881e8ef3 0x7fc429472f8e5e 0x15bc2a547a791ca)) (q (w 0x56422981549d0f 0x3cde0ff877688a7 0x3e4e39788790306 0x31a79bcf3710dd) (w 0xed43874f95809a 0x2b8e5718af29f43 0x30da053c0a7135d 0x32443a34c37863a))) (q (q (w 0x3e961078e589f47 0x155c7d3c3b70d0d 0x1b946ce87929f53 0x96416c4fb78b22) (w 0x3e460c98f909f93 0x3f2e07880f30cb9 0x3f56106820b0fb5 0x3f5e42d8ded10a5)) (q (w 0x3de27f1c1ff1b01 0x21e643c8191040e 0x3de639781871f25 0x15d23cac2070f29) (w 0x8143f44f9390e2 0x23aa191c3231056 0x33fa7f4c85903fe 0x2e641cc4feb825e)))) (q (q (q (w 0x2e663a6873d07c6 0x994057862f1999 0x3fbe1428eca84cb 0x20a27f8c2dd05be) (w 0x137451f4ff3878a 0xd6226ec0091a2a 0x18ac32985c70d22 0x2c425643599a46)) (q (w 0x19bc17744ad8c5e 0x19be1708e0c85df 0x151a348c31d1525 0x101428a4a9388d6) (w 0x4841c74d158812 0x8d411c8fbb06ba 0x6642a64ff78496 0xba44f24ff988d6))) (q (q (w 0x3b3463a49e5932e 0x33e411d8d2298eb 0x2e72638c43b18e2 0x2e762cc823b191e) (w 0x2be254dc4d71535 0x6445074a939526 0x233a507ce1f0636 0x387e42988311d72)) (q (w 0x1ce26d3cd191b4d 0x4cc5d94739876a 0x109c2698af89767 0x318e0968c629d9b) (w 0x3bc27fdc11f151d 0x34546934ef18476 0x2b941c44fff92b6 0xe2452a500b8d2e))))) (q (q (q (q (w 0x9f46fc500d849a 0x37e677485cf1e0e 0x1e423d0c7a10bc9 0x338a807c18d0322) (w 0x24242164ce38266 0x5c68350119272 0xe62809c40b0812 0x3a4081501582c2)) (q (w 0x36de6db83f481d3 0x24ca1b3c3671161 0x405e4a689251bda 0xe6a23bc48f08ed) (w 0x9dc3834a839506 0xccc15b85a30eea 0x1a8c27184cb1846 0xd428d42b787c6))) (q (q (w 0x3e0448e45a38072 0x1d1c14e89631256 0x38fa80cc3e5196a 0x23b447288f50c06) (w 0x38fe477882b11ce 0x1edc43b8ee110f5 0x406e08481370eee 0x11b280ecedd172d)) (q (w 0x32ae03e80911956 0x14f280fc67d1295 0x25b43c0902182ee 0x26c614e89b0a047) (w 0x409622e8b631c2d 0x216c3fa817716f5 0x1e2c38189cf204a 0x2dee54a8f170f26)))) (q (q (q (w 0x247448b8eff0fdd 0x43c7704eff90a6 0x407e80f88be9e2f 0x23b2812c1ff1441) (w 0x7fc473502783fe 0x83455c87f6a053 0x2b5c54c502b876e 0xd0406c872aa05b)) (q (w 0xe6413b82ed064e 0x1b4461183e312da 0x27bc3eb874f0e06 0x245c4728177076e) (w 0xc9e4298919123e 0x1cae6a481ff1ae5 0x216a814d02910a9 0x12cc4a9502fa04e))) (q (q (w 0x40ce8168876a063 0x40d64578b9713f5 0x307281bc9cf1bd9 0x3bd44e950398e62) (w 0xa74236503b88ba 0x5c41dd89d2a07b 0x3b7c6e0503f88ba 0x410e4538d48a083)) (q (w 0x24dc271860717f1 0x3d6435282771106 0xedc1998c1d1572 0x2ae4301882ea08b) (w 0x14ec821904511de 0x1e4c3a78ded08ba 0x27dc3c58a5b139e 0x522417c5910f1a))))))) (q (q (q (q (q (q (w 0x1e9c19350438966 0x3ea44264327924a 0x273c22e882f16c6 0xada822c5910f16) (w 0x40841db839b01b6 0x21fc476817712da 0x273c4fb904510b6 0x1e343a787030da2)) (q (w 0x1cac2c887930f16 0xa1476940db9b3e 0x27bc1d783f507ee 0xade2c8878d13ee) (w 0x15e428f85511d22 0x12c18080cea08b 0x7e43f7880f1da6 0x214c82281ef03fa))) (q (q (w 0x41162798575092e 0x3db64968f6d10b9 0x16346c9817b10d9 0x83409187e703ce) (w 0x411e46481ef1e1e 0x212824c67d10d1 0x239c3f8829d076e 0x1ef45cb504b9256)) (q (w 0x413e14e903aa09b 0x5dc14e8acd1969 0x245c429891d11ca 0x1f7a566c46d124a) (w 0xedc4e9808502ee 0x2d8a65ac29d08ba 0x32d442689a30f02 0xb9c80c478188ba)))) (q (q (q (w 0x23b43fa8177076e 0x412c6a3878110b6 0x3c5408789668f03 0x32d62d28e4092cf) (w 0x390621084230ae9 0x38042f58b890a75 0x273c39b845d053a 0xc0c6ec4b8994b6)) (q (w 0x2b343c0846c9c03 0x1a1c49147818c46 0x1d247ba8e16959b 0x2e5c66b50199846) (w 0x1e6c3c08edd161a 0x1d2460e47818aa2 0x1e02244c4891eea 0x40dc4a5478197c2))) (q (q (w 0x180435286870f9e 0x12241708df302ee 0x2c345cb9019140a 0x12261db85511dba) (w 0x1bea6f9cfa910c1 0x37cc5668f811eea 0xbfc6e64df3876e 0x2e5c6f9846d2033)) (q (w 0x2f841c885511dba 0x12263c08be10912 0x1e1438182c91345 0x37ce0bb90210f0e) (w 0x24c2244c61f0911 0xedc2448687187a 0x1a1419b44898aa2 0xbfc31e86010d3e))))) (q (q (q (q (w 0x11b425784b10c46 0x1e2c3e78f810b22 0x37b43c389cf0e06 0x238442688ed02ee) (w 0x122447488e711ca 0x1e045f086430aa2 0x216470b8b0c8913 0x27418e82368d0b)) (q (w 0xb6470688e986ba 0x40de094826705ba 0x1a165f082ff0d0a 0x1a14825c0290d71) (w 0x2f842448781062a 0x1a9417f8a668d0b 0x273c14e87cf08da 0x5dc22e8ded13a6))) (q (q (w 0x1e043428551204e 0xedc5f084890f4e 0x40dc51046858c3e 0x2533c2ff1606) (w 0x1cd46358001868a 0x190c533846d1ac2 0x21340bb831511da 0x1e1c368872708ba)) (q (w 0x5dc6f68783153a 0x23b45f087a7109a 0x1e04342861f0aa2 0x2f8424490290912) (w 0x165c24a8f92868b 0xc14679448996d6 0xd1624483448d0b 0x11b417e861f1b99)))) (q (q (q (w 0x20dc7424781906e 0x31ae4a08c3494cf 0x31ac33e8a67197d 0x299e30f8eb30722) (w 0xc1c17e8eff08d9 0x41345334c6b85c2 0x11521a2c489068a 0xc1c10f86411826)) (q (w 0x370222ac497092a 0x188c17f8b97145a 0x297c7c0807d08da 0xe4480b87870e06) (w 0x7fc25a87fd128a 0x218c499817711ea 0x30b2320c551124a 0x12243204a5f8bb6))) (q (q (w 0x3702320c34517c2 0xd1424483910f02 0x25145cb46418c82 0xd161a286410912) (w 0x190647283b713dd 0x22da3c0ca4d1145 0x161c33e81ef1782 0x190c1938923159a)) (q (w 0x30ca451c3b70722 0x3ea472a4a678966 0xe445e081ef0422 0x3f9a6e6ca670b0e) (w 0x37346b981ff0d0e 0x15442bc83b71146 0x37361a28da11a96 0x318c1098ce32065)))))) (q (q (q (q (q (w 0x340c2364ce38b0e 0x39564f88d03906e 0x395453383911a05 0x340e6e683450722) (w 0x352a6e6cedf1529 0x16946c14e55876e 0x340e2448d029d0b 0x3bfe55c8b890f9d)) (q (w 0xba459c835f0d79 0x1af61ca891f11ca 0xc8428d85af0cad 0x40ac0a48d190246) (w 0x1a4c1af8c1d03de 0x1f3c351865f0d2e 0x318c4a38b890e8e 0xe442c38e2108da))) (q (q (w 0x3bfc4764b398966 0x11b435e8b3911de 0x1af672a85871c42 0x14ec59cc4b10ee5) (w 0x2fe277fc747139e 0x3074611833304ee 0x117441784e51dfe 0x1a9435186050c0e)) (q (w 0x13842578b388c0b 0x1f3c4e7853b0c0f 0x181622e882f0c0a 0x181436880d90731) (w 0x7fc3c386fb12da 0x21747b681771eea 0x23bc3218883126e 0x1af41938f9b0966)))) (q (q (q (w 0x190c2a884891caa 0xc9e6818683068a 0x37b2302c0ed0f91 0x39ba089c6030226) (w 0x16b434946bd86fe 0x195a3e4c4f910e2 0x2e0434983210b5a 0x1f3c5c48f9a9673)) (q (w 0x161c38d4bf98d46 0x1edc08987908e37 0x13ec0b0817d0e36 0x2fe41d783f5070a) (w 0x15d424b8b390cbe 0x2d443e4846d19c6 0x318c1c885511c42 0x15e410985870d72))) (q (q (w 0x1f266818327068a 0x195259cc0e30df5 0x3825fcc6930b5e 0x39dc38c40e1821e) (w 0x32241c887199702 0x338e6ed885c9703 0x5dc76381130b35 0x2e0432f8ed31afe)) (q (w 0xd142a88c890912 0x44e3e48d03064e 0xc9e1c18ad51bb1 0x36823e4cbf90a29) (w 0x40c2089c3450226 0x44e0898925068a 0x228a1a2cd4d1121 0x12242a888e5110a))))) (q (q (q (q (w 0x83c5e08a669147 0x228c44280db0722 0x15e428f86430aa2 0x390427985370912) (w 0x82c45248a38226 0x1906472880f0c82 0x367c7cd9043105d 0x1a0c29a8b970c82)) (q (w 0x190c2a884891146 0x13cc2ba84290a3e 0x3dd459246418226 0x245c47288530f4e) (w 0x228e5e8885a905f 0x7aa452ce4d1a31 0x2b5609a89af0356 0x27c425988851865))) (q (q (w 0x19045c0cedf164b 0x84c7008ed29783 0x1fbc1f68ed297a3 0x203c5e882b70412) (w 0x10a45cb42b78426 0x29841f6802c97a3 0xadc5e884b31532 0xb624b85510426)) (q (w 0x22dc6008c6b2089 0x3da40e883af021e 0x1e4c3c687030da2 0x214c0fc81770b22) (w 0xade28f8551101e 0x1e4c38189a31be9 0x78423685911a8e 0x11562a884551c66)))) (q (q (q (w 0x217449b80e11181 0x11b42598817128e 0x34ba070c6431c42 0xadc22a80e10352) (w 0x39042bc851f005a 0xb629a84f30aea 0xb448b8b971b3d 0x13cc2ba84291782)) (q (w 0x2172016c6410226 0x122401640e183f2 0x36c51d8e76805b 0x147c3218551105e) (w 0x14dc01485870a0e 0xb42808b671c82 0xca20d4c11309e6 0x87473b83298702))) (q (q (w 0x115424481a888ab 0x15e429b8b670052 0x13cc0168e410a02 0x1a3432a41a98226) (w 0x2f065268b968c83 0x36e32180db105d 0x251a15bc2b7122d 0x1174580482f9eda)) (q (w 0x23040fc8f169803 0x12cc40b894710ba 0xde402b87409a07 0x14246cf83dd1a06) (w 0x14045e080db056e 0x6a429a85510a3e 0x1224089802d0b0e 0x7fc58b8b62805b)))))))) (q (q (q (q (q (q (w 0x2494442903081b7 0x117406d88630b0e 0x23d44998925129a 0x44c28f85510912) (w 0x11545b341a9805a 0x14dc82085010052 0x13cc0168e410af2 0x40c20d4c1a90226)) (q (w 0x6a4244892517a2 0x44c279802d0aea 0xdc414e8a82805b 0x203c48e83b50402) (w 0x23944918a511062 0x245c81188528227 0x1cf43c28f4e8353 0xa745eb839b098a))) (q (q (w 0x20c448e8113076a 0x44e48b88e514a2 0x2a5414d86d5203d 0x81c14d42b7939e) (w 0x169c60244559442 0x290a36ac5a5049a 0x28544f880a700d6 0x1c6c089887708da)) (q (w 0x273c3c5896a814f 0x2544d781610a7a 0x369c36d84c50456 0x299c09a85171c42) (w 0x274a089c71b18c6 0x28560b88741876a 0x369c541c2151531 0x1c6c0898a671c42)))) (q (q (q (w 0x29c6cf8c63014e 0x38846d340a798c6 0x7bc22a871b18c6 0x29e4428551014e) (w 0x10dc28d813513e1 0x4042089c91b17b2 0x4d428d84370966 0x44c2b9857114ce)) (q (w 0x29e01680a7110a 0xadc65283b514e5 0x24a089c29b1442 0x13143728df30d12) (w 0x4a443b851700a6 0x19f44078c1118b6 0x247c1da870f13e2 0x248c41888530f4e))) (q (q (w 0x246447b887511ca 0x3e8440a40938c86 0x273c6f688391296 0xf8a372c96b0f16) (w 0x20ec4a883b50d12 0x2c643c3874f0966 0x4a428b84c50a7a 0x3bd45338d490dca)) (q (w 0x22146d0872f0126 0x2f62049c0a70aa2 0x154448d81a9150a 0x228e81088a28353) (w 0x12cc0948d372021 0x228c4e7878b12d6 0x1e0426281a914ce 0x154401685730ae2))))) (q (q (q (q (w 0x1e068128a048353 0x2f6421b851b0252 0xb40d48fe9062a 0x36844428093014e) (w 0x3b247934093910a 0x1c3c40780290252 0x248c41889f1076a 0x4a45cc40a791ca)) (q (w 0x37b438787851002 0x218442d8a05076a 0x6a677a881f109a 0x40ec03e8e0707c9) (w 0xed416587470052 0x288480f82b70226 0xa2089c6b70536 0xed438788152032))) (q (q (w 0xe4441c894b0fea 0x1c0471e4a738d6e 0x11b4687874f04ce 0x37b477581090f0e) (w 0xe443218a731dc2 0x161c77a84b50d6e 0xbfc16e47018672 0x11b403e826714e7)) (q (w 0x20ac3f480570596 0x12d4089870111da 0x1adc2a880a70352 0x3e8c1f140a78b0e) (w 0x2fcc1ae835f0c9e 0x4a476482671a1e 0xed4387880f0052 0x2394491883113e2)))) (q (q (q (w 0x3312089c5871dea 0x1c0601481291d92 0x299c38086e51a91 0x3bd42a880a70226) (w 0xbfc6e540a78b0e 0x1e4c6ce85188227 0x5dc58c8591098a 0x1c042e88a408dcb)) (q (w 0x10dc3728e630052 0x246c42989f117b2 0x38da542c5870aa2 0xa7440085eb0a52) (w 0x29042c9846d0052 0x117421b85d10f56 0x218442d8a0517b2 0x21662c3855110b2))) (q (q (w 0x2f643d58b471551 0x37b43c18a9d1dba 0x5dc2a8901f08ba 0xa47758ee2962f) (w 0x17443728a4108da 0x2d1e19c8643086e 0x169c526850d0b81 0x2c5a5e0c6b70b4a)) (q (w 0x1adc2a88859168e 0x2c5e2c38d7290b3 0x1b94533870111fd 0x2f6421b8859162e) (w 0x29c54285511782 0x55a372c093005a 0x299a42cc0ff023a 0x2f6401481130e02)))))) (q (q (q (q (q (w 0x1e6c3978fe9062a 0x161c01686e50f4e 0x1a1471e41138126 0xa435b870104ce) (w 0x1c3c3f88811152a 0xe4441983b5096a 0x3c0416946859262 0x94414e80911daa)) (q (w 0x29042e3846d0052 0x17446cf46e58d6e 0x2f6454a84370dca 0x24ac42a90290d0a) (w 0x44c494891711ce 0xb42a880930b0e 0x15da089cb510127 0x2dac2cb84951142))) (q (q (w 0x314a542c02d11ff 0xa0c3e54b178842 0x1a9c59687570cae 0x10b45b58597086e) (w 0x15cc35b8cb50ae2 0xb40498113150a 0x44e2d48b6a8127 0x34aa2b8c0971e6d)) (q (w 0x1f245a3c4ef07aa 0xe4401680930cd6 0x19ac34987bd022a 0x3dfa5b5c02d0126) (w 0x18144e14c059faa 0x2fe428c4c118a1e 0x30443358b4718a7 0x35625a3c3911412)))) (q (q (q (w 0x2d1a366c9970d9a 0x19ac34987bd022a 0x24e5b5802d0126 0x27c208ac10f1335) (w 0x2e040494a6794ce 0x228c0bb8c68968f 0x9342d5827096d7 0x14642de8e3c84e3)) (q (w 0x21c4177832101da 0x1adc17e87d30aee 0x27c451c8a049703 0x2a5451cd01f0536) (w 0xe442c38b8108da 0x75c0148b7a9703 0x18dc1838c6b05fa 0x13bc2bb84950fa6))) (q (q (w 0x1adc04985511702 0x23fc5a3802d0b0e 0x35a2183ca67005a 0xbf45118e491b52) (w 0xc1c1e98b470d6e 0x288e1c8802d0126 0x3b463386a70cb1 0x171c01d813904da)) (q (w 0x1adc2e884370a32 0x29345ec80290b0e 0x2440008b6a96f7 0x407c502873502ee) (w 0x1e0c39386d1153a 0x13144f888a30f0e 0x1544511846d16f6 0x161c049802d0c86))))) (q (q (q (q (w 0x654a8307168e 0x1e0e0f78f1b03c1 0x276458348a392d6 0x273c3c588a31447) (w 0x27c4502845d16c6 0x29da54ec3d3203e 0x2a740148b639d22 0x15440008da107a6)) (q (w 0x24c1838b470b0e 0x2c2405d4001805a 0x15cc533860d1ce2 0xc1c000802d0d6e) (w 0x39e2000cb470126 0xc1e1c88d970d6e 0xc1a54ecef50731 0x3b62183c02d11fe))) (q (q (w 0x2c2638182671956 0x3b6403e8d651459 0x1e2c38189cf1fae 0x1adc3c1896b0f26) (w 0x1e0e2c38ef51fda 0x273c64881a70a7d 0x1aac71d896b0f16 0x161c77a8783075e)) (q (w 0x3b2474e41a78aa2 0x1fc23c1c12906ee 0x25ac25a87931612 0x69c48b88551c76) (w 0x161c35b85510f06 0x15c23641a79fda 0x23fc1ee81a7145b 0x2d1c0498001060e)))) (q (q (q (w 0xbf477641a7805a 0x15a183c3d3154e 0x4183846d07ba 0x2d1c04981a70d6e) (w 0x12cc4174307805a 0x2c263c589cf105f 0xb41e985ef1531 0x40d383dd145a)) (q (w 0x65a383070126 0x43358ae50e31 0x601683910126 0x2392049ccb91061) (w 0xadc3c541a78bf2 0xade22a89f10b22 0x1eac17083c30b8d 0x2f6468b84510896))) (q (q (w 0x187c14e845d0daa 0xc1e236901f13e2 0xf0e30e8cb515b5 0x11562c8878f1731) (w 0x294441881a7076a 0x4a47b845f991ca 0x22443f8fb68e33 0x1c0c4e78ed91bda)) (q (w 0x6a43c9878b0802 0x1cbc77a85911632 0x17e419c86430e32 0x6a628f82b70252) (w 0x26bc3ee86911b71 0x12d40b081710b26 0x11746f6829d0bd6 0xe33)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,73450397984372781833797691),(1,36271648783038509220282407),(2,14794586003383372562438),(5,15302197383),(8,15302197387),(10,15302197395),(12,657604719695413264),(18,91284746309640615218200616),(20,14966702233),(21,128450951049373550557331463),(22,76171292748756839090896955),(27,101167351849095),(42,100616656593046),(43,122607827943471),(46,67103500276667713489895563),(47,6493952051612128206984),(57,13825802353),(61,544755278406032920444406988938),(66,23878683284360327426474001),(73,510078447650245424863915761712),(83,2765623197962886823022710493098131315919118368),(89,589326561720673477681269047430),(91,12953509935),(92,927837191354318991),(93,71939794188743398680805580),(94,136901547188392),(105,109417121750045719400374346),(109,27808651554915339658027039),(110,299613830707999702000601530415),(112,1080950779503976473),(113,126039482375444899532595231),(116,116562393759893),(124,703177750965524787600633831443),(125,1121524412534620214),(137,73450914542749191186792642),(138,136187610749469958703415500814),(146,100616656593031),(152,1089973376687267975),(164,1080969473886650401),(177,124259780731049),(178,9150666049830000517337),(211,927847086824210465),(212,1520417432651805958467691027019553945507851260118780567611),(220,6973661979718022447240),(235,86871888756769),(238,101167083618424),(240,86871620321313),(248,10551785325185745502233),(275,737839769391406242160554893322),(280,5821333838919109726230351664373774),(281,23757471843),(282,873790146729820294),(283,873792345753075846),(284,873796743799586950),(285,124804368777350),(286,309515235402071392051897032733),(292,14905419600110310195234),(293,873791246241448070),(295,1597608),(297,71032730835103358228185226),(298,1324087980348211239),(299,1324087979945549830),(301,8781442908838773792903),(306,70729798237272470224715911),(310,819750800968704134),(312,139104530243772),(314,1121502422637977753),(328,128656685801578),(331,2170465435547780508135207559380998),(332,17780452848009533727295386665674227718),(333,136351656935452),(336,1139547611231649980),(337,10994520702001000833034),(338,2150183021712667094620374800023562),(339,10994736881380184383498),(344,102266259726474),(345,128654538793098),(346,128655344099466),(347,41210814492983770443402640988738093115),(350,25942769225122153478127861994331950864809295323162),(353,9298240005716868702286),(356,1059696320886729280101571313679),(357,3948013102772724670478),(362,564557484327566339441213956264),(363,833262149740863630),(373,1080977173219909791),(375,139104530112690),(376,102816619479187),(387,23112760260770606304976555065274476902324718231611),(389,72542633510316360774828172),(390,16712081457),(393,1004402778501988382),(394,105563720712225),(395,11289920813158069854226),(400,102266796662930),(401,105563586428961),(402,133053390676114),(403,1121515067424448672),(404,869290946692645017),(405,131953878229050),(408,1022417731935420554),(409,114859759342597481028821024),(411,517249969341432039186687935647780430217282),(414,1049438779339300894),(418,1135013219238289532),(421,1116998273120755879),(425,828762947891413043),(428,4929219810498224067997858599846038),(432,2914887322415409610766),(435,9150449851754151936057),(437,86742825904327642453377050),(441,15053106169082238591042),(457,9298140900131283918875),(458,8855491110951476633678),(464,5132053817913626334644123978662043),(465,842270998262923325),(476,129204831371294),(478,57491443542417847953778846112267059206),(480,125356607717433),(481,626470506329985819179826643138),(501,75264635255000071962632344),(502,1121502421430018193),(524,1135026962529394781),(530,8892384607901230686384),(536,179225227747334),(537,626466576730749234180510990490),(550,133606300934345),(551,7342524800849396482188),(553,455612715245090992391564951686),(554,3712052367288582072525225709535258),(557,15973810371),(560,7343049349592778218679346689310730),(566,1425454),(571,1053963823470985419),(572,86871619674145),(573,1053955576194228362),(574,134156727894211),(575,1053962173398212746),(579,284361177655804617240669902433188085618758873109618722),(580,76171292811808883946930370),(581,307042076882487431396084695084),(582,1139547605526511646),(593,1818831),(594,113813011087502),(595,1121502422369714342),(598,7637740263871517638790),(612,11275567132),(613,1522279351851835410),(616,122060086124691),(622,1089990970483851399),(627,131955221282874),(629,1117025764602822863),(632,122060287893654),(637,56825417187140972361957516),(639,927827295346475041),(673,1139547611231772854),(689,15052993575241854238749),(691,9335079443522806939842),(696,475421871420022898149662179361),(700,138553297944732),(701,1094477526070509718),(710,5866771764703841624203),(711,9298253519816232632522),(714,990912328639307915),(716,16242262243),(717,16107503728),(718,13023883251782714515482),(719,36271648728982117673140258),(720,589315680576572653881718399034),(721,122060287369351),(728,9187528012229667905686),(729,8781708649256550097035),(730,981886983817895994),(735,9150584976239540502678),(742,124806382346407),(750,1085498365570318505),(751,136905573867689),(752,1117024664621220008),(758,92368640679967),(759,869298093920854161),(761,131406874632330),(764,36225641536941598978629211897337593915),(766,1121530463943221474),(770,102266997989527),(771,4206308057702352936978),(772,594245071879327059109264850984),(773,224305204486150),(778,138554573168874),(779,1139544862251368636),(780,138554371817693),(781,138554573168844),(787,1085496716705767594),(800,9187573051525080752338),(816,1135043460169924701),(818,8781650092015765037195),(819,8227896424701978992655),(820,36272091640008663909163026),(823,1071952929722818609),(825,1117027414004564156),(826,136355885498580),(827,15302197415),(828,138555110105300),(832,213863065600054),(834,41210814505366796285144354066946072635),(835,4612231004564197179424),(837,626472622245412628301457064086),(840,133605830877331),(861,14351864145614343323654),(862,136901480038553),(863,14499438098204019736582),(864,1135035763588415581),(865,14315123789751604543522),(866,14942159955973048975366),(867,15089733908562725388294),(868,15089887040847405711394),(869,3449143),(870,4178651781483469062601989610135584),(871,3514655),(872,3547451),(873,16241721465),(874,130857253126318),(875,133606434652190),(876,9003105606938687652022),(877,74961592035267479440801926),(878,6715331001493094449206),(879,3350805),(880,10293733599277256081474),(881,136355683876942),(882,2765608223710546653168972604111805775903719455),(884,3449113),(885,3514649),(886,3547417),(888,1121521666037833867),(889,3416349),(890,981871590655615111),(891,3547421),(892,4612231004014441365536),(896,1117024663949992089),(897,3547423),(898,932341341542989959),(899,14794739135668052885538),(900,14499591248083033849922),(901,219910379552822),(902,222109402808374),(903,544986136809275417),(904,3186983),(907,3350823),(908,4036905872108873814087770760680271731166240815),(909,14496817287),(910,3350827),(911,1288059732078305294),(913,3481903),(915,3547439),(916,3350833),(917,1080969474289033249),(919,105563720744993),(920,3121473),(921,3547447),(922,94904624852840169098043423),(923,3383611),(924,264938815628572115872812056590),(925,7600896314764337471503),(927,125356675096744),(928,227808473021317092718367973402),(929,3350845),(930,80273610948675),(933,131951999713310),(935,3547457),(936,3187043),(937,2028448957264014187361744988487686),(938,14647165200672710262850),(939,133606435258566),(940,14942313105852063088706),(941,80273610948709),(942,15052993570294320398402),(944,1445724207648178236),(945,2535581007247792619714919440703520),(947,3383631),(949,3481935),(950,3514703),(953,34458075586179676921987090),(955,711649014735487006),(956,981890282352779328),(957,297135835857880420980431011864),(959,12802603372845937917984),(960,1116998272919257121),(961,1026926830194909337),(962,3514715),(964,1089951383434608754),(967,3514721),(968,1080944184179867760),(970,5756041752418271633441),(973,105563720646689),(974,1085473625283633206),(975,1099011915781652647),(976,1445714861195280458),(977,267427390867211961919565250574),(978,32342381650910976496230442),(979,927847086958428193),(981,16175087817),(982,409875946682949654),(983,1116972981198831736),(985,16644595827),(986,626466576841461225469628711106),(987,1053922586415644778),(989,297140974714950986839901093940),(990,16711983320),(991,8966144543354501931158),(992,136355885326525),(993,1139516821147689113),(994,940939013525403965817992208413),(995,16443048075),(996,9187577560621997818066),(997,15302287528),(998,11806208973589243494429),(1000,12765628834200219279389),(1001,1085498366912733360),(1002,8191228173170173534365),(1004,102815746965565),(1008,1053945679448522926),(1009,136904366088361),(1014,539798683541831705747122258066),(1017,15369109617),(1025,684627416971264024),(1026,1085496717980950733),(1030,8633918497494601515146),(1040,792357796324418850233786949664),(1041,1053958323832209555),(1042,1139547611096924190),(1047,856727051368718126063106515003),(1050,8412697185145935085724),(1051,138551418609711),(1058,1562766664964194318),(1059,133606502392010),(1068,7969714102104837218440),(1074,1085498367650832529),(1076,819735405792378934),(1078,837749804301860922),(1079,864771402066083904),(1080,133605831188693),(1081,133605831123122),(1083,927821796849270862),(1084,7084391984856363483169),(1085,981864992377716826),(1086,23879015370781403396653070),(1088,15638225118),(1090,1974494),(1092,136905372745935),(1094,124809469690066),(1095,1288061931101593622),(1096,16912810108),(1098,8191340772507713495179),(1101,122059885043847),(1103,100617260548231),(1104,139104530219221),(1105,58491062446391489680015320324435542108),(1106,8191178615430451536017),(1107,37782289566731082144284704),(1110,4612208486567603830816),(1140,40379235612568879256106859082152009866),(1151,626471110792909137843051839644),(1152,8228117154968917844127),(1171,128108406907051),(1185,15906201768),(1197,133605361385670),(1198,1080969473349263407),(1199,136353267253361),(1200,136355549659256),(1201,3383583),(1202,2629919),(1203,19647258425742143007178777),(1204,133056209273000),(1205,106394622792125097779626016),(1206,10551947470165694996502),(1207,1292568830941724704),(1208,1445688469694529562),(1209,130856380915847),(1210,133605831155925),(1211,1026940025743884441),(1212,3383599),(1213,2892063),(1214,136349643333656),(1215,8191075032089131950227),(1216,9334921799391759302809),(1217,19647258394225192691040270),(1218,130857723322563),(1219,100617260548153),(1220,1695946),(1221,74962256325244460224544966),(1222,584376615431939790232647909516),(1223,1071978770997665931),(1224,1058448728514674830),(1225,166029410197518),(1226,136349106503793),(1227,11806425149669892284448),(1228,1080983767806247005),(1229,14206428078128464511811598),(1230,8855139778499468304443),(1231,10551803340134145040398),(1232,871585959134110393705593700384),(1233,10551947470165694996494),(1234,10551947473466041819150),(1235,1080956830509563958),(1236,11142315338119512449038),(1237,5801393130689613225708247631265823),(1238,8965991420966902775942),(1239,100615985512590),(1240,37782879758955350617096239),(1241,109962371203209),(1242,122060287565974),(1243,14508844018487257410519054),(1244,37781330205429911647502367),(1245,70124486732194071539032209),(1246,127558516924591),(1247,68311392898444385069744174),(1248,136904768422041),(1249,1139547611231568050),(1250,19647258394216945615552526),(1251,1080949682677350433),(1252,87971601784974),(1253,176477790994464),(1254,1085473625417785504),(1255,3383643),(1256,2892123),(1257,27808651491857247890653210),(1258,3416379),(1259,2580767),(1260,12953526425),(1261,1134987379708313724),(1262,9298028310144627245212),(1263,1080949682677080097),(1264,1085473625686147217),(1265,1139531116141191322),(1266,34154552733070276633559054),(1267,878304192523108507),(1268,122060556427459),(1269,1414228693312036890),(1270,16980418780),(1271,940910601039015841510602686524),(1272,136353267761230),(1273,100617260753046),(1274,131955220938830),(1275,3416445),(1276,8191286701821508403339),(1277,136351924568119),(1278,14315123807345938333762),(1279,1292583126337929242),(1280,16980418748),(1281,3394597262067920928797),(1282,136351656951838),(1283,8191196629828960985235),(1284,1139547611231617208),(1285,133606032556210),(1286,103366643826827),(1287,8965959893569145757830),(1288,3394597262067920928800),(1289,7084265876919165763648),(1290,27808651491859996669722653),(1291,8191178609932020826246),(1292,14899765398),(1293,500184299868763656465291255862),(1294,932341340804694166),(1295,136355683762240),(1296,136352328237120),(1297,106115489833113),(1298,1139547611231699122),(1299,133606502391978),(1300,19647258394225192422604814),(1301,120407261962387),(1303,3416411),(1304,65288746528717261354746001),(1305,130856783569038),(1306,1139547611231748312),(1307,2744607),(1308,614088989246874372529090945071),(1309,132504440135849),(1310,121508719665298),(1311,115462613680263),(1312,127556637876399),(1313,100617059385486),(1314,1134992872366907451),(1315,15973507238),(1316,19647110820264355939139598),(1317,1094496770007457994),(1318,16309330130),(1319,14508844000472858901004302),(1320,8043708243427744768027),(1321,8781519474430888452238),(1322,16711983288),(1323,1695939),(1324,1085498366644265136),(1325,3383659),(1326,122059683381383),(1327,1121528812863414441),(1328,106114751537264),(1329,19647110820272602746191886),(1330,6494024117452704669832),(1331,136355549659318),(1332,8191070527389791625366),(1333,999886538988011673),(1334,37783211921949166198521888),(1335,7969898772231695442056),(1336,138554371817676),(1337,8892402596457726746766),(1338,19647258443769736931311642),(1339,9150454358654328242328),(1340,2028404384168011861222355525255174),(1341,102816283836477),(1342,11142315338119445266446),(1343,455615435328185125307208048783),(1344,1116976274834137143),(1345,1080977171072409753),(1346,601709891639039951626095001659),(1347,1121527164266995881),(1348,6863008486290155315225),(1349,8191345281055680061599),(1350,1418702609883824188),(1351,932333094467453063),(1352,1071985919098314891),(1353,70730351792736862400528523),(1354,136354073067610),(1355,8228076619823022727303),(1356,16107815056),(1357,999920078253678739),(1358,94906506713487256108621874),(1359,32644945066126123295170586),(1360,11585073225236054728730),(1361,7342811698354348181614135569932316),(1362,3416427),(1363,1085473625686335657),(1364,16175169737),(1365,10588913034053053702170),(1366,122060489121946),(1367,1139544860908855483),(1368,9334921798841802350742),(1369,1085473625686122641),(1370,1080959577744744497),(1371,1080943079768596527),(1372,14020088508102268911676),(1373,1080969468987310097),(1374,133605361270938),(1375,13893189774),(1376,7084252354570109820987),(1377,122059884912775),(1378,8412715218238961189014),(1379,864770300876283968),(1380,1080969473349509184),(1381,120407194755214),(1382,614080523777359162230885023776),(1383,16712016099),(1384,76171514204269013838307544),(1385,136903694680169),(1386,8191349764860675334286),(1387,999886538987937931),(1388,1094477526070542490),(1389,76473450479740094625972418),(1390,123617277192009961460531234),(1391,15772401871),(1392,1094496769940324502),(1393,39549036082083354415076899043454214166),(1394,136905573990569),(1395,122059885191318),(1396,3357703783266283421725),(1397,133605361385607),(1398,122059683840142),(1399,999919527894032538),(1400,1094498968359362743),(1401,27808651491856696322809878),(1402,1116994972370542650),(1403,1292566082363932698),(1404,70730351792736862400528588),(1405,11806479192865420607517),(1406,873798944232194186),(1407,264946977058585738679398121486),(1408,13356005721448725102666),(1409,136905372844208),(1410,8855491099955487432747),(1411,869298094524833945),(1412,874058211918713449911694254139),(1413,104576031414278396255133725),(1414,76171219038350535756120285),(1415,10551803340134145040406),(1416,68916557171886655438127242),(1417,14094557334),(1418,1558314196654440474),(1419,121510666248348),(1420,3394610785512663023642),(1421,8191070525190499868814),(1422,1099011914909311159),(1423,986376289995956366),(1424,8043492043707663343646),(1425,132506319249577),(1426,136354341699766),(1427,1585333595462172697),(1428,5903665248452677296264),(1429,1139516820946149533),(1430,130857051955366),(1431,2535566147130843000300927109513230),(1432,869297544769020057),(1433,136905372663992),(1434,136351925583930),(1435,1094477526070378631),(1436,86749393237969451354644511),(1437,1139516821147672736),(1438,1139547611231781084),(1439,1589788262728417302),(1440,562998336295469085),(1441,1950141653927059482),(1442,122060287918215),(1444,139104932995265),(1445,74961481197161656525832312),(1446,824256049930616982),(1447,1117012018358452376),(1448,1925342),(1449,1121527164267331753),(1450,1071980968544755881),(1451,1121527164267061417),(1452,14794797708854172385346),(1453,1071980970021150855),(1454,136905574195416),(1455,75264598406563314047271062),(1456,747786513489713412628992614414),(1457,614090802635653350563173867672),(1458,74961592125354319019557047),(1459,9298276039463033012434),(1460,16175161566),(1462,869297544366366874),(1463,1049444828667314345),(1464,16712081644),(1465,1949915),(1466,1076448282543308939),(1467,14497235151),(1468,1949903),(1470,96718234826095207838384153),(1471,136355548889143),(1473,136905574080728),(1474,1139516821147566234),(1475,75264524164654729448095776),(1476,8377236837509392865375709563412527),(1477,128654538793103),(1478,1094477526070411307),(1479,11678318638),(1480,1032515441575152628765896966170),(1481,134156726722611),(1482,614091708813482203124375683222),(1483,9298280541963685757149),(1484,1059731987518848873676346228762),(1485,87421308977176),(1486,70730536269173252066197638),(1487,122059884773511),(1488,3394597262067853819933),(1489,27808651527870649867649046),(1490,9187478466584238284953),(1491,60147454136610015368790030),(1492,1292568831210225696),(1493,19647258430245742634549270),(1494,1139544860908806301),(1495,106114751537231),(1496,71938244396500788295458962),(1497,999887088877969543),(1498,1445740694684819470),(1499,72542670448848202592682128),(1500,106113543643278),(1501,9335151511563212128460),(1502,122055857741907),(1503,12765709898993713274909),(1504,16309330143),(1505,869298094457725081),(1506,66498742345056558871937164),(1507,122059884716167),(1508,9335169527061367455956),(1509,122060287426695),(1510,128657491878092),(1511,1441187618913452057),(1512,9298280541963685699789),(1513,1949855),(1514,16617053865335653605904364094353457167),(1515,118761349963929),(1516,9335079443521531822237),(1517,9335174031210213818536),(1518,999887088878010395),(1519,1085498367919546567),(1520,1974431),(1521,70427898814747242860322966),(1522,614090803816402618161015972040),(1523,1089993170245845193),(1524,133606837936329),(1525,846779546028187787),(1526,8412634140800210690201),(1527,130857051807879),(1528,1058449279075721355),(1529,9150666048727602815144),(1530,138554640253129),(1531,1094477526137757862),(1532,9187577560621595115719),(1533,86446239585456102966550550),(1534,8412710713539151020189),(1535,16175030431),(1536,109412398870107956041179215),(1537,73148904489312860689547280),(1538,105563317993505),(1539,1139544862318362829),(1540,8929061901822569136274),(1541,136904097472662),(1542,1080969476101775534),(1543,1121521666105114818),(1545,1121502421899804825),(1546,76171514204273961640632536),(1547,1121502422705111193),(1548,8191178618729053544595),(1549,1121523865061171353),(1550,11806479192865622130720),(1551,8597182656225532633238),(1552,8966117539901095518355),(1553,11806479192865622065184),(1554,1071980968410489001),(1555,842273746773524627),(1556,27808540694292067355197454),(1557,8892402629997260775591),(1558,1121523865061089449),(1559,136903694672041),(1560,9335174030111171870889),(1561,136355549462640),(1562,1135043461848531112),(1563,1094498968963309715),(1564,133606435135689),(1565,136905573990601),(1566,75264524164654729448087584),(1567,9003105611335123452051),(1568,1067475172176052429),(1569,76473745663674071132086466),(1570,1071985919098724522),(1571,1094478076094898330),(1572,6715326495144419672203),(1573,14698537165),(1574,15571108047),(1575,68916963058801972490772634),(1576,5801308950768048777592174132060182),(1577,9187577560621595115670),(1578,101167352119471),(1579,1026942225639629000),(1580,15975290227836303171606),(1581,1094496769738727571),(1582,1121529913046376658),(1583,136905506963669),(1584,8966117539350199099539),(1585,1094496769738530963),(1586,8191268687422998847627),(1590,1071984268556034183),(1591,1089990971155439762),(1592,8191327260059026669702),(1593,13892804755),(1594,9150666055327558607046),(1595,9335169527061703000269),(1596,136903694557337),(1597,1794255),(1598,136905573720233),(1599,9335169527061636006076),(1600,73449401725068866288173190),(1601,8191178615430451511443),(1602,8412719703144071938204),(1603,596759038582136555363808903362),(1604,136903694753961),(1605,1080977173219975321),(1606,1135044011536949417),(1607,124806851911818),(1608,8377239354492949303023205873852442),(1609,74962367014719950161510598),(1610,1022439175298015382),(1611,999886538786586759),(1612,113261911916561),(1613,100065222729782),(1614,113261912399926),(1615,131953609793590),(1616,562998336295403549),(1617,9187307307807158632487),(1618,1116992773347090489),(1619,1058448728716075162),(1620,133606435012778),(1622,131955221250102),(1623,136353267761296),(1624,11806479192865420779552),(1625,117269494144196338226946082),(1626,8781708650906891436236),(1627,122407096840658888262115334),(1628,3357703773920434716701),(1629,11806208973589042167833),(1630,122105197422654854925770786),(1631,12215189558),(1632,101167352119342),(1633,133604555538579),(1635,5131999333136654466043490893742219),(1636,8781442908838572466311),(1637,133606435135701),(1638,71939720181062681064751242),(1639,999920078253801619),(1640,1071984269831037097),(1641,193528878268448),(1642,3394610785512663367712),(1643,9298276039464039817444),(1644,869291496448450713),(1645,8670974137220986110090),(1646,1094478076094660755),(1647,7637771781922016583734),(1648,601707171482019217629267410998),(1649,8855491084563197567006),(1650,869295894964723857),(1651,96768768688297),(1652,103366643761299),(1653,869296445123141686),(1654,986376289995858059),(1655,132506990420143),(1656,999912930018713742),(1657,14631108698),(1658,626466576841461225469494444186),(1659,8191075032089131925643),(1660,8191327255111224582282),(1661,67102541172092063523791002),(1662,1117025761448370359),(1663,1094500068474699926),(1664,19647258443765338347929626),(1666,873796744135131270),(1667,8966135548799832473746),(1668,133605831172274),(1669,16616688737389691836617105506075492358),(1670,8966135553747634798738),(1671,101167352111254),(1672,601707774764319385980985639051),(1673,8781668101465398689926),(1674,14899937475),(1675,8892402621749917139120),(1676,824246703410528401),(1677,32644945066125572801159182),(1678,102815075917971),(1679,119310904795302),(1680,133606300934298),(1681,15168299174),(1682,1957934),(1683,1026937276964856002),(1684,1017927327454445702),(1685,9335151499467107565724),(1686,15369437304),(1687,1818670),(1688,14899863694),(1689,130857454657702),(1690,130857051480199),(1692,8781713130864199467066),(1693,1121528814340161702),(1694,8191075032089131860107),(1695,9335174031210079281335),(1696,113262583488576),(1697,131951059927119),(1698,13892837515),(1699,927828394320977935),(1700,131954280882240),(1701,131955221332032),(1702,106114214731921),(1703,113260301787166),(1704,15369617521),(1705,7600896314770914394139),(1706,8855274911783164182555),(1707,1585335794216992797),(1709,160949132097932079029763121166),(1710,131955221053470),(1711,9298240007917839073450),(1712,7600923336362504347663),(1713,16241721458),(1715,16107503695),(1716,1071982067452338344),(1717,1080944184179867727),(1718,1080977170065604742),(1719,16108003407),(1720,16108003534),(1721,131951999180830),(1722,102264245706810),(1723,113262181089338),(1724,12483625018),(1725,113262180835386),(1726,71938244450550581296488618),(1727,11275583518),(1728,12886278208),(1729,1135043461848514738),(1730,1085464278964977830),(1731,113262583742528),(1732,7084391984856363483200),(1733,105562780868672),(1734,1094505567106941094),(1735,1094505567107219622),(1736,1071958427885191337),(1737,999886538719502471),(1738,1094495116645810315),(1739,12953510062),(1740,133054732320785),(1741,102264245985338),(1743,131956025802831),(1744,131956026753114),(1745,1094496769939726471),(1746,76171182126840291433988236),(1747,67102135280657203656278150),(1749,999887088878067859),(1750,1585335794418778144),(1751,131951059656720),(1752,70730351788228314701971594),(1753,8191178614879823151238),(1754,100617260753031),(1755,9187505475537887035527),(1756,824246152782291087),(1757,986391685037899935),(1758,129208187142310),(1759,4503205015900996322278172613755014),(1760,138555109589116),(1761,9298276039463033053394),(1762,138553096110173),(1763,9298212957725321977899),(1764,133050571571313),(1765,16174882992),(1766,1117014768009879642),(1767,103366643605651),(1768,601710798259509583418131366027),(1769,113259898404881),(1770,55617118610871343442477204),(1771,131955220938768),(1772,1121502421899878560),(1774,67103352927907749632868498),(1775,873799495061995695),(1776,67404772608979124358602918),(1777,71939720181063231424766118),(1778,8781704123665549222057),(1779,1085464827579736094),(1780,65289410570967669760229521),(1781,1139516821147680944),(1782,12765628834750780792858),(1783,136905372827824),(1784,7490215850328657715346),(1786,86871082917918),(1787,14698537099),(1788,9187564047074604794030),(1789,8191345281055680061597),(1790,1121530463204679849),(1791,133053122068510),(1792,1121528811319795872),(1793,13355929156955920621615),(1794,1135026963468754974),(1796,1026941125657837718),(1797,131951596527640),(1798,1071953480082833547),(1799,120410416005267),(1800,124806986326186),(1801,15772401839),(1802,1085473624947933214),(1803,1085495615516033054),(1804,76473598089726430331551910),(1805,623996740063539188493866762271),(1806,1071984816164249742),(1807,777488611213829415970521333810),(1808,1818799),(1809,869294795520090166),(1810,7600878300365559554063),(1811,716156463526002742),(1812,9335115471768258035868),(1813,9334975844786243772557),(1814,106115288473654),(1815,1695886),(1816,1071970524056510606),(1817,16175055023),(1818,37783211921949165929889821),(1820,138552290705532),(1821,86871888822305),(1822,8781704123664945242278),(1823,5111761502069282085085689812615227),(1824,138553297944777),(1825,2398346971400487747601),(1826,1071985919300157646),(1827,869296445190422574),(1828,132507124932784),(1829,8781474434036232470663),(1831,2398328957001978265617),(1832,864776894657339417),(1833,9150666055327558205606),(1835,15973703839),(1836,8191178615430451511449),(1837,11275468816),(1838,8781713157805590397102),(1839,101167352135855),(1840,589328374629683967617544568966),(1842,16644374648),(1843,13087727775),(1844,13355924648408021327914),(1845,1139547607406141609),(1846,986394431937814670),(1848,139104396075184),(1849,9298276039463032807607),(1850,1094477526137757865),(1851,1859752),(1853,125355601223814),(1854,138554908754131),(1855,869298094524981417),(1856,1121502422705234089),(1857,134156727894235),(1858,1135043461848539314),(1859,9335052420824926757018),(1860,1012654900665982928595003260938),(1861,8191345281055143190685),(1862,101167352111263),(1863,1085463728873414798),(1864,1080977173219909789),(1865,129758144315562),(1866,1026926829926490257),(1867,1094478076094898346),(1868,896317493198766215),(1869,1094477526137757831),(1871,1026921882392518791),(1872,1139547061408858300),(1873,127555094233223),(1874,5829869268256850755614),(1875,102816686727315),(1876,125356607955111),(1877,125356675096726),(1878,136905372721303),(1879,136355684155504),(1880,132507124498601),(1881,132507124637865),(1882,4848045606543512018621520267100306),(1883,133601266843678),(1884,11585118260681968443421),(1885,1121530463204958401),(1886,136904432885943),(1887,133605361016971),(1888,16107815080),(1889,11275534360),(1890,1076485120411189398),(1892,824254950418882710),(1893,15302221992),(1894,73450877617735296687448270),(1895,873804442864312489),(1896,14966014030),(1897,13825802318),(1899,981870484633411611),(1900,86446239585456102966550542),(1901,1139547611231748280),(1902,16175186149),(1903,14899749047),(1906,1139516821147631786),(1907,1139544861982597307),(1908,9187564040474582171816),(1909,2312459641490674747247342876098591),(1911,8633913996085943459883),(1912,623994324130717167960246534278),(1913,85772108693537),(1914,711654509138894875),(1915,6862891406993494630427),(1916,225322920576877649162462814222),(1917,1135043456009175133),(1918,136351925035066),(1920,166582186344480),(1921,136355548913776),(1922,9150679557327461482643),(1923,132506722255014),(1924,864770297587572761),(1925,12322780866295170981919),(1926,869298093987979409),(1927,864793393237540897),(1928,8191075032088930541703),(1929,11806425149670160719904),(1930,11806208974138932191257),(1932,67102135213101559642742929),(1934,138555110088899),(1935,1121509569329307726),(1936,1099011913835569335),(1937,999917878626377875),(1938,1094496219781808306),(1939,14966653006),(1940,1950094376806318105),(1941,14942425704639981224002),(1942,1441218405574606873),(1943,15053106169082238533698),(1944,66497856761726133561598091),(1945,837770698042949747),(1946,136349106462736),(1947,7084261373319203307553),(1948,1135020366264770638),(1949,8966117539901095764115),(1950,66498483964537087903039633),(1951,623996742166607659126263726214),(1952,117570471175457090184601610),(1953,130854971424942),(1954,136351656837136),(1955,264946977058585738679398146062),(1956,2170445636063934371261629612638225),(1957,6491118844266153468700924303376398),(1958,10588723865274101784601),(1959,1558295504352665629),(1960,1139547611097555120),(1961,8191142586083274047633),(1962,4612208486017848016928),(1963,8929174493463661822102),(1964,1711436585662898236),(1965,136905372819661),(1966,76473450488747293545136322),(1967,1360184397399375886),(1968,1121530462869135529),(1969,1135039057962598493),(1970,133056477839526),(1971,1292559484488859662),(1973,97025262704693799339647007),(1975,297140067504077441804152619062),(1977,463043377573595008880301309966),(1979,58639839069354975732777094),(1980,7084391984306607669281),(1981,66196547657538609962229900),(1982,13023910258534722691104),(1984,86441553765684210439553055),(1985,1032515441575152628214060523546),(1986,8929061902373466005673),(1987,55616380669045303061651592),(1988,136905372704973),(1989,125356607864982),(1990,9298023807094353002650),(1991,122059884773465),(1992,8191340757661420576902),(1994,7416311777693990502540),(1995,133057014022223),(1996,7600761188634916823101),(1997,131957099675727),(1998,131957100494954),(1999,1121528814339743889),(2002,8191178614880561479833),(2003,4612231004564197171232),(2005,133054732566642),(2006,1121527162387898534),(2007,1002758937318736161087940681743),(2008,8080601732130087682126),(2009,995398333932773533),(2010,136905573728425),(2012,1085498367650635921),(2013,7158165463545855164550),(2014,138552290541681),(2015,138554572914812),(2016,131955221004312),(2017,10551893420373096783894),(2018,8781474434036165386382),(2019,53198639728292136364368008),(2020,8781474434586324058281),(2021,133605830647955),(2022,9150639005139001606187),(2023,136903023337550),(2024,1445717610041507888),(2025,1085492866535792785),(2026,83572547919905),(2027,856725236946700783730016108570),(2028,23878388113937700028153887),(2029,6510814431904284138174343830298638),(2030,195614173281016867888986054670),(2031,4612231004564196950045),(2032,2292159898610594674271114376593414),(2033,105564390826015),(2034,1139547605526241310),(2036,125906967576609),(2037,8966144560946687983763),(2038,139103590629532),(2039,125356742156459),(2040,8781677101517358022798),(2041,6862891425685662310458),(2042,1135026962529230864),(2043,614076899472173896322188918918),(2044,8191345281055344517259),(2045,932333094467477639),(2046,86444025922135057408147470),(2047,73450656256805862215680204),(2048,11843057419692470886414),(2049,9298239962829606625341),(2050,8855419025868774957083),(2051,5050711218144006535416564798439453),(2052,125356876300442),(2053,9187577545776577298584),(2054,1121522214183026840),(2055,8855279415932480438384),(2056,1080980472493310064),(2057,133603750527158),(2058,1414215499172503602),(2059,856730678146176996341057290266),(2061,318540521079513052924019266901805288087584),(2062,9298280541963954241757),(2063,136355146809450),(2064,12765561280206010277919),(2068,981890282486972449),(2070,8855437067758230282379),(2071,1053947876525031457),(2074,623994626214566608676563894330),(2076,14056981969858187427872),(2078,95664692748331),(2079,309517351981630540618521722909),(2081,1080969473886380065),(2083,67102467376093176065900577),(2084,819735405792379001),(2085,15973335193),(2086,9298280541963685699800),(2087,3205006987011381251101328037863471)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577122 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20e44a382e91971 0x296c38c47dd91da 0x1c662c8878b139e 0x274c43fc99d11dd) (w 0x7bc72c81610966 0x1c6614e845d0e32 0x1cbc77a859d0b21 0x6a423687dd0e32)) (q (w 0x154415b81290bf2 0x2c5c29b88850a3e 0xb447f800109e6 0x22e40948d0e8353) (w 0x1d3c1f1835f06ca 0x1644174879308da 0x24b410383b51742 0x6a449888e71066))) (q (q (w 0x147c2a88b170a6e 0x6a6442800109e6 0x29042c88f7d08d9 0x247c407820b06e2) (w 0x2a6215bc8e51246 0x167656a83659b72 0x167423c8b090b21 0x3c1415b8d490aa2)) (q (w 0x14dc228844b14ce 0x1676279851f0aa2 0x7bc7f48b7515f9 0x33541908c750b8a) (w 0x141426c850308ba 0x293449a8657098a 0x16942d585a71236 0xe442a8859d12ee)))) (q (q (q (w 0x15cc44280010a3e 0x14da281c02d0352 0x25da2cec4f31872 0x4281859d0226) (w 0x368401681a90ae6 0x23fc0534113910a 0x44c2c3872f005a 0x239c5428684814f)) (q (w 0x44c2a880a7122e 0x6a6520846c814f 0x39da281cca507cd 0x1a9c32a85c704fa) (w 0xada2cecd170c6e 0x1adc2ce8a67105e 0x16443c589cf08a2 0x15cc4bb851f062a))) (q (q (w 0x140452680a717b2 0x408985070b0e 0x2f6461c8551005a 0x1404526802d014e) (w 0x23fa053c0010226 0x2f62089cadb0ae6 0xbf468b42b79872 0x29c44286b70052)) (q (w 0x42798b170a6e 0x13647628fca8b3b 0x48c35c8eb503ce 0x38842368a39042e) (w 0x299a2fccedf0722 0x16742fc80290f06 0x2c5c2bb85370852 0x1676053800109e6))))) (q (q (q (q (w 0x47198edf060d 0x17e6053802d0b3a 0xbf42368057060d 0xf742fc86b714b2) (w 0x29c1e98a0117b2 0xc1e000859d005a 0x299c76f80570351 0x2f64228844b060e)) (q (w 0x42ce83d31402 0x6a601680a707ba 0x9c415b4307950a 0xb40d4830707a6) (w 0x29a0d4c0a70002 0x2a52138c1a91b9a 0x14dc13880290f06 0x24a405384f3162e))) (q (q (w 0x2a52138c1a90002 0x161c42a81f90dca 0x114422588111b9a 0x9c42b98bd912ee) (w 0x245c05385511256 0x6a401680011252 0x29c0898d9e814f 0xb40d48929122e)) (q (w 0x3e242bb40a78002 0x44e00080a709e6 0x1b445c48a510735 0x6a614e87930f16) (w 0x69e2c89043034d 0x14f2138c1a90fb9 0x1b4477a8a9d1726 0xade3c589cf0f26)))) (q (q (q (w 0x44c0d382711a5d 0x34ac1d785350a3e 0x4053866b09e6 0x69a138c551005a) (w 0x9c42c382b716e2 0x15dc24a85350a3e 0x19ac2798d2b075e 0x15440168001014e)) (q (w 0x13fc0d48590834f 0x5c46484271923a 0x6a63c581a91072 0x6a413889df0b21) (w 0x19547b087ca8353 0x11b471085011386 0x15440d38b490352 0x15dc21485350a3e))) (q (q (w 0x19ac2798d2b075e 0x69e00080a7005a 0xba40d4cddf08d9 0xd8c45c8113125a) (w 0x1e4c3a78bcf06be 0x239c508859105c2 0x34ac1d7851f0aa2 0x80c016866b09e6)) (q (w 0x69c29a88111066 0x367a089c001014e 0x69c48b81131692 0x1e1a089c02d014e) (w 0xf4c29d88eb1e52 0x13141af845d075e 0x295449a88131402 0x2f64494891b149a)))))) (q (q (q (q (q (w 0x14d401685510226 0x44e00080a70a62 0x69e174820b1421 0x44a138c3011bb1) (w 0x69c47542b7950a 0x18a41d783d308da 0x32d44098a012022 0xadc2b98bd90786)) (q (w 0x29c29a85310226 0xb4000851f09e6 0x107c2bb40018aa2 0x107c2ba402d883a) (w 0x147c06d40a7883a 0x238c79b901b0a32 0x4c2028409001a 0x11747338851002e))) (q (q (w 0x44e47c88fd120a 0x2f0c2368cef1145 0x273c089878b016e 0x1adc2fb89051bda) (w 0x1a9c355866b16ca 0x21440bb802d014e 0x23e480986551cce 0x101420f840711fa)) (q (w 0x4205841b0812 0x3d22000c5510722 0x20a442587e702d2 0x227a016c8cf11ae) (w 0x44e68e8da7026a 0x26da0d3cf991249 0x2c2c43142b78526 0xc1e4928841129a)))) (q (q (q (w 0x214a1e1c16903e1 0x216a27fc831177e 0x13fc22e8839177e 0x283c50b44ff8a76) (w 0x1cc4789459d826a 0x21748028b2e8bf3 0xe5434f4685928e 0x230465181148dcb)) (q (w 0x38ca08ac81710ba 0x2f442ba47198b0e 0x1cc672084f30a6e 0x35dc3eec7cb1f65) (w 0x187c76e8b0d0ba6 0x20be7918ddc9027 0x377a419c61f1d61 0x20cc3ee8b35071e))) (q (q (w 0x204c10d82ff1c92 0x2fac64047dd8c3e 0x15e400087dc9027 0x110451d800a8fbb) (w 0x41343ee48399026 0x1f4c538863c8fbb 0x49c5e543098612 0x2c342e983089083)) (q (w 0x32da184c61f1dba 0x31440e98cbd021a 0x1e4c3a7870307ce 0x2bd41b883bf0b22) (w 0x1cec40488dd0d0e 0x234c46588c91096 0x24470b43bf90d6 0x1d1c4bc82cf13e2))))) (q (q (q (q (w 0x7bc1708503161a 0x10b42778f248a07 0xeac14985030fa6 0x3f4c41987ca8a07) (w 0x187c36a8a210a06 0x86c23681ab0376 0xc2410d83bf188e 0x6ec0f780010aa2)) (q (w 0x15e48268e410356 0xc263ee8be108da 0x2a52281c3331965 0x413418488d1188e) (w 0x15e40d581bb0002 0x441c8d768613 0x86c21481ab0376 0x15e427985750e62))) (q (q (w 0xb9c7a246d58612 0x3c041d48293059e 0x15446bb8c471b0e 0x351c2368b970a3e) (w 0x1cc410d86d508da 0xc2427985750852 0x6ac0dd81ef0002 0x3702184cbe10af2)) (q (w 0x251446f8c47172e 0x40dd81ab0612 0x168447443098af2 0x377c6c282dd1c1a) (w 0x168617f861f04ce 0x235425a87e7206a 0xe9a36ac001119e 0xaa470847dd8f96)))) (q (q (q (w 0x2fdc0978e731e7e 0xc6c1338db506ba 0x407436a8caf1073 0x9a4664486b8c3e) (w 0x60c11b8bb0913f 0x136432c48a3830e 0x339c706839f046e 0x1a1c6c048d384ba)) (q (w 0x1f0446988911cca 0x228c40983af0aa2 0xbfc44f86191bde 0x15e436a861f10d6) (w 0x234c7f48d6890d7 0x204c30c8def0f82 0x1e6c17f889f1146 0x187c36a871910d6))) (q (q (w 0x58415b46198af2 0xb9c1d78f731d2e 0x351c42987ef159a 0x2aac3fa42b78636) (w 0x1fea36ac4b503a6 0x3dcc1d782e70d0e 0x37d436a8161188e 0x38e418d8d47056e)) (q (w 0x2f842368caf1b0e 0x42a88d77203a 0x2cd215bc6190c3e 0x35e238cc587114a) (w 0xa4442486b860a 0x154438c83bf1147 0x186423682b70612 0x2e5c000857911be))))))) (q (q (q (q (q (q (w 0x20321dfc00111aa 0x1d41594719935a 0x23a482584fa91d3 0x1a1c1d78cdd0752) (w 0x24480f8aff02c2 0x1642474c55108da 0x28bc3c5853b0c0e 0x2e9a303c6fb12c6)) (q (w 0x23f628b851b098a 0xb443a789f70a05 0x164478087930f1a 0x206c01488fd0a3e) (w 0x1c7c08483471e82 0x24fc46286071f86 0x5cc474888b121e 0x407c22e8aff02ea))) (q (q (w 0x190c4f88a050122 0xadc5f0846d0c3e 0x15e430c83bf0612 0x1dca281ca210aa2) (w 0x140c6e04607895e 0x9ac09b857a8a07 0x1ac0c1823691d3 0x31249ace97188e)) (q (w 0x2e2c73a83050516 0x6d40e083ad1d96 0xc6c74288e9126a 0x186418485790a06) (w 0x1cc2062c3bf056e 0x31415bd04d0a6a 0x24d41d78686818b 0x23444988a9511d2)))) (q (q (q (w 0x24a449988e7172e 0x15e40008551018a 0x212c0149046818b 0xefe46481ff1e1e) (w 0x140e0628be10f01 0xa143cd828b14c9 0xeb47658a0f1cea 0x3a1449a81b5101a)) (q (w 0xefc281831b11d2 0x15e430c80c50612 0x29aa062c2b70002 0x14145af43098b0e) (w 0x140e0bf8308877f 0x3acc4428bc11869 0x31615b80c50c3e 0xade689803b1659))) (q (q (w 0x23a458e87c11269 0x1cc60c1823a8c33 0x2a623c0cbeb1026 0x3a8c2f08e1d013a) (w 0x24a6316878104d2 0x32bc17b889f11a5 0x18b449487c1186a 0x139c7108bc11072)) (q (w 0x21c45f28b669073 0x18b47108bc11072 0x234e0628a669073 0x1e6c6a389831b0d) (w 0xa4c532846d12ba 0x39dc0898c0d0516 0x6ec5ce8bf715b2 0x16e42dd83af036a))))) (q (q (q (q (w 0xc6c47486b9126a 0x139c720883911a6 0x44e0008579018a 0x3c84130850f0af5) (w 0x24d43e08c351073 0x16940898a6711d2 0x42bc80c509ce 0x44c30c8a668227)) (q (w 0x3142bc800109ce 0x186622e8f9a8227 0x234e1c3804b02bd 0x11041348acf0b8d) (w 0x3dc11d49298c5a 0x193c6c885130552 0x175c572869b0b8e 0x6d40df8e7704ba))) (q (q (w 0x1e0631689290f02 0x249448e83950bcd 0x24a63d28f9a8bcf 0x1e063c0864d1705) (w 0x3eb236ac6d51be9 0x39dc4a2c62d04ba 0x139c71087810a0e 0x110413485c88f03)) (q (w 0x8dc1d2499d8c5a 0x204c4e9c9ad0306 0x18b4543481397d6 0x204c0da900913bf) (w 0x21c42ba8429133a 0x31400084e70f02 0x2df23c0c5790226 0x22dc407820b1396)))) (q (q (q (w 0x20524e5c8e5123e 0x23b445f894716fa 0x1d3c52d8a2d9cd2 0x7bc2c887930f16) (w 0x61c1d484fb0526 0x28ee28f85930476 0x29ae51d818319b9 0x1282398c1870e61)) (q (w 0x29ac4e546198c32 0x147c2a8893508da 0x169460784970a6a 0x1e6c6a386d494d7) (w 0x15440b081ab018e 0x216c600885c8dab 0x1c0c52d8fc310c6 0x7bc2c887930f16))) (q (q (w 0x11b44e586d509f6 0x14740848133005e 0x2422088e9178e 0x14d4607849714d6) (w 0x139c2d2888d0a3e 0x15e408987810b26 0x1b562a88001018a 0xcda446c731074d)) (q (w 0x2df4293874913ee 0x22dc40789cb0f4e 0x24944728395123e 0x3ff2535c91911ee) (w 0x1e1c3cd8d470e06 0x5840d5853d018e 0x29ac1d38a858aa2 0x2f2c2d18127005e)))))) (q (q (q (q (q (w 0x11b434185510e36 0x1e2c18a8590950f 0x5840bf853d139e 0xeac1498928953b) (w 0x147c29a89cb153a 0x2234474846d150e 0x194c2ba8481092e 0x190c36a84c509de)) (q (w 0x44c3c0859309ce 0x154400080c50af2 0x28ec28f89ca8757 0x194c327806118a6) (w 0xe9c1d4823b0272 0x1b5649a873119ba 0x1a0c48f84b914d5 0x351c4db8df4911b))) (q (q (w 0x584149895d0f36 0x20341d28497018e 0x13e432785751f66 0x171c2eb83890d2e) (w 0x146401780350076 0x223422080070d6e 0x11b400084e711d2 0x154432185870052)) (q (w 0x24a432987e09253 0x3e6a494c00109ce 0xa4c51649b79bda 0x296c4db81610752) (w 0x1e4c3c5874f139e 0x147c4e583150b22 0x11b436a88e91252 0x139c1d585870052)))) (q (q (q (w 0x15e408987810b26 0xeae2a88001018a 0x82c0f38ad71735 0x1d3c54c8f130f4e) (w 0x247c44e89ef0fae 0xf846a446d591ca 0xd7c30c876f0e9e 0x193c28a8699085e)) (q (w 0x2b5c1d6895d0ca6 0x7a411d807d1716 0x2032494c46d18c6 0x28b66ee882f001e) (w 0x23b44ae8d471305 0xa4c03387a50616 0x1364329823b075a 0x42738a2d098a))) (q (q (w 0x15442c9831508da 0x351c7b98d869307 0x12c4ae879b145b 0xe1c34c815f0c9e) (w 0x175c23689291306 0x154400084e70daa 0x3af413083549253 0x257451649838636)) (q (w 0x20341d68a65062a 0x1a6c3278c0d0516 0x24a42c3802915ca 0x139c4c1846d0bae) (w 0x40b411d49298002 0x253251dcd1d145b 0xa4c32f8e69115a 0x1e2c52d83ad0cb2))))) (q (q (q (q (w 0x10bc30c4a658b22 0x4e4038851d00fa 0x299418f89ad073e 0x16443c58767075e) (w 0x23b47898946950f 0x2a1c2628cd508ba 0xc542c887930e9e 0x28ee1d785931476)) (q (w 0x2a1e47a8f1312a5 0x171c327827f0d29 0x1404283831514ca 0x272c51d86b70b0e) (w 0x11dc494851f0a6a 0x6fc0e081b5075e 0x260c23685d70376 0x164c27383ab1cee))) (q (q (w 0x154400080c50af2 0x361a494c7810226 0x1e6c6a38df5138a 0xc2c0f4810912ba) (w 0x20343298bc70a3a 0x98c2e386b70daa 0x11b449480070882 0x7040dd8e770bae)) (q (w 0x139c1d583af036a 0x44c06280010aa2 0x2a621d5c7810af2 0x5fc67d89298422) (w 0x61c0c188769477 0x1f3c32f86e494cb 0x3c7c52d85d70d32 0xea414985e71d96)))) (q (q (q (w 0x17e455c46e5924a 0x3b2c1378adc8bf3 0xea437282330f32 0x21d448c864314ca) (w 0x1e9c2fc8841124a 0x1a0c3218a3b14d6 0x247c48e88e5124a 0x23a449a46e5913a)) (q (w 0x1b52372c6e5113b 0x1b941d781b50376 0x61c4e946e58aa2 0x29ae328900a93a7) (w 0x3b2c63c8a9d9bba 0x274c66e83a70752 0x2aae2738a3b0852 0xbc5428a6b074d))) (q (q (w 0x2f2c2d184c5024e 0x11b4555871b168a 0x120427386e5092e 0xbe273889d0852) (w 0x2e2c1d6902d1359 0xc2c6d7489d83d2 0x2161498067010a 0x1c454e88d30171)) (q (w 0x212469c00f075a 0x19c1858ac90f36 0x11b438c801111a6 0x1c62042c3af113a) (w 0x1712042c0850de2 0x11040058cf90bae 0x6fc0dd8085000e 0x10a4372802f036a)))))))) (q (q (q (q (q (q (q (w 0xbe27384970902 0x2032042c9d30e31 0x14642628651150a 0x2234805803b0062) (w 0x11044748d350b92 0x11b42a884e70c86 0x1c640da80848063 0xa43f180110062)) (q (w 0x10a401786b70b0e 0x3f0a017c4e7092e 0x217440b8031821e 0x1c0c25981bf9182) (w 0x1b962c8830b8f26 0x274c00784fb03de 0x147c23689cb010a 0x1bc651d8535126a))) (q (q (w 0xc542c889d1136d 0x147c4e5816102fe 0xa4c03e8c28911b 0x4cc1d4895d03da) (w 0x7bc37281ef0422 0x11b44e5888d09f6 0x1544378800911d2 0x1b9629a851f092e)) (q (w 0x140428386410b81 0x1a8c71c46418d6e 0x944168872113ee 0x25742eb865f0b8a) (w 0x141456b80110caa 0x79c38c807d0a16 0x1bc6236864103d2 0x6fc7898ab911d9)))) (q (q (q (w 0x1d3c38189f7150e 0xc542c887930f1a 0x14d428f846d0de2 0x2bc236ac6410daa) (w 0x17121dfc31b077e 0x110400585d704c6 0x6d40dd83bf0daa 0xbc32086e5075e)) (q (w 0x21c42ba842909ce 0x154408987810756 0x31423b85790002 0x2dba017c0c51b42) (w 0x9a42e385e105ea 0x139c1e688130882 0x20dc59a41138c5a 0x24d453341b588da))) (q (q (w 0x390408981b5079a 0x15e40178001018a 0x6d44748a668757 0x15e472081130002) (w 0xeac00080c5005e 0x1f740d58db68227 0x388474088131782 0x3a4427d41b5879a)) (q (w 0x2141d48cdd00c2 0x18613a83cd13a6 0x246c4fa821f1b6d 0x7847fe4085879a) (w 0x1e1c3818baf1a8e 0xacc1d443ab936e 0x3a441fb83ab02c2 0x15440308007010a))))) (q (q (q (q (w 0x1862368275079a 0x184042c5870fa9 0x44c6d084e7036a 0x3142bc8001005e) (w 0xb841d78d7c805f 0x13e4790406187c6 0x122401740c589de 0x44e27c900a805f)) (q (w 0xb2a0dac2ad191d 0xeae467884b0e76 0x1e4c1d783631e51 0x14d42c88d2b1012) (w 0x81c2a8851f09e6 0x2d7419543bf9052 0x19ac46488af077e 0x11de6078c3a877f))) (q (q (w 0x19ac1df857317b2 0x233c46a802f166a 0x459a43bf8002 0xbc5a4832a8913) (w 0xefc2448001119e 0x233c5f4832a877f 0xbc00088d517b2 0x20ac7a388ec8913)) (q (w 0x26b4177857689f7 0xbfc44f82a90fa6 0x1f43fd85759d1e 0x281445582cb096a) (w 0x407c51c829b0cfa 0xefc0178be10c3e 0x38344d6457993e2 0x299c2bc8a948bc3)))) (q (q (q (w 0x1f942ba88928af3 0xb2c25a807d0122 0x209c30f8be11092 0x22dc45f8c9f1172) (w 0x15d61df802f0af2 0x15d42bcc8ff005d 0x1b560918b1a8c83 0x20ea030c06107cd)) (q (w 0x221464f46e5840e 0x7fc43046f1916e 0x1f4e0ff88488f03 0x9a475185d90015) (w 0x9a61e88a011026 0x1c7c3eec7030f51 0x117440d809101a6 0x2a5480f867d140a))) (q (q (w 0x25aa446c5870f56 0xc2e2c3888d0616 0x1eac3c58a5b01a5 0x117429488c10b22) (w 0x231445f88070966 0xa44f8830b1172 0x2f641e8826908da 0x190459283d11402)) (q (w 0x34e2a8802f077e 0x34c134802908f1 0x2c945008bd90b0e 0xbc32083bf07a2) (w 0x1d5c2ec8cda81a7 0x2f640698bf1086e 0xefc1e88b251402 0x34e510802f0c82)))))) (q (q (q (q (q (w 0x29da185c3cf0c2d 0x176644283cf05d6 0xf3c2ec82171301 0x176601783bf01a6) (w 0x22142ec8a391b41 0x3b922ecce2108da 0x176230bc3cf0fda 0x194430b45d98af2)) (q (w 0x2b0c2e247ed89b2 0x1a2c417813908a2 0x33741d3864f0ca2 0xf3c1858a770356) (w 0xe9e44284370d72 0xe9c228c7c31661 0xf3c5008bd9010a 0xefc01780d30bb2))) (q (q (w 0x216a042c6b90c4a 0xc0c76543a79642 0x37ac2ee838c8607 0x29dc0d58b850606) (w 0x15d45ec80850d6e 0xefc06983cf1402 0xadc28c4303805e 0x9a435b843702ca)) (q (w 0x29dc7d986510c9e 0x2f6404283030616 0x34c1e78a010aea 0x15d4228802f077e) (w 0x59601780d3077e 0x9a632785f11dcd 0x3b946be82f50f95 0xade1e78a010556)))) (q (q (q (w 0xc0e1e78fb314ed 0x143c22b82830081 0x2ec35386550a02 0x87c5c280b904d2) (w 0x29dc21c80490356 0x161c18189ad0f96 0x2fc45008bd90ae6 0x59432082b7079e)) (q (w 0xefc06980850d6e 0x59415b8029005e 0xefc01780850d6e 0x13cc089404981a6) (w 0x2e604d824a810b 0x303414580c9012a 0x34e2d68e771db6 0x14140f68cc70171))) (q (q (w 0x289432a83a10f96 0x403411583eb01a6 0x2a6205cc66b1a56 0x14140f340d381a6) (w 0x34c32a83a12016 0x1ae461f88850172 0x15dc24b866b1c42 0xbc02483bf010a)) (q (w 0x34e0678a988173 0x175c76d8c0d0516 0x2dc47608113844a 0x15dc35684970172) (w 0x12433580851a56 0x2f6a05cce21005e 0x1ef457281659cee 0x12433580b90a6a))))) (q (q (q (q (w 0x251408940b9805e 0x32145b88ae50a0e 0x34ac2bb86ad092e 0x3fb42c3866b010a) (w 0x14d45728834810b 0x2e42c38fed010a 0xbc024866b077e 0x1bd409c40858af2)) (q (w 0x13bc3e48c530b0e 0x3b2c5c28ce91a56 0x303c5048ae5070a 0xf3c7738a01092a) (w 0x12433583bf010a 0x280423b4085805e 0x2f642b9866b07a2 0x12404283d11402))) (q (q (w 0xcaa024c02f077e 0x2e64678085910a 0x11b425985a111b1 0x233c46b802d0756) (w 0xb64648829040e 0x154401685870171 0xb600088d10092 0x94417080910f45)) (q (w 0x372c2c9846d0c02 0x17442d08aa90b8e 0x1f9c35b84370f56 0x235c2c3884b096a) (w 0x235c22e80850656 0x2344467802d17b2 0x124017800111aa 0x311c0358e96805b)))) (q (q (q (w 0xdec11280d2810b 0x445fb82850516 0x1b6c04286ab0f3e 0xc6c01788e90b3a) (w 0x15dc24b84290d72 0x1240168885018a 0x1a442dc8b9c8173 0x1ae405c8009001e)) (q (w 0x174c64240b98092 0x12542c386b70c6e 0x144c647898a81a7 0x1adc1338d110af6) (w 0x1aac41c41138b0e 0x9a618d8a0d0022 0x67215bc31b1729 0x9a438c82b7025e))) (q (q (w 0x161c47487010226 0x15dc0698b171fda 0x31401780b91fda 0xaca05cc049005a) (w 0x24d474b80851b6a 0xb418d80b907a2 0x15e405cc049005e 0x2e2069c0b90912)) (q (w 0x97c1c7411396a2 0x4dc74d857b0f7e 0x15cc1e88cb5126a 0x34c08986b70af2) (w 0x2e6024802f0172 0x1f4441483d30bdd 0x7e42c8878b139e 0x1f9c3c1880915ea))))))) (q (q (q (q (q (q (w 0x212c02b84b508da 0xf742a88edf0b0e 0x33ba069c8cf11aa 0x11b4467832b0c1a) (w 0x235c76f83dd00ae 0x2e401788d101a6 0x122069c0010092 0x1462089c0b91dbe)) (q (w 0x309c1bb85bd0a6e 0x1fb4753812f0d22 0xc6c6958b170c2e 0x2cea062c3cf018a) (w 0x44c2c380c51f66 0x34c18d802f0172 0x23fc01640b98092 0x177c6bc402d805e))) (q (q (w 0xb446a866b17b2 0xb601780b90002 0x31669f89831ced 0x2dc2368ecf1af1) (w 0x12405c80c5005a 0x4122016c001005e 0x34009801715e2 0x19ac488840b0812)) (q (w 0x102446680a70caa 0x6000802d0816 0xb633e867f12a9 0x230c017c67b1189) (w 0x4bc11b4049805a 0x2182053c35d1b6a 0xc4453a40b99c36 0x99c687835d06be)))) (q (q (q (w 0x34e01a8e4a818b 0x11b2089c2851ac5 0x102c23e426985b6 0x19ac309842d0567) (w 0x3a6215bc9ed167a 0x117468d42db807e 0xc2e3368ae48607 0x215442d904f1095)) (q (w 0x3d1c414437790a6 0xe3646888cf11ae 0x3bda1d0c9e71559 0x2de21d5c1d112da) (w 0x3f6c4cb43bf8c56 0x2441748fd905d2 0x10a6259892087d7 0x11de4a78451877e))) (q (q (w 0x5745db80c11825 0x14d409182171772 0xf1435140c1870a 0xce463c896888fb) (w 0x122649e802d0a6a 0x2d72277d00107cd 0x1d40e245019cfa 0x253c1868a488a1f)) (q (w 0x248401683eb0122 0x7dc1b1810f077e 0xb2186c4891032 0xc34236862d1f3e) (w 0x1d72186c3391bfe 0x3e5a244c5230a4e 0x3eac1df8921061a 0xefc6cc430d877e))))) (q (q (q (q (w 0xb430f85cf1806 0x23c41df89211f2e 0x253c30f8bd3061a 0xb840d4402d88a2) (w 0xf9478983e306be 0x24471789208353 0x28cc490430d80fa 0x1dca228c07d0122)) (q (w 0x35c08b457589c2 0x75416881d3004e 0x14ac5ac877c822f 0x1a0c485893b0276) (w 0x15de03e8e2e8a57 0x18ca2bcc30d10bd 0xdb412482c115a6 0x3c4c3ac835f06d2))) (q (q (w 0x1d1c3d884b9132e 0x23c4443890b1276 0xb0601688c3016e 0x42c086805b1fc1) (w 0x15e40ea81d3059e 0x2064160896312f2 0x221c485893b0a56 0x2dc47881ff0a3e)) (q (w 0xb0642f802d1186 0x2484094802909e1 0x255429484b31032 0x230c162851f0582) (w 0x120c37042c1805a 0x248404884a1022e 0x25e43b3842f0876 0xa43a3851b12c6)))) (q (q (q (w 0x1a2440c83e70252 0x242c49d89550a52 0x23c40ff82c50a3e 0x217c01688c3016e) (w 0x147c52f8d62822f 0x230c160894f022e 0x3b3c6b14117805a 0x23c405b846d121a)) (q (w 0x1e22160c02d1186 0x24346ef452b825e 0x2afa2bcc02d1186 0xb44618a4300de) (w 0x4dc295459d8156 0x16642fa84a48a57 0xdc21f80d30b92 0x167413383551a0a))) (q (q (w 0xb4461890d0c5e 0x3eaa214c429087f 0x10fc214894f05fe 0xb44618d0f0af2) (w 0x10fe08586c68853 0x230c214837d1ac5 0xa147c24429805a 0x20641b88a48894b)) (q (w 0x424094885f062a 0xb041ee8d0f1d1a 0xb84521807d12aa 0x10a4133862d05b2) (w 0x29222bcc02d1186 0x4d4094885f062a 0xf7401688c30212 0x44c2bc459d8582)))))) (q (q (q (q (q (w 0x230c133862d05b2 0x18ec4a74579805a 0x17c421d89210966 0x2d5414685991482) (w 0xd6c089862d1ac6 0x15e401688c304ce 0x20c17f87f88227 0xdc45248bf31242)) (q (w 0x12942cc82e1157e 0x1bc42f8819062a 0x19c15482ad1c1a 0x42429581350252) (w 0x18b413385790226 0xb4461842912aa 0x752037c2c107ba 0x2062089c0811ece))) (q (q (w 0x7fc105885f0242 0x10a6160802d1186 0xb4461813510bd 0x149c29181168af3) (w 0x1d4a2d0c06f1152 0x22a22e8c4e901aa 0xc362bc806f061a 0x14ac2c280991a61)) (q (w 0x3dba2ecc02d1186 0x32f22eec5290a46 0x3cb42ce8143066a 0xb04443870d06e2) (w 0x1bf4374806f1152 0x12c425785dd0e8e 0x15e408481d512c6 0x17644908429061a)))) (q (q (q (w 0xb446181291032 0x2cca2cec93b1216 0x25542bf8e870a0a 0x50c0c4835f06e2) (w 0x13a44ab892f107a 0x1d6479585530abe 0x253c2ee85910b3a 0x248425984b1095e)) (q (w 0xb04485893b0bb2 0x230c09488190a56 0x1e2c37e86e9005a 0x42418681d512c6) (w 0x24ba186c5790852 0x263c26f85530866 0x18843ae89570166 0x3eac25f8f2b0b0a))) (q (q (w 0x4a440c85a10b22 0x243449e852b026e 0x73c01688c31216 0x9cc19782490d92) (w 0xae44438e4f149e 0xb0472182e70226 0x7544b1878b1276 0x22a418687f90102)) (q (w 0x15e4214810900de 0x44e1868dc88103 0x44c4a784bb0101 0x342a040c30d0ff2) (w 0x35c02d802704e6 0x7540e982d1059e 0x44e19787030e4e 0xb4c1f182930745))))) (q (q (q (q (w 0x309c1ab825106be 0x74c3c481610632 0xb0403e809f0132 0x230c040806f1152) (w 0xb9c3fc8e2f005a 0x9ce160806f1152 0x26943c48e0f125d 0x38bc03e809f0132)) (q (w 0x1fe4040827311b6 0xb0403788a905ce 0xc3630f8b0284e7 0x187c31f85d31ac5) (w 0xf041f3432f85c2 0xb0401688c3127a 0x154c0bc43a38102 0x1b1c377875d0ac6))) (q (q (w 0x35c013805b000a 0x74c16882cf1352 0x1d1c4b189791f86 0x24ec30689490746) (w 0x22a404888871216 0x16c363417980de 0xb4416780d7004e 0x258c4bc8fc303a6)) (q (w 0x228c40c43c18122 0xf94214cadd06da 0x3cbc1e0874707ce 0x242c49d817912ae) (w 0x1bc45482c1110e 0xcbc49084af0962 0x221c49d842882f3 0xb041f383e500de)))) (q (q (q (w 0xebc35a89571e5e 0xb04485893b07ca 0x2dc45e444298aa2 0x1d7479784df12ae) (w 0x5e421487470782 0x221c485893b0aa2 0x12bc258806f1152 0xf9a0bcc32f1242)) (q (w 0x28443c9874f0226 0x24419781790b22 0x221c485893b1242 0x5e603788a90582) (w 0x28441f385770225 0x1d3c393870304e6 0x242c49d85910f26 0x1bc45482c1110e))) (q (q (w 0x2d5c6b1427382f2 0xcbe5b8860d0b32 0x347c2cc86270859 0x94414984ed1a46) (w 0x10ec16882cf0a36 0x24f42c284511626 0x20403788a9121a 0xe8c3a389790c42)) (q (w 0x10921d1c85f02f2 0x24bc2ab89571ce2 0x1e2404085851c1e 0x38bc3fc8099013e) (w 0x9cc1d182e105ce 0x1bc45482c102f2 0x1614278417990be 0x230c197850084e7))))))))) (q (q (q (q (q (q (q (q (w 0x45a197c61f005a 0xcbc4aa85250a42 0x168440c80290a2e 0x147c040806f1152) (w 0x174c1bd89ba822f 0x14a440c8d6304c2 0xb9c3fc830d12aa 0xb84160806f1152)) (q (w 0xb44618179022e 0x1624251411797c2 0x9ee13d859e82f3 0xf9208bc11708ed) (w 0x44e3a783e70226 0x42c0a180d503a1 0x1d3c3938f4a81ab 0x5ec6c9878885cf))) (q (q (w 0x1fe4014858d1f4a 0x83442f8819107a 0x45c0ff820b040e 0x230c160806f0102) (w 0x6cc063402d805a 0x7140a880ce80df 0x71208bc0790103 0x21f20a8c07502fa)) (q (w 0xf1478941b38122 0xcbe10b81e68583 0x8e21d1c5570a75 0xeb21e0c7050156) (w 0x36c2212c31901d6 0x2b1a214c19701de 0x28bc29d4433812e 0x11de13385c888a3)))) (q (q (q (w 0x12ee099812d10dd 0x12fe008800b1cc1 0x116e2e7861f08b5 0x21f21b3cca506cd) (w 0x151c67a845902c2 0x30c42cc44df93d2 0x176c51a861f16a6 0x5dc4ff89a289d3)) (q (w 0x2fec1d588d089e3 0x14060fb89668757 0xfca290c3751cfd 0x2d216ac52105aa) (w 0x149652982591c1a 0x14ae04e80450199 0x33a2b1c68f0715 0x3fc0e24579850a))) (q (q (w 0x16362da838c8b13 0x24740b882e90e71 0x233c472891f122e 0x193c783459d9062) (w 0x167e142827d0d2a 0x1c9c1f3833f0599 0xd0427745a18e9e 0x16d60488fdc89df)) (q (w 0x1a6a2ecc51f1941 0x18a403043898712 0x156429f40618556 0x177e0518e308bbb) (w 0x13b431c8a591eb9 0x3b6c51a8659050a 0x21222edc66b0bb6 0x3fbc1fa45ef83aa))))) (q (q (q (q (w 0x5c42ee45f587ee 0x185e36e81e68bbb 0x29e2313ce2703cd 0x9e400e82bb066a) (w 0x5141f380d50286 0x112c62b40d583aa 0x94a254c4a90956 0x37c42a5462f8b2e)) (q (w 0xf2436145478a8e 0x7cc3e643c7878e 0x60c0c387908793 0x99c2bd8eae8c77) (w 0x19041be859a8c83 0x3541f146419a1e 0xb5c03283ac81ab 0xebc5d442a98552))) (q (q (w 0x18b40538d9085af 0xd3c1a682a91212 0xc3a154c59b0c82 0xd3e70682df012e) (w 0x194613382a906a9 0x1946328831b1d5d 0x1a2e09781370f21 0x1904617850b1289)) (q (w 0xd5449c87cb0ca2 0x2362154c2670552 0xb32320c92d02ee 0x275c75c42cd85d2) (w 0x1aae17c8ce68d4f 0x240a356c6b71ad1 0x1b6e1ff84030bca 0x36c2370c0a51c5d)))) (q (q (q (w 0x1bbe00781971046 0x356a37ac21b1bd1 0x2fc0ac470186c6 0x6ac03740bf82b6) (w 0x1c1611080ce80df 0xd3452a8c2f0f95 0xd3452a87ca8e1b 0x1ce62858f64869b)) (q (w 0xd44386834d0bae 0x1a14496434d8636 0x1a1630f8d3a86a3 0x2a2a386cfd30191) (w 0xf142fc47538b06 0x1e0e28985c88efb 0x28dc78547898d6e 0x61c287479f9f86))) (q (q (w 0x143e0f7872f0f36 0x348c55f84730b31 0x1e8e2d385c288e7 0xd343e5837d1d55) (w 0x1f0e41b846c8f7f 0x19d420f81371a09 0x2e142f88c248ceb 0x2fc433a8aaf0356)) (q (w 0xd341118ea118fe 0xfd41f98ab11d2a 0x24041ba8aa70052 0xf3c50087cb0a42) (w 0x20dc0d5c31b0d6e 0x17c62608e5a8447 0xb5417d87f30ca1 0x88e1f9822308da)))))) (q (q (q (q (q (w 0x2a9c17e80b7171d 0x772111c3f30446 0x3f220eecd630cf6 0xc6c35b81dd05ea) (w 0x6ac111839f0f86 0x1efa0d5c31b19fa 0x6ac34183791a5a 0x9841bc80bc8357)) (q (w 0x1cfa05ec1ab094e 0x7760d5835504c2 0x1694111cb1d0da5 0x7744a0824d0b56) (w 0xbf472441dd817a 0x88c4a042d58d6e 0xdd405e85a50b56 0xfa41d240bd83ba))) (q (q (w 0x88e1ba86ad1d96 0x2f411180b71c8d 0x205bc1dd0356 0x2f635b8b7316f2) (w 0x6ae35886b50ce6 0xb646f089850569 0xbd412c83751c1a 0xfa439f41dd8d6e)) (q (w 0x35ba111c6b71ad2 0x246c11182d585aa 0x7741118fed0b02 0x6ae05b81ab07a6) (w 0xdd47c282b31bc1 0x1aa411182f504b2 0x17c42cd42238b52 0x1adc6b482fd05f6)))) (q (q (q (w 0x2dc11185a90a42 0x25ec6ab41ab8356 0x396c25a8f26873f 0x3e1478e8de0874b) (w 0xdd617a825906ea 0xbec6b482d51e4d 0x6ac1ba86b7074a 0x3efa0d5c0b708da)) (q (w 0xfb429242d58d46 0x77411183d9152e 0x34b439f852105ea 0x161c35b868306f2) (w 0xb1405b81ab0b0a 0x2441a840b79b2e 0x247c4a9883b10ba 0x6ce0d9846c8357))) (q (q (w 0x7760bb823103a5 0x9ea111c37d1ce9 0x37e2118c633088e 0x9fc765427b8c3e) (w 0xdd622d890886a3 0x38f21bcc30d1181 0x2c3a12ccd6904b2 0x371455c43a58d4e)) (q (w 0x40843248f5887d3 0x28bc4fb8399088f 0x268c0bb86fb13aa 0x2dc76f44a78aae) (w 0x14861a6835a816f 0x10ec26c812f0a39 0xfc01e857a8a4b 0x3afc65b89168b53))))) (q (q (q (q (w 0x21d447b885303a2 0x39dc50545f18212 0x9fc18d8ad906a2 0x207c7c1886286a3) (w 0x1d244b181d310aa 0x3e0c37d46498e8e 0x20ac47388f503a6 0x192632483e3109a)) (q (w 0x8dc11d840915e1 0x2bc2328ce971b9e 0x3c21280ef0be6 0xd5c1a8835c81df) (w 0x16ec7e543518636 0xc6c077835d06a2 0xd742dd86b881df 0x2cdc73d44258636))) (q (q (w 0x195c2d5835d04fe 0x109618d8357084a 0x1c5401245bb826a 0x58456c82930be2) (w 0x25e44e281d10116 0x203c3a381f712c6 0x2fdc1af837b07c2 0x21dc174826f04c2)) (q (w 0x247c4728ed310a6 0xce4316862b08da 0xebc08480ef016e 0x16ec44286b9084a) (w 0x1942012c425026e 0x10940128085026e 0xdee17c8832804b 0x175c13087391d55)))) (q (q (q (w 0xd521f0c37d185e 0x8540f344258a42 0xdf421245218246 0x15fc2a6425f84be) (w 0x342426a8c948b77 0x2ce33280b28be3 0x1cba2f9ce03128d 0xe041f846659d0e)) (q (w 0x15fc52546738602 0x1a9e2c38c628ceb 0x363a354c66b0ca9 0x15fc54d46ad8c4a) (w 0x19ce11086728d63 0x31da369c61f1d65 0x5ec78c47158ad6 0x1cfe2c38f908e73))) (q (q (w 0x388236ac5870da9 0x18b444f47bf8b0e 0x54610881508f87 0x1942107c20f12fd) (w 0x18b46684085810a 0x1f2668a8cf88ca3 0x283a2cac5951525 0x156c81f47cd800e)) (q (w 0x10a600784288ab7 0x2b42380c1f70e01 0x73c62847d18f7a 0x1fce2c28c708fdb) (w 0xa9225fc24f097d 0x1c059422f845e 0xa960098dd08167 0x45a366c3dd0d99))))))) (q (q (q (q (q (q (w 0x174c2cf41178436 0xd661ac8b128b3f 0x121a111c22307c1 0x142c61643df87be) (w 0x9841be835b0b8a 0x3c15243e18bae 0x121e2bf8ffe854b 0x176a1acc43b06b1)) (q (w 0x14d4575424d849a 0x1fe61c0800a8bb7 0x29a240cc09108d9 0x8ea411c5830302) (w 0x33fc28e818f0882 0x20ae26a857f1b2a 0x20de6948d351c5d 0x4241cc29d1335))) (q (q (w 0x20f635b8cdb1c8a 0x2fe2302c6050cb1 0xffc35f485f8cda 0x95c5b087130942) (w 0x2794174822d004e 0x1fb40e9864101ae 0x9e4b189790ece 0x212a0d5c4b30355)) (q (w 0x1a1c7e6422d871a 0x2e641cd90171d5a 0x1bec36789d5145e 0x29141bb8ed71db2) (w 0x15fc3978dc5045a 0x161c05b846d00ae 0xdc440a422d8b0a 0xa741af8a091296)))) (q (q (q (w 0x2e641cd83e30a12 0x1804551437780ae 0xddc1d783b50d6a 0x2754552874706ef) (w 0x3b6437d89630d9e 0x15fc2c2858d1dae 0x15c2c3872f017a 0x15643a0438d816e)) (q (w 0x212c77a829d08ba 0x214c42a885b103e 0x1afc1c6822c8d7f 0x15fc2c3846d00ae) (w 0xddc0d5422d8b0a 0x2a943a3822d0b3a 0x1bec4b186cf13aa 0x1afc2c68ed71db2))) (q (q (w 0x15fc2c2846d00ae 0x2dc2c3872f017a 0x23943bc84fa8357 0xdde5938860845b) (w 0x35744e7878b104a 0x214c42d845d0bba 0xe3642a881f0ab2 0xdde259848d06ed)) (q (w 0x17a40b08b8d1409 0x213405b8848891b 0x1ad41d78f2d0cfa 0x1174246884a89f7) (w 0x183442d838d1fae 0x218427d86011aba 0x1d3c4e78a5b1fca 0x214c1bb87930f16))))) (q (q (q (q (w 0xdde42a881f0ab2 0x281405b8fdf1099 0x21321c6c55910c2 0x156442980b7200e) (w 0x2f41bb8863071a 0x215440f85851c76 0x12362c388010afe 0x197c42e8e170d25)) (q (w 0xf141b18a6d0966 0x385418644fb9092 0x13ec42684b310ba 0xe344298559091a) (w 0x38ec05e837710c6 0x15fc42a881f0b0a 0x13ee28f85871002 0x338c4268e150c71))) (q (q (w 0x163634f847d0c02 0x1412881110691 0xd7c18887750b8e 0x1a5432c84cb0a0e) (w 0x163432f84e30d26 0x13fc0b5816f098a 0x273c4fb8ded067a 0x1e2c3c6885b0e66)) (q (w 0x13ec6d683b90f26 0x218c1c6848d1092 0x207c71d855906ee 0x210c429880110aa) (w 0x161435b8643109e 0x1605e85870afe 0x14f2088c13d0349 0x3dac611413d908a)))) (q (q (q (w 0x2ce44d2416b876e 0x249c31b416f876e 0x696622860f0c7a 0x1ab419ec27d1065) (w 0x16142bf883d0ba6 0x15fc05d88a10c36 0x2ee35b84270b0a 0xdde408810f1171)) (q (w 0x10ac09480551869 0xe2a02acc5f1142 0x333405a80bf051a 0x29147f940bf8b86) (w 0x2e45108dc10d0e 0x13c0f7821b1b8a 0x9741a5815b02b2 0x341c00780ed017e))) (q (q (w 0x1adc014899d00aa 0x25d421185870b0a 0x13f462f88730622 0x15fc05d84cf0caa) (w 0x155c6e0404f9142 0x20cc61a4055952a 0x38d414d40bf9fa6 0x8a403d8a211b82)) (q (w 0x3f2c02a8a67017e 0x16146838367001e 0x21cc213842b017a 0x195427e865f18be) (w 0xc54450857f099e 0x405a02ac587009e 0x30d203dc8630726 0x1542158a991646)))))) (q (q (q (q (q (w 0x2fe2c28c5f1142 0x56623680910355 0x1ec0848e1f1a1e 0x1c0c36889cf0756) (w 0x1a242c887930f16 0x15fc2c3858506be 0x564002407b800a 0x25c70e838e82b3)) (q (w 0x6ae35b89bd1a1e 0x56402b8e351061 0x6aa114c58508da 0x267413382390f12) (w 0x56411489248357 0xc542c280b900f6 0xf5c0e3407b8b0e 0x24cc77588de82b3))) (q (q (w 0x8a64928863129a 0x30c2598a711a71 0xebc1db81cb119e 0xdc446e40c394da) (w 0x24449141cb9012 0x2184498894b03ba 0x71a1a5c3b70d0e 0x2bfc1d781610186)) (q (w 0x237439d81cb0d0e 0x233c42588d111ae 0x2f435b807b0696 0xce4236822900ae) (w 0x16142bf8587062a 0x107c05f81ab0c86 0x317c4398311084e 0x133c32a84fd0cbe)))) (q (q (q (w 0x1a4402788a10176 0xa744dc407b80aa 0x155c40888d106e2 0xce418a80570452) (w 0xe3a05fc6c11c0a 0x1e247068d0f0512 0x26744de82670472 0x1ec33080bf08da)) (q (w 0x190c02780550d22 0x161c2bf85850d6e 0xc4462f88a1083e 0x299a027c0bb10e6) (w 0x161461a80b70da6 0x13c4508c5f0856 0x30cc1bd8010809f 0xc6c2c289f10966))) (q (q (w 0x107c215899d135a 0x156439804f18be 0xc5471d83cd14ed 0xec28c407b83de) (w 0x9b205dc4410b92 0x335c2e140bf867a 0x15405d8a67017e 0x21cc62f804f0636)) (q (w 0x10ac26789751142 0x30d2027c5850d6e 0x14342e48d1304ba 0x2f0402786b716ce) (w 0x291c2f040558636 0x1f2c12e86510512 0x30ac2e140bb8d6e 0x1adc30987cb0ba6))))) (q (q (q (q (w 0x101421b842d14ce 0x161435b80bb1a26 0x15418d8bc1009e 0x2ee33e8cac80ab) (w 0x252c087845d0f3d 0x231443089231262 0x1f8c3e540bb8176 0x1565e08055017f)) (q (w 0x30e328828919cd 0x11042e482630f95 0x1565e086b700aa 0x17240d5c2830ced) (w 0x15432e850d0b82 0x233a02acbc10d6e 0x71e429891702ee 0x24ac46883771071))) (q (q (w 0x2f040d585c08397 0x1adc32e850d0b92 0x245c0b588ce8357 0x251c77588d882d7) (w 0x3aa42e44229925a 0x1adc26c850d0642 0x9b60d580551782 0x58c130878306b5)) (q (w 0x6ac5e086b70f96 0x7bc1fc8314867b 0x30c2368fc10176 0x268c54a40bb856a) (w 0x139c1cb873d0d9e 0x1f405a80cf03de 0x289c70e84930526 0x1ad41d78e5d108e)))) (q (q (q (w 0x1b5c2e9828f0512 0xa3c0ad80bb1c32 0xc443e585d30512 0x10bc2e1866b2026) (w 0x404c596842d0b92 0x56c14687ca82b7 0x1adc2e185c90a0e 0x2f42c3857f0b0a)) (q (w 0x3c0048bc1009e 0xcf468380ed01ce 0x9b432a81ab00aa 0x1f2c2e98c2a82b7) (w 0xa3e3d5842d0c26 0xac4217862f0175 0x9f412e85c10052 0x1f2c35b81630506))) (q (q (w 0x1adc335815b051e 0x2f04027857f0b0a 0x3c2c390130caa 0x154136833d1a0e) (w 0x2fc5b340558356 0x2f040d5826d00aa 0x376418a404f809e 0x5bc477405583de)) (q (w 0x2ee4a9892d11b2 0x2fe26c831f0cb9 0x247a0adc27d1699 0x247449287a70ec6) (w 0x24439d88f71232 0x6ae22b898c82c7 0x11fa0d0c0650341 0x27dc16a426d80d2)))))))) (q (q (q (q (q (w 0x270402a428f8df6 0x19dc141827d04fe 0x4a476440558b0e 0x72439742838052) (w 0x1e0447942b583de 0xcf625989f085ab 0x1fb21a5c597009d 0x214c45b880f021e)) (q (w 0xe2e2c38e3a86ef 0x214c492816b11c9 0x407c22e85e482d7 0x14021c6ca9513e2) (w 0x31643d44393876e 0x253440e8e69021e 0x249449988c711be 0x3f3473443ab9b8e))) (q (q (w 0x2a9454a901f0cfa 0x11b4048871f0df6 0x10ae33e881a8773 0x77445f43b98772) (w 0x2441dc88b9115e 0xa74734445788da 0x214c42a884b1d6e 0xba4259816a891b)) (q (w 0x13a05dc1630176 0x1adc12d41639cee 0x4747c3416b85ee 0x132e4bb885884b7) (w 0x3572185c52d0615 0x6e46a344fb8176 0x296c246802700fa 0xebc1ea83e30e8e)))) (q (q (q (w 0x14c41984fb0d66 0x171c21784410496 0xd7c146828b00ae 0x193c18e825908da) (w 0x56c1ae857b06b6 0x2f42bf85850d6e 0x9bc2d285930816 0x13c1a582610672)) (q (w 0x161c0b18283062a 0x2174114891e804f 0x203c1b889228373 0x18040dc84b30d9a) (w 0x193c02b84fb0d5e 0x38341aa8bf708da 0x172c2e98289051a 0x144c6478c2f0b8e))) (q (q (w 0x98418a80270a12 0x1adc32183390506 0x58c05e857f0b0a 0x9e027834b0b0e) (w 0x22e445f8eeb115d 0x2ea0dcc8b71092 0x175c2e38507146a 0x58c35b864308ae)) (q (w 0xc541a582c5004e 0x15fc2c3804f0b26 0x16843d440bb8b0a 0x212c246829d05d2) (w 0x164c05d8eb710ba 0x13c01383150372 0x16142bf85870696 0x25945be40bb8c86))))) (q (q (q (q (w 0x8a648f880f06ee 0x1d1c2da8a5b0919 0x200212cc2e916fa 0x45212cc25907d6) (w 0x217458284570122 0x9fc13e828104b2 0xb140b182290176 0x9c18a81b90b26)) (q (w 0x15fc2c3834b009e 0x16146a586430b0a 0x2514283869a8177 0x299c114c5d7022b) (w 0x2ec23682599bca 0xd2c0b185850d6e 0x96401440bb804e 0x58c2c286b70176))) (q (q (w 0x299a05dc0270696 0x2a5212cc0270b0a 0x27c480f829b0596 0x213411688e68503) (w 0x400c25981a6845b 0x3e3411681610c92 0x28d41af857f0b0a 0x161c1c383150bae)) (q (w 0x9741148ff100fa 0x193c05d85a50d6e 0xd2c4a2850715ca 0x8b6027825902c6) (w 0x2f411680790935 0xc2c2058437085a 0x28d430a857f04da 0x383405a89450a0e)))) (q (q (q (w 0x8a47f88585050a 0x3a8c2c385a50d6e 0x58c12e82590bae 0x1f8205ac04f0696) (w 0xb1c1d783490622 0x1b2c3a38e691e2a 0x1bec37e8963154a 0x6fc087870106c6)) (q (w 0x24b44a388171182 0x15fc6a484b310ba 0x2ec027834b0b26 0x2d4014846d062a) (w 0x1c02116c587004e 0x239448f880f05d2 0x16141168853116e 0x2d42368029004e))) (q (q (w 0xa4c2f3422d8b0e 0x249212cc2a10752 0xf444f7825d8aae 0x20c40b08259075e) (w 0x296c4fb83c303a2 0x1d1c3a489f112c6 0x22dc4078b7d021e 0x15fc2598853122e)) (q (w 0x161c6b08315017a 0x24448f42598b0a 0x8b412c829b90ba 0x2ec05a802908da) (w 0x161c02785930b0a 0x5ac0270696 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,133605495619790),(1,36271648783038509220282407),(2,1094497315467755550),(5,15302197383),(8,15302197387),(10,15302197395),(12,657604719695413264),(18,1094496767792570446),(19,133605629624503),(20,14966702233),(21,128450951049373550557331463),(22,1982578),(23,136351656599606),(24,86441110935733452277014553),(27,101167351849095),(36,16644980918),(39,16309305567),(42,1121521666507464737),(43,122607827943471),(46,67103500276667713489895563),(47,6493952051612128206984),(48,792352656692724705340707766304),(55,8154168030943002083464),(57,13825802353),(61,9150427333756418457633),(64,4462667431979057076604786407776396),(66,8965964399369407094918),(73,510078447650245424863915761712),(83,58639654561377445085495434),(89,71939277553793149131014283),(90,133606770729152),(91,1581239),(92,623996740063548215489028571168),(94,16309280989),(95,133605830910099),(96,75264487577456443579949209),(97,124256559382697),(98,453138950417373309717425946650),(105,8781474434036232544391),(106,239478555724302879372056982676053456799775627191435274),(109,27808651554915339658027039),(110,299613830707999702000601530415),(112,1080950779503976473),(113,126039482375444899532595231),(116,116562393759893),(119,1094506113641406611),(124,703177750965524787600633831443),(125,1121524412534620214),(136,5760432126540293277546574053056535),(137,71946493676246668789299004826024402958),(138,9187523506428802621609),(139,544759209075239204665674637457),(146,100616656593031),(152,1089973376687267975),(158,27808651527870649867649038),(164,1080969473886650401),(168,8117283551094550700171),(172,623988277804297944960393756820),(173,100617193595030),(177,16309280936),(178,1139547611231715496),(181,1004398935513636999),(183,73446855637470453929598990),(188,1695903),(208,8043618172539877081231),(210,8892402629447236993229),(211,9298086840439994327101),(212,96721223730091791860858912),(213,321265106610177820609422852314483913752712),(217,52591188072104872689000474),(218,8670992132375961755799),(220,38884340952089903298104004776231821344),(223,5801363412875189371982506428325920),(227,8043708259925788049435),(229,318540520673862383155267609552031418933262),(235,86871888756769),(238,2312459641489936854962547059843086),(240,86871620321313),(248,10551785325185745502233),(263,999886538988003475),(273,1121521664091676841),(275,737839769391406242160554893322),(276,1121518915111215273),(279,262473513392659557448776220682),(280,7464223873909382364845528995692578),(281,23757471843),(282,873790146729820294),(283,873792345753075846),(284,873796743799586950),(285,124804368777350),(286,309515235402071392051897032733),(292,14905419600110310195234),(293,873791246241448070),(294,626472924476876547953024975017),(295,1597608),(297,71032730835103358228185226),(298,1324087980348211239),(299,1324087979945549830),(301,6789108968389117878408),(302,1135020362036895822),(303,1121499123834757255),(306,70729798237272470224715911),(308,1071953479747092526),(310,1053962173398212751),(312,1121502421430042769),(313,14497210518),(314,1121502422637977753),(317,1121528813534494894),(320,614088989689704329883316117518),(321,122607828803737),(327,86749725797339960951144508),(328,128656685801578),(331,2170465435547780508135207559380998),(332,17780452848009533727295386665674227718),(333,8855364983772758269967),(336,1139547611231649980),(337,10994520702001000833034),(338,8966189596942492098699),(339,10994736881380184383498),(340,1080966727188471920),(344,102266259726474),(345,16376553667),(346,66498004475292510776819745),(347,76473745663681218024734920),(350,25942769225122153478127861994331950864809295323162),(352,96718677764131256539545629),(353,9298240005716868702286),(356,1059696320886729280101571313679),(357,3948013102772724670478),(358,11142342363015744405542),(362,1116998271308333089),(363,1292637001266692128),(365,109413756493959),(371,1072111387911702669827462397966),(373,1080977173219909791),(375,139104530112690),(376,102816619479187),(385,267427390608980068933149515790),(387,7018337715373039016012984512905307),(388,87421711761561),(389,136905506857129),(390,16712081584),(393,1004402778501988382),(394,105563720712225),(395,11289920813158069854226),(400,102266796662930),(401,105563586428961),(402,133053390676114),(403,1121515067424448672),(404,869290946692645017),(405,131953878229050),(407,8191223650876633850006),(408,1022417731935420554),(409,114859759342597481028821024),(411,517249969341432039186687935647780430217282),(414,136353267761265),(418,1135013219238289532),(421,16309379295),(422,1121499123834839191),(423,594283157027587550096496312459),(424,1094477526070411414),(425,828762947891413043),(428,73451098956139033823330454),(432,2914887322415409610766),(434,8855364997519808544911),(435,1116998272919207993),(437,86742825904327642453377050),(441,15053106169082238591042),(442,16711704688),(444,1121496374585458742),(445,16174669993),(452,75264192533143952200892568),(453,122606016725025),(454,896343550477489550512547004514),(457,37781330205429360616488985),(458,8855491110951476633678),(463,1292601818437910557),(464,8191340764260302307484),(465,1558314196654506058),(466,37781108803955435071840278),(467,8634058098081557733406),(469,2810212435535938036321318349044951741848879135),(476,337598992326473526848173304815893625626655),(478,57491443542417847953778846112267059206),(479,207),(480,512565815771121345115649622159),(481,10551947467966604615705),(483,117270416639030957860732957),(484,11806208973589243486237),(495,34712057819312087065511462699363766470859855093794),(496,136904365760681),(500,940910600227007776967636115516),(501,34155069282441135797829663),(502,1121502421430018193),(524,1135026962529394781),(530,1121499123901980838),(532,70730351788226114403623059),(533,136349642842136),(536,179225227747334),(537,58034896346019169085022272),(543,1012654900665982928595003195398),(547,63145347823026137274167280543772074015),(550,133606300934345),(551,7342524800849396482188),(552,1878051628255952970),(553,455612715245090992391564951686),(554,3712052367288582072525225709535258),(555,2765610945138471131940235713123868622142570527),(557,16712081603),(560,7343049349592778218679346689310730),(566,1425454),(569,1089984920418369675),(571,1071980969417171119),(572,86871619674145),(573,1053955576194228362),(574,14020088509750529499165),(575,1053962173398212746),(579,8966144560948903051468),(580,15052993573043099418649),(581,307042076882487431396084695084),(593,1818831),(594,8929061901823307538601),(595,309519769796236659144075239438),(596,71939498982288675325993102),(598,7637740263871517638790),(605,864778549764112448),(607,1071982067385172110),(612,11275567132),(613,564562320288991114303527608456),(616,122060086124691),(622,1089990970483851399),(623,2821354642023295278708378991285690598103965710),(627,131955221282874),(628,1139547611097399465),(629,1117025764602822863),(631,19647073926784454924361742),(632,27506087995559712257204238),(640,2398346975798534291481),(641,102815008792729),(647,66498004470788910746787873),(656,999886538786676881),(658,1094496769134747795),(661,6494042131851751071879),(673,1139547611231772854),(675,549711876443407409131537268882),(685,37782879876059936313393181),(689,9039881982802352586920),(691,9335079443522806939842),(696,475421871420022898149662179361),(698,34458075608697675058839570),(699,1695759),(700,6826056503580221866120),(701,1094477526070509718),(708,66496823744058005826723980),(711,9298253519816232632522),(714,8634076146574324023435),(716,16242262243),(717,16107503728),(719,9187573055919972819113),(721,122060287369351),(724,1094484123408851079),(728,9187528012229667905686),(729,8781708649256550097035),(730,23878683261842879380979743),(733,120960977551514),(735,9150584976239540502678),(742,124806382346407),(744,16617236399593237087901235419493253126),(748,977349842978603037),(749,1121529912576123015),(750,1558295503815794717),(751,1071970524056510609),(755,896344759624742151614636867626),(758,92368640679967),(759,86444911428887246354432014),(760,8966117539348588322966),(761,896341132625372885811989012527),(762,1026926830530420896),(764,309519165923766780676683456544),(766,1121530463943221474),(770,9003105598140916899991),(771,34458075586179677123313682),(772,594245071879327059109264850984),(773,224305204486150),(778,138554573168874),(779,549700389471175569932198920246),(780,100954161428869262558674958),(787,67101286662872519668744246),(797,8855279414832968810608),(800,8855419042361449373723),(818,626464763342010796788405190689),(819,8227896424701978992655),(820,36272091640008663909163026),(823,1071952929722818609),(825,869298093518168209),(826,133605428519114),(827,15302197415),(828,138555110105300),(832,213863065600054),(834,136905372745894),(837,1080964526017429616),(851,133605159592083),(852,1139547611231699154),(853,132502896591017),(854,133606435258534),(856,120960977428627),(861,14351864145614343323654),(862,136901480038553),(864,1135035763588415581),(865,14315123789751604543522),(866,14942159955973048975366),(867,15089733908562725388294),(868,15089887040847405711394),(871,3514655),(872,3547451),(873,16174817449),(874,87421443252366),(876,9003105606938687652022),(877,199027308986435),(878,6715331001493094449206),(879,3350805),(880,13892968593),(881,136355683876942),(882,1080949679992610849),(884,3449113),(885,3514649),(886,3547417),(887,70730351788226114403811475),(888,122059616600118),(889,3416349),(890,65289410557456870878118033),(891,3547421),(892,4612231004014441365536),(896,2398324453952106733582),(897,3547423),(898,7121235930108675588232),(899,14794739135668052885538),(900,14499591248083033849922),(901,219910379552822),(902,72846193153303076754522248),(903,544986136809275417),(904,3186983),(906,9335169527061702992077),(907,3350823),(908,601709588411321238805166506118),(909,14496817287),(910,3350827),(911,1288059732078305294),(913,3481903),(915,3547439),(916,3350833),(917,1080969474289033249),(919,105563720744993),(920,1022419930287661190),(922,94904624852840169098043423),(923,3383611),(924,8191178614880561422481),(927,986388934379659398),(929,3350845),(930,80273610948675),(933,131951999713310),(935,3547457),(936,3187043),(937,990912328639144095),(938,14647165200672710262850),(939,133606435258566),(940,14942313105852063088706),(941,80273610948709),(942,15052993570294320398402),(944,1445724207648178236),(945,2535581007247792619714919440703520),(947,3383631),(949,3481935),(950,3514703),(953,34458075586179676921987090),(955,711649014735487006),(956,981890282352779328),(957,297135835857880420980431011864),(958,309519165923766780675810918429),(959,12802603372845937917984),(962,3514715),(967,3514721),(968,1080944184179867760),(970,5756041752418271633441),(973,105563720646689),(974,1085473625283633206),(975,23879015370789649801011222),(976,1445714861195280458),(977,130857253486758),(978,32342381650910976496230442),(979,927847086958428193),(981,16175087817),(982,409875946682949654),(983,1116972981198831736),(985,16644595827),(986,626466576841461225469628711106),(987,1053922586415644778),(989,297140974714950986839901093940),(990,16711983320),(991,1433759),(992,136355885326525),(993,96768768483463),(994,940939013525403965817992208413),(995,16443048075),(996,999917877820973194),(997,15302287528),(998,1094477526070452363),(1000,9298280542513307295960),(1001,819741997962543137),(1002,8191228173170173534365),(1004,102815746965565),(1006,2973983),(1008,1053945679448522926),(1014,708167596529302768272017711126),(1017,972891331985752198),(1020,1026926830328946823),(1025,684627416971264024),(1026,1085496717980950733),(1030,8633918497494601515146),(1033,73449401725068867697614982),(1036,95662813470735),(1040,792357796324418850233786949664),(1041,986375740105891990),(1045,8966144565347150454934),(1047,67103352927907751042203800),(1049,16174678185),(1050,8412697185145935085724),(1051,1071980970021142702),(1054,1058468522609983656),(1056,122060287451271),(1059,133606502392010),(1071,9187573042178359443655),(1074,1085498367650832529),(1076,819735405792378934),(1077,1085469776657129530),(1078,837749804301860922),(1079,864771402066083904),(1080,133605831188693),(1083,927821796849270862),(1084,7084391984856363483169),(1085,981864992377716826),(1086,23879015370781403396653070),(1087,8855301932278463569979),(1088,15638225118),(1090,1974494),(1092,136905372745935),(1095,1288061931101593622),(1096,16912810108),(1098,8191340772507713495179),(1101,122059885043847),(1104,139104530219221),(1106,8191178615430451536017),(1107,37782289566731082144284704),(1110,4612208486567603830816),(1140,133603213631623),(1150,549710664971405635342310129678),(1172,1080977171072409757),(1178,73449401725068868234485894),(1185,15906201768),(1186,136902486646953),(1197,133605361385670),(1198,1080969473349263407),(1199,136353267253361),(1200,136355549659256),(1201,3383583),(1202,2629919),(1205,106394622792125097779626016),(1206,10551947470165694996502),(1207,1292568830941724704),(1208,1445688469694529562),(1209,130856380915847),(1210,133605831155925),(1211,1026940025743884441),(1212,3383599),(1213,2892063),(1214,136349643333656),(1219,100617260548153),(1220,1695946),(1223,1071978770997665931),(1224,1058448728514674830),(1225,166029410197518),(1226,136349106503793),(1227,11806425149669892284448),(1228,1080983767806247005),(1230,15168036999),(1231,10551803340134145040398),(1232,871585959134110393705593700384),(1233,10551947470165694996494),(1234,10551947473466041819150),(1235,1080956830509563958),(1236,11142315338119512449038),(1237,5801393130689613225708247631265823),(1238,8965991420966902775942),(1239,100615985512590),(1240,37782879758955350617096239),(1241,109962371203209),(1242,122060287565974),(1247,68311392898444385069744174),(1248,136904768422041),(1249,1139547611231568050),(1250,19647258394216945615552526),(1251,1080949682677350433),(1252,87971601784974),(1253,4868288394207741119363356211920943),(1254,1085473625417785504),(1255,3383643),(1258,3416379),(1260,12953526425),(1261,1134987379708313724),(1262,9298028310144627245212),(1263,136904365695145),(1264,1085473625686147217),(1265,1139531116141191322),(1268,122060556427459),(1269,1414228693312036890),(1271,940910601039015841510602686524),(1272,136353267761230),(1273,100617260753046),(1275,3416445),(1276,8191286701821508403339),(1277,136351924568119),(1278,14315123807345938333762),(1281,3394597262067920928797),(1282,136351656951838),(1283,8191196629828960985235),(1288,3394597262067920928800),(1289,7084265876919165763648),(1290,27808651491859996669722653),(1291,8191178609932020826246),(1292,14899765398),(1293,500184299868763656465291255862),(1294,932341340804694166),(1295,136355683762240),(1296,136352328237120),(1297,106115489833113),(1298,1139547611231699122),(1299,133606502391978),(1300,19647258394225192422604814),(1301,120407261962387),(1302,594279833588527859829235138694),(1303,3416411),(1304,65288746528717261354746001),(1306,1139547611231748312),(1310,121508719665298),(1311,115462613680263),(1312,127556637876399),(1313,100617059385486),(1314,1134992872366907451),(1316,19647110820264355939139598),(1318,16309330130),(1319,14508844000472858901004302),(1320,8043708243427744768027),(1323,1695939),(1324,1085498366644265136),(1325,3383659),(1326,122059683381383),(1328,106114751537264),(1329,19647110820272602746191886),(1330,7600900817820719300686),(1331,136355549659318),(1334,37783211921949166198521888),(1335,7969898772231695442056),(1337,8892402596457726746766),(1339,9150454358654328242328),(1341,102816283836477),(1342,11142315338119445266446),(1343,455615435328185125307208048783),(1344,1116976274834137143),(1345,1080977171072409753),(1348,6863008486290155315225),(1350,1418702609883824188),(1351,932333094467453063),(1352,1071985919098314891),(1354,136354073067610),(1356,16107815056),(1359,32644945066126123295170586),(1360,11585073225236054728730),(1362,3416427),(1367,1139544860908855483),(1369,1085473625686122641),(1370,1080959577744744497),(1371,1080943079768596527),(1372,14020088508102268911676),(1373,1080969468987310097),(1374,133605361270938),(1375,13893189774),(1376,7084252354570109820987),(1377,122059884912775),(1378,8412715218238961189014),(1381,120407194755214),(1383,16712016099),(1387,999886538987937931),(1388,1094477526070542490),(1390,123617277192009961460531234),(1391,15772401871),(1392,1094496769940324502),(1393,39549036082083354415076899043454214166),(1394,136905573990569),(1395,122059885191318),(1396,3357703783266283421725),(1397,133605361385607),(1398,122059683840142),(1399,999919527894032538),(1400,1094498968359362743),(1401,27808651491856696322809878),(1403,1292566082363932698),(1404,70730351792736862400528588),(1405,11806479192865420607517),(1407,264946977058585738679398121486),(1408,13356005721448725102666),(1409,136905372844208),(1410,8855491099955487432747),(1411,869298094524833945),(1415,10551803340134145040406),(1416,68916557171886655438127242),(1417,14094557334),(1418,1558314196654440474),(1420,3394610785512663023642),(1422,1099011914909311159),(1423,986376289995956366),(1428,5903665248452677296264),(1429,1139516820946149533),(1430,130857051955366),(1433,136905372663992),(1434,136351925583930),(1438,1139547611231781084),(1439,1589788262728417302),(1440,562998336295469085),(1441,1950141653927059482),(1442,122060287918215),(1444,139104932995265),(1445,74961481197161656525832312),(1447,1117012018358452376),(1448,1925342),(1449,1121527164267331753),(1453,1071980970021150855),(1454,136905574195416),(1457,614090802635653350563173867672),(1458,74961592125354319019557047),(1459,9298276039463033012434),(1460,16175161566),(1462,869297544366366874),(1464,16712081644),(1467,14497235151),(1470,96718234826095207838384153),(1471,136355548889143),(1474,1139516821147566234),(1475,75264524164654729448095776),(1480,1032515441575152628765896966170),(1484,1059731987518848873676346228762),(1485,87421308977176),(1487,122059884773511),(1488,3394597262067853819933),(1489,27808651527870649867649046),(1490,9187478466584238284953),(1493,19647258430245742634549270),(1494,1139544860908806301),(1497,999887088877969543),(1498,1445740694684819470),(1500,106113543643278),(1501,9335151511563212128460),(1502,122055857741907),(1506,66498742345056558871937164),(1507,122059884716167),(1509,122060287426695),(1510,128657491878092),(1511,1441187618913452057),(1514,16617053865335653605904364094353457167),(1515,118761349963929),(1516,9335079443521531822237),(1518,999887088878010395),(1519,1085498367919546567),(1521,70427898814747242860322966),(1523,1089993170245845193),(1524,133606837936329),(1526,8412634140800210690201),(1527,130857051807879),(1530,138554640253129),(1531,1094477526137757862),(1534,8412710713539151020189),(1535,16175030431),(1538,105563317993505),(1539,1139544862318362829),(1540,8929061901822569136274),(1541,136904097472662),(1543,1121521666105114818),(1545,1121502421899804825),(1546,76171514204273961640632536),(1547,1121502422705111193),(1548,8191178618729053544595),(1549,1121523865061171353),(1550,11806479192865622130720),(1551,8597182656225532633238),(1552,8966117539901095518355),(1553,11806479192865622065184),(1555,842273746773524627),(1559,136903694672041),(1561,136355549462640),(1563,1094498968963309715),(1564,133606435135689),(1566,75264524164654729448087584),(1568,1067475172176052429),(1569,76473745663674071132086466),(1570,1071985919098724522),(1571,1094478076094898330),(1572,6715326495144419672203),(1573,14698537165),(1574,15571108047),(1575,68916963058801972490772634),(1578,101167352119471),(1581,1094496769738727571),(1582,1121529913046376658),(1584,8966117539350199099539),(1586,8191268687422998847627),(1590,1071984268556034183),(1591,1089990971155439762),(1593,13892804755),(1594,9150666055327558607046),(1597,1794255),(1598,136905573720233),(1601,8191178615430451511443),(1603,596759038582136555363808903362),(1604,136903694753961),(1605,1080977173219975321),(1606,1135044011536949417),(1607,124806851911818),(1609,74962367014719950161510598),(1611,999886538786586759),(1612,113261911916561),(1613,100065222729782),(1614,113261912399926),(1615,131953609793590),(1616,562998336295403549),(1619,1058448728716075162),(1620,133606435012778),(1622,131955221250102),(1624,11806479192865420779552),(1625,117269494144196338226946082),(1628,3357703773920434716701),(1629,11806208973589042167833),(1630,122105197422654854925770786),(1631,12215189558),(1632,101167352119342),(1633,133604555538579),(1637,133606435135701),(1638,71939720181062681064751242),(1639,999920078253801619),(1641,193528878268448),(1642,3394610785512663367712),(1644,869291496448450713),(1646,1094478076094660755),(1647,7637771781922016583734),(1648,601707171482019217629267410998),(1650,869295894964723857),(1653,869296445123141686),(1654,986376289995858059),(1656,999912930018713742),(1657,14631108698),(1658,626466576841461225469494444186),(1659,8191075032089131925643),(1663,1094500068474699926),(1664,19647258443765338347929626),(1666,873796744135131270),(1667,8966135548799832473746),(1668,133605831172274),(1670,8966135553747634798738),(1671,101167352111254),(1673,8781668101465398689926),(1674,14899937475),(1675,8892402621749917139120),(1676,824246703410528401),(1678,102815075917971),(1680,133606300934298),(1681,15168299174),(1682,1957934),(1683,1026937276964856002),(1684,1017927327454445702),(1685,9335151499467107565724),(1687,1818670),(1689,130857454657702),(1694,8191075032089131860107),(1696,113262583488576),(1697,131951059927119),(1698,13892837515),(1699,927828394320977935),(1701,131955221332032),(1702,106114214731921),(1703,113260301787166),(1704,15369617521),(1705,7600896314770914394139),(1706,8855274911783164182555),(1707,1585335794216992797),(1710,131955221053470),(1711,9298240007917839073450),(1715,16107503695),(1716,1071982067452338344),(1717,1080944184179867727),(1718,1080977170065604742),(1720,16108003534),(1721,131951999180830),(1722,102264245706810),(1724,12483625018),(1725,113262180835386),(1727,11275583518),(1728,12886278208),(1729,1135043461848514738),(1732,7084391984856363483200),(1733,105562780868672),(1734,1094505567106941094),(1736,1071958427885191337),(1737,999886538719502471),(1738,1094495116645810315),(1741,102264245985338),(1744,131956026753114),(1745,1094496769939726471),(1746,76171182126840291433988236),(1749,999887088878067859),(1750,1585335794418778144),(1752,70730351788228314701971594),(1753,8191178614879823151238),(1754,100617260753031),(1756,824246152782291087),(1757,986391685037899935),(1758,129208187142310),(1759,4503205015900996322278172613755014),(1760,138555109589116),(1761,9298276039463033053394),(1762,138553096110173),(1769,113259898404881),(1770,55617118610871343442477204),(1771,131955220938768),(1774,67103352927907749632868498),(1777,71939720181063231424766118),(1778,8781704123665549222057),(1779,1085464827579736094),(1782,12765628834750780792858),(1783,136905372827824),(1786,86871082917918),(1787,14698537099),(1789,8191345281055680061597),(1790,1121530463204679849),(1792,1121528811319795872),(1794,1135026963468754974),(1796,1026941125657837718),(1797,131951596527640),(1798,1071953480082833547),(1799,120410416005267),(1800,124806986326186),(1801,15772401839),(1808,1818799),(1809,869294795520090166),(1810,7600878300365559554063),(1811,716156463526002742),(1812,9335115471768258035868),(1813,9334975844786243772557),(1814,106115288473654),(1815,1695886),(1817,16175055023),(1821,86871888822305),(1823,5111761502069282085085689812615227),(1824,138553297944777),(1831,2398328957001978265617),(1832,864776894657339417),(1833,9150666055327558205606),(1835,15973703839),(1837,11275468816),(1839,101167352135855),(1842,16644374648),(1844,13355924648408021327914),(1845,1139547607406141609),(1846,986394431937814670),(1851,1859752),(1857,134156727894235),(1860,1012654900665982928595003260938),(1861,8191345281055143190685),(1863,1085463728873414798),(1865,129758144315562),(1867,1094478076094898346),(1871,1026921882392518791),(1874,5829869268256850755614),(1875,102816686727315),(1877,125356675096726),(1878,136905372721303),(1884,11585118260681968443421),(1885,1121530463204958401),(1886,136904432885943),(1887,133605361016971),(1889,11275534360),(1893,15302221992),(1894,73450877617735296687448270),(1896,14966014030),(1897,13825802318),(1901,1139547611231748280),(1902,16175186149),(1908,9187564040474582171816),(1909,2312459641490674747247342876098591),(1911,8633913996085943459883),(1912,623994324130717167960246534278),(1913,85772108693537),(1916,225322920576877649162462814222),(1917,1135043456009175133),(1918,136351925035066),(1921,136355548913776),(1924,864770297587572761),(1925,12322780866295170981919),(1926,869298093987979409),(1928,8191075032088930541703),(1929,11806425149670160719904),(1934,138555110088899),(1939,14966653006),(1941,14942425704639981224002),(1944,66497856761726133561598091),(1945,837770698042949747),(1946,136349106462736),(1947,7084261373319203307553),(1948,1135020366264770638),(1949,8966117539901095764115),(1950,66498483964537087903039633),(1951,623996742166607659126263726214),(1953,130854971424942),(1958,10588723865274101784601),(1959,1558295504352665629),(1960,1139547611097555120),(1961,8191142586083274047633),(1962,4612208486017848016928),(1963,8929174493463661822102),(1964,1711436585662898236),(1965,136905372819661),(1967,1360184397399375886),(1969,1135039057962598493),(1970,133056477839526),(1979,58639839069354975732777094),(1980,7084391984306607669281),(1981,66196547657538609962229900),(1984,86441553765684210439553055),(1989,125356607864982),(1991,122059884773465),(1994,7416311777693990502540),(1998,131957100494954),(2002,8191178614880561479833),(2003,4612231004564197171232),(2007,1002758937318736161087940681743),(2008,8080601732130087682126),(2010,136905573728425),(2012,1085498367650635921),(2013,7158165463545855164550),(2014,138552290541681),(2015,138554572914812),(2016,131955221004312),(2017,10551893420373096783894),(2018,8781474434036165386382),(2019,53198639728292136364368008),(2021,133605830647955),(2022,9150639005139001606187),(2023,136903023337550),(2024,1445717610041507888),(2025,1085492866535792785),(2026,83572547919905),(2027,856725236946700783730016108570),(2033,105564390826015),(2037,8966144560946687983763),(2040,8781677101517358022798),(2042,1135026962529230864),(2043,614076899472173896322188918918),(2044,8191345281055344517259),(2045,932333094467477639),(2049,9298239962829606625341),(2050,8855419025868774957083),(2052,125356876300442),(2054,1121522214183026840),(2055,8855279415932480438384),(2056,1080980472493310064),(2057,133603750527158),(2058,1414215499172503602),(2063,136355146809450),(2064,12765561280206010277919),(2068,981890282486972449),(2071,1053947876525031457),(2076,14056981969858187427872),(2078,95664692748331),(2085,15973335193)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577122 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x351c05dc3051065 0x2d41bd846d0b0a 0x1f82116c58702c6 0x9661e88bad0c9e) (w 0x2d441983051be9 0x2882163c58702c6 0xd263c9874f07ce 0x141c59983671342)) (q (w 0xa1413e83050b8e 0x161435b883305c2 0x161c18a85d30afe 0xa1476d828086ef) (w 0xddc12c85d30afe 0x161405e80270052 0xd2c02780b506f6 0x174c35b863f02c6))) (q (q (w 0x8b41638163016a 0x9661dc8a04845b 0x13a415b859f14b1 0x1adc12c830b049a) (w 0x8b40dc8593017a 0xdec2368029062a 0x9c0b1840b016a 0x15fc2c3834b009e)) (q (w 0x9c1bb86430b0a 0x58c05a837b0052 0x393c7dc87ee845b 0x2394407810f06c6) (w 0x11b41168853116e 0x2d42e9837b0052 0x161c2c286b7004e 0x1b4c0b1402782c6)))) (q (q (q (w 0x9c64580b5804e 0x378a116c58502c6 0x299a126c6b70b9a 0x2f42c28aaf0cd6) (w 0x96605a8027016e 0x35ca126c2f50499 0x29dc0f789f108ae 0xa0605b86430542)) (q (w 0x37f215bc3b913e1 0x6e415b85d70cd6 0xa041e9838b000a 0xd2c12c824d08da) (w 0x161c2bf85850c86 0x58c0278593017a 0x8b405a8027016e 0xfb433381ca800b))) (q (q (w 0xfcc1d783d91eaa 0x197c2e3825104fa 0xe0c34a851f0a0e 0xeac15b85d71912) (w 0x15fc23680b70d6e 0x190c0dc8d5d0b0a 0x2d42c9857f0b0a 0x93423680b7045a)) (q (w 0x9c2c3804f02c6 0x7e47e040bd800a 0x2d42c280bd1aba 0x24ca05ec587045a) (w 0x3714456828f1356 0x1f8402a83af079a 0x197c32785c708da 0x1a5428f85070452))))) (q (q (q (q (w 0x1adc2eb8c890706 0x2d400280bd0b4a 0x15fc0278163004e 0x180c80f40558b0a) (w 0x296c183838d1866 0x25ac54a878b139e 0xf345b141639b8a 0x161402a807b02c6)) (q (w 0x2dc11680b50b26 0x15fc0278587004e 0x16146ae80bd000a 0x13c2cb80b50b0e) (w 0x9e08e80f6800b 0x291441483c511bd 0x15612e8916809f 0xb7a03dc0051c65))) (q (q (w 0x250c2ff40b58782 0x184460740bd8bee 0x11d42a6806b1d26 0x18441588e9282c7) (w 0x58e2b5816308d2 0x19720dcc4f3190d 0x152c68280eb0476 0x13545a284750a2e)) (q (w 0x55a0e5c0050cea 0x2a62114c045042a 0xab41a7422d8136 0x9661b98590849b) (w 0x1a9419982bf0d85 0x9761f283e304ee 0x145a140c4450579 0x35fa147cb451d4a)))) (q (q (q (w 0xa4c73442b185ee 0xaf60028524856f 0x173c30f81b91829 0x4a41bf8c1e8373) (w 0x93e6a6824e858f 0x239217ac66b15c9 0x2472183c831076a 0x244134430b853a)) (q (w 0x239a134c6b700fa 0x7121a5c81106c6 0xd7c5d5434f81ce 0x20ea1aac3550212) (w 0xea20f9c85d03e6 0x147c6d642b7856e 0x12ac03487f286e7 0x16421bbc9731312))) (q (q (w 0x1e2c1f283e30502 0x1bec4b186f30e8e 0x2af4000437b876a 0xe1e2fa83a88707) (w 0x38821c5c0051109 0x1ef40b2438d800a 0x3ac4f942f585ea 0x165c7e543ab863a)) (q (w 0xed44b883c88773 0x133c29785168783 0x1f2459643d5800a 0x165c00284371872) (w 0x1435c43d98c4a 0x11163698e7687e7 0x115e3ff82071015 0xe6a246c4490ba1)))))) (q (q (q (q (q (w 0x9fc6c044e9951a 0x19ec47944fb9d4e 0x1fa425a8a1289fb 0x26bc27d84ff9b72) (w 0x13ec61384fe89f7 0x363227dc135135e 0x15fc6d144ff8c4a 0x37bc13e8ee88a1b)) (q (w 0x30e4216427d8d0a 0x47c0f2458d9996 0x3c081411f8136 0x160c7888b1e8b3b) (w 0x18ac63645838302 0x16863158b5a8b3f 0x13722cfc5cf0b3d 0x16146478bcb06b2))) (q (q (w 0x31ec2d0826b000e 0x25944b643598b3e 0x1c13244dd983a 0x167e6e18b4484cb) (w 0x17062e1828d1ca5 0x1eba2e1cacf1d75 0x34322e3c133025a 0x33fc415818f032a)) (q (w 0x3a0c3e083a88b93 0x1354002854b1a0e 0x5f404a81e48b9b 0x17460518e2e82fb) (w 0xb42e9c00516a1 0xb22f2c67f0bc3 0x17d633f85e98716 0x17d44a88e2f12bd)))) (q (q (q (w 0x330c3d745f78cfa 0x257c05680a90b8e 0x19fc016867d0bee 0x171c1c58c328b8f) (w 0xe2e19c867f005a 0x21822e3c123065d 0x622fbc67d0716 0x4b40998b9b0412)) (q (w 0x19dc73b86848bff 0xdae1db836a8c1b 0x19b428b86050d2d 0x1aa2307c005099e) (w 0x25b230dc66b0db2 0x4b4589462f821e 0x18e600284a28c6f 0x40c4ee800100b9))) (q (q (w 0x303c347823b15de 0x404c32c8d071386 0x140ed81df0642 0x4cc282852d0a6a) (w 0x34f44ee405d825a 0x19644e1868f05d6 0x1414683823b0642 0x18e402e812d0266)) (q (w 0x17d40e785f7000a 0xce433f802d0722 0x40e2fa8a9880bb 0x16942d583210cb5) (w 0xce4282812d00ba 0x1761c8867f005a 0x79c0bd83210cad 0x196a0edc0050426))))) (q (q (q (q (w 0x1940cf84d901e2 0xbac00281e703d6 0x35c42e4839103b6 0xb402e85f50c72) (w 0x27720edc3390cfe 0x36920efc39105d6 0x7ac1fa826d0362 0x1a3c0ef821303ce)) (q (w 0x286460781db0cd6 0x2d446b885c90002 0x18e402e85f5000a 0xb419c81cf0bee) (w 0x1444041db8cfe 0x14743268eba83bf 0x76c0ef86b90b72 0x19fc016800500ba))) (q (q (w 0x1ffa02ec1cf0bee 0xd2c1b1839902e2 0x1d3c36883e30676 0x38fc2c88a450f26) (w 0x17ca0edc5f51b8a 0x272c3c584b314b6 0x24c48b41df8b22 0x26643bc84b305d2)) (q (w 0x1efc300846d03be 0x17d400081db167a 0x73c2fb85350a3e 0x165c2c9805d0672) (w 0x18da049c67f005a 0x2b4054823b09b2 0x64c11d41df9c5e 0x17245778133025a)))) (q (q (q (w 0x9b62d2800509aa 0x14099812d1459 0x303c13680930bea 0x17dc0ef840b0b4a) (w 0x19fc0168339039e 0x5f6108817c8697 0x24c2fa80051532 0x102c2d28c0f04da)) (q (w 0xce40e785f703be 0x16ae1a5867f005a 0x1a54145822d0081 0x17d473b85d704c6) (w 0x19340e785f703be 0x16ac11d84410a3a 0x19fc01680050696 0x7261eb81c88083))) (q (q (w 0xe44081821100f2 0x24c0bd800100ba 0x102c2d28c0f04da 0x1040e785f703be) (w 0x8b633f802d0672 0x126407389290389 0x17d41168b3d1386 0x9b4049817b0002)) (q (w 0x77c20585a5181e 0x10426c81cf0bee 0x10633f802d0672 0x76a049c0a11531) (w 0x147c0f68acb02f6 0x145a8805d0a6a 0x73c2fb80410d52 0xb426c812d1626))))))) (q (q (q (q (q (q (w 0x4b458980930cfe 0x17d433f802d09b2 0x2c60588e2e8127 0x76c0818ad71ad9) (w 0x343405885d30c36 0xb4002899d0126 0x147c2fa83910cfe 0xce40e785f70a6a)) (q (w 0x21ba049c04100ba 0x1d6c3a287b70ec6 0x1972073c9db0f22 0x1e426c817b069e) (w 0x2ecc8068c0f01ce 0x76c108901315ae 0x19fc01680050002 0x14d428f85f50722))) (q (q (w 0x17419c81cf0bee 0x176049846d0082 0x63c526812d1c11 0x20da081c4d51a1a) (w 0x174c02e41db8c56 0x40c04981db0c36 0xe440e785f70082 0x2a6419c867f005a)) (q (w 0x17d4020809303b6 0xe3401640418672 0x34f2049c67f00bb 0x181434c41038426) (w 0x10b442f8514845b 0x11da1a5c005181e 0x161c6d5434f8c5a 0x3a5a23bc213071b)))) (q (q (q (w 0x18a46af45ab87a2 0x8640f445d38556 0x181614383f88be7 0x345a31bc3cd1565) (w 0x604184463985c2 0x20610d80808613 0xd5a10dc62314e5 0x10fc244462386fe)) (q (w 0x2dc6c484fa887f 0x2dc3558d8089f7 0x19267088e5e8c7b 0xb6447582850f95) (w 0x2dc15582670c5a 0xdc2198fba8c9f 0xc6405a88e50c9e 0x99c4c8862d11c6))) (q (q (w 0x2dc155863d11de 0x34c548886e816b 0x27cc653864901d6 0x18b405b82ab016a) (w 0x29042898e32816b 0x2dc2fd830f0c6a 0x364413382d913e6 0x1a404b862d1cbe)) (q (w 0x4bc05b886f1486 0x99c05340d393e6 0x2dc06982ad11c6 0xa346c040d39b6a) (w 0x3602146c0b718aa 0x2dc356828d0512 0x23ac3e5428d84ce 0xa3425280b701a6))))) (q (q (q (q (w 0xdf450f40b5816a 0xa3405a8c550f96 0x2dc44b88eb01a6 0x348c6a089be816b) (w 0xb413383390cf6 0x2dc44b80b50b32 0x2ac15e886e816b 0x2d405b8897015e)) (q (w 0x225c03d80b4815f 0x2bc4728abb016e 0x362a03dc0b70fd2 0x2be05b88ef016e) (w 0xb7405782f91b01 0x225c316826700f6 0xbdc6c0407b816e 0x2be03d80b7112e))) (q (q (w 0x1f0c437831d014d 0x1ec05782d91c1a 0x225c133862d016a 0x34ca03dc0b711c6) (w 0x10ec1bb40a78c56 0x2d61888e5e815f 0xb2057c62b015d 0x161c23c40d389fe)) (q (w 0x154c2aa89fc851b 0x2ecc1c6880285b3 0x16740a842dd95ae 0x11e40f782dc82a3) (w 0x3f541ee8457051a 0xc3e2fa8e0a851b 0x15b42b48c0f090d 0xdde684802c8633)))) (q (q (q (w 0x3b0a0e5c58d0395 0xc3c407443387da 0x319405b8807157e 0xc3e5d98803012a) (w 0x382c05b85f5100d 0x4b40f580a3101e 0x202c0f78e3b061e 0x38c016430f851a)) (q (w 0x1f9404188b681c7 0x1fec041892288af 0x21840fe87fa88f3 0x13fe32e802c894b) (w 0x2da2289c9c30059 0x459e45698afe 0x17ee0d389ee8b3b 0x202a31ac05700f5))) (q (q (w 0x824401463d851a 0xbdc7f182b08c93 0x193e22e89468563 0x194635b82f7097d) (w 0x196e0bb83b70731 0xb232ec3430739 0x13540164661944e 0xc96321832489ab)) (q (w 0xb232bc6570059 0x196401646558caa 0x165e2cb802c8cb3 0x1662333c9ad0059) (w 0x194c01645998c86 0x1936326802c8ca7 0xb2335c66b0059 0x134c01644cf899e)))))) (q (q (q (q (q (w 0x136e26d802c89a7 0xb226cc4d90059 0x19b4016431b8636 0xc7e18f802c8cdb) (w 0xb218ec31d0059 0x2bc40164687957a 0x1a665b3802c8d23 0xb2355cb3d0059)) (q (w 0x2284016457b8af6 0x1b0e5f4802c8d7f 0xb2365c7570059 0x211c01646cd90e2) (w 0x1b663218be68daf 0x4c2389c95b0059 0x310c01641318c86 0x1cee62d802c8e67))) (q (q (w 0xb239ecc610059 0x25d401647419926 0x1d6e610802c8eaf 0x30223bacd0d0059) (w 0x17f401647798c86 0x163e2c7802c8bfb 0x1f423c0cce10059 0x337401647838c86)) (q (w 0x1ef66c1802c8f13 0xb23e0ca250059 0x3a0c01647c395d6 0x1f8658e802c8fa3) (w 0xb23f1ce970059 0x3c7401647ff97ee 0x20963218c8c9023 0xb2415cedb0059)))) (q (q (q (w 0x348401648339d7e 0x210e67f802c9073 0xb2226c44d0059 0x2e4401642a18542) (w 0x150e2a1802c908b 0xb2423cca90059 0x190c27548599e76 0x1b8e32186e289d7)) (q (w 0xb2438cd950059 0xbbc0164873986e 0x1c56321871485df 0xb2440c6431ead) (w 0xa9401648879e7e 0x22367f5802c854b 0xb23e6c7cd0059 0x190c02448979f96))) (q (q (w 0x6000802c8093 0xb244ec8e90059 0x3b3401648139026 0x19d633a802c913f) (w 0xb2450c9350059 0x404c0164487890e 0x1a9e353802c9147 0x3d9238cc7190059)) (q (w 0x2b6401648a98c86 0x1aa6354802c9157 0xb2159c2b30059 0x1ab401648c3946a) (w 0x234e623802c8d5b 0xb2012c0250059 0x214016435186a2 0x23563218c6e810b))))) (q (q (q (q (w 0xb22f8c5f10059 0x3bc01645db8bb6 0x11ce321847281df 0xb2292c5250059) (w 0x217c01645a98b52 0x235e62e802c90bf 0xb20b2c1650059 0x1401643838706)) (q (w 0xaf615e802c800b 0xb205fc0bf0059 0xfcc016416f82de 0x186e30d802c87e7) (w 0xb22d5c5ab0059 0x190c0dc43d987b2 0x17262e4802c8373 0xb21dcc3b90059))) (q (q (w 0x77c016458d8b1a 0xd2e1a5802c83bf 0xb2116c22d0059 0x183c01642f585ea) (w 0x190e570802c8c1f 0xb21eac3d50059 0x167c01643ab8756 0x9b6136802c8b3f)) (q (w 0xb22e6c5cd0059 0xc64016450d8a1a 0x72e0e5802c8633 0x1e8a016c59d0059) (w 0x167635b87cb1cee 0x3c223d1c87f11b1 0x161c28d48db8416 0x2460787f291d3)))) (q (q (q (w 0x36ca3f9c00f002e 0x13546d848eb8b0e 0x13dc0db810691e3 0x136428b80f7029e) (w 0x4b468e831f0f12 0x23ac43440f78b0e 0x53e17b8010820f 0xa320dbc27b0091)) (q (w 0x14d402442f78416 0x185e713861689ef 0x2dc43c4c9891959 0x22d46078495091e) (w 0x32fa24ac049117a 0x18b435c8507128a 0x2e1a479c04911d7 0x32fa1e2c3c50aca))) (q (q (w 0x12443c44825904a 0x98c45448ff8c26 0x23fc357868d0882 0x1ac47fc8869197e) (w 0x22f445a8c0f0afe 0x3c4c170837884c7 0xebc1e788b11422 0x1ac62c887930e9e)) (q (w 0x156435888ff0d69 0x125428f82631172 0x22d460788f308da 0x14d44038203117a) (w 0x1e744584263904e 0x231c46083c5061a 0x14d4403820304c6 0x20944584495904e)))))))) (q (q (q (q (q (q (q (w 0x1e4c3a784950582 0x80c13188c71aae 0x209c28f8535100e 0x98e02488f308da) (w 0x1242cc861304f9 0x278c64e427d918e 0x32e468088b902c2 0x81c13e88c105d2)) (q (w 0x22bc41383b50a3e 0x11b41318eef118e 0x18441ee8e2884fb 0xb8417483788583) (w 0x12416085511406 0xed428f846d04fa 0x231c13188af104e 0x22e42bf8e2084fb))) (q (q (w 0x223a160c8270ab2 0x3272088c1670222 0x230408888490162 0x1c0c37b830d07c6) (w 0x280c3c982e10e9e 0x14d440382c10b22 0xed428f82070092 0x9f413188af104e)) (q (w 0x22f460780488163 0x5b41174111916a 0xe6417482ed1572 0x230436889f7072e) (w 0x1e4c3c686630c8e 0x355c4568277078a 0x15945a08ca10092 0xed428f88bb040e)))) (q (q (q (w 0x2c413188af104e 0x10845a740b18222 0xc3417e827a82db 0x161471081da845f) (w 0x9f646084b3116e 0x22c40248599045e 0x161464e422f8162 0xb065a488c11c42)) (q (w 0x177414984591d25 0x1e2c36889cf073a 0x156432585910f26 0x58a176c17115d2) (w 0xb0417688b90afe 0x98c457851f0c22 0x209c10180b11162 0x22f445a8049181e))) (q (q (w 0xc4c5a840b1845e 0x27dc32387c51d72 0x1e3445686d1139e 0x355c2b287930f16) (w 0x8bc05888c70776 0x22bc413851f0406 0x13dc40340b184c6 0x124c60740b18162)) (q (w 0x13b407481c5005e 0x22d445e8e8b1bf6 0x122017c0b10316 0x22f40178bfd0a62) (w 0xbe27b80b1116a 0x15cc35a84991789 0x1241e88c0f0a5a 0x3a605888b5117a))))) (q (q (q (q (w 0x1e45b889891531 0x2c45e284930932 0x14b445e88b5181e 0x286c23641638092) (w 0x335446084591e26 0x1a944588645170e 0x155c1d783cd1eaa 0x27dc3c9874f0092)) (q (w 0x1e22117cdad0f1a 0x8bc0b1848f0372 0x231c0248c0f0a62 0x13dc40381f901d2) (w 0x22d445e802f1172 0xbe42480b10a3e 0x424262844f0a39 0x25b4810807d08ae))) (q (q (w 0x125c45c89891346 0x14d4607856d091e 0x1e4c3c58703139e 0x2124058851f0b22) (w 0x22d42a8802f115e 0x305c458402f917a 0x3a60fc81ff100e 0x32fc711804b0e09)) (q (w 0x201c45887e50382 0x7e40ff81fd01d2 0x12442480b1005e 0x2c61018826805f) (w 0x3a645a88bd17b2 0x2ecc23b8ad710d1 0x18ac2ef41638b0e 0x230425988b7086a)))) (q (q (q (w 0x1f9441383d313c2 0x82410188491162 0x3a40f781f90416 0x388c67240e9900e) (w 0x8143f241b99c5a 0x7d442480e90372 0x2caa0e0c2071162 0x83442488b11c5a)) (q (w 0x70441380e903fa 0x47c04d806e845f 0xb0603a8e2684c7 0x189a176c1e5018e) (w 0x98c36e82ed012a 0x22f445a8bd9009a 0x31c16081e284c7 0x98c01480a100de))) (q (q (w 0x22f445a8bd9009a 0xf4c71683f480df 0x1bc131c7d31162 0x704413822f0fca) (w 0x98a037c1ef01d2 0xa142b140e983de 0x389c11481550d66 0x1d436e81ad0362)) (q (w 0x6e406680c705da 0x25404d86168363 0x12c65f41b18362 0x19447e38e268383) (w 0x32fa0f1c0a103c6 0xa40f186dd02d6 0x7bc07481c10362 0x2122037c8bd00de)))))) (q (q (q (q (q (w 0x81c0fa88b10372 0x201a037c06f104e 0x3c32058c06f0162 0x22c2074c3d31c46) (w 0x1bc40380e90416 0x7e442440b18162 0x1be03788070162 0x1bc3f281fd1091)) (q (w 0x82471688068163 0x2c403787e51656 0x2c410688b08163 0x209a058c06f0fca) (w 0x1bc3f280b1040a 0x353405084be80df 0x3392050c6b70052 0x7ac0728e2d14fe))) (q (q (w 0x364c7138869065e 0x201c45e81ef0142 0x212410287e50406 0x2ee2050c82703ea) (w 0x7d442480a1012a 0x80c40382050fca 0x388c06740a1904e 0x28410388b08163)) (q (w 0x388c45840a1904e 0x55471380e98fa6 0x1f4c45841b183de 0x6c40d68e2305da) (w 0x7bc06380cd00ea 0x47c3e940cd8142 0x3fc1f888691162 0x1d40f781bd035a)))) (q (q (q (w 0x26c43441b18142 0x7bc05841b9812a 0x22c46a6801483c7 0x22f471388690fa6) (w 0x3340f78155006a 0x71401783828407 0x1d404c806900ca 0x7bc0af8203012a)) (q (w 0x33a017c0cd0142 0x3a401781ef0362 0x33401780ff0372 0xe340dc402f8142) (w 0x78c45887d3018e 0x22d445e897700f2 0x21a2066c0a103de 0x55c07f81ad023e))) (q (q (w 0x1d406681ef1c4e 0x38b445887d30142 0x389c3e940e9805e 0x47e0178ceb1162) (w 0x22c408f80950fa5 0x7bc063802f19d6 0x3a4063402f81d2 0x6e43e9411f83de)) (q (w 0xbc0ab80ff023e 0xbe05080cd03de 0x3a401780b11161 0x21a2017c1c103de) (w 0x7bc7fd86dd13f2 0x1f940fe8849041e 0x1f9464c80a1005e 0xca465f402f805e))))) (q (q (q (q (w 0x161c3e940b183de 0xbc01480b11162 0x3361888658805f 0x212410481630fc9) (w 0x82c45881ef03f2 0xbe050802f100e 0x286458836701a9 0xbc45883671839)) (q (w 0x18fc142838881d3 0x165c2e9411f9666 0x6b61e6838682c7 0x15fc28a41b1843e) (w 0x340098f368373 0x1be33f806e8383 0x420f1c0170995 0x7f400c42038702))) (q (q (w 0x1be05b806e841f 0x1c0098d271a25 0x2b5c5d9886e8453 0x236c117c587071a) (w 0x98e0f783150c7a 0x3f5433f88a5005d 0x1bc18a82630b0e 0x82c728426383de)) (q (w 0x1bc13182c18c7a 0x98e2c3830e80df 0xbb672d82050991 0xbf678982e91fa1) (w 0xddc44b80ed1085 0x1c343f2430f8eea 0x22f425984b51182 0x14dc22685c48627)))) (q (q (q (w 0xec38987570d52 0x152c0cc8781024e 0x1428e88bd061e 0x2cfc6ab438989aa) (w 0x5844248389118e 0x37ec2a58753104e 0x1428e8109005e 0xc3c389851f09aa)) (q (w 0x303c2434389917a 0x135400288b515de 0x388c112439d917a 0xcc22b80c70192) (w 0x42403e851d147e 0x212401781d103a6 0x16443c5819512c6 0x125c3e185db0a3e))) (q (q (w 0x62c0cc857d0f02 0xbc34c839d02c2 0x22f418784d5000a 0x2b12112c6cd0aa2) (w 0x16442b587931686 0x21243e1851f044a 0xbc0cc81950f02 0x22f418784d5000a)) (q (w 0xf42e242258aa2 0x210c41c80051586 0x173201ec4d5117a 0xe7401e88691066) (w 0x22f41878377063e 0x584112403d8d9a 0x124c189403d807a 0xcc3ab842d116e))))))) (q (q (q (q (q (q (w 0x14343e18439087a 0x152c1c481990f02 0xddc187803d0cea 0x135400288bd116a) (w 0x14dc5b88c9e807b 0x22dc220851d024e 0x10842138c4108c6 0x135400287c30cea)) (q (w 0x165c52e8af8844b 0x1354002850d007a 0x145cf4225844a 0x3334449431389aa) (w 0x21f42dc807d1c4a 0x118c23488b70be2 0x10bc22584f5085a 0x212428e86430cb2))) (q (q (w 0x21640c780eb01e2 0x584036822510d2 0xbc33a854b08b2 0x135400288bd116a) (w 0x197c0664225807a 0x22bc1dd88ad0732 0x15ac41388c7005e 0x7440848ac50ada)) (q (w 0x140b08bff1092 0x1e4c368870309aa 0x147c01788bd0b22 0x231a066c2250aa2) (w 0x1f942b7886501d2 0xbc58784b5104e 0xc7e72b884881d3 0x424607897701d2)))) (q (q (q (w 0x33441c884315de 0x1d3c26a8005115e 0x22f42c887930e06 0x154428f802f116a) (w 0x32b430f88b7044a 0x1f9443280a0819b 0x74425a81d500b2 0x303c4bb8109100e)) (q (w 0x151424788391086 0x1d3c45988671176 0x16443c986ed0e06 0x147c01788b5117a) (w 0x212445b82250aa2 0x286656861f1cae 0x1f947128a731125 0x12d40e9850d1586))) (q (q (w 0x1cf444a81610476 0x395c42480a10706 0x22dc656861f019a 0x1c0c01e84d5000a) (w 0x147c01785910f26 0x17ba050c2250aa2 0x210c11d8109025a 0x1c0c01e854508e2)) (q (w 0xbc45e85910f26 0x28411285510a3e 0x2122066c50d00fa 0x263c0e9823b031e) (w 0x1434066868702c2 0xf400284a900fa 0x22f42c887930e06 0x8942a8851f005e))))) (q (q (q (q (w 0x286050862b0142 0x33605084d516ed 0x2302074c5970079 0x2c3c259884917fe) (w 0xbc35187d70e06 0x1432181090aa2 0x209c1dd80cd116e 0x10dc2b388c717fa)) (q (w 0x89445e80a10e26 0x8f418f4389916a 0xe2432f86590622 0x22cc43388bb115e) (w 0x231c5fe882709aa 0x28438984370ace 0x89645a8225117a 0x1a43cf82df1125))) (q (q (w 0x21a444a883308b2 0x89472b84291092 0x135401780e90b7a 0x1c4c21787c3007a) (w 0x1405086430212 0x1c4c2dc80cd116e 0x230201ec03d0142 0x76a050c599036e)) (q (w 0x262408884650b32 0x23047ad80a0819b 0x3272050c0490222 0x28647580a1019a) (w 0x28408884f702d9 0x21ba066c67f0143 0x83443740e98f2a 0x11c0aa41118032)))) (q (q (q (w 0x6de17c860c808f 0x8360278ac111e9 0x169c2d28c4d1aa1 0xb7e1bf89c0844b) (w 0x3b74112c2251271 0xfda112c2250c3e 0x26479b42f9879a 0x102405743118f36)) (q (w 0xc7e28280af8b0a 0x18e031806d0389 0x2322036cab507c9 0x6b2027c20d009e) (w 0x83c3bb41ad844a 0x7bc031872e841b 0xe260558cf080c7 0x2dda081c0a90205))) (q (q (w 0x119c4c4431f863e 0x4e4009831f12ee 0xc7e11280b7000e 0x2a641cec3010e09) (w 0x5344bb80770022 0x2dc00381390026 0x181203bc225063e 0x1c09c814b043a)) (q (w 0x894008414b816e 0x57a0a5c14b029b 0x4e410e814b0406 0x89403b80b7000e) (w 0x443398a9880ef 0x2dc0038139063e 0xc7c54c414b844a 0x52c0a681bd073a)))))) (q (q (q (q (q (w 0x1c09c8077028e 0xe044e64077816e 0x4e403b8011043a 0x4611280b7000e) (w 0x1de1128c0f1bb9 0x10b20a5c2250349 0x8944bb415f844a 0x8761128566834b)) (q (w 0x5218fc2251621 0x8940054015844a 0xe761128c0e8017 0x2ff21dac2250e65) (w 0x8943a043c5844a 0xfd61128bec87e3 0x1f2a1fbc22517b1 0x8943da442d844a))) (q (q (w 0x11361128cf4886b 0x35a2227c2251c11 0x89474f4457844a 0x11961128ac488c7) (w 0x210a233c2251d55 0x8948044477844a 0x12561128eca8927 0x223224bc225189d)) (q (w 0x8947f844a9844a 0x132e1128fd2897f 0x3e2a243c225090d 0x89426f44ed844a) (w 0x13d6112883489bf 0x19da111c2250445 0x8943fc44f7844a 0x59611281648a6f)))) (q (q (q (w 0x6aa1c3c225070d 0x8942e441ab844a 0x158e112858c8a8b 0x18321a5c2250695) (w 0x8940e54567844a 0xc6611283188397 0x1fca2b5c2250ca1 0x8940a74573844a)) (q (w 0x6c611281b0829f 0x80a0f1c22503c5 0x8941144203844a 0xc3e112830e8453) (w 0x52a0dbc225036d 0x379422b414b8c3a 0x19fc002422587f2 0x50c246814487f3))) (q (q (w 0x2b741f14485890a 0x1d1c1ef875d091b 0x3c4a1efc2e50f9e 0x232c5c288e10fb2) (w 0x5842f58293053a 0x1d1c58081d31226 0x1c944bc8aa50d9e 0x163620183ff0e42)) (q (w 0x19ec1ad837d121d 0x22cc1a883ad085a 0x16961288109068e 0x23842d287d91389) (w 0x19ec48745a5970a 0x23dc01283590b4f 0x1f0c1da890e8b8b 0x1714459867f0cfa))))) (q (q (q (q (w 0x65c2c081990e8a 0xfec1ff854111f6 0x28bc1b088f70802 0x232c0b081d30df6) (w 0xb442d2858d1352 0xb3c14989a91196 0x19ec1a843618b1a 0xd1c0b080031166)) (q (w 0x7540e986330212 0x1ea452d87030f62 0xd8448986031602 0x16344d482d11196) (w 0x1034207840307fe 0x111413d40038822 0x2be0578b7686c3 0x13e40e54403873a))) (q (q (w 0x1b0c40287d102be 0xffc1d141cb8b2e 0xfe435c43a38802 0x103e25988f6881b) (w 0x17d4483840d0c56 0x10462598906881b 0x150c06184f71ca5 0x165c31681630556)) (q (w 0x58e63d88f68187 0x1a1a155c9070966 0xaac3108471131e 0x3a3c44c4445800a) (w 0x1fac43e809109f3 0xff40b08065096a 0x213c0ff82ab07fe 0x103445980b711c2)))) (q (q (q (w 0x1fac3cf84f88a83 0x1a1c0848069096a 0x213c0ff854108ee 0x2dc47083ff07fa) (w 0x20cc155840d1166 0x21c2222c44511ee 0x10344598445026a 0xaac1fd81ca888b)) (q (w 0x103444d88b28397 0x2f7a27cc00509aa 0x187c23d851d1882 0x1d1415e812f10e6) (w 0x22cc33a81cb09f2 0x135400282ab081a 0x18e45d041cb888a 0x187c28f88cb105a))) (q (q (w 0x1cec2548197030a 0x22cc05b88e107f6 0x154400282ab081a 0x11942b6819a8953) (w 0x2b0c09b84770af6 0x1420688b30e8a 0x12a40e5844509aa 0x38ac57c41cb8396)) (q (w 0x244c0648b69043a 0x54c1158b410996 0x20b41ae81eb06be 0xfc019803905b6) (w 0x60428f843d0896 0x190c28e873f032a 0x13540e5813508ee 0x2dc47083fb000a))))))))) (q (q (q (q (q (q (q (q (w 0xce155840d1166 0xc340b282851055 0x301c1ce40398b9e 0x10420e5c66b05ea) (w 0x1adc012822b8bd2 0x234a155c40d1166 0xfca16dc3af02c2 0x7ec3f542ab8556)) (q (w 0x23da0fdc84f09e2 0x2640fd44119c5e 0xffc208807d0152 0x22cc05b88e10802) (w 0x232c01988fb081a 0x13c204cc8f70556 0x238420083ff03fe 0x23ec20688b3016e))) (q (q (w 0xce15588cb0066 0x213c05685250e89 0x1034459807d0066 0x104404c800511ee) (w 0x221448340338456 0x26647b85870966 0x2c4c6a280f50e89 0x19ec487809906b2)) (q (w 0x103445981350066 0xd7413f84f68133 0x22cc09a809906ae 0x15dc2784099881a) (w 0x213c0ff840107fe 0x22cc05b88e10132 0x11bc4c440a9881a 0x2a646580a911f6)))) (q (q (q (w 0x11d4234831f0a95 0x20b46058497078a 0x5840b388fb0afe 0x42443e84f1121e) (w 0x23dc3cf80910cf6 0xffc1fe88cb0152 0x7fc019840107f6 0x2dc4708099109e)) (q (w 0x241a054c40d1166 0x1dbc17382e90ad2 0xffc1fe8f0b0122 0x238404c884f03fe) (w 0x58c20688b3016e 0x58e13084f681eb 0x2bc58988d5184e 0x7ee20688b30066))) (q (q (w 0xe8c4838f511225 0xb9c51782e105d2 0x19ec3b78769121e 0xffc1fe8f0b0122) (w 0x26442781ff0066 0x103445980b711c2 0x23da115c0f511f6 0x2a407a822b03f6)) (q (w 0x10ec2c280b28153 0x1e7a07ac6250132 0x213c0ff83ff07fa 0x22cc05b88e10132) (w 0x3d43a241fb881a 0x10344598137025e 0x4240fd88f7058a 0xba400140a98152))))) (q (q (q (q (w 0x238404c884f03fe 0xe20688b3016e 0xc48388890b4d 0x16644818e2f00fa) (w 0x37ba07ac0a90066 0x1a1430082511ebe 0x1c9c55289070db6 0x1dbc3b48003121e)) (q (w 0x23dc78580910cf6 0x2a4481859901ea 0x213c01983ff07fa 0x103c48340038132) (w 0x19ec48786850876 0x178c2cc834f04ce 0x226420688b30066 0x323c2d840a98006))) (q (q (w 0x2ac25088f681eb 0xff41568a4300fa 0x2ae20688b307fe 0x348c05780f5014d) (w 0x29cc3f540a784ce 0x12cc041807d120e 0x29c47b84a10107 0x1dbc33d890f0156)) (q (w 0x213c01983ff07fa 0x103445982670132 0x240c00188990c5a 0x20c42740a78152) (w 0xc44c82670c5a 0x20e20688b30132 0x27cc687837d0859 0x243c04181d50212)))) (q (q (q (w 0x213c0ff80330cf6 0x22cc05b88e10132 0x1c0c0018899081a 0x22045894083814e) (w 0xfec687835f00c2 0x26442781ff0066 0x226413380b711c2 0x240c20688b30006)) (q (w 0x23dc053874f0152 0x11cc64740618106 0x4240ea807d1a46 0x1c0c04188f700c2) (w 0xc44c8267014e 0x26442781ff0066 0x103445980b711c2 0xce21b815e8007))) (q (q (w 0x22c2030c57d15f1 0x74a041c3f90c6a 0x3a2204cc08902ea 0x9a2053c0030216) (w 0x72a054c07d0ad6 0x7dc1aa40ab8002 0x144018235142e 0x221c27f86bd0812)) (q (w 0x584398877710de 0x2dc0bf81870306 0x16ac1d7889d0636 0x25bc0e940f58fc6) (w 0x7ee15488d88397 0x8ae1578463046d 0x8de26b812f089d 0xc60fb8f4d0061)))))) (q (q (q (q (q (w 0x325a134c4cd02bd 0x333c0cd42ab832a 0x1a2c1ad419b8a9a 0x8ae75382af0456) (w 0xab6108838d1a31 0x702173caf703a1 0x2a24404431f802e 0x1e4c3a788a707ce)) (q (w 0x4bc70743559b5a 0x2439c8dbe86b3 0xd6e095817b001e 0x17f21d1c88507e1) (w 0xf6436583a30d1a 0x140038bcb0882 0x3ebc0e843a38b2e 0x205a1ecc00303aa))) (q (q (w 0xc142b343f18a6a 0x3f1424a43fb861a 0x1f4048846d0152 0x110406940a98d6e) (w 0x184435f822887fb 0x189406186610b2e 0xe8c01d83fc8187 0x23bc80285008077)) (q (w 0x8a61d783cf07a2 0x41d1c2a11865 0x230411483a287fb 0x21740938817113a) (w 0xd457680010266 0x6fa114c0050882 0x205c316846d03f2 0x227400286b910ba)))) (q (q (q (w 0x138429d43a3923e 0x12bc2ab87091b5a 0x110c218875f03f2 0x1e2c710846d1e16) (w 0x1bfc4b18a2f0ed6 0x8a44a983a30df6 0x2174576891f08ba 0xd40938133102e)) (q (w 0x6c002892d126e 0xc01d89470882 0x205c3ea80e08037 0x335429a8149138e) (w 0x1448485571866 0x266466a40358a3e 0x14d45578bad0292 0x38628f892d0cd6))) (q (q (w 0x227401a89531866 0x6c28e84c51796 0x24b422e8441000a 0x1274000803b128e) (w 0x6c251891e8037 0x14251401b800a 0xff46d68952806b 0xc44b183af0f16)) (q (w 0x205c496885d037e 0x524477891f1182 0x20ec56b87f68063 0x1e8201dcb41096a) (w 0x180432a83e30b26 0xb433584c5075e 0xec4a980e10542 0xc41b1900f0e32))))) (q (q (q (q (w 0x1448488ef0292 0x230429a88170a3e 0x251c22e800108da 0x17ca018c91f125a) (w 0x1c6425a87f7012a 0x6c201dc909201e 0xb2c41d8a990c76 0xc401d885d0536)) (q (w 0x144968625128e 0xc648f846d0036 0x30cc24e80050d72 0x6fe21d8c7481c3) (w 0x13da114c37f1749 0x141c2d88dbd134e 0xb2e35b8c451182 0x2d441658c2f09d9))) (q (q (w 0xdf400a42cb9182 0x2424157822b0f22 0x309c2de82528457 0x30bc0a64253801e) (w 0x146412987910747 0x230411582cb073a 0x2d442bf85851212 0x94e5a880050cfe)) (q (w 0x4dc12f859d06b9 0x1433f88c104d6 0x18942cb8d5e84bf 0xdf423342cb855e) (w 0xd361d68493069a 0x94c28f83a30d15 0x4f43c584c50b22 0x18ec0e9899912c6)))) (q (q (q (w 0x2304115834d02c2 0x97c1fc829b125a 0x11b442e85850afe 0x65c0cc8790827b) (w 0x97e78183b884a7 0x22b432f86470cb1 0x15444a9823d0776 0xe74234819b086a)) (q (w 0x97c28b8ae70a3e 0x220c00780170afe 0x3cc07880eb126e 0x20ec0fa819711b2) (w 0xc0c7885d030a 0xe6c13b82988337 0x1b441e483e51976 0x6ca11ec0030e9e))) (q (q (w 0x3d8c21a845913e6 0x1e8c11e87930b22 0x43446080b711de 0x220c0688017021e) (w 0x3c40758161126e 0x7d40cb88d901e6 0x63c42e81851076 0x157c5ea84de8367)) (q (w 0x1e2c2c885511ec6 0x7444b184b1095e 0x147c639891f0366 0x147428b8ae7085e) (w 0x24dc44180d1128e 0x15fc07980eb02c2 0x21740c2883b03ea 0x66e0cd8003031e))))))) (q (q (q (q (q (q (w 0x6ce47787a30a01 0xb9a11ec67f1181 0xee458283c10682 0x236442e81610cfe) (w 0x7cc0cb87a31076 0x7ce0c2818f11de 0xee458289870781 0x217407880eb02c2)) (q (w 0x23bc0cb883b11b2 0x7cc4608185031e 0xfc428b41f388da 0x3ac781857f0336) (w 0x21720f9c1f301e6 0x190a12fc83b03ea 0x3ac619819b07e2 0x2dc460867f016e))) (q (q (w 0x30cc29a86428337 0x8f446081b3102e 0x5840cd81f313e6 0x21740cb80f101d6) (w 0x63e2bf818f030a 0x230426b868b089d 0x66e0c7800f032f 0x2bbc2cb857308f5)) (q (w 0x136c2bf830f0d0e 0x66c19c867f1866 0x65a0cdc18f001e 0x65e0c7800f0cfe) (w 0x15ca0d9c2a91019 0x30cc2bf88f115de 0x136c27f85970366 0x5c00481970cce)))) (q (q (q (w 0x1a9a0c7c18f001e 0x63c0cd41978082 0x20ec12f83a4831f 0x7fc42e419b90ba) (w 0x7ce08e84648367 0x17dc33f85350d4d 0xa66460823d839e 0x54c5018ea70f45)) (q (w 0x266441d88ef0a3e 0x287455a8273031e 0x85408c832f11de 0x2a6414c8fa51906) (w 0x54e14c8c83042a 0x26641038f8f08a9 0x1e8c477883b11b2 0x3cc807817b016e))) (q (q (w 0x240c7815302c2 0x65a08cc2990232 0x161c08c41538cfe 0x26644e385908233) (w 0x8560f7838c832f 0x24a2139c4d91625 0xe3a0bcc38d02f2 0x161c5de42998f82)) (q (w 0x20ec49681971e9e 0x8045cc87850f1e 0x2dc09588ef0f46 0x5c41c88119102e) (w 0x63c49681791076 0x23044e381528257 0x4ae08c81790256 0x23640c6867f01ed))))) (q (q (q (q (w 0xebc7bb40f78256 0x63400780170012 0x89a0a9c12b11b2 0x122447e871d08be) (w 0xb4c0cb84af0a3e 0x1d1c3a689790f1e 0x266448f815307c6 0x257417187390146)) (q (w 0x13ec1af825114c6 0x230405b8ea705e2 0x11b40f7807d01ee 0x161c3df8d1d03da) (w 0x24b449b8009025a 0x63408c8817031e 0x3de001812b11b2 0xe4a08cc0ef0d71))) (q (q (w 0x2362095c8d90c82 0x241d783b71142 0x4b605b88ef002e 0x54e0e88099014d) (w 0x27cc2368e2f0535 0x1d1c4b181d300fa 0xc741ab835f07c6 0x217405b88ef03fe)) (q (w 0x251a0b8c11b01ee 0x14942f0891f1dd6 0x7fc19c818f125a 0x3dc42e80b711de) (w 0x254c096900282f3 0x11b2096c0b711de 0x236400289f302f2 0xc7400b80091142)))) (q (q (q (w 0x46e0b883af0236 0x1e8c15480ef2095 0x3be05b81710236 0x138c36886690731) (w 0x36b47aa8b190f26 0x144c4a9812d0aae 0x344341811911b2 0xc7419c818f125a)) (q (w 0x217405b88ef03fe 0x1cec28f84d901ee 0x4b437c4119800a 0x25442df82ef12a6) (w 0x1426c812f0232 0x7fc18e818f125a 0x3dc42e80b711de 0x46661980ef81de))) (q (q (w 0x14fa08dc11d0a2d 0x1bec3b98a2f0906 0x149c2ab81d11746 0x205c4a981f90a46) (w 0x424076811d0a26 0x24dc068851f0a2e 0x1407b885d125a 0x34608c818f09b2)) (q (w 0xebc1e9850111dd 0x36b42a889530542 0x258c41d878b0b22 0x7e408781d10f5a) (w 0x205c29a811a81db 0x136408c80d101da 0x24b407788c1000a 0x34607b885d031e)))))) (q (q (q (q (q (w 0xa5a013c4d9004d 0xc36240ef8006 0x4b600186c68233 0x1d620b8c0030ea9) (w 0xc3ae41798006 0x7b60018708832f 0xcda100c0030d75 0xc3dd42278006)) (q (w 0xb9e0018f2a852f 0x1d8a06ec00301b9 0xc24542ef8006 0x44e001811285e3) (w 0x35218ec0030911 0xc3bd40d58006 0xa060018280865f 0xdea12cc00304b1))) (q (q (w 0xc16c43378006 0xd36001843e85b3 0xf7a1bdc0030909 0xd7c7da40038006) (w 0x16443c9874f07c6 0x166c1e7899911de 0xe4e33583af07a2 0x1b3434985ad07e5)) (q (w 0xa843358d2b09e6 0x2bc000439b8726 0xe6c1fb85390a62 0x24244a983930542) (w 0x403c29043938a72 0xf641b1885d102e 0xf8c65e86810682 0xf9412e833300da)))) (q (q (q (w 0x142368883126e 0x1ae42d68eba80db 0x1a8c32f806d11de 0x6c0028683075e) (w 0x193428a425d8a72 0x18ac2d680310d26 0x1405b86b90b72 0xade52d82b68063)) (q (w 0x1cc415b8035123d 0xc4477806d2006 0x6c2cb894704ba 0x155c34e85390d06) (w 0xb6c7ac40318b26 0x1f84262865f0a7a 0x251a036c5570d22 0x97622c845d0dae))) (q (q (w 0x2b7441d81b111dd 0x9bc3cc8751078e 0xa4c2f584950466 0x251c1d48883126e) (w 0xabc33041b194b6 0x97425a87f70362 0x18942d941b18c02 0x9be22c845d128e)) (q (w 0xebc58a81610361 0x195432f869f1eb2 0x247c1378cd5098a 0x1b400d81db0f22) (w 0x155c29c8031017e 0x273c3c987030e9e 0x36b43c689f70f16 0x304a018c05d0726))))) (q (q (q (q (w 0x81447787f714c2 0x20ec0f789c70dca 0x6c6193859a80db 0x1b20edcc890b35) (w 0x147c01881ef05f2 0x5fc0f0420583b6 0x1b40d6827514c2 0x147c0d8406d83de)) (q (w 0x1a6c144859a8363 0xc428f81b107de 0x29b2036c20500da 0x254c32f855714f6) (w 0x20bc1b185130cb2 0x1b40a488ef1182 0x145a2863b102e 0x1e7c115864e8363))) (q (q (w 0xaa401288ab08da 0x10bc084863b0362 0x52428a8517168a 0x6c642e800500da) (w 0x3f0c22e84510df5 0x4d4115885d128e 0xaa42368109026e 0x1ac01f8a16840b)) (q (w 0x8141a8835d0a36 0x9418d84d9098a 0x1bdc140403f800a 0x1d243c38afb07ca) (w 0x3d4422853d1076 0x1f8c45583af02c2 0xbd44a98557007e 0x23bc44189370636)))) (q (q (q (w 0x131403681490a3e 0xae400182a2807f 0x1d3c3d28bcf07ce 0x1e5c3c389cf0466) (w 0xc740bc853b0e3a 0x57c4a3848108ba 0x24dc28d84370bc2 0x148c28f89091106)) (q (w 0x155c1b180050a4e 0x1d3c56b88208007 0x14ec25a87870fee 0xb2c236894708ba) (w 0x14c00181390f7e 0x136426280050f22 0x155c4608363099e 0xfc28f82f512a6))) (q (q (w 0x1b44778149102e 0xe29c801b0722 0x147c00180af123d 0x21416b8fc28007) (w 0xd4201fc109026e 0xfe01f83e3176a 0x30a029c46b1129 0x1ae05b82cb055e)) (q (w 0x14143d680531259 0x424484851f034a 0x3445b6900480a7 0x1e4433380eb031e) (w 0x76c61940c39212 0x4e4008883b00a6 0x217406180b7001e 0xec48f4053800a)))))))) (q (q (q (q (q (q (w 0x1403586b90c56 0x14c07b87910f7e 0x14e12984768077 0x24b405b806d1865) (w 0xee01d805300d7 0xed45bf406d8626 0x258c3c58d5712a6 0x147c036810903a2)) (q (w 0x20ec0ce87c304be 0x1c05b88c11212 0x73c0b0803b0012 0x1c0c5801a800f) (w 0x65400d40078076 0x1e01d800710ba 0x49c09980771865 0x1ac26a847715de))) (q (q (w 0x2dc01d8009000e 0x742003c0051212 0x1bb406a871f00b2 0x2a043c9874f0e06) (w 0x1dc46088170b22 0x42409b81270aa2 0x24dc23b854b15de 0x135400289091106)) (q (w 0x73c3e1851f031e 0x68c2c8403b83fe 0x258c374878b0286 0x43c28081f10dfa) (w 0xd7202cc1ff06c6 0x2e7a035c31b026e 0x20ec02c8817024e 0x23bc01d81610316)))) (q (q (q (w 0x23043e1851f000e 0x1426a8ac300d6 0xec155885c8077 0xf6a01dc0050a1a) (w 0x1c3c4a8839d1186 0x36ec40b83af0376 0x23bc484812303d2 0x14c41c8aef000e)) (q (w 0x152c2a8854f00d2 0x1e44419800509aa 0x16601d8253031e 0x11b40a7862d0549) (w 0x1fdc0dc842f0f3e 0x6cc09c84b5034a 0x22ac48f805910ba 0x424419845908e2))) (q (q (w 0x14c3c8854f15de 0x14484803b04a6 0x63c26a800711de 0x7fc281885c8077) (w 0x14e47786e50292 0x1a8c41d83af1025 0xa6c272846d08fa 0x2a6425886d5065e)) (q (w 0x23f44e7807d0f9e 0x254c09d85570a76 0x1a0c01882f50006 0x1c02988ef126e) (w 0x1174484815f0902 0x2bc48f85e1128e 0x1428b84c5099e 0xd7202cc03b125a))))) (q (q (q (q (w 0x14619831b136a 0x1428d843700b2 0x6a02cc03b0036 0x2bfc42e406b8076) (w 0x403c4a3829b1332 0x178423681610c76 0x1ac61982a906a2 0x16428f8031123e)) (q (w 0x1c029803b125a 0x12740128c3280d7 0x16428f803100d6 0x24b4003800500a6) (w 0xec07040598076 0x1ae02e8035123e 0x1384300825d0a75 0x12bc258832f044e))) (q (q (w 0x3f0c37d8a2f13ee 0x24dc09d812310ba 0x342036c5570212 0x217409c81b1200a) (w 0xbd44a9806d0006 0x14c018891f0d06 0x11b40358c330036 0x1c02c803500ba)) (q (w 0x181a001c03b125a 0x273c379853b01f2 0x208480187470e92 0x12d43fb8ad71076) (w 0x1e44165894708ba 0x148c293800301ee 0xc4036881706c6 0x254c00d80530aae)))) (q (q (q (w 0x1ac619868305ea 0x24dc460805d08da 0x24b400388ef000a 0xec01a891f00b2) (w 0xdc4383870a8007 0xfc13b82e306d2 0xa6c1d781f7138a 0x214236881710ba)) (q (w 0xaa409b8129026a 0xd448f80030672 0x1c47780590212 0x190a001c883126e) (w 0x3c00840078afe 0x6e2c38bb28023 0x3fda018c8791ef1 0x98c71d4035816e))) (q (q (w 0xfe2bf88f08077 0xba029c6290499 0x13542a540598cfe 0x1ae05f830e80bb) (w 0x20740ff834511e9 0x218c0fe87fd03f2 0x14329889a80db 0x21626284f080ef)) (q (w 0xe62012c0050049 0x6b202dc39700b6 0x5d41bd40bf82fe 0x74438f8591003a) (w 0x1bac367878f028a 0x234a00ec10f03f2 0x58432083af0cf6 0x258c3a681d1179e)))))) (q (q (q (q (q (w 0x14e40fc86e70dd6 0xa061c0b711de 0x14e442e86410cf6 0x15542a9860881ab) (w 0xf9c2c882bb04f2 0x258c19a87470f16 0x3540e88bab0892 0x7e406181450286)) (q (w 0x2dc477852910ba 0x1fc04484c28187 0xb640f682010ee2 0x6203fc5530aaa) (w 0x2742b840898c92 0x23240ff884a813b 0x218c0ff88f481ab 0x3ae33d82d481c3))) (q (q (w 0x32c29580751e6d 0x274397831503de 0x15bc1d0409d8f36 0x379c3ef40f593d2) (w 0x161442984b51aba 0x19ec00240f98b0e 0x19ec58188608287 0x161c07c80050d6e)) (q (w 0x3e62c385851aba 0x45614282890229 0x323a0a2c1b70619 0x514371405380a6) (w 0x3c9a0a2c585000a 0x14371859913be 0x277c41e41498b0a 0x14a0a7c57f0b0a)))) (q (q (q (w 0x3af462a8d0f022a 0x2dc1338149029e 0x1433f86e3116e 0x3c9a029c1450b0a) (w 0x4561db89251cd6 0x19fc45b80570dc6 0x14c2368005119e 0x58c45b41458b0a)) (q (w 0xc3448f41498cfe 0x27aa0a7c2e105d2 0x5243a3835d0e6e 0x4240a2814f07ca) (w 0x19fc45b80570dc6 0x15fc00288cf038e 0x14c23685850b0e 0x1b3c08a82c8828b))) (q (q (w 0x22dc02b814503a2 0x233c0e386e30cfe 0x1407c805308da 0x4562c3857f0b0a) (w 0xf9c128835f1e65 0x1c8c3a3814f05a2 0x4544d186ff12c6 0x19fc37188b700ae)) (q (w 0x3b4407c8005119e 0x14e2c2805308da 0x1a5a02bc37d1e4d 0x21dc23387c70a12) (w 0x1094753826b04c2 0x1b8c02b858500a6 0x22da029c585000a 0x161400280530cfe))))) (q (w 0x15e2cc87aa80a7 0xfec05dc0bb1cc9 0x39aa08ac0050cf6 0x254c2cd81458446) (w 0x526002867b12a2 0x3cd47fa81450acd 0x16446d68149022a 0x8ac57f000a))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,121510666289266),(1,131953945624688),(2,1826930),(3,120411019985010),(5,1376391),(8,869281600038428811),(10,1376403),(12,657604719695413264),(13,87971601719431),(14,8701401335480732963349955216662553),(18,102816619053134),(19,6567734528705788272754),(20,14966702233),(21,128450951049373550557331463),(22,9335174027361251868786),(23,12214255649),(24,864793943195303969),(25,116561924382914),(26,74960558977053760920043654),(27,101167351849095),(28,139104932995186),(29,702645114484563992),(30,120408737988662),(31,8634062628074497851506),(32,977368534273679392),(35,55616823422429918951276679),(36,16644489331),(39,1135012671697158205),(41,14965915680),(42,1135026966689980494),(43,132506856267891),(44,12214755361),(45,1414163272303001611),(46,999920078253408370),(47,6493952051612128206984),(48,5111746643162070122198147643572380),(49,66498410321676530493775905),(53,1017933924523991154),(54,138549069316129),(55,139098422403105),(57,13825802353),(59,1022417732740636786),(61,12281446446),(63,18611220412233540413656943559159439366),(64,544759208005242478348265988236),(65,14966849600),(66,63774194625391914270318606),(68,5608467803127399104545),(73,1433655),(76,10551947481160811274251),(78,7084342454056756854817),(80,119309226369078),(83,15089589791725851959306),(84,8228072095326163689487),(85,76473745654661373446602866),(87,1769679),(88,7121262963801603883041),(89,71939277553793149131014283),(90,101167352111155),(91,1581239),(92,623996740063548215489028571168),(93,136355616268408),(94,1071985919098699944),(95,869297543158423709),(96,75264487577456443579949209),(97,4868231438687813842224833303355414),(98,453138950417373309717425946650),(102,14564114547),(104,1080944732324888602),(105,129205905178738),(106,864793393640194081),(109,27808651554915339658027039),(110,36573953939340721308172335),(112,1135012669817847841),(113,126035128894303908177338399),(115,41875550224943698609341980535320600608),(116,7084252366119948566561),(117,1116998271308292129),(118,41377089429394565182752422806423814169),(119,264949393471234821048244518918),(122,9335052420823920361630),(123,131952066846832),(124,1826846),(125,1121524412534620214),(129,8191286719963450286219),(131,716152614362857526),(136,7084207329024163233825),(137,8782530966035846037480816169443342),(138,871577192023364013275119616016),(139,544759209075239204665674637457),(140,1823976541990764550),(141,999917878626164883),(143,616566986126446291266978627736),(146,100616656593031),(149,4868318102953192130084776423186457),(150,1841990940500246534),(152,837770146676269171),(158,5050914273560742910579954057871392),(161,1826937),(165,132506923581645),(166,1376395),(168,66498742214450520075149451),(169,8296213657101981575848109505986585),(172,623988277804297944960393756820),(173,100617193595030),(175,116561924391106),(178,139104932397170),(181,1004398935513636999),(182,136354006147224),(183,37783138130469271665631246),(184,1787984033285242952),(188,1824012830304206920),(190,8191070527389523124363),(199,131956093378672),(203,1837523629186318408),(205,594258977182804472331392925718),(208,8043618172539877081231),(210,119310703411353),(211,9298086840439994327101),(212,96721223730091791860858912),(213,39216931939441972540356498213867454600),(218,8670992132375961755799),(223,9150666055327558607055),(224,878307491057909793),(227,8043708259925788049435),(228,623988277804297944960393756812),(229,19647110820264355939172366),(235,86871888756769),(238,2312459641489936854962547059843086),(239,124808462590066),(240,86871620321313),(241,7526992244335807979656),(249,8191349779707102175379),(253,1080964527627829306),(256,1751918947952836614),(257,106115288473739),(262,5829828732011913723937),(263,5387097863744825597983),(266,87421711704097),(269,1085463728604979342),(270,1139532216458084546),(273,136901748514985),(274,71939720212593926441656480),(275,63140865398124028221031242144504447048),(276,1121518367502950553),(278,616567892599378012461369319538),(279,7084270387666558787648),(280,7464223873909382364845528995692578),(281,23757471843),(282,873790146729820294),(283,120408805425299),(284,873796743799586950),(285,124804368777350),(286,87421443268663),(292,14905419600110310195234),(293,873791246241448070),(295,107215336972433),(298,1324087980348211239),(299,1324087979945549830),(300,123323420671525002253295648),(301,6789108968389117878408),(306,8634008573885799587975),(308,986404330562715842),(310,8375808210494687535218),(312,1121502421430042769),(313,113809521008754),(314,1121502422637977753),(317,1121528813534494894),(318,131956563427382),(321,122607828803737),(326,83567246057496),(327,67103352927894555291893790),(328,128656685801578),(331,36272091640008665385730100),(332,626465971271593633750669525106),(333,8855364983772758269967),(336,1139547609687883890),(339,10994736881380184383498),(342,100615985537169),(344,7084346957656384217121),(345,16376160370),(346,66498004475292510776819745),(350,113811735601266),(352,105563586494497),(353,9298240005716868702286),(355,9187528009480821727385),(356,1059696320886729280101571313679),(358,11142342363015744405542),(362,1116998271308333089),(364,1747451637243011144),(366,67101286662874168869134360),(367,136904768413849),(371,1824026575273435208),(373,1080977173219909791),(374,92369446895649),(375,309519165923802809473635311648),(376,37480722275694266527842348),(378,139104932790386),(379,10201079841),(382,34156139369243294849949728),(385,267427390608980068933149515790),(387,7600923335263932358715),(388,120407194837145),(389,8634004010904221769771),(390,16712081584),(391,1017933924792713330),(392,62568995426430379329896481),(394,105563720712225),(395,11289920813158069854226),(396,9187473964634549231730),(397,102816619585650),(398,1837523629521862681),(399,107215269904417),(400,102266796662930),(401,105563586428961),(402,102266595065971),(403,1121515067424448672),(404,869290946692645017),(405,131953878229050),(408,1022417731935420554),(409,114859759342597481028821024),(411,5821299172063578681324966064136218),(414,136353267761265),(420,106696854030842772377174048),(421,9187424416792713904242),(422,2028461336663004930983957629059078),(423,124258102993071),(424,842273745968218226),(425,828762947891413043),(426,3772978842397303818524537011961888),(428,120410416275603),(429,67102983871424687523471507),(432,1121528811319902382),(434,8855364997519808544911),(435,1116998272919207993),(437,86745039536134485736423450),(441,1585386374235381792),(442,16711704688),(443,124259512238194),(444,1121496374585458742),(449,995408780903792754),(451,869298094726185114),(452,999912930018713739),(453,16644300855),(454,87971601817747),(458,8855491110951476633678),(462,136903761952962),(463,1292601818437910557),(464,8191340764260302307484),(467,8634058098081557733406),(469,824254949479309426),(474,9335174018015335825522),(476,129203019341938),(478,57491443542417847953778846112267059206),(479,207),(481,10551947467966604615705),(482,995415927595483293),(490,117108257243250),(496,136904365760681),(500,940910600227007776967636115516),(501,34155069282441135797829663),(502,1121502421430018193),(506,918843188655153305),(507,1139532215182966941),(513,136903090864322),(524,1135026962529394781),(530,1121499123901980838),(532,70730351788226114403623059),(533,136349642842136),(534,1466536),(537,9187347829757303726104),(547,63145347823026137274167280543772074015),(550,76472749431397802879500442),(553,455612715245090992391564951686),(555,130853696299176),(557,16712081603),(560,7343049349592778218679346689310730),(566,1425454),(571,120406859235442),(572,9150512881256066441231),(575,1053962173398212746),(579,986407079878688882),(582,8296297847301297351307029624668192),(587,8191340768109532520602),(593,1818831),(594,1116979578671136801),(595,309519769796236659144075239438),(598,7637740263871517638790),(605,864778549764112448),(607,1071958427885158542),(612,11275567132),(616,122060086124691),(617,120410819158130),(618,14698569842),(620,14161174642),(622,309512515282083774287235506198),(627,131955221282874),(628,37783211921946417352228890),(629,1117024664151515251),(631,19647073926784454924361742),(632,27506087995559712257204238),(634,981887534379548828),(635,1376423),(638,136352327688256),(639,124258908258418),(640,2398346975798534291481),(641,102815008792729),(647,66498004470788910746787873),(667,106115288473735),(674,986388384623804530),(675,549711876443407409131537268882),(685,37782879876059936313393181),(689,1058465223135477874),(691,16712081576),(698,34458075608697675058839570),(699,1695759),(700,6826056503580221866120),(701,842273746773524594),(705,986376289995956359),(708,66496823744058005826723980),(711,9298240006266491060338),(714,8634076146574324023435),(715,15772442738),(716,15705333875),(717,16107503728),(719,76171477238717773614473330),(720,124258706972807),(721,122060287369351),(724,896319142465953906),(730,23878683261842879380979743),(733,120960977551514),(736,9150666055327558344870),(737,136905574080705),(739,999905230819901593),(744,13892837521),(748,977349842978603037),(749,1121516714007257202),(752,1925234),(754,1925175),(755,896344759624742151614636867626),(756,1974386),(758,92368640679967),(762,1974327),(763,16643448862),(764,309519165923766780676683456544),(765,7707939643711617773690042519765057),(767,716155363544612897),(770,869295894494969993),(772,594245071879327059109264850984),(773,224305204486150),(775,1121515068766765170),(778,138554573168874),(780,100954161428869262558674958),(781,9335174021861546049650),(785,1121496924475826326),(791,86441553675610017862246425),(795,1085473625619013777),(798,105563317084184),(800,8855419042361449373723),(811,134155586650226),(813,94905288935630121780789279),(814,11584821020907001929754),(818,626464763342010796788405190689),(819,7158178972145177116786),(821,139104933027954),(822,136905641074802),(823,1071952929722818609),(825,869298093518168209),(828,138555110105300),(834,136905372745894),(835,120410080493682),(837,1080964526017429616),(844,9298276030116244635762),(853,1139547610761887858),(854,129208186880114),(864,1135035763588415581),(868,15089887040847405711394),(870,124259646742642),(872,3547451),(873,16174817449),(874,87421443252366),(875,129758144315506),(876,999918978540839027),(879,3350805),(880,13892968593),(881,136353267212366),(884,3449113),(887,70730351788226114403811475),(888,122059616600118),(890,65289410557456870878118033),(896,2398324453952106733582),(897,3547423),(904,3186983),(905,120411020378226),(906,9335169526510470668403),(907,3350823),(908,579414578187675272741955616882),(909,14496817287),(910,3350827),(911,1288059732078305294),(913,3481903),(915,3547439),(916,3350833),(917,1080969474289033249),(919,105563720744993),(922,94904624852840169098043423),(923,3383611),(927,986388934379659398),(929,3350845),(933,131951999713310),(935,3547457),(941,8191345281052122964082),(944,1445724207648178236),(947,3383631),(949,3481935),(950,3514703),(956,6863013045421294633075),(958,309519165923766780675810918429),(959,12802603372845937917984),(961,9298280537015010918515),(962,3514715),(967,3514721),(968,1080944184179867760),(973,105563720646689),(977,8855301948774091194429),(979,927847086958428193),(981,16175087817),(982,409875946682949654),(983,1116972981198831736),(985,16644595827),(987,1053922586415644778),(990,1135043460707270770),(991,1433759),(992,1139547610090455154),(993,120411019862130),(996,999917877820973194),(998,842273746303672434),(1000,134155586986098),(1002,8191228173170173534365),(1006,2973983),(1008,1099002566443196530),(1014,708167596529302768272017711126),(1023,842274297670320242),(1030,8633918497494601515146),(1032,138555109695602),(1036,95662813470735),(1041,986375740105891990),(1045,1139547610493157490),(1051,1071980970021142702),(1054,1058468522609983656),(1056,122060287451271),(1059,129206173646962),(1071,9187451443338951581810),(1074,1085498367650832529),(1076,819735405792378934),(1077,1085469776657129530),(1078,837749804301860922),(1079,864771402066083904),(1081,1017933924591100018),(1083,927821796849270862),(1085,981864992377716826),(1087,8855301932278463569979),(1088,7785363769252576936051),(1090,1974494),(1096,16912810108),(1098,8191340772507713495179),(1101,122059885043847),(1103,70730351792736862601855090),(1105,107214867447922),(1130,981904029939548275),(1131,1121520566325100658),(1140,118760544657558),(1198,1080969473349263407),(1199,136353267253361),(1200,136355549659256),(1201,3383583),(1205,106394622792125097779626016),(1206,10551947470165694996502),(1212,3383599),(1213,2892063),(1214,136349643333656),(1220,1695946),(1225,166029410197518),(1226,136349106503793),(1227,11806425149669892284448),(1228,1080983767806247005),(1231,10551803340134145040398),(1233,10551947470165694996494),(1234,10551947473466041819150),(1235,1080956830509563958),(1239,100615985512590),(1240,37782879758955350617096239),(1241,109962371203209),(1250,19647258394216945615552526),(1252,87971601784974),(1255,3383643),(1258,3416379),(1260,12953526425),(1261,1134987379708313724),(1271,940910601039015841510602686524),(1272,136353267761230),(1273,100617260753046),(1275,3416445),(1277,136351924568119),(1282,136351656951838),(1283,8191196629828960985235),(1288,3394597262067920928800),(1290,27808651491859996669722653),(1292,14899765398),(1296,136352328237120),(1297,106115489833113),(1300,19647258394225192422604814),(1301,120407261962387),(1303,3416411),(1304,65288746528717261354746001),(1310,121508719665298),(1312,127556637876399),(1313,100617059385486),(1316,19647110820264355939139598),(1319,14508844000472858901004302),(1320,8043708243427744768027),(1323,1695939),(1325,3383659),(1328,106114751537264),(1330,7600900817820719300686),(1331,136355549659318),(1334,37783211921949166198521888),(1335,7969898772231695442056),(1342,11142315338119445266446),(1345,1080977171072409753),(1351,932333094467453063),(1354,136354073067610),(1356,16107815056),(1359,32644945066126123295170586),(1360,11585073225236054728730),(1371,1080943079768596527),(1387,999886538987937931),(1390,123617277192009961460531234),(1391,15772401871),(1393,39549036082083354415076899043454214166),(1395,122059885191318),(1399,999919527894032538),(1401,27808651491856696322809878),(1404,70730351792736862400528588),(1410,8855491099955487432747),(1411,869298094524833945),(1415,10551803340134145040406),(1417,14094557334),(1418,1558314196654440474),(1420,3394610785512663023642),(1428,5903665248452677296264),(1430,130857051955366),(1433,136905372663992),(1434,136351925583930),(1445,74961481197161656525832312),(1448,1925342),(1449,1121527164267331753),(1454,136905574195416),(1458,74961592125354319019557047),(1460,16175161566),(1464,16712081644),(1470,96718234826095207838384153),(1484,1059731987518848873676346228762),(1485,87421308977176),(1501,9335151511563212128460),(1507,122059884716167),(1510,128657491878092),(1515,118761349963929),(1518,999887088878010395),(1521,70427898814747242860322966),(1527,130857051807879),(1530,138554640253129),(1538,105563317993505),(1541,136904097472662),(1548,8191178618729053544595),(1549,1121523865061171353),(1553,11806479192865622065184),(1559,136903694672041),(1561,136355549462640),(1566,75264524164654729448087584),(1568,1067475172176052429),(1572,6715326495144419672203),(1573,14698537165),(1578,101167352119471),(1593,13892804755),(1594,9150666055327558607046),(1597,1794255),(1598,136905573720233),(1604,136903694753961),(1607,124806851911818),(1612,113261911916561),(1613,100065222729782),(1622,131955221250102),(1624,11806479192865420779552),(1625,117269494144196338226946082),(1628,3357703773920434716701),(1630,122105197422654854925770786),(1631,12215189558),(1632,101167352119342),(1641,193528878268448),(1644,869291496448450713),(1647,7637771781922016583734),(1654,986376289995858059),(1657,14631108698),(1659,8191075032089131925643),(1664,19647258443765338347929626),(1671,101167352111254),(1674,14899937475),(1681,15168299174),(1682,1957934),(1684,1017927327454445702),(1687,1818670),(1694,8191075032089131860107),(1696,113262583488576),(1697,131951059927119),(1701,131955221332032),(1702,106114214731921),(1703,113260301787166),(1705,7600896314770914394139),(1706,8855274911783164182555),(1710,131955221053470),(1715,16107503695),(1717,1080944184179867727),(1718,1080977170065604742),(1722,102264245706810),(1724,12483625018),(1725,113262180835386),(1727,11275583518),(1737,999886538719502471),(1741,102264245985338),(1744,131956026753114),(1750,1585335794418778144),(1756,824246152782291087),(1758,129208187142310),(1760,138555109589116),(1762,138553096110173),(1769,113259898404881),(1770,55617118610871343442477204),(1771,131955220938768),(1774,67103352927907749632868498),(1778,8781704123665549222057),(1782,12765628834750780792858),(1787,14698537099),(1792,1121528811319795872),(1794,1135026963468754974),(1797,131951596527640),(1801,15772401839),(1808,1818799),(1815,1695886),(1817,16175055023),(1821,86871888822305),(1824,138553297944777),(1831,2398328957001978265617),(1837,11275468816),(1846,986394431937814670),(1851,1859752),(1878,136905372721303),(1897,13825802318),(1908,9187564040474582171816),(1909,2312459641490674747247342876098591),(1912,623994324130717167960246534278),(1913,85772108693537),(1916,225322920576877649162462814222),(1917,1135043456009175133),(1918,136351925035066),(1921,136355548913776),(1944,66497856761726133561598091),(1945,837770698042949747),(1947,7084261373319203307553),(1948,1135020366264770638),(1950,66498483964537087903039633),(1953,130854971424942),(1961,8191142586083274047633),(1964,1711436585662898236),(1981,66196547657538609962229900),(1984,86441553765684210439553055),(1994,7416311777693990502540),(1998,131957100494954),(2003,4612231004564197171232),(2008,8080601732130087682126),(2014,138552290541681),(2015,138554572914812),(2016,131955221004312),(2017,10551893420373096783894),(2022,9150639005139001606187),(2023,136903023337550),(2027,856725236946700783730016108570),(2055,8855279415932480438384),(2056,1080980472493310064),(2058,1414215499172503602),(2063,136355146809450),(2064,12765561280206010277919),(2068,981890282486972449),(2071,1053947876525031457),(2076,14056981969858187427872),(2078,95664692748331)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577122 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc34756815b0acd 0x42c03f83bc828b 0x1fe0e981d1011a 0x19ec0a280bb0ff5) (w 0x29c30540bb800a 0x4f40ea8619021a 0x5dc32081fb0152 0x220c07c80530132)) (q (w 0x15fc002867b12a2 0x12c403f40998b0e 0x2ec44187f70132 0x1e2c3818767139e) (w 0x1425881150f26 0x14c259805301f2 0x14a03fc053096a 0x30bc41e4099896a))) (q (q (w 0x37b405d8951128e 0x19ec0a986fb145e 0x12bc18e80990a3e 0x14c03f84b30b16) (w 0x15fc2c2800501f2 0xf9c16982f28153 0x90c11f8369054e 0x173c17f87fa8177)) (q (w 0x4565208c5503f6 0x9244e282bf0d49 0x258c3a3833315ba 0x4f60ea86fb13ee) (w 0x4f41b680430281 0x27dc36f833301fa 0x1d1c37e86e90df6 0x2ea021c1d512c6)))) (q (q (q (w 0x8400f84a108ba 0xaec1e583350282 0x330200fc3e707c6 0xaa010c2e1197a) (w 0x11b412a8115085e 0x841f282b9059e 0xda41b6813f0492 0x1d1c021801f06be)) (q (w 0x258c37487230ed6 0x2340ea86fd0dfe 0x5cc0b480a7025a 0x19fc054817702ea) (w 0x20c25980990cf6 0x162c00280f9016e 0x1c5c293852302f2 0xc743a187290e3a))) (q (q (w 0x7e03f8053095e 0x7c44181451115 0x1433d80530966 0x230407d811e803f) (w 0x1adc1ee84b30043 0x284024813b00a6 0xae002867f003e 0x2840248c89197d)) (q (w 0xac04180050cfe 0x12cc029401f803e 0xac0a2892c8057 0x7c45c867b1262) (w 0x7e2bf80050cfe 0x1413384251e65 0x12cc0a286088087 0x904122841500a6))))) (q (q (q (q (w 0x24fc20b8413048e 0x7c33f88bb0cf6 0xdfc021401f800a 0x51440b40438052) (w 0xae00f80430056 0x27ca021c6191b41 0xa40948283085a 0x7c002802b12fa)) (q (w 0x1fe33f88068057 0xa417f83790091 0x1f94002801f00fe 0x14c25988c1096a) (w 0x7e002867f0056 0x2a015c0b700b1 0xa43cd8f3702d6 0x1fe194814c80a7))) (q (q (w 0xa439582ff0139 0x1e6c2c287a7001e 0x7bc03f8587003e 0x2c203fc029003e) (w 0x20e01480b70cfe 0x20c3cd82b10051 0x2362c3801f000a 0x14c12d804b08ad)) (q (w 0x1cbc03f80290d6e 0x7c00280830f36 0x162014c08d0b0e 0xa40a182d506fe) (w 0x7c2c380050106 0xc5401580048053 0x16014801f0b0e 0x153c18780690475)))) (q (q (q (w 0x60473685830faa 0x28ac26a80b7000a 0xbc0fc85f6803f 0x17fc5474029816e) (w 0x14b430740538032 0x38ec1f68d7e80ff 0x20e01481f903c2 0x3bcc1c6810300a5)) (q (w 0x20c2e881ef000a 0x17d46b340538412 0x2dc0178ed30107 0xa40f7827100a6) (w 0x7ac69e85fe811b 0x396a04cc1ef000a 0x2340298dd71c02 0xa60f782090052))) (q (q (w 0xa471d843303c1 0xa405b802f0856 0xee01d8ef280a7 0x374c08180ad0111) (w 0xe3416e87db0132 0x1401480530076 0x19fc187402983de 0x14e33e802e8077)) (q (w 0x22609380110495 0x57451e81bd0101 0x96c0448155035e 0xc04339804b0702) (w 0x2060f78029049e 0x3d64046c65f0cad 0x273c36887cf1542 0x5dc73b90210f0e)))))) (q (q (q (q (q (w 0xec01740999af2 0xa201dce77016e 0x131427f409d9446 0x33cc2ab802b0132) (w 0xc844488e770076 0xf341e98d7f002a 0xbc040809d075e 0x7d46bf402b816e)) (q (w 0xac0148d4d0992 0x5c10788508057 0x2a01dc00d0026 0x11e0938537008e) (w 0xa408e80110419 0x35fa008c02b03ae 0x1812040c3810bda 0x7bc01480150702))) (q (q (w 0x53410186048133 0xac0238099041a 0x55204cc1ef0052 0x11c00880990102) (w 0x46015802903de 0x832040c67d0949 0x2f8a04cc00b029a 0x14d460d83850112)) (q (w 0x3fc01d81ef0132 0xac0eb80290022 0xee23584968023 0x4405b8081005d) (w 0xe046ea40118056 0xae072801519b2 0x92c2fb8ee90181 0x73c05b802b0476)))) (q (q (q (w 0x286400d85c700ca 0x140918f531392 0x8ec11c87bc8103 0x4140d78b068113) (w 0x171c00480470a6e 0x2609183d5000a 0x276458381af08a5 0x194015824b05da)) (q (w 0x286404085c71392 0x4400480050246 0x7bc05b802f0052 0x2605b802f0cfe) (w 0x168a008c5f7005d 0x2a014c0050a6a 0xa40e78011024a 0x23a446a851c8023))) (q (q (w 0x440f54029800a 0x4609981ef000a 0xae0f7800503d5 0x24015809b1809) (w 0x3aa008c1330022 0xa1400540478a6a 0x10e45374081819e 0x3403c815f0016)) (q (w 0x1142d180c68017 0x243cd81ef000a 0x4400483150022 0x4400483148133) (w 0x55c080800a813b 0x49c3cd804502ba 0x240f78099013a 0x44004872f0022))))) (q (q (q (q (w 0x31c04080368017 0x1e6c397807903de 0x11429a82d500a6 0x243cd800d034a) (w 0x2418a80110016 0x6142a4400b8022 0x722008c00509ae 0x4479b80750312)) (q (w 0x1e6c397800b03de 0x302a008c69d0012 0x19fc16a802f0252 0x37dc0c483830cf6) (w 0x140e08f37078a 0x2439783150016 0x69437a40378022 0x5c08e80ff078a))) (q (q (w 0xc54008856d006e 0x46004879b0e5e 0x135c0c2866500d9 0xde004872f000a) (w 0x624070856f0a99 0x1400880371e6e 0x46004872f0016 0x404022cf9502bd)) (q (w 0x1d4031806908d6 0xdc0708f370ade 0x1cbc18a800b03de 0x4420380090f36) (w 0x18e03a81c8806f 0x1a42358f7b0089 0x1cbc18a81ef00ea 0x11620380090f36)))) (q (q (q (w 0x15b41e2804d03c5 0x11479b80ff02b2 0x1cbc18a800b03de 0x1a7420380090f36) (w 0x6240c28f36808b 0x1cbc0088037008a 0x79a008c00b0012 0x2e6c4114037800a)) (q (w 0x24437820b0c7a 0x440f78a2b0016 0x7bc6768c04808b 0x4400480450612) (w 0x79404a80e8808b 0x11416083230246 0x28ac0058009000a 0x3a2022c01103de))) (q (q (w 0x28ac02281930302 0x2c00481ef0022 0x13f4103883e8023 0x3cc5eb85350cf6) (w 0x241608011033e 0x30642de84fe808b 0x1b411e802e80db 0x140f780450a3a)) (q (w 0x3cc07882c10246 0x79c0088009033e 0xb04091800503de 0x2540f540458012) (w 0xb041918123008a 0x11600481ef000a 0x82c146867f07a9 0xbc00481ef045e))))))) (q (q (q (q (q (q (w 0x12ea036c045055a 0x206004812305ee 0x1b204cc2f7045d 0x1140028ad70102) (w 0x27656b808080db 0x1404e80a30055 0x32c14380508057 0x40378e41018e)) (q (w 0x20404a807502a2 0x14600581ef0246 0x11400481ef0131 0x2060bd858880df) (w 0x1eda04cc38b005d 0xedc27485e1053a 0x2643e089db0aae 0x2c11d800910de))) (q (q (w 0x2340028f5308da 0x8e411d887b055a 0x7bc03c8081083a 0x19fc002800b02fa) (w 0x21b4156802f0022 0x5f40f780790102 0x7bc5ee80050016 0x19fc0004081800a)) (q (w 0xab4017806f0102 0x44036802b00a2 0xcc1fa406f808a 0x85443782f71432) (w 0x140be800b0012 0x44036802b00a2 0x442015c06f008a 0x33dc004800b042a)))) (q (q (q (w 0x301409181ef000a 0xae022802b0012 0xb54019c53505e9 0x2418a867d0cfe) (w 0x146052846c808b 0x145c0af80f31e79 0x1408e80ff09a2 0x31c0d0806280db)) (q (w 0xf5c0e1406380ea 0x7bc002851701e6 0x11c00480ff023a 0x1e424789890002) (w 0x4400483f702be 0x1426880170056 0x20629986f480df 0x2a7c23683ab00a5))) (q (q (w 0x11fc22e849b0c02 0x58400783b9205e 0xb5433d87a72052 0x14d463983af01aa) (w 0x1e403681c5039a 0x7bc040815f00de 0x5c01580110012 0x3fc00284d1023a)) (q (w 0x1cbc01580090f36 0x162029c02b0012 0x3ac0028783058e 0x2bc00086d907ee) (w 0x1cbc0028d150022 0x8a2036c0090056 0x12c0a6406f800a 0x7140d08081818e))))) (q (q (q (q (w 0x3cdc03a801103de 0x1e6c397800b00a6 0x23603680090056 0x51c017804500c5) (w 0x3cdc00881ef0252 0x1b43cd800b00a6 0xac004872f011a 0x33c142815c808b)) (q (w 0x7bc022814d0096 0x2c0298f3700ea 0xac004872f0f36 0x18041708302808b) (w 0x211c24d8117205e 0x1e9c236867b0002 0x1a403380970342 0x40a406a807d0622))) (q (q (w 0x14bc299815f0022 0x1d429a82d5063e 0x1cbc00580531e6e 0x2401580450f36) (w 0x1e6c79b80750102 0x240f780530e5e 0xac18a802b0016 0x1a459440118012)) (q (w 0x7cc1e28f37009a 0x135402e868715de 0x2c0f780050316 0xc7c3cd872f062a) (w 0x9a015c0110012 0x3cdc333818301fe 0x1cbc18a80110016 0x31a013c009063e)))) (q (q (q (w 0x534025884700d2 0x1e6c03a831503de 0x243978027055e 0x10dc0d540458022) (w 0x126c14481a502be 0x40418f81ef019e 0x40a6804b0a1e 0x3c00580710622)) (q (w 0x9c03a81870056 0x1e6c18a80110e5e 0xf4402286150012 0x1c41888001056a) (w 0x61c015800f0016 0x443cd802700ea 0x33a007c0090e5e 0x534025800f060a))) (q (q (w 0x9c03a831503de 0x3e004879b0e5e 0x1e6c03a80670101 0x2418a872f004e) (w 0x1a4040402b83de 0x9c03a802b001e 0x1e6c397831503de 0xc54023800f8012)) (q (w 0x4a451840278012 0x3c3cd802700b2 0x7bc0048315029a 0x12c2bc825a801f) (w 0x7bc0078f37002a 0x1e6c39783150016 0x12c00a400f8012 0x1d403c8f3703c6)))))) (q (q (q (q (q (w 0xc54397879b001e 0x3e005800903de 0xb04091803103cd 0x2c00481ef000a) (w 0x8ba005c011001e 0x140c31e8c050416 0x24008800f0016 0xfb4041400983de)) (q (w 0x12b4694400b8716 0x46156800f8476 0x21dc156800b10d1 0x84400d838d0022) (w 0x3a005c00515ae 0x17d46b5400f8036 0xab4434800f10ee 0x6c0028ad7071a))) (q (q (w 0x1844355400f8422 0x233c02088b68023 0x2bc5998f9c802b 0x2dc80f8535070a) (w 0xae08e823a804f 0xc605b8093117d 0x262436084910d55 0x1e2c2c885511896)) (q (w 0x216c08781d512c6 0x20dc03e859903be 0x10ec201851f0956 0x22fc0048905015e) (w 0xc40138815016e 0xc32013c62b000a 0x12cc3fa894714c2 0x9e013891d096a)))) (q (q (q (w 0x19fc020826d090d 0x2dc013901e8063 0x11e6f2838e808b 0x11b2025c213017d) (w 0x134c46b404d81ce 0x1660c7879080a7 0x18e13384bf1a1d 0x19e03e821b08f1)) (q (w 0x2212036c0051c65 0x19bc3d74071800a 0x42409b812f138a 0x187c13380c500ce) (w 0x1d608480c480cf 0x137432d835f0169 0x1d44b686fb13aa 0x2d4203ac177076e))) (q (q (w 0x1e3c1644079800a 0x147c23684a71b5a 0x2bc0bb8075076e 0x19ec27e88dd12b2) (w 0x20e11a8d228103 0x9941a783890475 0x2145b2408d800a 0x1084213845900fa)) (q (w 0x10ec5e689890956 0x1456f4085800a 0x2c4c5e3802a8127 0x1f441b84f1098a) (w 0x2cc255816d08b2 0x2bc0e78bcd1312 0x232015c0050876 0x290a046c43b057a))))) (q (q (q (q (w 0x3c0a04cc063036a 0x1c404ec6e30966 0x18ac05280988143 0x8c42a982f08133) (w 0x12f43c987b90b22 0x6a2051c2e90226 0xa543a380a30762 0x268c77c81cb12c6)) (q (w 0x11b41748e2f00fa 0x1a742f189950132 0x5dc040851f0b32 0x24c448880af09d6) (w 0x19ec781893f1116 0x12477e80a100e2 0x343a040c4fd0012 0x3bac236862d008e))) (q (q (w 0x30c08485e1128e 0x2040e7881706e2 0x19f4619892d11b2 0x8ea023c07112a2) (w 0x18c2e08077012e 0x18b41338d0f13e6 0x17844a38eeb08da 0x19f454c80470252)) (q (w 0x24b446c891f1866 0x1c432080d112a2 0x18b403140478102 0x1de0028e2080c7) (w 0x266124855302f1 0x12f4344836f0b22 0x1dc23689970972 0x1e2c0d483b30762)))) (q (q (q (w 0x21d448c88f90e8e 0xc5c08c872c8143 0x21c39a80dd01b2 0x2474031846d05d2) (w 0x1f401181090bc2 0x258c39b89a312da 0x257c25988750142 0x368419e83391af6)) (q (w 0x8e0388081008e 0x10ec63a85970109 0x11e31588d9015e 0x2cc3f3809f10d9) (w 0x165c04684c10956 0x2bc21d82bd18ea 0x2ba031c0050c56 0x1e404240a1837e))) (q (q (w 0x1c40e7804700c6 0x11e011862b0102 0x12ac3f8809f10f5 0x23400284c10166) (w 0x10ec15e8c750b2e 0x73c023892d015e 0x8c315808100e2 0x265433e8c9a808f)) (q (w 0x1b8401540639866 0x165c54a862b00c6 0x2cd421d80af18ea 0x8c315808100e2) (w 0x18ac0504023808e 0x3bac2f088ec8057 0x2324473833900f6 0x8c04088e51442)))))))) (q (q (q (q (q (q (q (w 0x23b42bb81dc808f 0x1ec19c802b0b2e 0x8c46488e70102 0x8c510804700e2) (w 0xc7412c40238012 0x12bc1b486c90057 0x18e26b87ae808f 0x340203dc0050d71)) (q (w 0x1eac10e408182c2 0x3f3427440858b32 0x2e40b3864700ce 0x73c33d8959107e) (w 0x3bf4042804f00cf 0x2162a880790046 0x272046c0050741 0x73c011808d010a))) (q (q (w 0x3e9c48a40858092 0x15a046c8cd1222 0xd3c236405780f2 0x252c4ac843705de) (w 0x166433d8f03127e 0xf1402b804909ce 0x8c042856f011a 0x73c075855100f2)) (q (w 0x216266802280af 0x2be404287ab02bd 0x8c0e780f50e2a 0x21600280790b32) (w 0x13c33d8efb00cd 0x15c03c8efd010a 0x2be43d58268809f 0x142cc80f50e2a)))) (q (q (q (w 0x152c01d826880cf 0x220201dc0050312 0x2d2c2a540858a22 0xec03180051136) (w 0x166430f867b17de 0x8c03c8057009e 0x73c0338bf50f66 0x12402b80790046)) (q (w 0x424587403b813a 0x59c2b280c5066e 0x2401d404f876e 0xd643d7403b89fa) (w 0x8c6fb85990b42 0x8d202bc04900f2 0x16846fb8d2306b2 0xec33d805680c7))) (q (q (w 0x15e03889608077 0x13540318c8f1625 0x31ec01140639bee 0xcaa02bc05700cf) (w 0x1a62046c8cf00e2 0x227c3ad85950476 0x154419b409d800a 0x20ec6aa8547133e)) (q (w 0x12cc4418937031e 0x27e00281cf0122 0x247c14e82e91a01 0x27c48e8d53060e) (w 0x8ec1bb409f839e 0x15bc3ad85950472 0x226c04f800509aa 0x140e780f509aa))))) (q (q (q (q (w 0x1e4011807708da 0x27bc1db89248143 0x1e3438189f71f86 0x424094896b0f26) (w 0x2742a883c515ce 0x11b426a889b013e 0x1e4050881100ee 0x1c4046803b0046)) (q (w 0x1dc236408d800a 0x236004808c813b 0xec011867d0079 0x15e033808d00ae) (w 0x19e00280f51021 0x15c046c0711a95 0x8c01d806700c6 0x8e02b8a21039e))) (q (q (w 0x196a01dc5591429 0x1cdc4e789f7088e 0x15e1db87470e92 0x12aa031c76107c5) (w 0x145b44067800a 0x13fc2ca82388143 0x155c57140a3800a 0xedc51440a5800a)) (q (w 0x158c5a984f68153 0x187c2cb86ad0296 0x12fa056c45b0b9e 0x44a058c62d04ce) (w 0x2a62059c7271326 0x1cc34540b580e2 0x2c404280970a2e 0x99c2cc8f33069e)))) (q (q (q (w 0x1ad2042c0051c26 0x25e1d787a307ee 0x13c44ea864b0e69 0xa6c7c0845d0df6) (w 0x73c48f88d9128e 0x8c2eb80728163 0x21423680790162 0x1c46d0867f195a)) (q (w 0x1ce01185d7016a 0x18443c58cd30d5d 0x40440e980b112c6 0x368425980910c82) (w 0x147c2eb85d51da6 0x1dc236852d0d1a 0x1ce03980710046 0xd3410082d90b21))) (q (q (w 0x258c3c7896d0216 0x1d1c3a680870116 0x21d40e3880f0396 0xba44cb8919119e) (w 0x21e0e784b3097a 0x3684042846d0b36 0x1c40118c2f00de 0x120434d835f016a)) (q (w 0x19c436c8d1502be 0x1401180730d26 0x21633f8cac80df 0xe62037c07100de) (w 0x25c4ea850b06a6 0xdf430886fb1b7a 0x166c0588f81134e 0x190448f88d92022)))))) (q (q (q (q (q (w 0x3684011833906ea 0x284414a80988117 0x154c58c40979a02 0xecc3648197098e) (w 0x21c1b68369012e 0x233c43a81c7101e 0x12e425e82e91232 0x368404581cf0966)) (q (w 0x1c403b846d0a3e 0x14d4298852d00e6 0x1bc066802300de 0x1d440c84a680df) (w 0x12cc4a988d9076e 0xedc02b81a880e7 0x23e4467892500aa 0x2146d08073123e))) (q (q (w 0x251a02bc07100de 0x11b41ce8eeb0022 0xacc0008e2105ea 0x1448f83390cd6) (w 0x172c1af86948023 0x14d41d782fd010e 0xbd4150860108da 0x19ac000802d1c42)) (q (w 0x139c00880050972 0x3b440b40119b42 0x1be17a851f0a6a 0x14d41d78501101d) (w 0x12cc00082f50542 0x3684273817700de 0x5ba008c011195a 0x254c03a846d0536)))) (q (q (q (w 0x38c3a4406f839e 0x23e449283b70352 0x3684273806f0966 0x8c03880570022) (w 0xd043bf8b1480df 0xdac4d2896d093e 0x1ce0bb84b312a6 0x17841a0903913dd)) (q (w 0xedc0bb836b12da 0x139c0398055124a 0x15c0088cad1b42 0x46037802300e2) (w 0x16641f084f70d09 0x35d202bc0a10046 0x233c011830d10d6 0xf846b3406f89ce))) (q (q (w 0x15c01180790b32 0x1ce1a7804c80af 0x1e42cc83e11da5 0xbd202bc02300ae) (w 0x1407a8075876a 0x21e6208b7080ef 0x24dc4a9804f08d9 0x12cc41d809f1106)) (q (w 0x1dc2f084d50632 0x121a027c1cf0046 0x22e21084230a62 0x13c2ca84b300b1) (w 0x178426a889b00e2 0x116c039404f800a 0x102c2028013002e 0x226c2f08077009e))))) (q (q (q (q (w 0x1401181cf09aa 0x57c269885e809f 0x3bc413580d3165a 0x11d42b182f50142) (w 0xf8443980bd08d2 0x13a02cc6250b2e 0x13e008806f00ae 0x3d41a7858f0099)) (q (w 0x5c203841d08b6 0x102c00684050026 0x226c7d8404d800a 0x3ce400284d500ba) (w 0xe44928c3d0aa2 0x19ac63e8ed28073 0x8cc02d846080e7 0xa5c3cb8765065a))) (q (q (w 0x15842ae82e702e2 0x27dc4f786a1097a 0x1d1c3a4873714b6 0x24941db83950352) (w 0x246401c891f00e6 0x13402c804f123a 0x1a0c0e7806f00ae 0xe600885390046)) (q (w 0x13633583b516b9 0x286468a85350271 0x13e002800d002e 0x15e03880390109) (w 0x135445180870695 0x66a02cc0050116 0xc6432f8a6d0676 0x16bc2ca822d0aa2)))) (q (q (q (w 0x1f0c38981090476 0x63c2cb84d5000e 0x1403b8953076e 0x2bbc0b0850080b7) (w 0x14d41ce881700df 0x13544a983b700b6 0x12cc00281cf00ee 0x2bbc368901480b7)) (q (w 0x18c24387d70676 0x8b432f866d0d42 0x135400387130b5e 0x203a031c005076e) (w 0x18c29a839d00de 0x16c49283b7072a 0x1dc2cb805909ce 0x73c26a803d061e))) (q (q (w 0x15c01c80111146 0x122008c0050046 0x3bac6974057816e 0xd0c39a8da080b3) (w 0x2754391802714fa 0x3f0c04886fb0dfe 0x142fa8e2108da 0x368202dc00516a2)) (q (w 0x1b5c1ca40639b5a 0x1e2c2c882270c02 0x1bec4b1845913ee 0x155c57984b9097a) (w 0x2464492891f12da 0x17d4341805b122e 0x19ac2e1861a80b7 0x1db4021406f816e))))))) (q (q (q (q (q (q (w 0x34bc0488a7d0e4a 0x9c084851b085e 0x14d47054043800a 0x3f3c40740438086) (w 0x178408783470086 0x10e03785f500b6 0x89202dcc891af1 0x1fb4236862d05f6)) (q (w 0x20a43c9821f0e06 0x16c28f87ad1b5a 0x234446784b50fce 0xcaa039c06f11be) (w 0x1ce4678073015a 0x43c404853500b5 0x299a021c04300e6 0x10c02dc0b70bea))) (q (q (w 0x16600280588087 0x22e402c85e10089 0x10c05b88af116e 0x1f9202cc67f0087) (w 0x12d430f85cf10ca 0x15c05b88b7195a 0x382a021c04300b2 0x43c003853506c2)) (q (w 0x10c71080b70212 0x15e002867f00b6 0x139c582865d14f9 0x9c0b083610966) (w 0x22c1a5859715de 0x275439184d5061e 0x15c0ea86fb0dfe 0x11b405b88a30122)))) (q (q (q (w 0x19fc02d80431c42 0x14d40034057800a 0x1e084810f101e 0xa740e887dd0bcd) (w 0x2bbc013816106c2 0x22c1a585930b2e 0x73c26a830f00ee 0x388423680b71146)) (q (w 0x15c0038005119e 0x1bc4021805b0cfe 0x20a003c005016e 0x128c00340278476) (w 0x49c0134007800a 0x240034027823a 0x10e25c8226800f 0x159a02bc0071ab9))) (q (q (w 0x135c08d40599c02 0x14420405b800a 0x1c03785f680e7 0x1c2fb406f8cfe) (w 0x1354136806080ef 0x2dc03f801f061e 0xefc03b8057000a 0x7e2f2806f0cfe)) (q (w 0x2dc00a83271da5 0x12dc38d8018802b 0x1860a68d9b0082 0x18464480411b35) (w 0x2c6a1838d0016 0x1efc81e855a8017 0x23644a9892d1076 0x15c00a800b0966))))) (q (q (q (q (w 0x1141df801f00ee 0x1da005c06f0bca 0x32b2005c00b00b2 0x2c0028885016e) (w 0x10468a400b877e 0x2c42888cd000a 0xbac02b4015800e 0x1c4a00ac015077e)) (q (w 0x1428b401f8b72 0x1660028a0680af 0x2d92030c00515dd 0x1444d406f800a) (w 0x20e002889480ff 0x1f22042c0050899 0x146ee4087800a 0x2660028d92812f))) (q (q (w 0x10a204fc0050b29 0x1437740ad800a 0x2d6002828e8163 0x302a05cc0050b3d) (w 0x141ad40bb800a 0x2fe00285c6817b 0x1da002c00500b9 0x5600a86d30ace)) (q (w 0x11b202ec2c504f5 0xb14406406d80da 0x30e162871880ef 0x2c2060c2c50181) (w 0xb1441b40b1858a 0x31e3df846c818b 0x3d0a05ec2c50179 0x1b8423640cb858a)))) (q (q (q (w 0x560048014819b 0x8643f283bf1931 0x22d401788490016 0x1e00380b7002a) (w 0x295c201400b9a96 0x130402887e8802b 0x23d447788e7014a 0x1c00888c8805f)) (q (w 0x16e29a805a80a3 0x29633f83390c35 0x212c03d862b00a1 0x3440ef8d7a81a3) (w 0x236433f89fb014a 0x14d41aa88d0814b 0x100c0578c4b0a3e 0xba4466833900a2))) (q (q (w 0x29433e88dd11be 0x1c46488d9013a 0x18ac0ef80c480a3 0x1444258d7b014b) (w 0x27446c867f0672 0x8c2fb40518012 0x1c0084023800e 0x34629a80ae818b)) (q (w 0x1ec31580c51a95 0x10417a40d3800e 0x14406983bf1aba 0x34e00480230cfe) (w 0x312c405810f005d 0x352c692801501a2 0x8c02880c7109a 0x56004800701a6)))))) (q (q (q (q (q (w 0x239c6d6897b0c5d 0x344625851f1016 0x352c4718403015e 0x144069802311ea) (w 0x2946a5402f800e 0x19fc19c802f109a 0x560048015000e 0x26243f8845901b5)) (q (w 0x33428f84c10832 0x4420180af1896 0x13c00a80d3000e 0x14406380230672) (w 0x31c066874a805f 0xbe063802f1a9e 0x205c057cc4b0255 0x217400880d10806))) (q (q (w 0x31c027802f12a6 0x8c0698339000e 0x1f4380402f802a 0x10ec40e886300ce) (w 0xce431580d1014a 0x8c069867f1f7a 0x13e017801505d2 0x216c625862f1255)) (q (w 0x3440528403102a 0x258c14889050672 0x13c61189b10e8e 0x8c028867f05d2) (w 0x13e2f2802f002a 0x100c40b80af10b9 0x19fc19c80d1014a 0x254c48480150046)))) (q (q (q (w 0x19b4116406781a6 0x151438980310b5e 0x156c496830f09aa 0x2174020800f1076) (w 0x2adc033891f018a 0x254c4a38b051362 0x14433f8339009e 0xbc00a802301a6)) (q (w 0x2aa00ac0090bca 0x17d400a4023809a 0x8ec11a8684802b 0xefc005402f88b6) (w 0xc601c8d5c8017 0x1c45880111091 0x2a008c3bf002a 0xefc00380110062))) (q (q (w 0xefc00a8cac8023 0xe606380108063 0x16ec26b8069020d 0x26ba020c21d010a) (w 0x44098873f06ca 0x1cfc11b8031077e 0x13601880110262 0x13e1df830b119d)) (q (w 0x1d1c4bc82cd0966 0xc941ab835f132e 0x1e409a877904a2 0x13c1838d0080a3) (w 0xefc00388cf14a2 0x14405e84b300cf 0x14617483bf00f2 0x142042c2ad1531))))) (q (q (q (q (w 0xc401c800b009a 0x136781800b8022 0x1044ae80a912a5 0x1cfc4d7807d1b72) (w 0x1c4778909002a 0x26ba020c0f711b2 0xb8455b8db900be 0xef2028c0f711de)) (q (w 0x32e404787850a4e 0x26640b08a291732 0xab44d7887f1076 0x26cc0288a991b72) (w 0xa42db82df102e 0x2ec3c88041125a 0x4d43bc82510262 0x23bc49b88830072))) (q (q (w 0x4407b88d9000e 0x13400583bf123e 0xefc6a0400b8062 0x1fc39f4029800e) (w 0x11da020c4d508ee 0xab403383070102 0x1c467804f1532 0x4d42f082e9077e)) (q (w 0x4401c80290062 0x102014c4b30016 0x21441d4031826a 0x251c582845d0076) (w 0x230401885e1125a 0x236400388ef002a 0xa400583bf123e 0x1c4004809d0022)))) (q (q (q (w 0x2e257802a800f 0x1a008c667000d 0x62c00340158332 0xae0ca80068053) (w 0x1a018c191000d 0xc6c0034039831a 0x1061e780068077 0x1a026c059000d)) (q (w 0x20c003404f8af6 0x1663f0800680a3 0x1a02fc275000d 0x299400340678ffe) (w 0x1fe807800680fb 0x1a025c04b000d 0x30c003407780ee 0x20e27a80068103))) (q (q (w 0x1a042c0ad000d 0x94003408f8162 0x2a61118006804b 0x1a055c351000d) (w 0xe1c00340ad8b52 0x2c631b8006815f 0x1a05dc7cd000d 0x2e404440038006)) (q (w 0x27a003c4d500d6 0x135400386790d9a 0xfa402240078fa2 0x1ae1388ed2808b) (w 0x2742cc805d0091 0x1e433f859904fa 0x27e07782d28093 0x12425980a91da5))))))))) (q (q (q (q (q (q (w 0x2e425986e28173 0x124054859a8173 0x1c405c8f030172 0xb94023848c8093) (w 0x1d1c3c5800b05c6 0x95c14f82d2808f 0x29e0868717014e 0x32cc3888257013d)) (q (w 0xda4658409f85ca 0x2c3c9874f013e 0x35c08682e5014e 0x11c4b181d31f86) (w 0x2e02389790122 0x1df2024c3bf0091 0x17404e409f8aca 0x6e10c801a814f))) (q (q (w 0x21dc00c84b700fd 0x2aa00cc0390062 0x3f0c0e9810902c2 0x2440248025013a) (w 0x1fe0248025013a 0x2a64078363116d 0x32b205cc4b30005 0x124001809d07d6)) (q (w 0x1d60248074817b 0x245c17a851f0039 0x2a45be874d00ea 0x21d440788b713e2) (w 0x27400180bd1232 0xc5402485e90092 0xdcc010401d811a 0xf405988b90f26)))) (q (q (q (w 0xb842da88bb118e 0x2740488049061a 0x1c7a010c61f0c62 0x206c445804712c6) (w 0x24433e85b5127e 0x14a41a48dac808f 0xf4462800b1172 0x11c43388bb100e)) (q (w 0x841b3901f1b82 0x2e04e8049017a 0x11dc01f80851891 0x15411380628043) (w 0x12f40b084b90042 0x258c4fb878f03a2 0x2df43a387490e9a 0x12404e80030586))) (q (q (w 0x249448c808d062a 0x19f4407810f00f2 0xc1473b403d916e 0xf4186805d007f) (w 0x2a40878e4f0fde 0x2c40788b713e2 0x23418a8079013a 0x8c6ae400b803a)) (q (w 0x12405c401d8092 0x2d42ec881e8047 0x135401080150052 0x149c06f8574807b) (w 0xe9c6d68fd70a76 0x12bc01e88551c0a 0x1d1c3a689cf0f1e 0x8c18682e107ce))))) (q (q (q (q (w 0x124502801d10c6 0x214c42b831500f2 0x2004046884906c6 0x17a4001400b8016) (w 0xd7c1288066803b 0x274174899705a2 0x1c442e403d8092 0xf400e40478966)) (q (w 0x1bfc39189630e8e 0x9404e809100fe 0x23418a801d8092 0x2c01280470016) (w 0x26c040400b8092 0x33c06481d9012a 0x2a64415828b050a 0x2eec0b284990bae))) (q (q (w 0x19ac03a802d0002 0x17ea016c09d0092 0x27dc54c800f1e72 0x203c45b8b7d0e92) (w 0x1e4005802d0046 0x23402480030012 0x124001833d013a 0x9fc14c400f80e2)) (q (w 0x13c1ab80390662 0x27405d813500ee 0x124007803b0016 0x1a3c043402380f2) (w 0xcc405680590f7a 0x13c1ab8039046a 0x27405d813500ee 0x8c03c80490076)))) (q (q (q (w 0x2e1df800f0016 0x12415080750001 0x3c05b833c801f 0x1ec020861f0006) (w 0xb600580238092 0x12403d861f0171 0x20c428f839e807b 0x584014809703a2)) (q (w 0x274010808f09aa 0x1e400580b70092 0x10a010c02d124a 0x1eb437d852713ee) (w 0x1ac10f88310786 0x245c02a84c10fde 0x246408786830092 0x43c0058021124a))) (q (q (w 0xf4161891f005a 0x1ec30f8079005a 0x8603d861f1f82 0xb603d861f1ab9) (w 0x187c01680211959 0x86005807b016e 0x2c05b803d13e1 0xd2a010c3bf0042)) (q (w 0x12404584d500c2 0x864259806a805b 0x24c01080031532 0x17dc024800b0142) (w 0x3a01ec021039e 0x3e03d862b0082 0x202015c02b0059 0x274644871b029a)))))) (q (q (q (q (q (w 0x1147df40418092 0x27dc17580af075e 0x10428f85910f1a 0x1c4001807b0c56) (w 0x124025802b1b8a 0x6c54c400f801e 0x3c01880391ada 0x84038807b0c56)) (q (w 0x73c2fb800b007a 0x18ac656400f8042 0x2c05b807b00e2 0x2922005c009001e) (w 0x15a007ca4f067e 0x12400584d9023a 0x2c02480328037 0x2c0688d4a8043))) (q (q (w 0xb400a802e8057 0x12400585db00b6 0xc6400240158056 0x2492002c0290092) (w 0x24740d38f390bf2 0x12406880030966 0x1c4010809d0016 0x123c2be4005800a)) (q (w 0xddc00880a300a2 0x2c2ed84d500b6 0x52008c04900a6 0xc32002c079000a) (w 0x247200ac0a7007e 0x3ef42da8831013e 0x2c068800305d2 0x1e4010809d0092)))) (q (q (q (w 0xebc79840298056 0x21dc26085f90fde 0x16d402a807d123a 0x1cc00082e91f7a) (w 0x14d4068801b0006 0x8404e80490016 0x14015802900f2 0x13bc00740018bea)) (q (w 0x12cc1df88b6800b 0x34445b400f9182 0x3c00a87e5096a 0x3572000c0010016) (w 0x60388001077e 0x15dc002400f9442 0x30cc1f582e913e2 0x1604e8001001e))) (q (q (w 0x1a466f802704e5 0x2c02489891c5e 0x230465684c10fca 0x45028071000a) (w 0x9424e808c8003 0x16000801d0092 0x1402480470049 0x35b2000c0090002)) (q (w 0x272401b8019012a 0x134091853500e6 0x27405280010016 0x2c54180490002) (w 0x32b2002c3bf0002 0x12404e80a50bee 0x1c40028001039e 0xe41358034800b))))) (q (q (q (q (w 0x13c05586230062 0x4002803b0242 0x8c000c00b0092 0x7c0084005877e) (w 0x12402f807b0a6a 0x2600280010016 0x2c0008d4d1ced 0x1405b8009000e)) (q (w 0x2a6403c80010092 0x9c4041400780e2 0x2c000822100be 0x46a680828013) (w 0xa007c0b10016 0x12400080b7067a 0x2001c0070012 0x2a640038003001e))) (q (q (w 0x304044400380e2 0x1b5405f80650496 0x85c0268049013a 0x14000800b0132) (w 0xefc0388a990006 0x2001c00d0003 0x102400040058836 0x262028000800f)) (q (w 0x2005c41f0001 0x5c000400d8026 0x462038000801f 0xc006800f1ad9) (w 0x187c03780ca8007 0x14004800108b6 0x1b400180070016 0x889890006)))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z893 := (m.upC 17 0 [19, 49] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z896 := (m.upC 17 0 [21, 49] (by decide))
  have Z898 := (m.upC 17 0 [25, 49] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1716 := (m.upC 33 0 [32, 41] (by decide))
  have Z1721 := (m.upC 33 0 [35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [41, 49] (by decide))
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
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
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
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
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
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h40 h48 h59 h86 h90 h95 h107 h112 h115 h125 h128
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u43 := (R u107 Z2170 107)
  have u51 := (R u115 Z2594 115)
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577122 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3919,(R u1 Z9 1),(R u1 Z9 1)⟩,Z789,(R u34 (R u1 Z1668 1) 34),Z2753⟩,⟨⟨Z308,Z4008,Z308,Z308⟩,(R u82 Z999 82),Z1905,(R u59 (R (R Z3042 u43 43) u51 51) 59)⟩,⟨⟨Z498,Z4090,Z498,Z498⟩,Z1225,(R u107 Z2197 107),Z3465⟩,⟨Z648,Z1437,(R u127 Z2422 127),Z3735⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3941,(R u1 Z92 1),(R u1 Z92 1)⟩,Z820,(R u98 Z1735 98),(R u127 Z2840 127)⟩,⟨⟨Z334,Z4026,Z334,Z334⟩,Z1043,(R (R Z1984 u47 47) u55 55),(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z544,Z4111,Z544,Z544⟩,(R Z1282 u90 90),(R u48 Z2235 48),Z3538⟩,⟨Z670,Z1479,(R u34 (R u18 Z2560 18) 34),Z3801⟩⟩,⟨⟨⟨Z139,Z3960,Z139,Z139⟩,(R u18 Z893 18),(R u115 (R u107 Z1792 107) 115),(R (R Z2911 u104 104) u128 128)⟩,⟨⟨Z385,Z4046,Z385,Z385⟩,(R u18 Z1094 18),(R u48 (R u40 Z2031 40) 48),Z3321⟩,⟨⟨Z586,Z4150,Z586,Z586⟩,(R u59 Z1351 59),(R (R Z2302 u47 47) u61 61),Z3602⟩,⟨Z717,Z1514,(R (R u115 Z2641 115) u123 123),Z3854⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3979,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u115 Z952 115),Z1874,Z2966⟩,⟨⟨(R u1 Z426 1),Z4065,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1182,(R u34 Z2119 34),Z3422⟩,⟨Z618,Z1395,(R u48 Z2343 48),Z3651⟩,⟨Z768,(R (R Z1628 u31 31) u64 64),Z2699,Z3899⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3924,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u48 Z795 48),(R u98 (R u65 Z1694 65) 98),Z2776⟩,⟨⟨Z315,Z4012,Z315,Z315⟩,(R u82 Z1009 82),(R u40 (R u34 Z1918 34) 40),(R u59 Z3081 59)⟩,⟨⟨Z512,Z4096,Z512,Z512⟩,(R Z1229 u86 86),(R u107 Z2203 107),Z3491⟩,⟨Z653,(R Z1441 u90 90),(R u127 Z2428 127),Z3756⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3945,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z828 u112 112),(R u98 Z1740 98),(R u127 Z2847 127)⟩,⟨⟨Z341,Z4031,Z341,Z341⟩,Z1063,(R Z2008 u104 104),Z3221⟩,⟨⟨(R u107 Z548 107),Z4126,(R u107 Z548 107),(R u107 Z548 107)⟩,(R u18 Z1293 18),(R u48 Z2242 48),Z3551⟩,⟨Z700,(R (R Z1497 u95 95) u125 125),(R u98 (R u82 Z2586 82) 98),Z3809⟩⟩,⟨⟨⟨Z177,Z3964,Z177,Z177⟩,(R u18 (R Z900 u2 2) 18),(R u40 (R u34 Z1812 34) 40),Z2922⟩,⟨⟨(R Z402 u104 104),Z4050,(R Z402 u104 104),(R Z402 u104 104)⟩,Z1132,Z2083,Z3328⟩,⟨⟨Z596,Z4159,Z596,Z596⟩,(R Z1362 u31 31),Z2324,Z3615⟩,⟨Z721,Z1520,(R (R u115 Z2646 115) u123 123),Z3861⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3984,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u115 Z962 115),Z1886,Z2989⟩,⟨⟨(R u65 Z441 65),Z4071,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1191,(R u34 Z2135 34),Z3434⟩,⟨Z622,Z1406,Z2362,Z3682⟩,⟨(R Z774 u95 95),Z1643,(R (R Z2724 u55 55) u61 61),Z3903⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3930,(R u65 Z29 65),(R u65 Z29 65)⟩,Z805,(R u34 Z1716 34),Z2787⟩,⟨⟨Z320,Z4016,Z320,Z320⟩,Z1021,(R u98 Z1937 98),Z3117⟩,⟨⟨Z520,Z4100,Z520,Z520⟩,Z1235,(R u107 Z2211 107),Z3498⟩,⟨Z658,Z1447,(R (R u48 (R Z2458 u47 47) 48) u64 64),Z3763⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3949,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 (R u1 Z838 1) 18),(R (R Z1770 u43 43) u51 51),Z2859⟩,⟨⟨Z346,Z4035,Z346,Z346⟩,(R Z1070 u86 86),(R u48 (R u40 Z2016 40) 48),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z555,Z4131,Z555,Z555⟩,(R u18 Z1302 18),(R u107 Z2257 107),Z3575⟩,⟨Z705,Z1501,(R u115 Z2624 115),Z3826⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3968,(R Z191 u66 66),(R Z191 u66 66)⟩,Z917,(R u98 Z1839 98),Z2948⟩,⟨⟨Z406,Z4055,Z406,Z406⟩,(R (R Z1154 u31 31) u55 55),(R u107 Z2094 107),Z3339⟩,⟨⟨Z606,Z4163,Z606,Z606⟩,Z1381,Z2329,Z3620⟩,⟨(R (R Z747 u31 31) u47 47),Z1536,(R u115 Z2679 115),Z3874⟩⟩,⟨⟨⟨Z244,Z3991,Z244,Z244⟩,(R u18 Z971 18),Z1893,Z3003⟩,⟨⟨(R u65 Z449 65),Z4076,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1202,(R u98 Z2151 98),Z3451⟩,⟨Z628,Z1413,Z2374,Z3690⟩,⟨Z778,(R Z1653 u95 95),Z2733,Z3908⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3937,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z811,(R u34 (R Z1729 u2 2) 34),(R Z2804 u86 86)⟩,⟨⟨Z330,Z4020,Z330,Z330⟩,Z1032,(R u98 Z1950 98),(R Z3121 u123 123)⟩,⟨⟨Z539,Z4106,Z539,Z539⟩,Z1273,(R (R u107 Z2220 107) u123 123),Z3517⟩,⟨Z664,(R (R Z1470 u31 31) u61 61),Z2539,Z3774⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3956,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 (R u65 Z864 65) 82),(R u107 Z1781 107),(R Z2907 u128 128)⟩,⟨⟨Z350,Z4040,Z350,Z350⟩,(R u18 Z1081 18),(R u48 (R u40 Z2025 40) 48),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨⟨Z559,Z4146,Z559,Z559⟩,Z1341,Z2276,Z3591⟩,⟨Z711,Z1507,(R u115 Z2632 115),Z3832⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3974,(R u1 Z205 1),(R u1 Z205 1)⟩,Z948,Z1852,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨(R u1 Z420 1),Z4061,(R u1 Z420 1),(R u1 Z420 1)⟩,(R Z1177 u95 95),(R u107 Z2106 107),Z3378⟩,⟨⟨Z614,Z4167,Z614,Z614⟩,(R Z1391 u123 123),(R u48 Z2333 48),Z3637⟩,⟨Z752,(R (R Z1551 u86 86) u90 90),(R u115 Z2683 115),Z3881⟩⟩,⟨⟨⟨Z288,Z3997,Z288,Z288⟩,(R u18 Z982 18),Z1900,(R Z3017 u90 90)⟩,⟨⟨Z460,Z4080,Z460,Z460⟩,Z1215,(R u98 Z2160 98),Z3460⟩,⟨Z643,Z1427,(R Z2378 u112 112),Z3706⟩,⟨(R u48 Z784 48),(R (R Z1657 u95 95) u128 128),(R Z2748 u125 125),Z3915⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3921,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u48 Z790 48),(R u34 (R u1 Z1669 1) 34),Z2755⟩,⟨⟨Z309,Z4009,Z309,Z309⟩,(R u82 Z1000 82),(R u40 (R u34 Z1906 34) 40),Z3071⟩,⟨⟨(R (R Z509 u66 66) u90 90),Z4093,(R (R Z509 u66 66) u90 90),(R (R Z509 u66 66) u90 90)⟩,Z1226,(R u107 Z2198 107),Z3467⟩,⟨Z650,Z1438,(R u127 Z2424 127),Z3738⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3942,(R u1 Z99 1),(R u1 Z99 1)⟩,(R Z825 u112 112),(R u98 Z1736 98),(R u127 Z2841 127)⟩,⟨⟨Z335,Z4027,Z335,Z335⟩,Z1044,(R Z2005 u104 104),(R (R Z3200 u61 61) u64 64)⟩,⟨⟨(R u107 Z545 107),Z4112,(R u107 Z545 107),(R u107 Z545 107)⟩,(R Z1285 u90 90),(R u48 Z2236 48),Z3540⟩,⟨Z690,(R Z1494 u95 95),(R u34 (R u18 Z2561 18) 34),Z3803⟩⟩,⟨⟨⟨Z149,Z3961,Z149,Z149⟩,(R u18 Z894 18),(R u40 (R u34 Z1800 34) 40),Z2912⟩,⟨⟨Z393,Z4047,Z393,Z393⟩,(R u18 Z1095 18),(R u40 Z2034 40),Z3323⟩,⟨⟨Z588,Z4151,Z588,Z588⟩,(R u59 Z1356 59),Z2307,Z3604⟩,⟨Z718,Z1515,(R (R u115 Z2642 115) u123 123),Z3855⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3980,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u115 Z953 115),Z1880,Z2972⟩,⟨⟨(R u65 Z434 65),Z4066,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1184,(R u34 Z2125 34),Z3424⟩,⟨Z619,Z1400,(R u48 Z2344 48),Z3661⟩,⟨(R Z771 u95 95),(R (R Z1629 u31 31) u64 64),Z2700,Z3900⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3925,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u48 Z796 48),(R u98 (R u65 Z1695 65) 98),Z2778⟩,⟨⟨Z317,Z4013,Z317,Z317⟩,(R u82 Z1010 82),(R u34 Z1922 34),(R Z3097 u64 64)⟩,⟨⟨Z513,Z4097,Z513,Z513⟩,(R Z1230 u86 86),(R u107 Z2205 107),Z3493⟩,⟨Z654,(R Z1442 u90 90),(R u48 (R u40 Z2446 40) 48),Z3758⟩⟩,⟨⟨⟨Z113,Z3946,Z113,Z113⟩,(R Z829 u112 112),(R u98 Z1742 98),(R u127 (R u115 Z2849 115) 127)⟩,⟨⟨Z342,Z4032,Z342,Z342⟩,Z1064,(R Z2009 u104 104),Z3222⟩,⟨⟨Z550,Z4128,Z550,Z550⟩,(R u18 Z1296 18),(R Z2247 u43 43),Z3553⟩,⟨Z701,(R Z1498 u125 125),(R u98 (R u82 Z2587 82) 98),Z3813⟩⟩,⟨⟨⟨Z184,Z3965,Z184,Z184⟩,(R u82 Z901 82),(R u98 Z1827 98),(R u59 Z2928 59)⟩,⟨⟨(R Z403 u104 104),Z4051,(R Z403 u104 104),(R Z403 u104 104)⟩,(R Z1150 u31 31),(R Z2088 u43 43),Z3333⟩,⟨⟨Z599,Z4160,Z599,Z599⟩,Z1369,(R Z2325 u125 125),Z3617⟩,⟨Z722,Z1525,Z2647,Z3866⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3985,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u115 Z963 115),Z1887,Z2992⟩,⟨⟨(R u65 Z443 65),Z4072,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1192,(R u34 Z2137 34),Z3437⟩,⟨Z625,Z1407,Z2363,Z3684⟩,⟨(R Z775 u95 95),Z1644,(R (R Z2726 u55 55) u61 61),Z3904⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3933,(R u65 Z30 65),(R u65 Z30 65)⟩,Z806,(R u34 Z1721 34),Z2793⟩,⟨⟨Z323,Z4017,Z323,Z323⟩,Z1023,(R u98 Z1938 98),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z524,Z4101,Z524,Z524⟩,Z1236,(R u107 Z2214 107),Z3500⟩,⟨Z659,Z1455,Z2488,Z3764⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3951,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 (R u1 Z840 1) 18),(R u107 Z1777 107),(R (R Z2881 u55 55) u64 64)⟩,⟨⟨Z347,Z4036,Z347,Z347⟩,(R Z1072 u86 86),(R u48 (R u40 Z2019 40) 48),(R (R Z3226 u125 125) u128 128)⟩,⟨⟨(R u107 Z556 107),Z4132,(R u107 Z556 107),(R u107 Z556 107)⟩,(R u18 Z1303 18),(R u107 Z2258 107),Z3579⟩,⟨Z706,Z1502,(R u115 Z2626 115),Z3827⟩⟩,⟨⟨⟨Z194,Z3969,Z194,Z194⟩,Z922,(R u98 Z1840 98),Z2958⟩,⟨⟨(R u1 Z408 1),Z4057,(R u1 Z408 1),(R u1 Z408 1)⟩,(R (R Z1155 u31 31) u55 55),Z2096,Z3341⟩,⟨⟨Z610,Z4164,Z610,Z610⟩,(R Z1388 u95 95),(R u48 Z2330 48),Z3632⟩,⟨(R (R Z748 u31 31) u47 47),Z1542,(R u115 Z2680 115),Z3875⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3992,(R Z270 u2 2),(R Z270 u2 2)⟩,(R u18 Z972 18),Z1894,(R Z3013 u90 90)⟩,⟨⟨(R u65 Z450 65),Z4077,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1205,(R u98 Z2154 98),Z3452⟩,⟨Z631,Z1418,Z2375,Z3697⟩,⟨Z780,(R (R Z1654 u95 95) u128 128),Z2739,Z3911⟩⟩⟩,⟨⟨⟨⟨Z88,Z3938,Z88,Z88⟩,Z814,(R u98 Z1730 98),(R Z2805 u86 86)⟩,⟨⟨Z331,Z4021,Z331,Z331⟩,Z1037,(R Z1955 u104 104),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z541,Z4107,Z541,Z541⟩,Z1274,(R (R u107 Z2221 107) u123 123),Z3521⟩,⟨Z665,(R (R Z1471 u31 31) u61 61),Z2541,Z3793⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3957,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 (R u65 Z866 65) 82),(R u115 (R u107 Z1789 107) 115),(R Z2908 u104 104)⟩,⟨⟨Z351,Z4042,Z351,Z351⟩,(R u18 Z1087 18),(R u48 (R u40 Z2026 40) 48),Z3317⟩,⟨⟨Z565,Z4147,Z565,Z565⟩,(R u59 Z1345 59),(R (R Z2297 u47 47) u61 61),Z3594⟩,⟨Z713,Z1510,(R u115 Z2633 115),Z3848⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3976,(R u1 Z211 1),(R u1 Z211 1)⟩,Z949,Z1854,(R Z2962 u123 123)⟩,⟨⟨(R u1 Z421 1),Z4062,(R u1 Z421 1),(R u1 Z421 1)⟩,(R Z1179 u95 95),Z2109,Z3382⟩,⟨Z615,(R (R Z1392 u95 95) u123 123),Z2339,Z3639⟩,⟨Z755,(R (R Z1552 u86 86) u90 90),Z2691,Z3895⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u86 86),Z3998,(R (R Z296 u66 66) u86 86),(R (R Z296 u66 66) u86 86)⟩,(R u18 Z985 18),Z1901,(R u63 (R u59 Z3019 59) 63)⟩,⟨⟨(R Z483 u2 2),Z4083,(R Z483 u2 2),(R Z483 u2 2)⟩,Z1216,(R u98 Z2161 98),Z3462⟩,⟨Z645,Z1428,(R Z2379 u112 112),Z3726⟩,⟨Z785,Z1659,(R Z2750 u125 125),Z3916⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3922,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u48 Z792 48),(R u98 (R u65 Z1689 65) 98),Z2761⟩,⟨⟨Z310,Z4010,Z310,Z310⟩,(R u82 Z1007 82),(R u40 (R u34 Z1916 34) 40),(R u59 Z3074 59)⟩,⟨⟨(R (R Z510 u66 66) u90 90),Z4094,(R (R Z510 u66 66) u90 90),(R (R Z510 u66 66) u90 90)⟩,Z1227,(R u107 Z2200 107),Z3488⟩,⟨Z651,Z1439,(R u127 (R u107 Z2425 107) 127),Z3739⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3943,(R u1 Z100 1),(R u1 Z100 1)⟩,(R Z826 u112 112),(R u98 Z1737 98),(R u127 (R u115 Z2843 115) 127)⟩,⟨⟨Z336,Z4029,Z336,Z336⟩,Z1046,(R Z2006 u104 104),(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z546,Z4113,Z546,Z546⟩,(R Z1286 u90 90),(R u48 Z2240 48),Z3542⟩,⟨Z694,(R (R Z1495 u95 95) u125 125),(R u98 (R u82 Z2577 82) 98),Z3806⟩⟩,⟨⟨⟨Z172,Z3962,Z172,Z172⟩,(R u18 Z896 18),(R u40 (R u34 Z1810 34) 40),(R u59 Z2915 59)⟩,⟨⟨Z400,Z4048,Z400,Z400⟩,Z1129,Z2064,Z3325⟩,⟨⟨Z590,Z4152,Z590,Z590⟩,(R u59 Z1357 59),Z2311,Z3613⟩,⟨Z719,Z1516,(R (R u115 Z2644 115) u123 123),Z3856⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3982,(R u65 Z231 65),(R u65 Z231 65)⟩,Z960,Z1881,Z2977⟩,⟨⟨(R u65 Z437 65),Z4067,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1187,(R u34 Z2131 34),Z3427⟩,⟨Z620,Z1401,(R u48 Z2345 48),Z3665⟩,⟨Z772,(R (R Z1630 u31 31) u64 64),(R (R Z2721 u55 55) u61 61),Z3901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3927,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u48 Z797 48),(R u34 Z1714 34),Z2781⟩,⟨⟨Z318,Z4014,Z318,Z318⟩,(R u82 Z1011 82),(R u34 Z1924 34),Z3111⟩,⟨⟨Z517,Z4098,Z517,Z517⟩,(R Z1231 u86 86),(R u107 Z2207 107),Z3495⟩,⟨Z656,(R Z1444 u90 90),(R u48 (R u40 Z2450 40) 48),Z3759⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3947,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 (R u1 Z833 1) 18),(R u98 (R Z1745 u66 66) 98),(R u127 (R u115 Z2850 115) 127)⟩,⟨⟨Z344,Z4033,Z344,Z344⟩,Z1065,Z2010,Z3223⟩,⟨⟨(R u107 Z551 107),Z4129,(R u107 Z551 107),(R u107 Z551 107)⟩,(R u18 Z1297 18),(R u107 Z2252 107),Z3560⟩,⟨Z702,(R (R Z1499 u95 95) u125 125),(R u115 Z2621 115),Z3816⟩⟩,⟨⟨⟨Z185,Z3966,Z185,Z185⟩,(R u82 Z909 82),(R u98 Z1828 98),Z2946⟩,⟨⟨(R Z404 u104 104),Z4052,(R Z404 u104 104),(R Z404 u104 104)⟩,(R (R Z1151 u31 31) u55 55),(R u107 Z2091 107),Z3335⟩,⟨⟨Z600,Z4161,Z600,Z600⟩,Z1370,(R Z2326 u125 125),Z3618⟩,⟨Z723,Z1529,(R Z2671 u51 51),Z3868⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3986,(R u65 Z238 65),(R u65 Z238 65)⟩,Z964,Z1888,Z2994⟩,⟨⟨(R u65 Z446 65),Z4074,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1197,(R u98 Z2145 98),Z3439⟩,⟨Z626,Z1411,Z2364,Z3686⟩,⟨(R Z776 u95 95),Z1646,Z2730,Z3905⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3935,(R u65 Z31 65),(R u65 Z31 65)⟩,Z808,(R u34 Z1724 34),(R Z2801 u86 86)⟩,⟨⟨Z328,Z4018,Z328,Z328⟩,Z1025,(R u98 Z1948 98),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z529,Z4102,Z529,Z529⟩,Z1248,(R (R u107 Z2217 107) u123 123),Z3505⟩,⟨Z660,(R Z1468 u31 31),(R Z2512 u51 51),Z3765⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3953,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 (R u65 Z859 65) 82),(R u115 Z1778 115),Z2898⟩,⟨⟨Z348,Z4037,Z348,Z348⟩,(R Z1074 u86 86),(R u48 (R u40 Z2020 40) 48),(R (R Z3227 u125 125) u128 128)⟩,⟨⟨(R u107 Z557 107),Z4144,(R u107 Z557 107),(R u107 Z557 107)⟩,(R u18 Z1305 18),(R u107 Z2259 107),Z3582⟩,⟨Z707,Z1503,(R u115 Z2627 115),Z3829⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3971,(R u1 Z195 1),(R u1 Z195 1)⟩,(R Z939 u51 51),(R u98 Z1841 98),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨(R u1 Z411 1),Z4058,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1156,(R u107 Z2102 107),Z3345⟩,⟨⟨Z612,Z4165,Z612,Z612⟩,(R (R Z1389 u95 95) u123 123),(R u48 Z2331 48),Z3633⟩,⟨(R (R Z749 u31 31) u47 47),(R (R Z1547 u86 86) u90 90),(R u115 Z2681 115),Z3878⟩⟩,⟨⟨⟨Z275,Z3993,Z275,Z275⟩,(R u18 Z974 18),Z1898,(R Z3015 u90 90)⟩,⟨⟨(R u65 Z452 65),Z4078,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1213,(R u98 Z2157 98),Z3456⟩,⟨Z633,Z1425,(R Z2376 u112 112),Z3703⟩,⟨(R u48 Z781 48),(R (R Z1655 u95 95) u128 128),Z2745,Z3913⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3939,(R u1 Z89 1),(R u1 Z89 1)⟩,Z815,(R u98 Z1731 98),(R u127 Z2834 127)⟩,⟨⟨Z332,Z4022,Z332,Z332⟩,Z1038,Z1958,Z3177⟩,⟨⟨(R u107 Z542 107),Z4109,(R u107 Z542 107),(R u107 Z542 107)⟩,Z1277,(R (R u107 Z2222 107) u123 123),Z3525⟩,⟨Z666,(R (R Z1473 u31 31) u61 61),(R u34 (R u18 Z2551 18) 34),Z3794⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3958,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z887 18),(R u107 Z1790 107),(R (R Z2909 u104 104) u128 128)⟩,⟨⟨Z353,Z4043,Z353,Z353⟩,(R u18 Z1088 18),(R u48 (R u40 Z2028 40) 48),Z3318⟩,⟨⟨Z568,Z4148,Z568,Z568⟩,Z1349,(R (R Z2299 u47 47) u61 61),Z3595⟩,⟨Z714,Z1512,(R u115 Z2636 115),Z3849⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3977,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u115 Z950 115),Z1866,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨(R u1 Z423 1),Z4063,(R u1 Z423 1),(R u1 Z423 1)⟩,(R Z1180 u95 95),Z2115,Z3412⟩,⟨Z616,(R (R Z1393 u95 95) u123 123),(R u48 Z2341 48),Z3641⟩,⟨Z757,Z1606,Z2692,Z3896⟩⟩,⟨⟨⟨Z300,Z4003,Z300,Z300⟩,(R u82 Z997 82),Z1903,(R u63 (R u59 Z3025 59) 63)⟩,⟨⟨(R Z484 u2 2),Z4084,(R Z484 u2 2),(R Z484 u2 2)⟩,Z1217,(R u98 Z2163 98),Z3463⟩,⟨Z646,Z1429,(R Z2381 u112 112),Z3729⟩,⟨(R u48 Z786 48),(R u34 (R u1 Z1663 1) 34),(R Z2751 u125 125),Z3917⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3923,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u48 Z793 48),(R u98 (R u65 Z1692 65) 98),Z2762⟩,⟨⟨Z314,Z4011,Z314,Z314⟩,(R u82 Z1008 82),(R u40 (R u34 Z1917 34) 40),(R u59 Z3075 59)⟩,⟨⟨(R (R Z511 u66 66) u90 90),Z4095,(R (R Z511 u66 66) u90 90),(R (R Z511 u66 66) u90 90)⟩,Z1228,(R u107 Z2201 107),Z3489⟩,⟨Z652,Z1440,(R u127 (R u107 Z2427 107) 127),Z3741⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3944,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z827 u112 112),(R u98 Z1739 98),(R u127 Z2846 127)⟩,⟨⟨Z340,Z4030,Z340,Z340⟩,Z1048,(R Z2007 u104 104),Z3220⟩,⟨⟨(R u107 Z547 107),Z4125,(R u107 Z547 107),(R u107 Z547 107)⟩,(R u18 Z1290 18),(R u48 Z2241 48),Z3543⟩,⟨Z695,(R (R Z1496 u95 95) u125 125),(R u98 (R u82 Z2583 82) 98),Z3808⟩⟩,⟨⟨⟨Z175,Z3963,Z175,Z175⟩,(R u18 Z898 18),(R u40 (R u34 Z1811 34) 40),(R u59 Z2916 59)⟩,⟨⟨(R Z401 u104 104),Z4049,(R Z401 u104 104),(R Z401 u104 104)⟩,Z1130,Z2070,Z3327⟩,⟨⟨Z593,Z4158,Z593,Z593⟩,(R u59 Z1361 59),(R Z2323 u125 125),Z3614⟩,⟨Z720,Z1519,(R (R u115 Z2645 115) u123 123),Z3860⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3983,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u115 Z961 115),Z1882,Z2978⟩,⟨⟨(R u65 Z440 65),Z4069,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1190,(R u34 Z2132 34),Z3432⟩,⟨Z621,Z1404,Z2361,Z3680⟩,⟨(R Z773 u95 95),(R (R Z1631 u31 31) u64 64),(R (R Z2722 u55 55) u61 61),Z3902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3928,(R u65 Z28 65),(R u65 Z28 65)⟩,Z804,(R u34 Z1715 34),Z2782⟩,⟨⟨Z319,Z4015,Z319,Z319⟩,(R u82 Z1012 82),(R u98 Z1936 98),Z3113⟩,⟨⟨Z518,Z4099,Z518,Z518⟩,(R Z1234 u86 86),(R u107 Z2209 107),Z3496⟩,⟨Z657,(R Z1446 u90 90),(R u48 (R u40 Z2453 40) 48),Z3762⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3948,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u18 (R u1 Z836 1) 18),Z1746,(R u127 Z2852 127)⟩,⟨⟨Z345,Z4034,Z345,Z345⟩,Z1069,(R u48 (R u40 Z2013 40) 48),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨(R u107 Z554 107),Z4130,(R u107 Z554 107),(R u107 Z554 107)⟩,(R u18 Z1299 18),(R u107 Z2253 107),Z3561⟩,⟨Z703,Z1500,(R u115 Z2623 115),Z3823⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3967,(R Z190 u66 66),(R Z190 u66 66)⟩,(R (R (R u82 (R Z916 u66 66) 82) u86 86) u90 90),(R u98 Z1829 98),Z2947⟩,⟨⟨(R Z405 u104 104),Z4053,(R Z405 u104 104),(R Z405 u104 104)⟩,(R (R Z1153 u31 31) u55 55),(R u107 Z2093 107),Z3337⟩,⟨⟨Z604,Z4162,Z604,Z604⟩,Z1375,(R Z2328 u125 125),Z3619⟩,⟨Z724,Z1530,(R u115 Z2678 115),Z3873⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3988,(R u65 Z239 65),(R u65 Z239 65)⟩,Z970,Z1892,Z2997⟩,⟨⟨(R u65 Z447 65),Z4075,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1200,(R u98 Z2148 98),Z3446⟩,⟨Z627,Z1412,Z2365,Z3688⟩,⟨Z777,Z1649,Z2732,Z3906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3936,(R u65 Z32 65),(R u65 Z32 65)⟩,Z809,(R u34 Z1726 34),(R Z2802 u86 86)⟩,⟨⟨Z329,Z4019,Z329,Z329⟩,Z1027,(R u98 Z1949 98),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨(R Z536 u43 43),Z4104,(R Z536 u43 43),(R Z536 u43 43)⟩,Z1259,(R (R u107 Z2219 107) u123 123),Z3506⟩,⟨Z663,(R (R Z1469 u31 31) u61 61),(R u115 Z2525 115),Z3773⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3954,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 (R u65 Z862 65) 82),(R u115 (R u107 Z1780 107) 115),(R (R Z2906 u104 104) u128 128)⟩,⟨⟨Z349,Z4038,Z349,Z349⟩,(R u18 Z1077 18),(R u40 Z2021 40),(R u127 Z3260 127)⟩,⟨⟨(R u107 Z558 107),Z4145,(R u107 Z558 107),(R u107 Z558 107)⟩,(R u18 Z1306 18),(R Z2275 u112 112),Z3589⟩,⟨Z709,Z1504,(R u115 Z2630 115),Z3830⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3973,(R u1 Z200 1),(R u1 Z200 1)⟩,(R Z941 u51 51),(R Z1850 u104 104),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨(R u1 Z417 1),Z4060,(R u1 Z417 1),(R u1 Z417 1)⟩,(R Z1176 u95 95),(R u107 Z2103 107),Z3375⟩,⟨⟨Z613,Z4166,Z613,Z613⟩,(R (R Z1390 u95 95) u123 123),(R u48 Z2332 48),Z3635⟩,⟨(R (R Z750 u31 31) u47 47),(R (R Z1548 u86 86) u90 90),(R u115 Z2682 115),Z3879⟩⟩,⟨⟨⟨Z282,Z3994,Z282,Z282⟩,(R u18 Z981 18),Z1899,(R Z3016 u90 90)⟩,⟨⟨Z455,Z4079,Z455,Z455⟩,Z1214,(R u98 Z2158 98),Z3458⟩,⟨Z634,Z1426,(R Z2377 u112 112),Z3704⟩,⟨Z783,(R (R Z1656 u95 95) u128 128),(R Z2747 u125 125),Z3914⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3940,(R u1 Z91 1),(R u1 Z91 1)⟩,Z817,(R u98 Z1732 98),(R u127 (R u115 Z2837 115) 127)⟩,⟨⟨Z333,Z4024,Z333,Z333⟩,Z1039,(R u40 Z1962 40),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z543,Z4110,Z543,Z543⟩,Z1280,Z2223,Z3536⟩,⟨Z669,Z1478,(R u34 (R u18 Z2557 18) 34),Z3800⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3959,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z891 18),(R u115 Z1791 115),(R (R Z2910 u104 104) u128 128)⟩,⟨⟨Z384,Z4045,Z384,Z384⟩,(R u18 Z1089 18),(R u48 (R u40 Z2029 40) 48),Z3319⟩,⟨⟨Z585,Z4149,Z585,Z585⟩,(R u59 Z1350 59),(R (R Z2300 u47 47) u61 61),Z3596⟩,⟨Z716,Z1513,(R u115 Z2639 115),Z3850⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3978,(R u65 Z225 65),(R u65 Z225 65)⟩,Z951,Z1867,Z2965⟩,⟨⟨(R u1 Z424 1),Z4064,(R u1 Z424 1),(R u1 Z424 1)⟩,(R Z1181 u95 95),Z2117,Z3420⟩,⟨Z617,Z1394,(R u48 Z2342 48),Z3644⟩,⟨Z761,Z1617,Z2693,Z3897⟩⟩,⟨⟨⟨Z302,Z4007,Z302,Z302⟩,(R u82 Z998 82),Z1904,(R u63 (R u59 Z3031 59) 63)⟩,⟨⟨Z486,Z4089,Z486,Z486⟩,Z1218,Z2166,Z3464⟩,⟨Z647,Z1430,(R u127 (R u107 Z2420 107) 127),Z3733⟩,⟨(R u48 Z787 48),(R u34 (R u1 Z1666 1) 34),(R Z2752 u125 125),Z3918⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
