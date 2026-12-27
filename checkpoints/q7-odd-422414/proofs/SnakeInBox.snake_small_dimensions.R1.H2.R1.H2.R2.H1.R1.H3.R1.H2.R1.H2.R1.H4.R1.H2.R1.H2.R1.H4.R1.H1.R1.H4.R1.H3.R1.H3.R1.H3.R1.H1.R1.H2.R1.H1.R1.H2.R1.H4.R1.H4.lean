import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1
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
private def s1872410 : Store4 := (node (node (node (node (node (lf 1161964990027087878) (lf 1657386792527724592) (lf 1161964990027087878) (lf 1161964990027087878)) (node (lf 2214797329) (lf 3441009) (lf 2214797329) (lf 2214797329)) (node (lf 100617260679318) (lf 1876142) (lf 100617260679318) (lf 100617260679318)) (lf 50033618231379)) (node (node (lf 1466517) (lf 3416479) (lf 1466517) (lf 1466517)) (node (lf 1876149) (lf 3391869) (lf 1876149) (lf 1876149)) (node (lf 103366643761306) (lf 15033909344) (lf 103366643761306) (lf 103366643761306)) (lf 6510288921)) (node (node (lf 118208171548823) (lf 3547567) (lf 118208171548823) (lf 118208171548823)) (node (lf 129205167038635) (lf 12215058456) (lf 129205167038635) (lf 129205167038635)) (node (lf 47834058006599) (lf 119861129461846) (lf 47834058006599) (lf 47834058006599)) (lf 1843297)) (node (node (lf 14698143899) (lf 3539291) (lf 14698143899) (lf 14698143899)) (node (lf 132503030849709) (lf 14631026778) (lf 132503030849709) (lf 132503030849709)) (lf 129207314800843) (lf 1612345298024710182))) (node (node (node (lf 24740152582155) (lf 25233784920) (lf 24740152582155) (lf 24740152582155)) (node (lf 88521357631633) (lf 3359091) (lf 88521357631633) (lf 88521357631633)) (node (lf 3825541145) (lf 13825917006) (lf 3825541145) (lf 3825541145)) (lf 1761367)) (node (node (lf 1466523) (lf 3383707) (lf 1466523) (lf 1466523)) (node (lf 127005338443943) (lf 3506557) (lf 127005338443943) (lf 127005338443943)) (node (lf 103916399599773) (lf 15704997994) (lf 103916399599773) (lf 103916399599773)) (lf 1558296054712582170)) (node (node (lf 118209782210711) (lf 3440975) (lf 118209782210711) (lf 118209782210711)) (node (lf 12684992683) (lf 123155503644696) (lf 12684992683) (lf 12684992683)) (node (lf 56630151012359) (lf 123159932829786) (lf 56630151012359) (lf 56630151012359)) (lf 15101272225)) (node (node (lf 85837127663781805736280084) (lf 3440993) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 102816619602099) (lf 15704768618) (lf 102816619602099) (lf 102816619602099)) (lf 1695823) (lf 1908841))) (node (node (node (lf 43431850270727) (lf 25502122044) (lf 43431850270727) (lf 43431850270727)) (node (lf 123705863954577) (lf 3252619) (lf 123705863954577) (lf 123705863954577)) (node (lf 101717040857240) (lf 1491045) (lf 101717040857240) (lf 101717040857240)) (lf 1540278906820018198)) (node (node (lf 29139004497941) (lf 3244315) (lf 29139004497941) (lf 29139004497941)) (node (lf 7046897705) (lf 85771570872336) (lf 7046897705) (lf 7046897705)) (node (lf 1441184869865881632) (lf 14630469699) (lf 1441184869865881632) (lf 1441184869865881632)) (lf 120410617757850)) (node (node (lf 7969822190145161576596) (lf 3408215) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 96768768688294) (lf 12483526684) (lf 96768768688294) (lf 96768768688294)) (node (lf 126458200129735) (lf 15369764960) (lf 126458200129735) (lf 126458200129735)) (lf 15436906723)) (node (node (lf 87971601793166) (lf 3359079) (lf 87971601793166) (lf 87971601793166)) (node (lf 12685090997) (lf 1523747) (lf 12685090997) (lf 12685090997)) (lf 1504245711217672206) (lf 132506789404841))) (node (node (node (lf 113261375783055) (lf 3187075) (lf 113261375783055) (lf 113261375783055)) (node (lf 1482921) (lf 3449251) (lf 1482921) (lf 1482921)) (node (lf 103916399583387) (lf 1523779) (lf 103916399583387) (lf 103916399583387)) (lf 1777753)) (node (node (lf 152833727062022) (lf 3195173) (lf 152833727062022) (lf 152833727062022)) (node (lf 15637815465) (lf 9664225296) (lf 15637815465) (lf 15637815465)) (node (lf 811075) (lf 16107044931) (lf 811075) (lf 811075)) (lf 53332555816989)) (node (node (lf 10671595675) (lf 3359067) (lf 10671595675) (lf 10671595675)) (node (lf 1450033) (lf 1491102) (lf 1450033) (lf 1450033)) (node (lf 1663051) (lf 131956831289446) (lf 1663051) (lf 1663051)) (lf 1908965)) (node (node (lf 18143888220177) (lf 3359083) (lf 18143888220177) (lf 18143888220177)) (node (lf 828762948696850582) (lf 1425475) (lf 828762948696850582) (lf 828762948696850582)) (lf 53331750412305) (lf 129758144512170)))) (node (node (node (node (lf 1543626759) (lf 1657386792259289136) (lf 1543626759) (lf 1543626759)) (node (lf 6509830169) (lf 3457393) (lf 6509830169) (lf 6509830169)) (node (lf 1515577) (lf 16107552880) (lf 1515577) (lf 1515577)) (lf 6107619411)) (node (node (lf 1269911) (lf 3449251) (lf 1269911) (lf 1269911)) (node (lf 125356406571176) (lf 3416479) (lf 125356406571176) (lf 125356406571176)) (node (lf 102816283967642) (lf 1523813) (lf 102816283967642) (lf 102816283967642)) (lf 1794139)) (node (node (lf 12282224791) (lf 3178821) (lf 12282224791) (lf 12282224791)) (node (lf 129205167055019) (lf 12483493912) (lf 129205167055019) (lf 129205167055019)) (node (lf 56630151028807) (lf 123159664394326) (lf 56630151028807) (lf 56630151028807)) (lf 1585320401323098144)) (node (node (lf 120409073901723) (lf 3318163) (lf 120409073901723) (lf 120409073901723)) (node (lf 132503030849705) (lf 15033679968) (lf 132503030849705) (lf 132503030849705)) (lf 119860593524939) (lf 127558852821158))) (node (node (node (lf 24740957921293) (lf 25233784888) (lf 24740957921293) (lf 24740957921293)) (node (lf 123705863954589) (lf 3391859) (lf 123705863954589) (lf 123705863954589)) (node (lf 466969) (lf 14362787926) (lf 466969) (lf 466969)) (lf 1540279456911474758)) (node (node (lf 1728667) (lf 3244303) (lf 1728667) (lf 1728667)) (node (lf 127005875314855) (lf 3539325) (lf 127005875314855) (lf 127005875314855)) (node (lf 103915929829532) (lf 16107651184) (lf 103915929829532) (lf 103915929829532)) (lf 120960977617098)) (node (node (lf 1253401) (lf 3457359) (lf 1253401) (lf 1253401)) (node (lf 12685025453) (lf 126454038577176) (lf 12685025453) (lf 12685025453)) (node (lf 127008023109831) (lf 15369715802) (lf 127008023109831) (lf 127008023109831)) (lf 15101206689)) (node (node (lf 85837127663781805736280076) (lf 3490145) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12550856883) (lf 16107421808) (lf 12550856883) (lf 12550856883)) (lf 1504246261309063238) (lf 7584161895))) (node (node (node (lf 1215980696489771014) (lf 1974497) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 1008894837687255184) (lf 3375481) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 101717040758936) (lf 1876150) (lf 101717040758936) (lf 101717040758936)) (lf 118761685926038)) (node (node (lf 954862087519273109) (lf 3277083) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 12416524455) (lf 9663963152) (lf 12416524455) (lf 12416524455)) (node (lf 581699) (lf 15033172035) (lf 581699) (lf 581699)) (lf 1810525)) (node (node (lf 1269787) (lf 3424599) (lf 1269787) (lf 1269787)) (node (lf 96768768688270) (lf 10469531676) (lf 96768768688270) (lf 96768768688270)) (node (lf 14027399367) (lf 126458870415456) (lf 14027399367) (lf 14027399367)) (lf 15705342179)) (node (node (lf 87971601760398) (lf 3408231) (lf 87971601760398) (lf 87971601760398)) (node (lf 12416622741) (lf 15435874339) (lf 12416622741) (lf 12416622741)) (lf 114363102478478) (lf 1080992018976014504))) (node (node (node (lf 1187857) (lf 3227907) (lf 1187857) (lf 1187857)) (node (lf 1876137) (lf 3187075) (lf 1876137) (lf 1876137)) (node (lf 102816351084699) (lf 13825949774) (lf 102816351084699) (lf 102816351084699)) (lf 6510288983)) (node (node (lf 10671562903) (lf 3309861) (lf 10671562903) (lf 10671562903)) (node (lf 15637881001) (lf 119856431841296) (lf 15637881001) (lf 15637881001)) (node (lf 11953940565911115726914) (lf 119860592590926) (lf 11953940565911115726914) (lf 11953940565911115726914)) (lf 6241869853)) (node (node (lf 102815008792731) (lf 3391835) (lf 102815008792731) (lf 102815008792731)) (node (lf 3288670225) (lf 1523870) (lf 3288670225) (lf 3288670225)) (node (lf 50033081294923) (lf 131957099724906) (lf 50033081294923) (lf 50033081294923)) (lf 1941733)) (node (node (lf 2214830105) (lf 3457387) (lf 2214830105) (lf 2214830105)) (node (lf 101167352135846) (lf 14362722390) (lf 101167352135846) (lf 101167352135846)) (lf 62127843434513) (lf 129207784521898)))) (node (node (node (node (lf 5033287691) (lf 24831082578) (lf 5033287691) (lf 5033287691)) (node (lf 6509830161) (lf 3482023) (lf 6509830161) (lf 6509830161)) (node (lf 3825639449) (lf 1523894) (lf 3825639449) (lf 3825639449)) (lf 14698602707)) (node (node (lf 1466519) (lf 3482023) (lf 1466519) (lf 1466519)) (node (lf 1368103) (lf 3441021) (lf 1368103) (lf 1368103)) (node (lf 1548349) (lf 1876154) (lf 1548349) (lf 1548349)) (lf 1558296054712647754)) (node (node (lf 14429708439) (lf 3359055) (lf 14429708439) (lf 14429708439)) (node (lf 128654538801323) (lf 10201096216) (lf 128654538801323) (lf 128654538801323)) (node (lf 56630687948871) (lf 126458199326806) (lf 56630687948871) (lf 56630687948871)) (lf 1585320401323032608)) (node (node (lf 14698373275) (lf 3375457) (lf 14698373275) (lf 14698373275)) (node (lf 132503030849681) (lf 1876126) (lf 132503030849681) (lf 132503030849681)) (lf 128656686547147) (lf 127558852591782))) (node (node (node (lf 1171471) (lf 25233653816) (lf 1171471) (lf 1171471)) (node (lf 88521357598865) (lf 3473779) (lf 88521357598865) (lf 88521357598865)) (node (lf 101717107974297) (lf 14631223386) (lf 101717107974297) (lf 101717107974297)) (lf 1540279456911474710)) (node (node (lf 1728691) (lf 3522833) (lf 1728691) (lf 1728691)) (node (lf 127005875364007) (lf 3383707) (lf 127005875364007) (lf 127005875364007)) (node (lf 499769) (lf 13825065027) (lf 499769) (lf 499769)) (lf 120960977617050)) (node (node (lf 48929945346069) (lf 3539279) (lf 48929945346069) (lf 48929945346069)) (node (lf 15906349229) (lf 10604478492) (lf 15906349229) (lf 15906349229)) (node (lf 117661570236615) (lf 126458467762266) (lf 117661570236615) (lf 117661570236615)) (lf 1859683)) (node (node (lf 88521357582479) (lf 3514795) (lf 88521357582479) (lf 88521357582479)) (node (lf 12416622771) (lf 1425443) (lf 12416622771) (lf 12416622771)) (lf 1504246261309063182) (lf 62129454243881))) (node (node (node (lf 96217938927759) (lf 1966304) (lf 96217938927759) (lf 96217938927759)) (node (lf 10773348927599370633250) (lf 3408249) (lf 10773348927599370633250) (lf 10773348927599370633250)) (node (lf 101716906541208) (lf 15704965226) (lf 101716906541208) (lf 101716906541208)) (lf 118761685827734)) (node (node (lf 1237015) (lf 3522845) (lf 1237015) (lf 1237015)) (node (lf 15637749927) (lf 12214992912) (lf 15637749927) (lf 15637749927)) (node (lf 614467) (lf 15435874371) (lf 614467) (lf 614467)) (lf 53332555817045)) (node (node (lf 50029725442059) (lf 3473751) (lf 50029725442059) (lf 50029725442059)) (node (lf 96768768655502) (lf 131951865233436) (lf 96768768655502) (lf 96768768655502)) (node (lf 14564270279) (lf 128657893703776) (lf 14564270279) (lf 14564270279)) (lf 860261)) (node (node (lf 87421510402190) (lf 3178857) (lf 87421510402190) (lf 87421510402190)) (node (lf 101717107957927) (lf 1491118) (lf 101717107957927) (lf 101717107957927)) (lf 113813011087502) (lf 1630361895557480490))) (node (node (node (lf 82209907429036952849072140) (lf 3260675) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1482925) (lf 3219847) (lf 1482925) (lf 1482925)) (node (lf 103366643826858) (lf 14362820694) (lf 103366643826858) (lf 103366643826858)) (lf 53332287348761)) (node (node (lf 12282175639) (lf 3440961) (lf 12282175639) (lf 12282175639)) (node (lf 1400875) (lf 10604445720) (lf 1400875) (lf 1400875)) (node (lf 1876173) (lf 123159127523406) (lf 1876173) (lf 1876173)) (lf 6510321693)) (node (node (lf 120407194837147) (lf 3440987) (lf 120407194837147) (lf 120407194837147)) (node (lf 7583703057) (lf 13825720398) (lf 7583703057) (lf 7583703057)) (lf 58829979639883) (lf 1612345848116297766)) (node (node (lf 53328528777233) (lf 3285391) (lf 53328528777233) (lf 53328528777233)) (node (lf 101167352135830) (lf 14631157850) (lf 101167352135830) (lf 101167352135830)) (lf 62128917192721) (lf 7584194605)))) (node (node (node (node (lf 15944059559947) (lf 203416228479026) (lf 15944059559947) (lf 15944059559947)) (node (lf 88521357631641) (lf 3506545) (lf 88521357631641) (lf 88521357631641)) (node (lf 466997) (lf 1491011) (lf 466997) (lf 466997)) (lf 14564368533)) (node (node (lf 1728663) (lf 3547567) (lf 1728663) (lf 1728663)) (node (lf 100617059377319) (lf 3473789) (lf 100617059377319) (lf 100617059377319)) (node (lf 499741) (lf 15436562534) (lf 499741) (lf 499741)) (lf 1558296054712647706)) (node (node (lf 14429905047) (lf 3408207) (lf 14429905047) (lf 14429905047)) (node (lf 128655344107691) (lf 117657945423896) (lf 128655344107691) (lf 128655344107691)) (node (lf 47834057990151) (lf 131955757547606) (lf 47834057990151) (lf 47834057990151)) (lf 1585320401054597152)) (node (node (lf 1286173) (lf 3408225) (lf 1286173) (lf 1286173)) (node (lf 1466419) (lf 15436333158) (lf 1466419) (lf 1466419)) (lf 15906480331) (lf 127008761233574))) (node (node (node (lf 43431850270731) (lf 206715166064696) (lf 43431850270731) (lf 43431850270731)) (node (lf 123705863954585) (lf 3506547) (lf 123705863954585) (lf 123705863954585)) (node (lf 101717107875993) (lf 15033876576) (lf 101717107875993) (lf 101717107875993)) (lf 1540279456911376406)) (node (node (lf 945853788618670228) (lf 3277079) (lf 945853788618670228) (lf 945853788618670228)) (node (lf 126455515512999) (lf 83572547584016) (lf 126455515512999) (lf 126455515512999)) (node (lf 466993) (lf 14362001475) (lf 466993) (lf 466993)) (lf 120960977551514)) (node (node (lf 119309428072601) (lf 3359063) (lf 119309428072601) (lf 119309428072601)) (node (lf 96218744414351) (lf 12215091228) (lf 96218744414351) (lf 96218744414351)) (node (lf 126457663258823) (lf 131956025983066) (lf 126457663258823) (lf 126457663258823)) (lf 7181492323)) (node (node (lf 87971601793174) (lf 3539297) (lf 87971601793174) (lf 87971601793174)) (node (lf 12685058227) (lf 1490979) (lf 12685058227) (lf 12685058227)) (lf 1504246261309030414) (lf 108807456308923179341512744))) (node (node (node (lf 113811198828687) (lf 3162371) (lf 113811198828687) (lf 113811198828687)) (node (lf 1417385) (lf 3424633) (lf 1417385) (lf 1417385)) (node (lf 103916399648939) (lf 16107618416) (lf 103916399648939) (lf 103916399648939)) (lf 118211594469526)) (node (node (lf 47830433718279) (lf 3178789) (lf 47830433718279) (lf 47830433718279)) (node (lf 12416589993) (lf 12483428368) (lf 12416589993) (lf 12416589993)) (node (lf 680003) (lf 15704342595) (lf 680003) (lf 680003)) (lf 6510321755)) (node (node (lf 155033018785802) (lf 3490135) (lf 155033018785802) (lf 155033018785802)) (node (lf 96218677297294) (lf 1425566) (lf 96218677297294) (lf 96218677297294)) (node (lf 15638012103) (lf 16108003440) (lf 15638012103) (lf 15638012103)) (lf 1876195)) (node (node (lf 1318945) (lf 3211625) (lf 1318945) (lf 1318945)) (node (lf 101717107859607) (lf 1523886) (lf 101717107859607) (lf 101717107859607)) (lf 62128917192783) (lf 129207851638955))) (node (node (node (lf 114910844690577) (lf 3293443) (lf 114910844690577) (lf 114910844690577)) (node (lf 1876141) (lf 3375485) (lf 1876141) (lf 1876141)) (node (lf 103366643826842) (lf 14631256154) (lf 103366643826842) (lf 103366643826842)) (lf 5973401625)) (node (node (lf 100615985504407) (lf 3522881) (lf 100615985504407) (lf 100615985504407)) (node (lf 102816082665643) (lf 11678187544) (lf 102816082665643) (lf 102816082665643)) (node (lf 1630279) (lf 131955220676686) (lf 1630279) (lf 1630279)) (lf 123709890977949)) (node (node (lf 12550660251) (lf 3490139) (lf 12550660251) (lf 12550660251)) (node (lf 97318524526737) (lf 14362591318) (lf 97318524526737) (lf 97318524526737)) (lf 50033081278475) (lf 1612345848116068390)) (node (node (lf 6509830173) (lf 3375473) (lf 6509830173) (lf 6509830173)) (node (lf 101167352037526) (lf 15033811040) (lf 101167352037526) (lf 101167352037526)) (lf 1728595) (lf 1974385)))))
set_option maxRecDepth 65536 in
private def p1872410 : Prog := (q (q (q (q (q (q (q (q (w 0x8fa1aec2ad04e1 0xa6414b4227844e 0xa021afc23d047f 0x9a2140c2970532) (w 0xd8e14b83618532 0xab413f4365838e 0xd9e03081ac84ff 0xda617b801705b5)) (q (w 0x1d21b5c09100e5 0x9fc138436d8092 0x9fe05681e284e3 0xc2617a80170611) (w 0x92a1b7c26d04d5 0xab412c424b850a 0xa7a1b8c26504b3 0xd7c106437384b2))) (q (q (w 0xa6614c825286bf 0x922127c2ad049d 0x2b408043758532 0xc3c0cd830a86ef) (w 0xdee127826486f3 0x4721bec2a30541 0x48605f81210052 0xdfe02f803b00dd)) (q (w 0x5ba1c0c1850325 0x8a61328229048a 0x5c03a4383838a 0x10c030806e870b) (w 0x9161568244870f 0xa8c12d438984ca 0x9460d3825104b7 0xba21c5c0ad03c9)))) (q (q (q (w 0x3ac07e438d839e 0xa0a01ec03d071f 0xa5c1064225844a 0xab413c42838446) (w 0x44c04c811084f3 0x446149820c8133 0x47a089c2ad0511 0xa84108428981d6)) (q (w 0x88c15242218442 0x47a111c2970422 0xa5214bc0ed01e2 0xa6c10b429586fa) (w 0x25400082370537 0xa2c1518272846f 0x86410b800084e7 0x5cc0a98150842f))) (q (q (w 0x75c0e8415182ea 0x746142827a82a7 0xbc07981870065 0x64c0aa814e805f) (w 0x7240374033832e 0x2bc05980fc81e7 0x55600b8172829f 0x8320b9c1cb00e5)) (q (w 0x9c40ef4187833e 0x53c08041c98406 0xa6c12141cb8052 0xa1a09dc13b0002) (w 0x23c1bf41df84da 0x56c0af813a8433 0x6ae0b281aa8487 0x71a138c063023d))))) (q (q (q (q (w 0x4ea13dc18f06f6 0xd94107413b8302 0x65a0c0c1eb0342 0xdc40e1414b8296) (w 0x2340394285834e 0x77e0ef826a850f 0x1d2135c04300e9 0xe240b5428b808a)) (q (w 0xd840e1429b838e 0x6840e1425384a6 0x95e13682568543 0x78a151c3710389) (w 0x12c01c42a58156 0x8a611481c6855b 0x5ba12fc26d04bd 0x7640f9426d827e))) (q (q (w 0x7560ea81ee83e7 0x4ea0f7c1350485 0x87c000413b826e 0x86e10d8000843f) (w 0x252000c21d0001 0x8ec04a421d8472 0x8b6120822c812b 0x87211ac2410469)) (q (w 0xa4410d421d853a 0x613e80008437 0x74a10fc263043d 0x96c12341d383ae) (w 0x47c06480c48473 0x5c2062c02b0246 0x5240b7423b86ea 0x8e40d240118022)))) (q (q (q (w 0x90611381308473 0x10c03742438556 0x88e111820c848f 0x3f212dc1bb024e) (w 0x22c16b42638046 0xa4618080a284fb 0x64a0eac0b103a9 0x75410640418082)) (q (w 0x55c0f141d58412 0xa407e415783ce 0xd860a2818a853b 0x6ba062c02d0189) (w 0x5960d5802b02ca 0x1d40ca800d04d9 0x9b607581008357 0xd960e183710351))) (q (q (w 0x1ba1b0c18306c1 0x77c0e2437b80a6 0xd8e1b181c283bf 0x6321bfc03f01f9) (w 0x60c0c5418d8306 0x88611082668723 0xb021c9c19d05f5 0x1dc040806f0076)) (q (w 0x67c10c82c08103 0x626182818906f2 0xb3c012808b00dd 0x4c40928127023e) (w 0xb0406e810b06be 0x2041098219062e 0x7210cc30500be 0x4bc10b821d0012)))))) (q (q (q (q (q (w 0x9d413b80b1020e 0x51c0ea8209041a 0x8fc0b78141028a 0x994134822d048a) (w 0x5e40ff81c704de 0xc1c10c830f042a 0x17c040831105de 0xc240068189060a)) (q (w 0x2617a8015056a 0x76092811f0609 0x1f40378059059d 0x4fc1c1407d80ee) (w 0xb3c18681970372 0x3402c80610056 0x11403e830902f2 0x5415a80090616))) (q (q (w 0x4fc11440b185ea 0x41e0c981970332 0xc5418280c30245 0x994122816d02ba) (w 0x41c0168185061a 0x5415a817900fa 0x114058800d0612 0x2c6004830b05ea)) (q (w 0x2c4097c1b70389 0x1f40838185061a 0xad4184800d02f2 0xc2c17a8045002a) (w 0x904126407d8012 0xb040d581270216 0x204045808f059e 0xc2c022806f01e6)))) (q (q (q (w 0xc5c0bd80dd0012 0xad403e830f0426 0x2618482f5002a 0x2403ec05f0609) (w 0x8fc0c3830a8013 0xb040858131047a 0x84c18b80dd011e 0x49c03b8091056a)) (q (w 0x1f4038808b059e 0x1f403a80450012 0xd9c18640818012 0x20418781b3036e) (w 0x2403e8075004e 0x7603e801c8163 0x114160819d0615 0x42c11140f38076))) (q (q (w 0x3cc16080b1003a 0x1f403a803b004a 0x26040830f0012 0x34a00ec3130145) (w 0x2416c407d81ca 0xe440c182508103 0x3ce085820c8163 0x78a072c0e501a9)) (q (w 0xdc40d240a98152 0x8ec1b041078386 0x59c0b14141828a 0x8120b1c1fb03f2) (w 0xa4c079416784e6 0x2b407f40f38226 0x75600b826a8313 0x82a0fdc04500dd))))) (q (q (q (q (w 0x3ea0ffc211052a 0x8da012c0ff004a 0x5ba003c0070016 0x5ec101400b828a) (w 0x6e415181a881ff 0x82e0cd82848413 0x28a10ac2210389 0x7fa10bc2e50242)) (q (w 0x7fe17382eb03d6 0x6640cd819305bd 0xb8c10981fe8433 0xb840dd825b0432) (w 0x3d409180650056 0xb3406880ad01ee 0x28c09281290192 0x43416b8103042e))) (q (q (w 0xb9416c82db021e 0x28c065812083ff 0x43c08682d703fe 0x32e17282db05b2) (w 0x1d2090c2e50145 0x86601d81ff80be 0x876020804f00e5 0x2ba110c3630419)) (q (w 0x32408f40af802e 0x55c0a6422d8246 0x4040148246829b 0x2dc05980d0846f) (w 0x82e0c1820a8477 0x5140f4838b064d 0x8fc0b7820f027e 0x71c1328269048a)))) (q (q (q (w 0xc6c0bc831d0336 0x5c15b83210082 0x234047804f001a 0x40c037807500ee) (w 0x3ac01682f70196 0x30406240418202 0x8b4148404f8246 0x3d4087810d05ee)) (q (w 0x33c10c40c18082 0x6f410a40c58246 0x85603b8179024e 0x32a10cc36900e9) (w 0x854190422d80ea 0x1bc043808f05a2 0xc6c1168015056e 0x3d406080c50432))) (q (q (w 0x32a020c0cb0082 0xec02080c18012 0x17c190403b8196 0x31604780728083) (w 0x2140dc81df0405 0xb4418f81eb02fa 0x1841958327056e 0x314020805f00b2)) (q (w 0x36407080df015a 0xfc01d80d301ae 0xc72069c0cb0182 0xcc0a481430276) (w 0x2b40b781a7064e 0x994080824504b2 0x8240e2815b02be 0xc7c04281790372))))))) (q (q (q (q (q (q (w 0xbc415b831b05a2 0xa4030802b0646 0x34029805f00b2 0x72206bc017002a) (w 0xcac0f580dd02f6 0xcc18e81450426 0x40405280ad064e 0xa401582b70636)) (q (w 0x10400b801500be 0x34c060803f01ae 0x872069c0cb0076 0x17c17b40d7807e) (w 0x32c01d80d301b3 0x17c19280a281a7 0x6e403f820a81bf 0xec06980de81c3))) (q (q (w 0x32c060810f021a 0x314070804081a7 0x30418e803f00a6 0x18418f805905a2) (w 0x402062c03b0196 0xbdc01480c5019e 0x32c01d80c1007e 0xec065805f01a6)) (q (w 0x40406780d6818b 0x17c17b80290056 0x30401f80d3018a 0x45201dc0cb0076) (w 0x96c18f40c18166 0x18402c810305a2 0x12401581930332 0xcc0568018818b)))) (q (q (q (w 0x2be0a580ae8033 0x6ec06e82430421 0x24c109832b024e 0x40c0198185063e) (w 0x5c03780770076 0xdb400a82b70092 0x922065c2d1018a 0xc6c0bd816f0506)) (q (w 0x8a2069c199056e 0x34c19540d782f2 0x4fc06b83210426 0xb40c981970332) (w 0x3408180ad0202 0xc6c024806f00ee 0xdb400a82b7002e 0x8cc02b828481a7))) (q (q (w 0x57c0f78001036a 0x5240a1824502da 0x5e40e380d704ca 0x914132812e81bf) (w 0x5e406f81990356 0x19c045831f0642 0xc9c065817f030a 0xc6c15b80d30066)) (q (w 0x3418c832305e2 0x5c00a806f00ee 0xbdc02480c506da 0x17c0fd40c5860a) (w 0x34e06781228197 0x64a06fc0eb0202 0x37c15a402f805e 0x17c0228075002a))))) (q (q (q (q (w 0x3ac04c40df818a 0x314022803b005e 0xa5c095811e81c3 0x314070802d017e) (w 0x22070c0c500be 0xa2c03680cf04da 0x32c06280e100b6 0x64136406d818a)) (q (w 0x5c06f801b0132 0x114062805f00ea 0xb409140458076 0x314036805f008a) (w 0x1b602f8122808b 0x2cc05780890031 0x3ac136802f00ea 0x66024805f0196))) (q (q (w 0x3ac02782970521 0x17c13680b305ea 0x11417a80190092 0x5c200cc03b018a) (w 0x94c0c6402f8472 0x13e0618162808b 0x1940d8802d023d 0x1960ac815d05c2)) (q (w 0xb9a04cc24f0221 0x5dc0e240af83ba 0x62c1ba816a818b 0x14601d80508197) (w 0xb2206fc19f0585 0xb1a070c19b033e 0x8da086c3430342 0x384086412f8086)))) (q (q (q (w 0x2e405a80d481c3 0x2e6021838e816b 0xca086c14504f5 0xce00c80fd005a) (w 0x91a077c0ef01f9 0x55c0f9413b80b2 0x5dc086414383c6 0x10c14e8246821b)) (q (w 0x52e1b982108293 0xd920abc03f00dd 0x541b5415b8372 0x5141c582e682c7) (w 0x5340f3416b827e 0xe14021829c829b 0x6407e41718086 0x3a607480a282fb))) (q (q (w 0x1ac0348031000d 0x3f40118122800f 0x40401182968063 0x2fc172812101d2) (w 0x1ae16b82db05b2 0x4940d681b30445 0x2640c682e1023e 0x8c01a82df033e)) (q (w 0x3ac1368047004e 0xb6401d82bd0206 0x19416d409985b6 0x496081820c80cb) (w 0x1940bac17505b9 0x7840fa813f02b2 0x494149835d04f2 0x29c067812101e2)))))) (q (q (q (q (q (w 0x2fc05e8099014a 0xb5c16d80c305d2 0x9fc173406585b2 0x30c0e982d900ca) (w 0x2ba032c2d705b6 0xa4c05280ad06ba 0x7a405d820f00d6 0x1ae08182d705b2)) (q (w 0x2b4173838d00ca 0xb5c16d80c305b2 0x5fc0b381e080cb 0x6640ca8193027e) (w 0x3dc173838d00ca 0xb6c06180a5015a 0x19604c82d905ae 0x4fc0b5815902e9))) (q (q (w 0xd7413c81e103ea 0x67c03581250526 0x2b406782e7071a 0x2f416c8099014a) (w 0xb5c16d80c305d2 0x19416f803b057a 0xec078811480cb 0xb6c04e821680d7)) (q (w 0x47204cc06b05ae 0x63204ec2db00ca 0x3a404e40a5833e 0xb6c172806b0132) (w 0x2cc03280d080d7 0xb6403582d7016e 0xb64075803100cb 0x46c131403185b6)))) (q (q (q (w 0xc416c806505b6 0x5640d882e080d7 0xb6c14482d88133 0x2640fa406b80d6) (w 0x2f41278279014a 0x42c0cf81110062 0x46416b80c305d2 0xe3401882db00d6)) (q (w 0x9c01e82bd0186 0x19408b80fd006a 0x1ac01882d705b2 0x11c07e402785b6) (w 0xb9c05680fa807b 0x45c01e82df004e 0xb5c16c806500d6 0x622013c2db0062))) (q (q (w 0x5741a440318092 0x5403e403d867a 0x1ae0f880a880cb 0x1f60f180b50285) (w 0x9b2038c01500e1 0xec1bf40998086 0x2960758122813b 0x10c08080cf03fd)) (q (w 0x9c185831d00da 0xc7418580eb05f6 0x2a606e80fe80db 0x92057c0bb0549) (w 0x32409540b5814e 0x15a05fc11f0246 0xac202bc21b0462 0x28a07dc07f010a))))) (q (q (q (q (w 0x67418e411186ae 0x1240be41178586 0xce02480328233 0x1a077c0f101dd) (w 0x5e40b6400780f2 0xd2401e814080f3 0x37c18e403d867a 0xc7c0dd82d08237)) (q (w 0xc740cd8320823b 0x4860758118823f 0xe02092c0190291 0x4b41084047808e) (w 0x5060448246825b 0xec0a1c0b9004d 0x59e00a82868293 0x53e075814f04d9))) (q (q (w 0x704070803b0171 0x64c036416b8242 0x2920b6c1990336 0xe2400541758186) (w 0x21e04381568017 0x99c1be812d0441 0x5f60db812d8386 0x9a0c4c02702d6)) (q (w 0x35c15d418d8242 0x1d40a2800d002a 0x75402183410676 0x9c17e812102d6) (w 0xbdc0b5c189069a 0x1b40cd817c8313 0x9c0ea8032832b 0x3420c4c189032a)))) (q (q (q (w 0xc7a068c0e3014e 0x302071c16b0312 0x2e408082970076 0x306013804301d6) (w 0x6640cd804700d9 0x81407982c2808f 0x6b4168817f010e 0x73c09681b3037a)) (q (w 0x3ce1938329004e 0x51414d8179056d 0xcc18d814100da 0x6bc168815902c2) (w 0x9c09681b3037a 0x38c06080f3064e 0x9a023c0e3008e 0x38e02380c180be))) (q (q (w 0x38e071817d063d 0x38c011802b02d9 0x184013402b808e 0xafa015c0470056) (w 0xb5c037803f0106 0x1dc123404780ee 0x11e023802a81c7 0xb5c02380430395)) (q (w 0xac0718026808f 0x1cc00a80fa81c7 0x9c03b802300b2 0x8e023802b01c6) (w 0xae161807b05a1 0x11e02d808900dd 0x712071c1770451 0x6fc09540f382f2)))))))) (q (q (q (q (q (q (q (w 0xa2406480a481f7 0xe2403c40a580c6 0xba03cc179038a 0x374100402f82ba) (w 0x4c408480068257 0x3f2084c1bb024e 0xd5c074811101e2 0x17c17540e9814e)) (q (w 0x6ec0c1802e81e3 0x29419f834f028a 0x1d41c28347001a 0x7e41ad80270242) (w 0x4a416a80f102a6 0xd6407480cd0192 0x9b40608289015a 0x6c2017c2eb0086))) (q (q (w 0x5dc0c040a58052 0xafc1c982fe8183 0x3a606181f8819b 0x28a078c17b02dd) (w 0x9a059c0b3052e 0x10c17a40d981b2 0x8c055826c81fb 0x32413e80a305fe)) (q (w 0x3ac0778123017e 0xbdc07e806f0512 0x9c06c82f50602 0x2ae02f83848147) (w 0xe140558061063d 0x52c0d440ab8086 0x49c021838500a6 0x366055815502b2)))) (q (q (q (w 0x36400b804302e5 0x36605180270102 0x20406c81bb0155 0x9a055c0a3004e) (w 0x3be04080d98086 0x1cc04581ff05a1 0x9c00b80ab01de 0x1641c240ab8146)) (q (w 0x24c01d817081fb 0x3bc00b807301fa 0x2ac05180270102 0x56c08c81168157) (w 0x104168831f0052 0x10602981ff00c2 0xe14039807702b2 0x58c00f8155002e))) (q (q (w 0x5c039808902ce 0x4640a8401f8086 0x2b4020802902b2 0x1dc044801f01aa) (w 0xe140b1816700e6 0x9c00b80ab0086 0xc6a00fc0810146 0x1d400f802700be)) (q (w 0x34c0514029804e 0x3ac080801f0636 0x7c18d802900be 0x2040218081004e) (w 0x10606b8029804e 0x422039c10d0051 0x42c161407b80f6 0x2ae09382d08147))))) (q (q (q (q (w 0x54c10380e706ed 0x6401340d7839a 0x3be0bd812a8033 0x49c03d80db000d) (w 0xa5c05f40078376 0x36e056814c80f7 0x36c018c0190061 0x53206dc02902d2)) (q (w 0x1ea07ec02902d2 0x3f403dc0f500be 0x2e401380db05ee 0x63401380db05ee) (w 0x3f601380db05ee 0x1ee17b807b004d 0x4260898293030d 0x1ec08080e7040e))) (q (q (w 0x2e4081803b057e 0x63417d8183039a 0x10c01380fd05ee 0x42406b407b804e) (w 0x40c03682c30306 0x9b401380430076 0x2b401880250086 0x2401380fd00f6)) (q (w 0x74c06d407b804e 0x39e02d81750173 0x15c0a380370321 0x97c0d281a702be) (w 0x10c06b828f04ae 0xec16180db0306 0xbc418c806d004a 0xa4056803101ce)))) (q (q (q (w 0x57c02b403180ce 0x1140838285006e 0xbfc06680378306 0xa403780770116) (w 0xafc17682f900ce 0xbec17b805b010e 0xc417b818d0086 0xc6040807b004e)) (q (w 0xbfc02d808b048d 0x22c097404585ee 0x11405680e70642 0x1ec0408031036e) (w 0x1640134031804e 0x1141358026808b 0x21400581c4808b 0x2e01481b702f2))) (q (q (w 0xc8402bc08b0275 0xadc019806d0016 0x9c022800d002a 0xc4193802902d2) (w 0x38401e4045860a 0xf600683550686 0xae401bc19d006d 0xa400582af0566)) (q (w 0x484033806d036e 0x1d40068047010e 0x11402d806f00ee 0x22c027803d004e) (w 0x5a403a806f02a6 0x68c01881210052 0x9c022805b010e 0xda005c0270086)))))) (q (q (q (q (q (w 0xa41a981b70106 0xc41798335068a 0x2c04382cb00ae 0x11402d80810242) (w 0x2e018802700ce 0x1d201bc08f02ad 0x2fc14b80f9019e 0x17c01380eb0246)) (q (w 0x2406c80270016 0x15410f403d804e 0x7f40038105012a 0x3bc008813103da) (w 0xb0c0bd80dd01fe 0xc84048808f056e 0x914112836f018a 0xa9c1548227046a))) (q (q (w 0x9c01482ab053e 0x1dc18c832305e2 0xb4401883270422 0x2c05581a3023a) (w 0x23c08d4007807a 0xc8407982b68023 0x11603b808f011a 0x47415082130641)) (q (w 0xaa41b780450586 0x1dc003832b0422 0x68c08e80270052 0x1e005803d0156) (w 0xa64034804d0321 0x69c130825d046a 0x91c02981830162 0x474168802b0586)))) (q (q (q (w 0x51400580ab0346 0x9c003812500da 0xc401e8327060a 0x8404e402b8052) (w 0x1b4058819900a2 0xdec013803f024a 0x1b40a2802b007e 0xc1408e8007024a)) (q (w 0x68c005803d064e 0x1e01880270052 0x53c00380d905e9 0x1c17b803105ea) (w 0x2e0568022800f 0xbf2010c01500e9 0x1c18f402b800e 0xf60bb829a8063))) (q (q (w 0x5e03e80170299 0xfe0b280fb0511 0xd42022c0070695 0x75c0ec827f0046) (w 0x4f4031803e8047 0x75c074802902d2 0xa44011832503b6 0x27c050809b003a)) (q (w 0x760598045004e 0x8e09b81390409 0x64c0db81850661 0x5e403c829b0332) (w 0x3403b80890572 0x4d4099836d00de 0xa402c83070092 0x6740a482c4807f))))) (q (q (q (q (w 0x1c2022c3070632 0x32c0bc82b90112 0xc6417c805b008a 0xfc197801f065a) (w 0xccc09b81350266 0x30c0fa8336803f 0xae40e88065017a 0xf40bc82550672)) (q (w 0xcbc02280cb0316 0xa418c82f90242 0x4dc09c81350266 0x7c169807f060e) (w 0xb1200fc0270666 0x95c01b818b033e 0x8c198828f00c6 0x7c09b8133000e))) (q (q (w 0x9c18c8121065e 0xbc1954007860e 0xe1c013401f8606 0xbe0188023860a) (w 0xde01d80ed0229 0xada01dc1a30061 0x39201fc3210122 0x5e415b80150016)) (q (w 0xa41278265038e 0x2e17b8027060a 0xbdc01380610041 0x8bc15680928043) (w 0xc03a800100ba 0xadc020800f001a 0x2c0c780350042 0x51403b82f10642)))) (q (q (q (w 0x1c0138029064e 0x3e18f800b8426 0x7ac10782810151 0xadc010c0290146) (w 0xc9c0138091011e 0xbc01d800f003e 0x12c0494041860a 0x17400980390036)) (q (w 0x403a822b045e 0xd400180050436 0x38c039803d001a 0x3c00f80410642) (w 0xa40a2803b063e 0x1dc1788305004e 0x60038327005e 0x9c01481690065))) (q (q (w 0x4408f4003860a 0xc0368001004e 0xdc1bb4001805e 0x2b40138043004a) (w 0x617b83050002 0xbdc01380b90609 0xddc052831e8007 0x10c03681f70306)) (q (w 0x9405780190476 0x405380270006 0x2001c30505ee 0x1617b8305016a) (w 0x7c0608021007d 0xc7c0118077001e 0xc9c01380290306 0x43c08d82c30206))))))) (q (q (q (w 0x640368001060a 0x3c2001c003000a 0x35c09f828d0496 0x84193801703ca) (w 0x3400a8043056e 0x2dc05d811b01aa 0x9c014810f0032 0x7c17b8001014e)) (q (w 0xc003c005060a 0x7dc035800e8007 0x68c01180610362 0x6408d806d0062) (w 0x3440638005021e 0xbdc18280270006 0xc2001c001012e 0x43c01780df0016))) (q (q (w 0x4641bb80f900da 0x29c0138043005a 0xc17b83050002 0x6001817f000e) (w 0x17c00040038286 0x2640134005804e 0x48c00040078002 0x9c06981fe8017)) (q (w 0xc00380f701ea 0x72006c0050002 0x2c01582710192 0x1400380f5001a) (w 0x2400080270006 0x4e 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1872410 : (runProg 5 (evenMask 217) (s1872410,get4 s1872410 0) p1872410).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1.H4 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  intro h31 h32 h55 h57 h59 h60 h61 h62 h73 h95 h96 h97 h128
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u73 (R u65 Z25 65) 73)
  have u69 := (R u73 (R u65 Z28 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u9 := (R u73 Z406 73)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u121 := (R u57 Z2912 57)
  have u58 := (R u62 (R u60 (R u57 Z2966 57) 60) 62)
  have u124 := (R u60 Z3071 60)
  have u126 := (R u62 Z3177 62)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have u29 := (R u63 (R u32 (R u31 Z1557 31) 32) 63)
  have u27 := (R u63 (R u32 (R u31 Z1560 31) 32) 63)
  have u23 := (R u63 (R u32 (R u31 Z1562 31) 32) 63)
  have u15 := (R u63 (R u32 (R u31 Z1563 31) 32) 63)
  have good : Claims4 f s1872410 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u9 9),(R (R Z2883 u55 55) u64 64),(R (R (R u1 Z18 1) u2 2) u9 9),(R (R (R u1 Z18 1) u2 2) u9 9)⟩,⟨(R u32 Z794 32),Z3828,(R u32 Z794 32),(R u32 Z794 32)⟩,⟨(R (R Z1393 u95 95) u123 123),(R Z4027 u23 23),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,Z2065⟩,⟨⟨(R u73 (R u65 Z440 65) 73),Z3331,(R u73 (R u65 Z440 65) 73),(R u73 (R u65 Z440 65) 73)⟩,⟨(R u82 Z914 82),Z3874,(R u82 Z914 82),(R u82 Z914 82)⟩,⟨(R (R Z1497 u95 95) u125 125),(R Z4056 u29 29),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,(R u60 Z2242 60)⟩,⟨⟨Z545,Z3620,Z545,Z545⟩,⟨Z1058,(R Z3923 u27 27),Z1058,Z1058⟩,⟨Z1751,Z4114,Z1751,Z1751⟩,Z2435⟩,⟨⟨(R u73 Z657 73),Z3741,(R u73 Z657 73),(R u73 Z657 73)⟩,⟨Z1212,(R Z3971 u15 15),Z1212,Z1212⟩,Z1892,(R (R Z2620 u55 55) u59 59)⟩⟩,⟨⟨⟨Z250,(R (R u60 (R (R Z3092 u58 58) u59 59) 60) u64 64),Z250,Z250⟩,⟨Z805,Z3833,Z805,Z805⟩,⟨(R u32 Z1411 32),(R Z4038 u27 27),(R u32 Z1411 32),(R u32 Z1411 32)⟩,Z2170⟩,⟨⟨(R u73 (R u65 Z449 65) 73),Z3341,(R u73 (R u65 Z449 65) 73),(R u73 (R u65 Z449 65) 73)⟩,⟨Z950,Z3878,Z950,Z950⟩,⟨Z1534,(R Z4060 u29 29),Z1534,Z1534⟩,(R (R Z2300 u47 47) u61 61)⟩,⟨⟨Z557,Z3683,Z557,Z557⟩,⟨(R u82 Z1107 82),Z3931,(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨Z1765,Z4124,Z1765,Z1765⟩,(R u128 Z2480 128)⟩,⟨⟨Z694,Z3760,Z694,Z694⟩,⟨Z1262,(R Z3976 u15 15),Z1262,Z1262⟩,Z1958,Z2647⟩⟩,⟨⟨⟨Z307,(R (R u62 (R (R Z3200 u58 58) u61 61) 62) u64 64),Z307,Z307⟩,⟨Z812,Z3854,Z812,Z812⟩,⟨(R (R Z1443 u96 96) u124 124),(R Z4042 u27 27),(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,(R (R Z2196 u47 47) u59 59)⟩,⟨⟨Z471,Z3445,Z471,Z471⟩,⟨(R u18 Z985 18),Z3896,(R u18 Z985 18),(R u18 Z985 18)⟩,⟨(R (R u32 Z1632 32) u64 64),Z4083,(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,(R (R Z2328 u111 111) u125 125)⟩,⟨⟨Z614,Z3718,Z614,Z614⟩,⟨(R (R Z1177 u95 95) u119 119),(R Z3945 u29 29),(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨(R (R Z1796 u67 67) u97 97),Z4134,(R (R Z1796 u67 67) u97 97),(R (R Z1796 u67 67) u97 97)⟩,(R (R (R Z2538 u81 81) u97 97) u121 121)⟩,⟨⟨(R (R Z774 u95 95) u111 111),Z3784,(R (R Z774 u95 95) u111 111),(R (R Z774 u95 95) u111 111)⟩,⟨(R u82 Z1325 82),(R Z3985 u29 29),(R u82 Z1325 82),(R u82 Z1325 82)⟩,(R (R Z1984 u47 47) u55 55),Z2680⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z3318,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u82 Z907 82),Z3861,(R u82 Z907 82),(R u82 Z907 82)⟩,⟨Z1481,(R Z4051 u29 29),Z1481,Z1481⟩,Z2223⟩,⟨⟨(R (R (R Z533 u9 9) u15 15) u27 27),Z3489,(R (R (R Z533 u9 9) u15 15) u27 27),(R (R (R Z533 u9 9) u15 15) u27 27)⟩,⟨(R u82 Z1009 82),Z3904,(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨(R u34 (R u1 Z1669 1) 34),Z4095,(R u34 (R u1 Z1669 1) 34),(R u34 (R u1 Z1669 1) 34)⟩,Z2333⟩,⟨⟨(R u73 Z645 73),Z3733,(R u73 Z645 73),(R u73 Z645 73)⟩,⟨Z1182,(R (R Z3964 u15 15) u27 27),Z1182,Z1182⟩,⟨Z1852,Z4154,Z1852,Z1852⟩,(R u98 (R u82 Z2583 82) 98)⟩,⟨⟨Z788,Z3801,Z788,Z788⟩,⟨(R Z1388 u95 95),(R Z4020 u23 23),(R Z1388 u95 95),(R Z1388 u95 95)⟩,Z2020,(R (R Z2748 u119 119) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R (R Z2884 u55 55) u64 64),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u32 Z796 32),Z3829,(R u32 Z796 32),(R u32 Z796 32)⟩,⟨Z1394,(R Z4030 u23 23),Z1394,Z1394⟩,(R u57 Z2076 57)⟩,⟨⟨(R u73 (R u65 Z443 65) 73),Z3333,(R u73 (R u65 Z443 65) 73),(R u73 (R u65 Z443 65) 73)⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),Z3875,(R u82 (R (R Z916 u66 66) u81 81) 82),(R u82 (R (R Z916 u66 66) u81 81) 82)⟩,⟨(R (R Z1499 u95 95) u125 125),(R Z4057 u29 29),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,Z2276⟩,⟨⟨(R u73 Z550 73),Z3632,(R u73 Z550 73),(R u73 Z550 73)⟩,⟨Z1064,(R Z3924 u29 29),Z1064,Z1064⟩,⟨Z1752,Z4115,Z1752,Z1752⟩,(R (R Z2458 u47 47) u64 64)⟩,⟨⟨Z660,Z3756,Z660,Z660⟩,⟨Z1215,(R Z3972 u15 15),Z1215,Z1215⟩,(R (R Z1900 u69 69) u97 97),(R (R Z2642 u119 119) u123 123)⟩⟩,⟨⟨⟨Z261,(R (R u60 (R (R Z3093 u58 58) u59 59) 60) u64 64),Z261,Z261⟩,⟨Z807,Z3835,Z807,Z807⟩,⟨(R u60 (R u32 Z1413 32) 60),(R Z4039 u27 27),(R u60 (R u32 Z1413 32) 60),(R u60 (R u32 Z1413 32) 60)⟩,(R (R Z2191 u47 47) u59 59)⟩,⟨⟨(R u73 (R u65 Z450 65) 73),Z3385,(R u73 (R u65 Z450 65) 73),(R u73 (R u65 Z450 65) 73)⟩,⟨Z952,Z3879,Z952,Z952⟩,⟨(R (R Z1552 u96 96) u126 126),(R Z4061 u29 29),(R (R Z1552 u96 96) u126 126),(R (R Z1552 u96 96) u126 126)⟩,(R (R Z2323 u111 111) u125 125)⟩,⟨⟨Z565,Z3684,Z565,Z565⟩,⟨(R u82 Z1113 82),Z3934,(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨Z1789,Z4126,Z1789,Z1789⟩,(R u128 Z2481 128)⟩,⟨⟨Z695,Z3762,Z695,Z695⟩,⟨(R u73 Z1273 73),(R Z3977 u15 15),(R u73 Z1273 73),(R u73 Z1273 73)⟩,(R (R Z1979 u47 47) u55 55),(R u60 Z2652 60)⟩⟩,⟨⟨⟨(R (R Z321 u15 15) u23 23),(R u128 (R u127 Z3298 127) 128),(R (R Z321 u15 15) u23 23),(R (R Z321 u15 15) u23 23)⟩,⟨(R Z829 u96 96),Z3858,(R Z829 u96 96),(R Z829 u96 96)⟩,⟨(R (R Z1445 u96 96) u124 124),(R Z4043 u27 27),(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,(R (R Z2219 u111 111) u123 123)⟩,⟨⟨(R Z511 u66 66),Z3446,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R u82 Z998 82),Z3898,(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R u34 (R u1 Z1663 1) 34),Z4085,(R u34 (R u1 Z1663 1) 34),(R u34 (R u1 Z1663 1) 34)⟩,Z2329⟩,⟨⟨Z618,Z3719,Z618,Z618⟩,⟨(R (R Z1179 u95 95) u119 119),Z3947,(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,⟨(R u98 Z1826 98),Z4135,(R u98 Z1826 98),(R u98 Z1826 98)⟩,(R (R (R Z2539 u81 81) u97 97) u121 121)⟩,⟨⟨(R (R Z775 u95 95) u111 111),Z3786,(R (R Z775 u95 95) u111 111),(R (R Z775 u95 95) u111 111)⟩,⟨(R u82 Z1328 82),Z4005,(R u82 Z1328 82),(R u82 Z1328 82)⟩,(R (R Z2008 u111 111) u119 119),(R Z2699 u124 124)⟩⟩,⟨⟨⟨Z353,Z3321,Z353,Z353⟩,⟨(R u82 Z909 82),Z3866,(R u82 Z909 82),(R u82 Z909 82)⟩,⟨Z1490,(R Z4053 u29 29),Z1490,Z1490⟩,(R u60 Z2229 60)⟩,⟨⟨(R u73 Z539 73),Z3495,(R u73 Z539 73),(R u73 Z539 73)⟩,⟨(R u82 Z1011 82),Z3908,(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R u34 (R Z1729 u2 2) 34),Z4104,(R u34 (R Z1729 u2 2) 34),(R u34 (R Z1729 u2 2) 34)⟩,(R u62 Z2339 62)⟩,⟨⟨Z647,Z3735,Z647,Z647⟩,⟨(R u32 Z1199 32),(R (R Z3965 u15 15) u29 29),(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨Z1854,Z4158,Z1854,Z1854⟩,(R u98 (R u82 Z2586 82) 98)⟩,⟨⟨(R u32 Z789 32),Z3806,(R u32 Z789 32),(R u32 Z789 32)⟩,⟨(R (R Z1389 u95 95) u123 123),(R Z4023 u23 23),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,Z2021,(R (R Z2752 u119 119) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z207 1),(R (R (R (R u57 Z2933 57) u58 58) u59 59) u61 61),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u32 Z797 32),Z3830,(R u32 Z797 32),(R u32 Z797 32)⟩,⟨(R u32 Z1406 32),(R (R Z4034 u27 27) u29 29),(R u32 Z1406 32),(R u32 Z1406 32)⟩,(R u73 Z2103 73)⟩,⟨⟨(R u73 (R u65 Z446 65) 73),Z3335,(R u73 (R u65 Z446 65) 73),(R u73 (R u65 Z446 65) 73)⟩,⟨Z917,Z3876,Z917,Z917⟩,⟨Z1500,(R Z4058 u29 29),Z1500,Z1500⟩,(R (R Z2297 u47 47) u61 61)⟩,⟨⟨(R u73 Z551 73),Z3680,(R u73 Z551 73),(R u73 Z551 73)⟩,⟨(R (R Z1072 u69 69) u81 81),Z3926,(R (R Z1072 u69 69) u81 81),(R (R Z1072 u69 69) u81 81)⟩,⟨Z1763,Z4118,Z1763,Z1763⟩,(R (R Z2459 u47 47) u64 64)⟩,⟨⟨(R u73 Z663 73),Z3758,(R u73 Z663 73),(R u73 Z663 73)⟩,⟨Z1218,(R Z3974 u15 15),Z1218,Z1218⟩,(R (R Z1901 u69 69) u97 97),(R (R Z2645 u119 119) u123 123)⟩⟩,⟨⟨⟨Z300,(R (R u60 (R (R Z3094 u58 58) u59 59) 60) u64 64),Z300,Z300⟩,⟨Z808,Z3839,Z808,Z808⟩,⟨Z1423,(R Z4040 u27 27),Z1423,Z1423⟩,(R (R Z2193 u47 47) u59 59)⟩,⟨⟨(R u73 (R u65 Z452 65) 73),Z3399,(R u73 (R u65 Z452 65) 73),(R u73 (R u65 Z452 65) 73)⟩,⟨Z961,Z3881,Z961,Z961⟩,⟨(R u32 (R u31 Z1607 31) 32),Z4079,(R u32 (R u31 Z1607 31) 32),(R u32 (R u31 Z1607 31) 32)⟩,(R (R Z2325 u111 111) u125 125)⟩,⟨⟨Z569,Z3688,Z569,Z569⟩,⟨(R u82 Z1120 82),(R Z3940 u15 15),(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨(R (R Z1794 u67 67) u97 97),Z4127,(R (R Z1794 u67 67) u97 97),(R (R Z1794 u67 67) u97 97)⟩,Z2488⟩,⟨⟨Z755,Z3763,Z755,Z755⟩,⟨(R u82 Z1316 82),(R Z3981 u23 23),(R u82 Z1316 82),(R u82 Z1316 82)⟩,(R (R Z1982 u47 47) u55 55),Z2654⟩⟩,⟨⟨⟨Z334,(R u128 (R (R (R Z3316 u96 96) u124 124) u126 126) 128),Z334,Z334⟩,⟨(R u18 (R Z900 u2 2) 18),Z3859,(R u18 (R Z900 u2 2) 18),(R u18 (R Z900 u2 2) 18)⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z4045 u27 27),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,(R (R Z2221 u111 111) u123 123)⟩,⟨⟨Z512,Z3458,Z512,Z512⟩,⟨(R u82 Z1000 82),(R Z3901 u27 27),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R u34 (R u1 Z1666 1) 34),Z4091,(R u34 (R u1 Z1666 1) 34),(R u34 (R u1 Z1666 1) 34)⟩,Z2330⟩,⟨⟨Z627,Z3721,Z627,Z627⟩,⟨(R (R Z1180 u95 95) u119 119),Z3957,(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,⟨(R u98 Z1827 98),Z4136,(R u98 Z1827 98),(R u98 Z1827 98)⟩,(R u34 (R u18 Z2557 18) 34)⟩,⟨⟨(R (R Z776 u95 95) u111 111),Z3793,(R (R Z776 u95 95) u111 111),(R (R Z776 u95 95) u111 111)⟩,⟨Z1369,(R (R Z4017 u23 23) u27 27),Z1369,Z1369⟩,(R (R Z2010 u111 111) u119 119),(R (R Z2726 u55 55) u61 61)⟩⟩,⟨⟨⟨Z377,Z3323,Z377,Z377⟩,⟨(R u82 Z910 82),Z3868,(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R (R Z1495 u95 95) u125 125),(R Z4054 u29 29),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,Z2230⟩,⟨⟨(R u73 Z541 73),Z3616,(R u73 Z541 73),(R u73 Z541 73)⟩,⟨Z1023,(R Z3919 u15 15),Z1023,Z1023⟩,⟨(R u98 Z1740 98),Z4105,(R u98 Z1740 98),(R u98 Z1740 98)⟩,(R u62 Z2345 62)⟩,⟨⟨Z648,Z3737,Z648,Z648⟩,⟨(R u32 Z1202 32),(R Z3969 u15 15),(R u32 Z1202 32),(R u32 Z1202 32)⟩,Z1866,(R (R Z2616 u55 55) u59 59)⟩,⟨⟨Z792,Z3823,Z792,Z792⟩,⟨(R (R Z1390 u95 95) u123 123),(R Z4024 u23 23),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,Z2031,(R u62 Z2768 62)⟩⟩⟩,⟨⟨⟨⟨Z249,(R (R (R u57 Z2938 57) u59 59) u61 61),Z249,Z249⟩,⟨Z804,Z3831,Z804,Z804⟩,⟨(R u60 (R u32 Z1407 32) 60),(R Z4036 u27 27),(R u60 (R u32 Z1407 32) 60),(R u60 (R u32 Z1407 32) 60)⟩,(R u98 Z2158 98)⟩,⟨⟨(R u73 (R u65 Z447 65) 73),Z3339,(R u73 (R u65 Z447 65) 73),(R u73 (R u65 Z447 65) 73)⟩,⟨Z948,Z3877,Z948,Z948⟩,⟨(R u62 (R u32 Z1516 32) 62),(R Z4059 u29 29),(R u62 (R u32 Z1516 32) 62),(R u62 (R u32 Z1516 32) 62)⟩,(R (R Z2299 u47 47) u61 61)⟩,⟨⟨(R u73 Z554 73),Z3682,(R u73 Z554 73),(R u73 Z554 73)⟩,⟨(R (R Z1074 u69 69) u81 81),Z3929,(R (R Z1074 u69 69) u81 81),(R (R Z1074 u69 69) u81 81)⟩,⟨Z1764,Z4120,Z1764,Z1764⟩,(R (R Z2460 u47 47) u64 64)⟩,⟨⟨Z671,Z3759,Z671,Z671⟩,⟨Z1235,(R Z3975 u15 15),Z1235,Z1235⟩,(R u98 Z1937 98),(R (R Z2646 u119 119) u123 123)⟩⟩,⟨⟨⟨Z304,(R (R u60 (R Z3096 u59 59) 60) u64 64),Z304,Z304⟩,⟨Z810,Z3840,Z810,Z810⟩,⟨Z1428,(R Z4041 u27 27),Z1428,Z1428⟩,(R (R Z2195 u47 47) u59 59)⟩,⟨⟨(R u73 Z455 73),Z3427,(R u73 Z455 73),(R u73 Z455 73)⟩,⟨(R (R Z966 u67 67) u81 81),Z3895,(R (R Z966 u67 67) u81 81),(R (R Z966 u67 67) u81 81)⟩,⟨(R u32 (R u31 Z1611 31) 32),Z4081,(R u32 (R u31 Z1611 31) 32),(R u32 (R u31 Z1611 31) 32)⟩,(R (R Z2326 u111 111) u125 125)⟩,⟨⟨Z610,Z3716,Z610,Z610⟩,⟨Z1167,(R Z3944 u27 27),Z1167,Z1167⟩,⟨(R (R Z1795 u67 67) u97 97),Z4129,(R (R Z1795 u67 67) u97 97),(R (R Z1795 u67 67) u97 97)⟩,(R u57 Z2499 57)⟩,⟨⟨(R (R Z773 u95 95) u111 111),Z3764,(R (R Z773 u95 95) u111 111),(R (R Z773 u95 95) u111 111)⟩,⟨(R u82 Z1319 82),(R Z3983 u27 27),(R u82 Z1319 82),(R u82 Z1319 82)⟩,(R (R Z1983 u47 47) u55 55),Z2670⟩⟩,⟨⟨⟨Z346,Z3317,Z346,Z346⟩,⟨(R u82 Z906 82),Z3860,(R u82 Z906 82),(R u82 Z906 82)⟩,⟨Z1478,(R Z4046 u27 27),Z1478,Z1478⟩,(R (R Z2222 u111 111) u123 123)⟩,⟨⟨Z521,Z3488,Z521,Z521⟩,⟨(R u82 Z1007 82),(R Z3902 u29 29),(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨(R u34 (R u1 Z1668 1) 34),Z4093,(R u34 (R u1 Z1668 1) 34),(R u34 (R u1 Z1668 1) 34)⟩,(R u62 Z2332 62)⟩,⟨⟨(R (R (R Z639 u9 9) u15 15) u29 29),Z3722,(R (R (R Z639 u9 9) u15 15) u29 29),(R (R (R Z639 u9 9) u15 15) u29 29)⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R Z3963 u15 15) u23 23),(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨(R u98 Z1828 98),Z4146,(R u98 Z1828 98),(R u98 Z1828 98)⟩,(R u98 (R u82 Z2577 82) 98)⟩,⟨⟨Z777,Z3794,Z777,Z777⟩,⟨Z1375,(R (R Z4018 u23 23) u29 29),Z1375,Z1375⟩,Z2019,Z2745⟩⟩,⟨⟨⟨Z399,Z3325,Z399,Z399⟩,⟨(R u82 Z912 82),Z3873,(R u82 Z912 82),(R u82 Z912 82)⟩,⟨(R (R Z1496 u95 95) u125 125),(R Z4055 u29 29),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,(R u60 Z2233 60)⟩,⟨⟨Z544,Z3619,Z544,Z544⟩,⟨Z1051,(R Z3922 u23 23),Z1051,Z1051⟩,⟨Z1746,Z4110,Z1746,Z1746⟩,Z2359⟩,⟨⟨(R u73 Z656 73),Z3739,(R u73 Z656 73),(R u73 Z656 73)⟩,⟨Z1211,(R Z3970 u15 15),Z1211,Z1211⟩,Z1867,(R (R Z2619 u55 55) u59 59)⟩,⟨⟨(R u32 Z793 32),Z3826,(R u32 Z793 32),(R u32 Z793 32)⟩,⟨(R (R Z1392 u95 95) u123 123),(R Z4025 u23 23),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,Z2064,Z2859⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1872410 ok1872410)
