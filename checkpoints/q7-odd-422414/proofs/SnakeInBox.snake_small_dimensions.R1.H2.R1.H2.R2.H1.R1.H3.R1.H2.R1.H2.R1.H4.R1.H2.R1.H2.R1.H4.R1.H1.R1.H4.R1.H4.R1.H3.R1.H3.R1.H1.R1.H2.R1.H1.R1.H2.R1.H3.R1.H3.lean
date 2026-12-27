import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s2577934 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 1007711) (lf 141838208024582) (lf 141838208024582)) (node (lf 128655344107691) (lf 1523770) (lf 128655344107691) (lf 128655344107691)) (lf 1531963) (lf 68727060930667)) (node (node (lf 47832446984211) (lf 100065222246416) (lf 47832446984211) (lf 47832446984211)) (node (lf 96218677297294) (lf 1982578) (lf 96218677297294) (lf 96218677297294)) (lf 1704143) (lf 7449927727)) (node (node (lf 6509830161) (lf 123155503644696) (lf 6509830161) (lf 6509830161)) (node (lf 1466419) (lf 126458870415456) (lf 1466419) (lf 1466419)) (lf 66526963769369) (lf 139104664576181)) (node (node (lf 100067236446375) (lf 126455514972206) (lf 100067236446375) (lf 100067236446375)) (node (lf 12416639155) (lf 138554572243056) (lf 12416639155) (lf 12416639155)) (lf 123709555343520) (lf 576527280542253112))) (node (node (node (lf 43433863553039) (lf 8658067553) (lf 43433863553039) (lf 43433863553039)) (node (lf 15906250925) (lf 126456320278586) (lf 15906250925) (lf 15906250925)) (lf 68723570860061) (lf 139104396091565)) (node (node (lf 1523868) (lf 117657408552976) (lf 1523868) (lf 1523868)) (node (lf 97318524526737) (lf 126457662455886) (lf 97318524526737) (lf 97318524526737)) (lf 1712209) (lf 132507057660081)) (node (node (lf 10805780625) (lf 133051108442136) (lf 10805780625) (lf 10805780625)) (node (lf 102816619602099) (lf 136354475212896) (lf 102816619602099) (lf 102816619602099)) (lf 2072733) (lf 2040039)) (node (node (lf 11879653543) (lf 136351119769646) (lf 11879653543) (lf 11879653543)) (lf 66524279136281) (lf 495452590436827174) (lf 8389615731))) (node (node (node (lf 113811198713999) (lf 3293443) (lf 113811198713999) (lf 113811198713999)) (node (lf 4058562945784431820814) (lf 136351925076026) (lf 4058562945784431820814) (lf 4058562945784431820814)) (lf 516143) (lf 7584211051)) (node (node (lf 423372451980951566) (lf 136349106503696) (lf 423372451980951566) (lf 423372451980951566)) (node (lf 16174686383) (lf 138552290541646) (lf 16174686383) (lf 16174686383)) (lf 132505178595473) (lf 132506990543024)) (node (node (lf 1417385) (lf 1277980) (lf 1417385) (lf 1417385)) (node (lf 12416622771) (lf 133056342933606) (lf 12416622771) (lf 12416622771)) (lf 794719) (lf 1990871)) (node (node (lf 15637881001) (lf 113261912113206) (lf 15637881001) (lf 15637881001)) (lf 12416639129) (lf 136905372803303) (lf 8255332411))) (node (node (node (lf 1237015) (lf 3318163) (lf 1237015) (lf 1237015)) (node (lf 96218744414351) (lf 1835104) (lf 96218744414351) (lf 96218744414351)) (lf 1441952) (lf 7449960551)) (node (node (lf 2214830097) (lf 100065759117336) (lf 2214830097) (lf 2214830097)) (node (lf 11879653521) (lf 131955757547606) (lf 11879653521) (lf 11879653521)) (lf 1777753) (lf 16376553650)) (node (node (lf 1368103) (lf 128653330300956) (lf 1368103) (lf 1368103)) (node (lf 279253966913945638) (lf 133056611369066) (lf 279253966913945638) (lf 279253966913945638)) (lf 576514084926324768) (lf 1761463)) (node (node (lf 129205167038635) (lf 128655075131446) (lf 129205167038635) (lf 129205167038635)) (lf 12416524441) (lf 1925227) (lf 16980541676)))) (node (node (node (node (lf 1171471) (lf 576527829895462974) (lf 1171471) (lf 1171471)) (node (lf 128655344124075) (lf 113262180548666) (lf 128655344124075) (lf 128655344124075)) (lf 549473243359494186) (lf 139104396091627)) (node (node (lf 5838921751) (lf 102264245534736) (lf 5838921751) (lf 5838921751)) (node (lf 1450033) (lf 2031736) (lf 1450033) (lf 1450033)) (lf 13960339598) (lf 7449731119)) (node (node (lf 10805813401) (lf 126454038577176) (lf 10805813401) (lf 10805813401)) (node (lf 32439284441139) (lf 128657893703776) (lf 32439284441139) (lf 32439284441139)) (lf 123709622509721) (lf 139104933028021)) (node (node (lf 126456052383911) (lf 128654538260526) (lf 126456052383911) (lf 126456052383911)) (node (lf 12416639143) (lf 136355683172466) (lf 12416639143) (lf 12416639143)) (lf 63229100089443) (lf 576527279736946744))) (node (node (node (lf 3154239499) (lf 8658034801) (lf 3154239499) (lf 3154239499)) (node (lf 1433647) (lf 128655343566906) (lf 1433647) (lf 1433647)) (lf 516155) (lf 131957302050988)) (node (node (lf 1319069) (lf 123154966773776) (lf 1319069) (lf 1319069)) (node (lf 132503030849709) (lf 128656685744206) (lf 132503030849709) (lf 132503030849709)) (lf 62128917192721) (lf 132506789224625)) (node (node (lf 15100813465) (lf 136349643374616) (lf 15100813465) (lf 15100813465)) (node (lf 133603213615283) (lf 138553498501216) (lf 133603213615283) (lf 133603213615283)) (lf 16913268892) (lf 2040023)) (node (node (lf 15637749927) (lf 138550143057966) (lf 15637749927) (lf 15637749927)) (lf 11511308765289616048152) (lf 15571148966) (lf 8389615723))) (node (node (node (lf 11678122127) (lf 3326211) (lf 11678122127) (lf 11678122127)) (node (lf 4058562945234340462606) (lf 138550948364346) (lf 4058562945234340462606) (lf 4058562945234340462606)) (lf 12416589985) (lf 7584211047)) (node (node (lf 51681207435278) (lf 138548129792016) (lf 51681207435278) (lf 51681207435278)) (node (lf 132503030849681) (lf 123159664394326) (lf 132503030849681) (lf 132503030849681)) (lf 132506252353681) (lf 132506722107568)) (node (node (lf 1482921) (lf 113260167282716) (lf 1482921) (lf 1482921)) (node (lf 16443154611) (lf 136354877866086) (lf 16443154611) (lf 16443154611)) (lf 778327) (lf 1990839)) (node (node (lf 1400875) (lf 117659958689846) (lf 1400875) (lf 1400875)) (lf 16711622839) (lf 136905372803241) (lf 8255266875))) (node (node (node (lf 3691192343) (lf 3342691) (lf 3691192343) (lf 3691192343)) (node (lf 96768768688294) (lf 1884262) (lf 96768768688294) (lf 96768768688294)) (lf 12349472928) (lf 7449960527)) (node (node (lf 6509830173) (lf 102264782405656) (lf 6509830173) (lf 6509830173)) (node (lf 16174686377) (lf 133055269191766) (lf 16174686377) (lf 16174686377)) (lf 66526963769431) (lf 2007157)) (node (node (lf 56628540203047) (lf 100067235512366) (lf 56628540203047) (lf 56628540203047)) (node (lf 279253966913945622) (lf 136355146301546) (lf 279253966913945622) (lf 279253966913945622)) (lf 576514084926259232) (lf 1117025763931635894)) (node (node (lf 129205167055019) (lf 131953610063926) (lf 129205167055019) (lf 129205167055019)) (lf 16711622825) (lf 1933547) (lf 1056891)))) (node (node (node (node (lf 3154255887) (lf 8658067577) (lf 3154255887) (lf 3154255887)) (node (lf 11879686315) (lf 117660227125306) (lf 11879686315) (lf 11879686315)) (lf 12550824107) (lf 132507057873069)) (node (node (lf 14362542231) (lf 1179664) (lf 14362542231) (lf 14362542231)) (node (lf 62125695688721) (lf 2064508) (lf 62125695688721) (lf 62125695688721)) (lf 13960339598) (lf 132507057856721)) (node (node (lf 10805813393) (lf 128653061865496) (lf 10805813393) (lf 10805813393)) (node (lf 32439284424723) (lf 131956428636256) (lf 32439284424723) (lf 32439284424723)) (lf 2072801) (lf 136355885498548)) (node (node (lf 3825541159) (lf 131953073193006) (lf 3825541159) (lf 3825541159)) (node (lf 828762948696850582) (lf 138554706460786) (lf 828762948696850582) (lf 828762948696850582)) (lf 194621209395299) (lf 16712114361))) (node (node (node (lf 3154239495) (lf 8658034785) (lf 3154239495) (lf 3154239495)) (node (lf 4058562945784431853606) (lf 131953878499386) (lf 4058562945784431853606) (lf 4058562945784431853606)) (lf 4228309039) (lf 138554371817644)) (node (node (lf 51681207517206) (lf 131951059927056) (lf 51681207517206) (lf 51681207517206)) (node (lf 11879702697) (lf 131955220676686) (lf 11879702697) (lf 11879702697)) (lf 132506252353743) (lf 132506990739664)) (node (node (lf 15100813457) (lf 138548666662936) (lf 15100813457) (lf 15100813457)) (node (lf 1089973376620331187) (lf 128658296356966) (lf 1089973376620331187) (lf 1089973376620331187)) (lf 6510338135) (lf 2039991)) (node (node (lf 12416589993) (lf 102266795671606) (lf 12416589993) (lf 12416589993)) (lf 12416639157) (lf 1908841) (lf 8389615675))) (node (node (node (lf 13825605775) (lf 3309881) (lf 13825605775) (lf 13825605775)) (node (lf 97318524510375) (lf 1687630) (lf 97318524510375) (lf 97318524510375)) (lf 1507504) (lf 7584211023)) (node (node (lf 1318945) (lf 85772107743256) (lf 1318945) (lf 1318945)) (node (lf 11879686289) (lf 126458199326806) (lf 11879686289) (lf 11879686289)) (lf 131956429430928) (lf 1990771)) (node (node (lf 1482925) (lf 123155772080156) (lf 1482925) (lf 1482925)) (node (lf 16443187381) (lf 138553901154406) (lf 16443187381) (lf 16443187381)) (lf 778319) (lf 1892567)) (node (node (lf 58827831894059) (lf 123157516910646) (lf 58827831894059) (lf 58827831894059)) (lf 12416622745) (lf 136355080093864) (lf 576529479968391276))) (node (node (node (lf 5838675991) (lf 83572547584016) (lf 5838675991) (lf 5838675991)) (node (lf 96768768688270) (lf 1917034) (lf 96768768688270) (lf 96768768688270)) (lf 56630687948871) (lf 7449960495)) (node (node (lf 2214797329) (lf 1245208) (lf 2214797329) (lf 2214797329)) (node (lf 16174686353) (lf 136353804124246) (lf 16174686353) (lf 16174686353)) (lf 53332287348761) (lf 68727597867123)) (node (node (lf 100617059377319) (lf 1425454) (lf 100617059377319) (lf 100617059377319)) (node (lf 279253966913847318) (lf 138554169589866) (lf 279253966913847318) (lf 279253966913847318)) (lf 4722803383716452892704) (lf 576527280542384216)) (node (node (lf 102266259734699) (lf 136351656640566) (lf 102266259734699) (lf 102266259734699)) (lf 16711622809) (lf 15839617194) (lf 1056879)))) (node (node (node (node (lf 5301739535) (lf 8658067569) (lf 5301739535) (lf 5301739535)) (node (lf 15906218155) (lf 123157785346106) (lf 15906218155) (lf 15906218155)) (lf 12550815914) (lf 139104127639725)) (node (node (lf 1532061) (lf 113259361976336) (lf 1532061) (lf 1532061)) (node (lf 11879702701) (lf 123159127523406) (lf 11879702701) (lf 11879702701)) (lf 1695886) (lf 132507057856689)) (node (node (lf 15100813469) (lf 131951596797976) (lf 15100813469) (lf 15100813469)) (node (lf 63225878470707) (lf 133055940280416) (lf 63225878470707) (lf 63225878470707)) (lf 1843357) (lf 2040051)) (node (node (lf 7046897705) (lf 133052584837166) (lf 7046897705) (lf 7046897705)) (node (lf 1515577) (lf 138555109113976) (lf 1515577) (lf 1515577)) (lf 495453140528414758) (lf 16712016057))) (node (node (node (lf 5301985295) (lf 8657969249) (lf 5301985295) (lf 5301985295)) (node (lf 4058562945784431853582) (lf 133053390143546) (lf 4058562945784431853582) (lf 4058562945784431853582)) (lf 516151) (lf 138554573168812)) (node (node (lf 51681207517198) (lf 133050571571216) (lf 51681207517198) (lf 51681207517198)) (node (lf 11879702673) (lf 136353267253326) (lf 11879702673) (lf 11879702673)) (lf 123709085573265) (lf 132506990739632)) (node (node (lf 1008894837687255184) (lf 102265050841116) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 133053122248883) (lf 131956831289446) (lf 133053122248883) (lf 133053122248883)) (lf 6510338127) (lf 1990887)) (node (node (lf 15637815465) (lf 1490998) (lf 15637815465) (lf 15637815465)) (lf 12416639145) (lf 66528037642343) (lf 8255332459))) (node (node (node (lf 114909770817679) (lf 3350935) (lf 114909770817679) (lf 114909770817679)) (node (lf 97318524510351) (lf 1753174) (lf 97318524510351) (lf 97318524510351)) (lf 1507488) (lf 7584210991)) (node (node (lf 2214830105) (lf 95667712540696) (lf 2214830105) (lf 2214830105)) (node (lf 16174686381) (lf 128657222615126) (lf 16174686381) (lf 16174686381)) (lf 14497276054) (lf 16443662515)) (node (node (lf 12081004712) (lf 126454307012636) (lf 12081004712) (lf 12081004712)) (node (lf 1499191) (lf 131957099724906) (lf 1499191) (lf 1499191)) (lf 576514084926324816) (lf 1892535)) (node (node (lf 102816082665643) (lf 126456051843126) (lf 102816082665643) (lf 102816082665643)) (lf 16711622837) (lf 136355549880488) (lf 576529479968391228))) (node (node (node (lf 47832447000599) (lf 85771570872336) (lf 47832447000599) (lf 47832447000599)) (node (lf 96768768655502) (lf 1966192) (lf 96768768655502) (lf 96768768655502)) (lf 1695823) (lf 7449927759)) (node (node (lf 6509830169) (lf 117657945423896) (lf 6509830169) (lf 6509830169)) (node (lf 8855234388183685070992) (lf 138552827412566) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 66526426882073) (lf 139104933028083)) (node (node (lf 127005875364007) (lf 117659421818926) (lf 127005875364007) (lf 127005875364007)) (node (lf 279253416822489110) (lf 136355548954736) (lf 279253416822489110) (lf 279253416822489110)) (lf 15101206689) (lf 576527280542384184)) (node (node (lf 128654538801323) (lf 138550679928886) (lf 128654538801323) (lf 128654538801323)) (lf 9150418326558640242840) (lf 1925290) (lf 1056831)))))
set_option maxRecDepth 65536 in
private def p2577934 : Prog := (q (q (q (q (q (q (q (q (q (w 0xba60c981950551 0xbae167819704c1 0xbac0c981a104c9 0xbb6002808e85d7) (w 0xbbe160816f0591 0x232178c1930405 0x4ec0f042f380b6 0x6440cc82ce85eb)) (q (w 0xbe603a808e85ef 0x5ea17dc01b0061 0x3d402b42fd8306 0xc0605d811a85ff) (w 0xbfa181c0270501 0x29c08c42ff81f2 0x9cc09d827c860b 0x7a40fb430784ea))) (q (q (w 0x454042810683ef 0xc2e03d809a8613 0xb22186c0b10229 0xb22187c209040a) (w 0x9f2188c20b041e 0x462189c275041a 0x54c14b4315816e 0xc660f48202862f)) (q (w 0x6ba048c1110121 0x64c16b431b82ea 0x83416f431d8332 0x41a188c311058a) (w 0x674132431f8192 0x644131432185ae 0x782131c321032e 0x33c0834321837a)))) (q (q (q (w 0xc960a882988647 0x41a193c06d00ad 0x214040432980fe 0x9a2050c0a1013e) (w 0x24a195c29100ea 0x31c06c409380b6 0xcb600d80da81b3 0x452197c0c701b5)) (q (w 0x6a40c5433181de 0x78e0b681e28353 0x5d2199c16f03bd 0x5d60d681b100de) (w 0x482004c009011d 0x1b407f4335825a 0x57219bc119022e 0x1411043398256))) (q (q (w 0x74016433b84b6 0x42c016433d82a6 0x6b4044818c867f 0x34c08341ad8366) (w 0xd0e003802e8683 0xd1610e80390469 0xb21a3c2eb0405 0x96a1a4c10f0046)) (q (w 0x43c196425b821e 0xd2e0258116865b 0x7721a6c0bb0229 0xce20eec16f0416) (w 0x43c06d4339841e 0xd3e085833c81b7 0xb21a1c1550685 0x844000415182a2))))) (q (q (q (q (w 0x610980008423 0x2108c2190421 0x54c1a44001842e 0x85e01b834e8427) (w 0x36a10cc1990405 0x7419f40db8046 0xd2601c8342867f 0x5ec0bf8087031d)) (q (w 0xd460ca8202869f 0xc21a9c0bf0229 0x2f408d4355803a 0xd660c481f886af) (w 0x86203ec08700f9 0x6f40fb435b83de 0xd76024811683ef 0x7e2030c06900c1))) (q (q (w 0x2c404d40698112 0x2ce059809c86bf 0x41a1b0c0350231 0x3e408d43638196) (w 0x3d408b43658172 0xda605a811886cf 0x33a1b5c0130245 0x2ac18d436d81a6)) (q (w 0x58c0b440ab80a2 0xa1c03a82c282c7 0x5fc03e817a82d3 0xdbe052822280fb) (w 0x89a1b8c0b70229 0x5f2113c00f000a 0x43c1374373830a 0x96e088825a86eb)))) (q (q (q (w 0x41a1bbc1c503f1 0x7fc0ef40e181c2 0xcce0ff833286f3 0x6ba1bdc0e30135) (w 0x61c1bb418d831a 0xdf60c480aa830f 0x7821bfc0d1020d 0x6fc0fc438183fe)) (q (w 0x7e403d818a8707 0x35606a837f070b 0x5fa1c3c37f022d 0x43c13a438980f6) (w 0xe36087827a8717 0x7e21c7c0fb0235 0x35408b418b8316 0x5c60b881ae81ab))) (q (q (w 0xb9a1c8c227011d 0xc3e18782cb041a 0xe4e09d813f0481 0xe4c125813d0591) (w 0xacc0a0823e8727 0x4521cac393057a 0x4cc1134397814e 0x1ac04f4399825a)) (q (w 0x5cc0c6439b80de 0x63607e834a82e7 0xd0208ec11d02c5 0x67417c416380f6) (w 0x6a604481a885f3 0xd92021c04306cd 0x8140fb43658092 0x61e02a818683ef)))))) (q (q (q (q (q (w 0x5ca06ac05501a9 0x814101417380a2 0xe7e10381f4873b 0xd521a8c20f06a1) (w 0x8340ae415382a6 0xe760f4839c8743 0x4520a7c14f06a1 0x21c040435181da)) (q (w 0xd4402b43a38136 0xe9e0768056874b 0x4240fb43a981de 0x17c02e831a8213) (w 0xeae0c7817c83ef 0xaee15d81bd057d 0x4621c0c1410701 0xac02743ad8162))) (q (q (w 0xdd4071830c875f 0x21c0eb831a81c7 0xdd418683a901de 0x73405880e30136) (w 0x44412e40e386ea 0x15403f831e8753 0x38e07183a88763 0x6ca198c0bb0661)) (q (w 0x7141ac41e383c6 0xa940de82a086b3 0x1dc1bd43a98546 0x74c1d4437b814e) (w 0xccc14f43b381e6 0x39c07182a30536 0x3ce0eb83b301e6 0x452064c0c900ad)))) (q (q (q (w 0x33a199c0fb015a 0x62a1d9c107038e 0x2241bb41c5838a 0x2240be41c5838a) (w 0x4fc0ee417d8756 0xaa402d827083bb 0x16c08e82948757 0xa6c09082a1052e)) (q (w 0x67413781c70396 0x6a414e81cd0392 0x4760fc825d0306 0x6a60d0819d0599) (w 0x47217cc10b05f1 0x15a08ec115061a 0x2dc1a6811d0386 0x14048411d822a))) (q (q (w 0x3dc0c48056876b 0x7940fc811d01f6 0x16c06c411d823a 0x7bc14541e5821a) (w 0x6c11f43b783e2 0x1d413c43b98046 0x42c06c43bb84da 0x8e400e827281b3)) (q (w 0xfc115401d8772 0x16c0484273807a 0x88c14480050123 0x31606280de8773) (w 0x80a153c00f054d 0x2bc08c43bd8216 0xf06002802e877f 0xef21e1c12f02c1))))) (q (q (q (q (w 0x3d41a543c583e2 0xf1e0d082028697 0x45a1e4c0b700ad 0x2c10843cb81ee) (w 0x4b40d94211801a 0xf3e0e1818a879b 0xb32178c10b05e1 0x9f2166c2f7063a)) (q (w 0x4ec0ac42f78426 0xf461ad82da863b 0xf4e0f581e905b1 0xf560cd81910559) (w 0xf5e0d181a10551 0x564095813b05bd 0x81c162412b82b6 0x1dc054809c87b3))) (q (q (w 0xdce03c83728153 0xab21edc13b0671 0xb4a1eec1a3032e 0x8ba1e8c2e307a2) (w 0xb6a117c23303d2 0x6041cf432b8656 0xf7e0428056873f 0xa721f0c03b049d)) (q (w 0xf9614083e383e6 0xedc14781f305b1 0xf9e01180de876f 0xb6a1f4c1ef05b9) (w 0x87a1f5c29103e6 0x62a1f6c03b0082 0x7b414543ef80aa 0x7cc0f582928517)))) (q (q (q (w 0x83c10482e087e3 0xa3403a82d687e7 0x14c02a80be87eb 0xd5e024835687ef) (w 0xa321fcc00f0505 0x7b4172436f86de 0x7a414743fb83e2 0x9521fdc3fb0526)) (q (w 0xec11a43fd8072 0x2f40274235807e 0x8721ffc117022a 0x1006017833d000a) (w 0x8721e0c3c10451 0xc0210ec041007e 0xfc4145430181de 0x100e01f81588517))) (q (q (w 0x1541ac413d827a 0xf4c1f482e486b3 0xfc414582dc87a7 0x11602283688517) (w 0xfa6149807505b9 0xaf21e3c1e9078d 0x5060a081d9039a 0x80a1a3c08b068d)) (q (w 0x50420141a98352 0x1a40c5413d827a 0x506088820280d3 0x8921f8c035022d) (w 0x22405f44038082 0x101e045807c880b 0x6a21a3c111068d 0x4440eb8407076e))))))) (q (q (q (q (q (q (w 0xc6412441a983a6 0xb8c1e382d28493 0x4440e981cd05ce 0x74c12442e383ae) (w 0x90c0d0824d0222 0x8ba124c13d03ae 0x1cc051808f000a 0x80c02b831f06a2)) (q (w 0x6a41b881d30222 0x8be12480f106ae 0x8bc0d0831d0569 0x8be0ec81d705c6) (w 0x75c11782eb0281 0x1e40be41418116 0xd741a94079822a 0x8bc0a083d300f2))) (q (q (w 0x92407881a90116 0x3c41a6407983a6 0xf4a03cc24900f2 0xbac1018141869e) (w 0x44404581d300f2 0x92407883f103ae 0x15c17e83b080f3 0x7341bb417d86e2)) (q (w 0x74c0be83f7080a 0x6a403c81150116 0x23c039817e82fb 0x44411880050353) (w 0xe42117c1150146 0x4ec11442498222 0x23e047815d000a 0x924047812906d5)))) (q (q (q (w 0x714117817f00e6 0x75c17581d9039a 0x5f402980bb03a6 0x45405181110116) (w 0x14e03c8117006a 0x45c02980490479 0x3c411e4053827a 0xe02029c13d00a6)) (q (w 0x1e611e82a30752 0xd62047c10b0205 0x8240fa4103823a 0x57610681e0827b) (w 0x4aa0bec20503bd 0x43406f412b829a 0x786085832e829b 0x4f20fac31f00ad))) (q (q (w 0x21c02b413d8302 0x1fe042807e8303 0xd1a114c0ed022d 0xba0a0c1d70282) (w 0xcf4120422f806a 0x8bc002822b0092 0x8be01a80530566 0x13401a84010781)) (q (w 0x8be088822f0096 0x45c08c80ed0791 0x87a159c3010493 0x3c408b421f807a) (w 0xd1401b821e85c7 0x50411782b2843f 0x14c0a282988283 0x4fc12240538282))))) (q (q (q (q (w 0x74c0294141856e 0x14c056825c80a7 0x17602e830a845f 0x8be077822f0229) (w 0xb2415e812b0461 0xae409e82b68257 0x56409d82bb057e 0x4ac01a829907a6)) (q (w 0x97401a8115015e 0x39c03c412b80a6 0xb341e9820301e2 0xe74177837880f3) (w 0xb2c16382c5037a 0xa8c07382cd00f2 0x7d203cc1d70256 0x67c156407b80f6))) (q (q (w 0x1e2095c2e9059e 0x6f40ee4079869e 0x97c1308237027b 0x99c132826904d6) (w 0x25401280e483bb 0x4541cb80c9020e 0x9602981dd01e6 0x25615a813f0485)) (q (w 0xf4c11780250405 0x9603c804b059a 0xa3c146813d0511 0xef411d82850526) (w 0xa42064c2cd07a6 0x32415e824b067e 0x1e40258035004a 0x78a012c1d7069e)))) (q (q (q (w 0x3b402b80a9002e 0x13c1ff80b101ce 0x94198805304ba 0x5641644017872a) (w 0x5e01a8395002e 0x1e6078830d04b9 0x1e40808303002d 0xb5200bc053004a)) (q (w 0xb42054c2dd06b6 0xb52064c2d90332 0x32419082dd0332 0x92a072c3fb0406) (w 0x38c07282bd06aa 0x21c0c2809d0006 0x39c076831b00ae 0x5c12e830d0162))) (q (q (w 0x1e41ca8331006a 0x5e0eb8053004a 0xc341a8837b00ad 0x2aa03cc0b10662) (w 0x2ae04d808703ae 0xfec10183210191 0x2a605482e48193 0x3240a082190129)) (q (w 0x17c0c280a907a2 0x39c02b80ab03ee 0x12c198830d06a2 0x97403c83fb0162) (w 0x9400b805301c6 0xac40038152802f 0x9615f8233049a 0x17e1f683fd0455)))))) (q (q (q (q (q (w 0x45a03cc05303b9 0x1e405380ad074e 0x5c17181d7002e 0x97203cc0170232) (w 0x5c03c8095875a 0x95200bc1d300a6 0x76400b4079806e 0x764029825c802f)) (q (w 0xa8c1ed822480a7 0xd414b8299053e 0x5c0a28053015e 0xddc0c080e08153) (w 0x2a408a835101de 0x2b402e40a9802e 0x71202ec18700f6 0x76405481190452))) (q (q (w 0x17600b805300ba 0xcc4058837d0749 0x1ec0e9805c80f7 0x49a02ec01700a6) (w 0x64c16040a98026 0x4409340ab858a 0x386040809a8193 0x39614081f10541)) (q (w 0xa0414f829b05e2 0x46a02ec1d300ba 0x7cc16140ed815a 0x1ec02940ef850e) (w 0x5e0eb801700ba 0x14e16f819305a5 0xfe400781ed0561 0x1ee0aa829480bb)))) (q (q (q (w 0x1ea078c0e703c1 0x6f41cf40f38242 0xa7c15082a3053a 0x4b40e5834f054a) (w 0xc940a2820100f6 0x4a03dc1d101e6 0x1ec18b40f3812e 0x3ce079817e80f7)) (q (w 0x78209ec00305f1 0x1ec101401f803e 0x82c10282e0827f 0xf540ca82d68283) (w 0x5561d181b082a7 0x61e102820705bd 0x66610e82730481 0xe3a0acc07b02b1))) (q (q (w 0x54c15541b18176 0x1ec1de415387aa 0x5060a082e6838b 0x3b20adc07b02b5) (w 0x1ec01640ed81f2 0xa6410682a2805b 0xcac10682c281f3 0x776080825d00ea)) (q (w 0xba0a0c1870281 0xe6c0bb402f80f6 0xfcc1ec82ca830f 0x78e007802e83c3) (w 0x8820fac07b05f5 0x1ec01841f78686 0xce03d80328063 0xce20abc07b02ad))))) (q (q (q (q (w 0x1ec1e2420180f6 0x86603d83a08407 0x9b200bc07b002d 0x16c0a6407b8772) (w 0x8760e382a0829b 0x8e2114c1ff0061 0x8a2117c23f01b6 0x3cc0914229844e)) (q (w 0x4740af81ad0452 0x97408a804d006a 0x72c08b801d061a 0x242079c1cd031a) (w 0x48414d826f044e 0x28c12e80f30356 0x45c08a830d009a 0x2460e481cd03fa))) (q (q (w 0x90c12b82170511 0x7fc1cc803081e7 0x6cc07e801d006a 0x72c0e681e70226) (w 0x6ae031835e82bf 0x6040d5815f04b9 0x7240e68113035e 0x2440f380f701f6)) (q (w 0x44c18a80568227 0x24604880fb01ee 0x3ee07d80f700ad 0xc8a089c0050061) (w 0x4520afc11501ee 0x15419141ab81f6 0x57c03b81aa835b 0x6ae01a821282bf)))) (q (q (q (w 0xafc01a81ff0679 0x6ce0a2804b049a 0x81c13d82130571 0x6ce04880350366) (w 0x55a018c0030061 0x55e094820d0276 0x85e088800f0065 0x92114c1cd002d)) (q (w 0xdfc191402583fe 0x8fe0bd829c846f 0xb2031c0630135 0xe0c11b409b803a) (w 0xf3a11bc0850112 0xd040fc424380aa 0x18c0bf8172848b 0x9560d082f280c7))) (q (q (w 0x81413f81450625 0x1b41ef425784fa 0x9fa036c119022e 0x4ec0ac425f823a) (w 0x60e0c1823e84c3 0x2720acc20d02b1 0x83414340318062 0xa520eec32b03ba)) (q (w 0x43c019423f8242 0x7fc114837484cb 0x9a60df806884cf 0x9ae14f820b0545) (w 0xc3a139c229039a 0x9cc0e68229066a 0xa261878228850b 0x5c147c11d01f1)))))))) (q (q (q (q (q (q (q (w 0x9cc142811d0557 0xa14096823e850b 0xaba139c29504e6 0xc441144285840a) (w 0xabe19a82948453 0xa840f7c1ef0539 0xad609d815c8567 0xa2a0e9c1d30565)) (q (w 0x71c15942b7828a 0x93c0f982588573 0x3bc145803b0292 0xefc10f41f3856e) (w 0x21401380f50652 0x45c08c810700da 0xa9207ac1f3006a 0xe320f9c29d03d6))) (q (q (w 0x43412a40e381c6 0x42e085802e843f 0x24a127c1cd0765 0x44408940938342) (w 0x95607d81408223 0xa5a049c10d0125 0xacc109810d83a2 0x74c13c825981ea)) (q (w 0x7ac12c827e84f3 0xfba0f5c1d304f2 0x1b419481c10162 0xf940838119010a) (w 0x13a12cc1eb0566 0xa62015c02b028a 0x1341c982a302ba 0x45407382ff0056)))) (q (q (q (w 0x6ec1948057015a 0xacc0dc81bf0382 0xbda015c1eb04b2 0x12c027c299056a) (w 0x14418480ff01ce 0x6ec0e081bf0056 0x3d40e982b30372 0xfaa015c25903d6)) (q (w 0x51407782b904c2 0xac0f580f503f6 0xa22015c2b3021a 0x502077c2290556) (w 0x81401240f58492 0xd4025804d03b2 0x9cc08f833101ea 0x3bc0a280170282))) (q (q (w 0x82c11640178546 0x81411840258462 0x81414940ef8466 0x82c14840f58522) (w 0x73400b410d851a 0x8d403c8240802f 0x576196824680f3 0xa020dfc00f0559)) (q (w 0x5241fd41cd83e2 0xa940f6828083b3 0x3960e380e483d7 0x15a0f6c0af06c1) (w 0x8c132422986ca 0x8c0fb8270846b 0x8406241f7805a 0x19c03281668043))))) (q (q (q (q (w 0x19e09d821880cb 0x23a062c0050459 0xf2c036413b80e6 0x92600281f48433) (w 0x1ae028806b01c1 0xa82070c10f027d 0x73c150425983a2 0x92c08e824684e7)) (q (w 0x824126820d041e 0x5c0d5826e841b 0xe120d5c2970232 0x29c02b83630382) (w 0x6ae0d580b1015a 0x62a100c2010441 0xe2a13cc0b10712 0x7dc071810f0402))) (q (q (w 0x38c070830681c7 0x2bc00b82970622 0xac0e180d5006a 0x58c058815301a6) (w 0x514056805704f2 0x9e41a08097024e 0xa62056c0ad00ae 0xe54069c2a302b2)) (q (w 0xbfc08c8035028a 0x2b408a801702be 0x1dc0d640ad8356 0x1de00b81ab015a) (w 0x2b613d820f04e9 0x26a06ac20d0481 0x1b401a807704b6 0x154043837701fa)))) (q (q (q (w 0x5c0d68085022a 0x46411b8336810b 0x21e02a8017022e 0x26e11880410591) (w 0x26c17a80db04e9 0x7e406081bb009e 0x3f404481070622 0xc541b4806d01ce)) (q (w 0x15414b81170232 0xba027c017028a 0x12400b82130676 0xa5c12d804f006a) (w 0xeba027c077002e 0x21c0a28115016a 0x71c07f4087809e 0x13c043805100aa))) (q (q (w 0x6e2027c017010a 0x76a042c1c10196 0x99c0164087836e 0x5c11c803f0113) (w 0x26c0a282748137 0x26e00b801d002e 0xa5c01380790425 0x18203cc1450136)) (q (w 0x13c17f8115002e 0x5aa030c07900ee 0xca40828245034e 0x15c04281db05fa) (w 0x45400b811d0176 0x1dc02782ff00c2 0x5ac0ed408580f2 0x32e11381a88137)))))) (q (q (q (q (q (w 0x9740098135024a 0xca4043818a81c3 0x26c0e782eb01c2 0x49c065408784b6) (w 0x93c175801300fe 0x96c12e80870392 0x2fc03783f70146 0x1240258115002e)) (q (w 0x13c17f811700c2 0x4e042807900ee 0x4741fa820f02d1 0x4a027c25d03ba) (w 0x8241f440618396 0x1d4045804f050e 0x814151404f853a 0xa14158406f854a))) (q (q (w 0x1e60d8806e80ef 0x1e418a838700ad 0x93a03cc14500e6 0x95408b405580aa) (w 0x8b202ac14100aa 0x9ea03fc233040e 0x21600b827f040e 0x51403c807300a9)) (q (w 0x15614e80750502 0x45c08c837f064d 0x9a41914079862a 0x78418882430232) (w 0x5c02a804f00f2 0x184188405580e6 0x81c14f407983c2 0x3140fa4087854a)))) (q (q (q (w 0x26e0ff8207048e 0x7fc04d82490499 0x44a04dc07f010a 0x6c11e40bf83fe) (w 0xd4030809a818b 0x15403c804d0096 0x9ec105827c8137 0x31405f40cb802e)) (q (w 0x13404d80250196 0x15401a80790096 0x8ec124822280f3 0xeec027804b009a) (w 0x1d400b81ff00f2 0x13e02a8035053a 0x1d6160820905a9 0x12c12682050495))) (q (q (w 0x12c11e4079861e 0xd40ff802c8137 0x2fe104822a805b 0x8ca016c02d00a9) (w 0x24412b40bf817e 0x82412f40e1802e 0x5c07082750626 0x38e0e5830e81c3)) (q (w 0xd409b813901a5 0x6404d80e3023a 0xb401182970036 0x6602a804f01c2) (w 0x5c13a820904fd 0x72403a821f005b 0x6414780a3061e 0xa6a02ac145009f))))) (q (q (q (q (w 0x15a04dc1c9043e 0x2ee05b80bb01a2 0x34e13f820504f9 0x1e407781110036) (w 0x38600b80350122 0x13c02a80bb022e 0xbb403f404f817a 0x7fc0fe82ec80ab)) (q (w 0x95405a807f0177 0x13c00c80a3022e 0x38c026805481c7 0x640ff81fd03c2) (w 0x51402ac04f0146 0x5c1b6806881c7 0x13c071831104d2 0x5c067404f80aa))) (q (q (w 0x36c14b405581a2 0x474189805503a2 0x45407380c1002e 0x71c1884069809e) (w 0x33c03080cc819f 0x34400b80690622 0x572034c04f022a 0x94052c0bb014a)) (q (w 0x39c00c81c70196 0x8ba012c04d0096 0x7fc1a140bb83a2 0x5c0268221006a) (w 0xf3405d832d04e2 0x9410e80ff00e2 0x1a40258055036a 0x46408a80e701a2)))) (q (q (q (w 0x9602780c1002e 0x5c03c832d01a5 0x214052807e80ab 0x12c02680550122) (w 0x354196802c80ab 0x39c02a830f01fa 0x940278119022a 0x3ca012c0190182)) (q (w 0x824149404f829a 0x6041274055850e 0x79c0f281af00aa 0x45415080e701ee) (w 0xc3c01681c702e6 0x1c60fd808e80d3 0x6403480a3043d 0xc3c0e48075005a))) (q (q (w 0x46402680e080d3 0x6c11d407980d2 0x23e0e4829a8037 0x5c047805b04dd) (w 0x28c0ff81fd011a 0xb6a046c01900f2 0xca2047c2dd040a 0x940458079016e)) (q (w 0x7fc0fe8008804b 0x2f407780190146 0x48a004c08d00f2 0x2403b812d027a) (w 0x234047802501ea 0x2603480790146 0x22012c0c700e1 0x260048145051e))))))) (q (q (q (q (q (q (w 0x1a6146820f050d 0x434136818d0035 0x83c14c401b802e 0x1403f4071853e) (w 0xb0410782ce800b 0x64051809a80ef 0x6600c802480f3 0x24111801b0221)) (q (w 0x46402680350032 0x1840e382a100f2 0xa5c00f821c8033 0x35403080690396) (w 0x45407380fd0032 0x9ba00cc00900f2 0x9ac00c801b802e 0x2404340198012))) (q (q (w 0x8640bf40098032 0x140fa40198012 0xdbc03d400583fe 0x13a00fc01703fa) (w 0x72c00e8297008e 0x71c15080c7002e 0x8f40028061003e 0x13401a80910392)) (q (w 0x42c13640058032 0x14042833b00c2 0x13401a808b002e 0xa7a002c0190122) (w 0xa8c037820b0306 0x1400cc00902f2 0x760ea8012800b 0x6200fc0f10235)))) (q (q (q (w 0x2fa002c005031a 0x45405180bd076a 0x72403a805b03fa 0x1408e802d01f6) (w 0xa82012c3710033 0xdcc0e3805501b2 0x1d402d802501ce 0x6405b818502e2)) (q (w 0x14004811d005a 0xa5c0ff83e68013 0x1a40e382a1018e 0x2b40f081cb0026) (w 0x16c00b80050012 0x1400480ad00ee 0x1407c81c9002e 0x260a280f8800b))) (q (q (w 0x2408e814500e1 0x18a009c06f0013 0x2c40098009002e 0x4c0e4800504ba) (w 0x960e581b28033 0xd402580c50061 0x7fc002825d0232 0x2400c808503c2)) (q (w 0x5c0128116805b 0x29c12a81e10026 0x1412e802d0012 0x2404340198032) (w 0x6040f381ae8013 0x2c4186833301ee 0x4c002825d0012 0x2609f80058032))))) (q (q (q (q (w 0x80a009c0050389 0x3c14a4019800a 0x141ee8202804b 0xc600281de805b) (w 0xc8a023c00502b5 0x6d4081404b836a 0x160028260809f 0x2202ac1b503b1)) (q (w 0x67412e405b8256 0x18e0cf800880c3 0xa8c139815702e9 0x51414c8259052e) (w 0x13e027821d0312 0x1a614c803b04a1 0x1a2037c4030531 0xefc12e40718292))) (q (q (w 0x1de0a3802880eb 0x2203cc03f0475 0x7a4152407b80aa 0x3c093829480ff) (w 0x99c031408584ba 0x26133800880c7 0x16a043c13b02fd 0x6fc132405b84ce)) (q (w 0xbe133802e811b 0x372019c2670065 0x99c06f408f84ce 0x26e13381508123) (w 0xd22051c267029d 0x99c01040a584ce 0x29e13381e28043 0x2203dc26700f5)))) (q (q (q (w 0xa7a056c26303de 0x61a05bc295032a 0x24205dc16b0392 0x16606380590046) (w 0x28404f81a702f5 0x9cc02c80bb02d6 0x5202cc28104de 0x39c074823d06ae)) (q (w 0x6f40be80158546 0xbf40d282a50242 0x27e0bd82a302da 0x4d2050c0b70011) (w 0x2840088121028a 0x144035817b031e 0x1460e481cd02ee 0xcd414c806f00cd))) (q (q (w 0x5401840118022 0x4a415281bd0022 0x27c0408155009e 0x7240b682a300a2) (w 0x16404c809702d6 0x1f4041401181ae 0x440ea8296802b 0x75c1374011802a)) (q (w 0xa7a008c2730022 0x84c14b4015855e 0x42027c1d50063 0x66c00a401d803a) (w 0xd2c11e40158322 0x13c01a803700da 0x9bc013814b04a2 0x46008801d03ae)))))) (q (q (q (q (q (w 0x9bc04980030109 0x974008829b00e6 0xd84017401d802e 0xa54093801d012e) (w 0x1460018126809f 0xa6a027c295009e 0x46008804f00c6 0x440f581490051)) (q (w 0x44082802a8053 0x4600e80290712 0x1ea00ec06d0095 0xf411240298202) (w 0xf60f6823d0057 0xa408b837f0501 0x15c12c8011032e 0x2e412e80bd053e))) (q (q (w 0xf401a8361016a 0xa401b82508053 0xa611e802b047a 0x424111834b0039) (w 0xd401c82310466 0x5140e58251002e 0x7612c8029028e 0x4cc0ea83c300b5)) (q (w 0x50c12c807f02c2 0xd4014801d028a 0x10c0228228803b 0x1bc00e80690052) (w 0x64c13b401d803a 0x8c137402984f6 0x594000821a8057 0xde00180328003)))) (q (q (q (w 0xe60118259052d 0x15a018c2590061 0x124076830506ce 0xa5c109801a807b) (w 0x1f4056404583aa 0x46c057806e8093 0x324201404b806a 0x1dc02480450532)) (q (w 0x10c07680568093 0xb2021c035060a 0x154051402d8092 0xa0c146828707c2) (w 0xb60248045005a 0x10403c803d0445 0x2dc0228019050e 0x1dc016825d0092))) (q (q (w 0x1f4030829c805b 0x3c4025403d8032 0x5c1378023007a 0xa04022801d052e) (w 0x974058801e807b 0xd400c82af0346 0xa5c00b826f0046 0xf40168045003a)) (q (w 0x2200fc2730502 0xb600f82cd07c6 0xa5a01ec0c7010d 0x14c12c8005800a) (w 0x7c014803d043a 0x2401680ab002e 0x1413e4029803e 0x394018827504b2))))) (q (q (q (q (w 0x1600b802903e2 0x4aa00cc2eb0031 0x4c014c4030192 0xa400440198032) (w 0x3aa014c005003e 0x8540b3806502de 0x8406182110002 0xaa41d58091011e)) (q (w 0x3410b8017011a 0x49c01182650016 0x97417582650006 0x5e401f80190052) (w 0xa5c011801f005a 0x5c002826f003a 0x405580088003 0x10c02f4001803e))) (q (q (w 0x94a005c1ed0332 0x3c093805d0292 0x8c01d80330006 0x5c137801d052e) (w 0x14000800b04ba 0xc09382a68003 0x2c12e80010066 0x7414b826f0046)) (q (w 0x272000c017000a 0x31c01780030276 0x6c01880010162 0x4c0d0829a800b) (w 0x1600f800504ba 0x482005c0350759 0x2420183d70262 0x4002800b04ba)))) (q (q (q (w 0xaa002c299003e 0x22412c8297002e 0xca005c00503e2 0xeb4000400d80ba) (w 0x32000c00b006a 0x7414b802300e2 0x97400b800b04de 0x49a000c0050002)) (q (w 0x9bc0118001006e 0x5c005801d052e 0x440bf40018502 0x603b8000800b) (w 0x972005c0b304b9 0x22c054400d8712 0x4e00e8296801f 0x8fa00ac0150539))) (q (q (w 0x3e08f800f025e 0x200bc0270001 0xd404a4001801a 0x660268074801b) (w 0x6c11a8013014d 0x26a009c295004a 0x52413780690072 0x40f981ef03a6)) (q (w 0x1a402340018532 0x2200dc299002e 0x7600980b70002 0x89200fc14503e5) (w 0x51c12880a50032 0x6614a8013003a 0xc003800b0449 0xe0088019052a))))))))) (q (q (w 0x1e00b8069005d 0x4c001800d005d 0x3c00340038032 0x1e00180510006) (w 0xe09481210005 0x14003801f0001 0xe001801a8003 0x2400180050029)) (w 0x2 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2577934 : (runProg 5 (evenMask 217) (s2577934,get4 s2577934 0) p2577934).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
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
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h79 h94 h95 h96 h97 h109 h111 h123 h125 h128 h184
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := posOk (f:=f) (i:=97) ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mpr h97)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u97 (R u65 Z27 65) 97)
  have u69 := (R u97 (R u65 Z30 65) 97)
  have u73 := (R u97 (R u65 Z32 65) 97)
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u33 := (R u97 Z1659 97)
  have u98 := Z1713
  have u100 := (R u98 (R u97 Z1730 97) 98)
  have u102 := (R u98 (R u97 Z1731 97) 98)
  have u106 := (R u98 (R u97 Z1732 97) 98)
  have u59 := (R u123 Z3018 123)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u206 := (R u184 Z3826 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u188 := (R Z3862 u212 212)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R u97 Z3990 97)
  have u81 := (R u97 Z3992 97)
  have u50 := (R u97 Z4089 97)
  have u114 := (R u97 Z4090 97)
  have u99 := (R u98 (R u97 (R u65 Z1689 65) 97) 98)
  have u101 := (R u98 (R u97 (R u65 Z1692 65) 97) 98)
  have u105 := (R u98 (R u97 (R u65 Z1694 65) 97) 98)
  have u113 := (R u98 (R u97 (R u65 Z1695 65) 97) 98)
  have u110 := (R (R (R u109 (R (R Z2323 u101 101) u105 105) 109) u111 111) u125 125)
  have u77 := (R (R (R u109 (R (R Z2328 u101 101) u105 105) 109) u111 111) u125 125)
  have u46 := (R u110 Z2329 110)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u176 := (R Z3761 u212 212)
  have u179 := (R Z3784 u205 205)
  have u13 := (R u77 Z618 77)
  have good : Claims4 f s2577934 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u63 Z3239 63),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R (R Z1074 u69 69) u81 81),(R u97 Z4052 97),(R (R Z1074 u69 69) u81 81),(R (R Z1074 u69 69) u81 81)⟩,Z1447,Z2755⟩,⟨⟨Z528,Z3901,Z528,Z528⟩,⟨(R (R Z1181 u95 95) u119 119),(R u97 Z4098 97),(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,(R (R (R (R Z2005 u99 99) u101 101) u111 111) u119 119),(R u63 Z2824 63)⟩,⟨⟨(R u15 Z786 15),Z3931,(R u15 Z786 15),(R u15 Z786 15)⟩,⟨Z1235,Z4135,Z1235,Z1235⟩,Z2242,Z2998⟩,⟨⟨(R (R Z964 u67 67) u81 81),Z4028,(R (R Z964 u67 67) u81 81),(R (R Z964 u67 67) u81 81)⟩,⟨(R u123 Z1371 123),Z4164,(R u123 Z1371 123),(R u123 Z1371 123)⟩,(R (R Z2486 u111 111) u128 128),(R (R Z3094 u59 59) u188 188)⟩⟩,⟨⟨⟨Z310,(R u63 Z3267 63),Z310,Z310⟩,⟨(R u82 Z1115 82),Z4059,(R u82 Z1115 82),(R u82 Z1115 82)⟩,Z1510,Z2794⟩,⟨⟨(R (R u77 (R (R Z665 u69 69) u73 73) 77) u79 79),Z3907,(R (R u77 (R (R Z665 u69 69) u73 73) 77) u79 79),(R (R u77 (R (R Z665 u69 69) u73 73) 77) u79 79)⟩,⟨Z1211,Z4108,Z1211,Z1211⟩,Z2011,Z2901⟩,⟨⟨(R u96 Z820 96),Z3937,(R u96 Z820 96),(R u96 Z820 96)⟩,⟨Z1262,Z4139,Z1262,Z1262⟩,(R u110 (R u109 Z2365 109) 110),(R u127 (R u123 Z3049 123) 127)⟩,⟨⟨(R u82 Z997 82),Z4032,(R u82 Z997 82),(R u82 Z997 82)⟩,Z1404,(R (R Z2620 u59 59) u179 179),(R u63 Z3125 63)⟩⟩,⟨⟨⟨Z336,Z3325,Z336,Z336⟩,⟨(R Z1154 u151 151),Z4063,(R Z1154 u151 151),(R Z1154 u151 151)⟩,(R u63 (R u15 Z1573 15) 63),(R u63 Z2808 63)⟩,⟨⟨(R (R u15 Z749 15) u143 143),Z3916,(R (R u15 Z749 15) u143 143),(R (R u15 Z749 15) u143 143)⟩,⟨(R u96 Z1217 96),Z4113,(R u96 Z1217 96),(R u96 Z1217 96)⟩,Z2047,(R (R Z2909 u119 119) u128 128)⟩,⟨⟨(R u82 Z906 82),(R u97 Z3948 97),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨(R u82 Z1316 82),Z4155,(R u82 Z1316 82),(R u82 Z1316 82)⟩,(R u63 (R u15 Z2392 15) 63),(R u127 (R u123 Z3056 123) 127)⟩,⟨⟨(R u82 Z1011 82),Z4038,(R u82 Z1011 82),(R u82 Z1011 82)⟩,(R u96 Z1426 96),Z2678,(R u63 Z3137 63)⟩⟩,⟨⟨⟨Z512,Z3756,Z512,Z512⟩,⟨Z1167,(R u97 Z4086 97),Z1167,Z1167⟩,(R (R u96 (R (R Z1656 u94 94) u95 95) 96) u128 128),(R u63 Z2817 63)⟩,⟨⟨(R u15 Z779 15),Z3923,(R u15 Z779 15),(R u15 Z779 15)⟩,⟨(R u96 Z1225 96),Z4120,(R u96 Z1225 96),(R u96 Z1225 96)⟩,Z2223,(R (R (R Z2963 u105 105) u113 113) u125 125)⟩,⟨⟨Z917,Z3956,Z917,Z917⟩,⟨(R (R Z1363 u59 59) u155 155),Z4159,(R (R Z1363 u59 59) u155 155),(R (R Z1363 u59 59) u155 155)⟩,(R (R Z2458 u46 46) u176 176),(R u127 (R u123 Z3063 123) 127)⟩,⟨⟨Z1058,Z4045,Z1058,Z1058⟩,(R u96 Z1437 96),Z2700,(R (R (R Z3225 u94 94) u125 125) u128 128)⟩⟩⟩,⟨⟨⟨⟨Z300,(R (R u63 (R Z3247 u59 59) 63) u191 191),Z300,Z300⟩,⟨(R (R Z1075 u69 69) u81 81),Z4053,(R (R Z1075 u69 69) u81 81),(R (R Z1075 u69 69) u81 81)⟩,(R (R Z1473 u13 13) u157 157),Z2781⟩,⟨⟨(R u15 Z531 15),Z3902,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1182,(R u97 Z4100 97),Z1182,Z1182⟩,(R (R (R Z2008 u101 101) u111 111) u119 119),(R u63 Z2826 63)⟩,⟨⟨(R u96 Z815 96),Z3934,(R u96 Z815 96),(R u96 Z815 96)⟩,⟨Z1236,Z4136,Z1236,Z1236⟩,Z2256,Z3004⟩,⟨⟨(R (R Z967 u67 67) u81 81),Z4029,(R (R Z967 u67 67) u81 81),(R (R Z967 u67 67) u81 81)⟩,⟨(R u123 Z1376 123),Z4165,(R u123 Z1376 123),(R u123 Z1376 123)⟩,Z2499,(R (R Z3096 u59 59) u188 188)⟩⟩,⟨⟨⟨(R u15 Z314 15),(R u63 Z3269 63),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1129,Z4060,Z1129,Z1129⟩,(R u63 (R u15 Z1569 15) 63),(R (R Z2802 u102 102) u114 114)⟩,⟨⟨(R u110 (R u77 Z701 77) 110),Z3909,(R u110 (R u77 Z701 77) 110),(R u110 (R u77 Z701 77) 110)⟩,⟨Z1212,Z4109,Z1212,Z1212⟩,Z2031,Z2904⟩,⟨⟨(R u96 Z822 96),Z3938,(R u96 Z822 96),(R u96 Z822 96)⟩,⟨Z1268,Z4140,Z1268,Z1268⟩,(R u110 (R (R Z2381 u102 102) u106 106) 110),(R u127 (R u123 Z3050 123) 127)⟩,⟨⟨(R u82 Z1000 82),Z4033,(R u82 Z1000 82),(R u82 Z1000 82)⟩,(R Z1420 u32 32),(R (R (R Z2643 u99 99) u113 113) u119 119),(R u63 Z3126 63)⟩⟩,⟨⟨⟨(R (R (R Z347 u67 67) u69 69) u79 79),Z3327,(R (R (R Z347 u67 67) u69 69) u79 79),(R (R (R Z347 u67 67) u69 69) u79 79)⟩,⟨(R Z1155 u151 151),Z4064,(R Z1155 u151 151),(R Z1155 u151 151)⟩,(R u96 Z1649 96),(R u63 Z2811 63)⟩,⟨⟨(R (R u15 (R Z750 u13 13) 15) u143 143),Z3917,(R (R u15 (R Z750 u13 13) 15) u143 143),(R (R u15 (R Z750 u13 13) 15) u143 143)⟩,⟨Z1218,Z4115,Z1218,Z1218⟩,Z2057,(R (R Z2910 u119 119) u128 128)⟩,⟨⟨(R u82 Z907 82),Z3949,(R u82 Z907 82),(R u82 Z907 82)⟩,⟨(R u82 Z1323 82),Z4156,(R u82 Z1323 82),(R u82 Z1323 82)⟩,(R u63 (R u15 Z2401 15) 63),(R u127 (R u123 Z3057 123) 127)⟩,⟨⟨Z1023,Z4039,Z1023,Z1023⟩,(R u96 Z1427 96),Z2691,(R u63 Z3139 63)⟩⟩,⟨⟨⟨(R u15 Z518 15),Z3774,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R (R Z1177 u95 95) u119 119),(R u97 Z4092 97),(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,(R (R u96 (R Z1657 u95 95) 96) u128 128),(R u63 Z2820 63)⟩,⟨⟨(R u15 Z781 15),Z3924,(R u15 Z781 15),(R u15 Z781 15)⟩,⟨(R u96 Z1226 96),Z4121,(R u96 Z1226 96),(R u96 Z1226 96)⟩,Z2229,Z2965⟩,⟨⟨Z935,Z4017,Z935,Z935⟩,⟨(R (R Z1364 u59 59) u155 155),Z4160,(R (R Z1364 u59 59) u155 155),(R (R Z1364 u59 59) u155 155)⟩,(R (R Z2459 u46 46) u176 176),(R u123 Z3068 123)⟩,⟨⟨Z1064,Z4046,Z1064,Z1064⟩,(R u96 Z1438 96),(R (R (R (R Z2747 u101 101) u113 113) u119 119) u125 125),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨⟨(R u15 Z308 15),(R u63 Z3265 63),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u82 Z1103 82),Z4054,(R u82 Z1103 82),(R u82 Z1103 82)⟩,(R u77 Z1490 77),Z2783⟩,⟨⟨(R (R (R Z560 u67 67) u73 73) u79 79),(R u97 Z3905 97),(R (R (R Z560 u67 67) u73 73) u79 79),(R (R (R Z560 u67 67) u73 73) u79 79)⟩,⟨Z1192,(R u97 Z4102 97),Z1192,Z1192⟩,(R (R (R Z2009 u99 99) u111 111) u119 119),Z2897⟩,⟨⟨(R u96 Z817 96),Z3935,(R u96 Z817 96),(R u96 Z817 96)⟩,⟨Z1247,Z4137,Z1247,Z1247⟩,(R u110 (R u109 Z2358 109) 110),(R (R Z3015 u106 106) u114 114)⟩,⟨⟨(R u18 Z972 18),Z4030,(R u18 Z972 18),(R u18 Z972 18)⟩,⟨(R Z1388 u95 95),Z4166,(R Z1388 u95 95),(R Z1388 u95 95)⟩,(R (R (R Z2513 u17 17) u33 33) u50 50),(R u123 Z3101 123)⟩⟩,⟨⟨⟨(R u15 Z317 15),(R u63 Z3270 63),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R Z1151 u151 151),Z4061,(R Z1151 u151 151),(R Z1151 u151 151)⟩,(R u63 Z1571 63),(R (R Z2804 u102 102) u114 114)⟩,⟨⟨(R (R u15 (R Z747 u13 13) 15) u143 143),Z3914,(R (R u15 (R Z747 u13 13) 15) u143 143),(R (R u15 (R Z747 u13 13) 15) u143 143)⟩,⟨(R u96 Z1213 96),Z4110,(R u96 Z1213 96),(R u96 Z1213 96)⟩,Z2045,(R (R Z2906 u119 119) u128 128)⟩,⟨⟨(R u96 Z823 96),Z3939,(R u96 Z823 96),(R u96 Z823 96)⟩,⟨(R Z1283 u81 81),Z4153,(R Z1283 u81 81),(R Z1283 u81 81)⟩,(R u63 Z2388 63),(R u127 (R u123 Z3051 123) 127)⟩,⟨⟨(R u82 Z1007 82),Z4034,(R u82 Z1007 82),(R u82 Z1007 82)⟩,(R u96 Z1421 96),Z2647,(R u63 Z3128 63)⟩⟩,⟨⟨⟨(R (R (R Z348 u67 67) u69 69) u79 79),Z3586,(R (R (R Z348 u67 67) u69 69) u79 79),(R (R (R Z348 u67 67) u69 69) u79 79)⟩,⟨Z1156,(R u97 Z4080 97),Z1156,Z1156⟩,(R (R u96 (R (R Z1654 u94 94) u95 95) 96) u128 128),(R u63 Z2814 63)⟩,⟨⟨Z777,Z3918,Z777,Z777⟩,⟨(R u96 Z1222 96),Z4118,(R u96 Z1222 96),(R u96 Z1222 96)⟩,(R (R Z2063 u100 100) u102 102),Z2912⟩,⟨⟨(R u82 Z910 82),Z3952,(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R u82 Z1329 82),Z4157,(R u82 Z1329 82),(R u82 Z1329 82)⟩,(R u63 (R u15 Z2402 15) 63),(R u127 (R u123 Z3061 123) 127)⟩,⟨⟨Z1038,Z4041,Z1038,Z1038⟩,(R u96 Z1432 96),(R (R Z2697 u100 100) u114 114),(R (R Z3198 u46 46) u190 190)⟩⟩,⟨⟨⟨(R u15 Z519 15),Z3895,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R (R Z1179 u95 95) u119 119),(R u97 Z4094 97),(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,Z1763,(R u63 Z2821 63)⟩,⟨⟨(R u15 Z782 15),(R u97 Z3927 97),(R u15 Z782 15),(R u15 Z782 15)⟩,⟨(R u96 Z1228 96),Z4122,(R u96 Z1228 96),(R u96 Z1228 96)⟩,Z2230,Z2966⟩,⟨⟨Z948,(R u97 Z4021 97),Z948,Z948⟩,⟨(R (R Z1366 u59 59) u155 155),Z4161,(R (R Z1366 u59 59) u155 155),(R (R Z1366 u59 59) u155 155)⟩,(R Z2460 u176 176),(R (R Z3092 u59 59) u188 188)⟩,⟨⟨(R (R Z1070 u69 69) u81 81),Z4048,(R (R Z1070 u69 69) u81 81),(R (R Z1070 u69 69) u81 81)⟩,(R u96 Z1439 96),(R (R (R Z2748 u113 113) u119 119) u125 125),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨⟨(R u15 Z309 15),(R u63 Z3266 63),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u82 Z1109 82),Z4056,(R u82 Z1109 82),(R u82 Z1109 82)⟩,(R (R (R Z1495 u94 94) u95 95) u125 125),Z2788⟩,⟨⟨(R u109 (R u77 Z654 77) 109),Z3906,(R u109 (R u77 Z654 77) 109),(R u109 (R u77 Z654 77) 109)⟩,⟨(R u96 Z1210 96),Z4105,(R u96 Z1210 96),(R u96 Z1210 96)⟩,(R (R (R (R Z2010 u99 99) u101 101) u111 111) u119 119),Z2898⟩,⟨⟨(R u96 Z819 96),Z3936,(R u96 Z819 96),(R u96 Z819 96)⟩,⟨Z1248,Z4138,Z1248,Z1248⟩,(R u110 (R u109 Z2359 109) 110),(R u127 (R u123 Z3045 123) 127)⟩,⟨⟨(R u18 Z985 18),Z4031,(R u18 Z985 18),(R u18 Z985 18)⟩,⟨Z1394,Z4167,Z1394,Z1394⟩,(R (R Z2616 u59 59) u179 179),(R u123 Z3106 123)⟩⟩,⟨⟨⟨(R u15 Z320 15),(R u63 Z3272 63),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1153 u151 151),Z4062,(R Z1153 u151 151),(R Z1153 u151 151)⟩,(R u63 (R u15 Z1572 15) 63),(R (R Z2805 u102 102) u114 114)⟩,⟨⟨(R (R u15 (R Z748 u13 13) 15) u143 143),Z3915,(R (R u15 (R Z748 u13 13) 15) u143 143),(R (R u15 (R Z748 u13 13) 15) u143 143)⟩,⟨(R u96 Z1216 96),Z4112,(R u96 Z1216 96),(R u96 Z1216 96)⟩,Z2046,(R (R Z2907 u119 119) u128 128)⟩,⟨⟨(R Z825 u79 79),Z3945,(R Z825 u79 79),(R Z825 u79 79)⟩,⟨(R (R Z1285 u73 73) u81 81),Z4154,(R (R Z1285 u73 73) u81 81),(R (R Z1285 u73 73) u81 81)⟩,(R u63 Z2390 63),(R u127 (R u123 Z3055 123) 127)⟩,⟨⟨(R u82 Z1009 82),(R u97 Z4037 97),(R u82 Z1009 82),(R u82 Z1009 82)⟩,(R u96 Z1425 96),Z2652,(R u63 Z3135 63)⟩⟩,⟨⟨⟨Z388,Z3613,Z388,Z388⟩,⟨Z1158,(R u97 Z4082 97),Z1158,Z1158⟩,(R (R u96 (R (R Z1655 u94 94) u95 95) 96) u128 128),(R u63 Z2815 63)⟩,⟨⟨(R u15 Z778 15),Z3922,(R u15 Z778 15),(R u15 Z778 15)⟩,⟨(R u96 Z1223 96),Z4119,(R u96 Z1223 96),(R u96 Z1223 96)⟩,(R (R (R Z2218 u99 99) u105 105) u111 111),(R u123 Z2942 123)⟩,⟨⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z3955,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1341,Z4158,Z1341,Z1341⟩,(R (R Z2456 u46 46) u176 176),(R u127 (R u123 Z3062 123) 127)⟩,⟨⟨Z1051,Z4044,Z1051,Z1051⟩,(R u96 Z1433 96),(R (R Z2699 u100 100) u114 114),(R (R Z3200 u46 46) u190 190)⟩⟩,⟨⟨⟨Z522,Z3896,Z522,Z522⟩,⟨(R (R Z1180 u95 95) u119 119),(R u97 Z4096 97),(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,Z1958,(R u63 Z2823 63)⟩,⟨⟨(R u15 Z784 15),Z3929,(R u15 Z784 15),(R u15 Z784 15)⟩,⟨Z1231,Z4123,Z1231,Z1231⟩,Z2233,Z2992⟩,⟨⟨Z961,Z4023,Z961,Z961⟩,⟨(R (R Z1367 u59 59) u155 155),Z4163,(R (R Z1367 u59 59) u155 155),(R (R Z1367 u59 59) u155 155)⟩,(R u110 Z2476 110),(R (R Z3093 u59 59) u188 188)⟩,⟨⟨(R (R Z1072 u69 69) u81 81),Z4049,(R (R Z1072 u69 69) u81 81),(R (R Z1072 u69 69) u81 81)⟩,Z1444,(R (R (R (R Z2752 u101 101) u113 113) u119 119) u125 125),(R u63 Z3236 63)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2577934 ok2577934)
