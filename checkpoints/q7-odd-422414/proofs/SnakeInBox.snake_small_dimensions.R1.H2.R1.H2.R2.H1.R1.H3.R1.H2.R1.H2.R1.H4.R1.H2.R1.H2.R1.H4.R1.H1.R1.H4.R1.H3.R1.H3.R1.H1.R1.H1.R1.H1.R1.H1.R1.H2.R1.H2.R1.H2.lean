import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2242575 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 119857371365406) (lf 548875) (lf 548875)) (lf 1908905) (lf 120410953392339) (lf 136905574121688)) (node (node (lf 113809185431687) (lf 128655343566906) (lf 113809185431687) (lf 113809185431687)) (lf 102816619585683) (lf 990912328639266970) (lf 3227941)) (node (lf 118209782210711) (lf 12685107373) (lf 1908841) (lf 3408225)) (node (lf 4228112411) (lf 50033081278475) (lf 62129856946257) (lf 83572547584016))) (node (node (node (lf 11208302727) (lf 1753123) (lf 11208302727) (lf 11208302727)) (lf 129204361715851) (lf 14295916693) (lf 1135040162709586106)) (node (node (lf 9731956877) (lf 119860592590926) (lf 9731956877) (lf 9731956877)) (lf 65424633258023) (lf 139103053652125) (lf 3162419)) (node (lf 972861642219094152) (lf 1540280) (lf 136905372803241) (lf 3342697)) (node (lf 6509813777) (lf 14027432139) (lf 65428660183123) (lf 131951059927056))) (node (node (node (lf 1812062219) (lf 11677491246) (lf 1812062219) (lf 1812062219)) (lf 25841409253391) (lf 118211594469526) (lf 1056831)) (node (node (lf 14161207443) (lf 16913186940) (lf 14161207443) (lf 14161207443)) (lf 66524279021593) (lf 1859683) (lf 3547567)) (node (lf 87421711769739) (lf 12027628456416746422278) (lf 1941613) (lf 3539313)) (node (lf 1384611) (lf 114912858300615) (lf 66528306159701) (lf 10201374744))) (node (node (node (lf 112709673787531) (lf 119858981978166) (lf 112709673787531) (lf 112709673787531)) (lf 1974445) (lf 1117012018962530504) (lf 3195139)) (node (node (lf 30238650327047) (lf 15435874405) (lf 30238650327047) (lf 30238650327047)) (lf 11584834534455804051498) (lf 57731273482279) (lf 3457359)) (node (lf 8043618172539877081226) (lf 7047159881) (lf 1135039063399415980) (lf 3187075)) (node (lf 127005875364007) (lf 62128917192721) (lf 8121147447) (lf 10469769244)))) (node (node (node (node (lf 1335431) (lf 128653464518686) (lf 1335431) (lf 1335431)) (lf 32438747504683) (lf 120410953375891) (lf 136904768684216)) (node (node (lf 96217938911371) (lf 138550948364346) (lf 96217938911371) (lf 96217938911371)) (lf 1089973376620322978) (lf 68725987057755) (lf 3162407)) (node (lf 7896026205551422750854) (lf 12684992669) (lf 66527500755017) (lf 3514795)) (node (lf 87421577519247) (lf 120410416455883) (lf 13577380161132323242088) (lf 10939924496))) (node (node (node (lf 13355835527) (lf 786467) (lf 13355835527) (lf 13355835527)) (lf 1417261) (lf 16443482325) (lf 14020102025498824900700)) (node (node (lf 936828446616682632) (lf 131955220676686) (lf 936828446616682632) (lf 936828446616682632)) (lf 93696104730988573316399126) (lf 1135028616763637916) (lf 3424567)) (node (lf 1269787) (lf 811075) (lf 1925227) (lf 3457387)) (node (lf 6509764625) (lf 15906513101) (lf 13651122103080490516530) (lf 85772107743256))) (node (node (node (lf 5033517067) (lf 11677728814) (lf 5033517067) (lf 5033517067)) (lf 91277957943849737030778894) (lf 66526426865689) (lf 909407)) (node (node (lf 7748434236364146507923) (lf 128657491050586) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 16711622839) (lf 106994141370980030466244642) (lf 3260741)) (node (lf 120407060603027) (lf 127008023109831) (lf 68726792478797) (lf 3506547)) (node (lf 1368103) (lf 936862535504150670) (lf 68727597867093) (lf 133051108442136))) (node (node (node (lf 918828891648401546) (lf 128655075131446) (lf 918828891648401546) (lf 918828891648401546)) (lf 16174620817) (lf 50033349713947) (lf 3326211)) (node (node (lf 118207768879251) (lf 136354877866086) (lf 118207768879251) (lf 118207768879251)) (lf 103916399648923) (lf 108203214782563847118798918) (lf 3277139)) (node (lf 121508719730843) (lf 15638012103) (lf 7584211051) (lf 3416479)) (node (lf 8486322021408760414342) (lf 114912858284177) (lf 2039929) (lf 131951865233436)))) (node (node (node (node (lf 89070240874630) (lf 138549069316126) (lf 89070240874630) (lf 89070240874630)) (lf 58827831894059) (lf 1089990970954113170) (lf 2072795)) (node (node (lf 113810124955783) (lf 786499) (lf 113810124955783) (lf 113810124955783)) (lf 4094074931) (lf 68725987057741) (lf 3309867)) (node (lf 84122774184073) (lf 1135011022429847708) (lf 62129453998121) (lf 3342691)) (node (lf 10671571086) (lf 129207314800843) (lf 16175177937) (lf 9664225296))) (node (node (node (lf 40133852209159) (lf 15436374118) (lf 40133852209159) (lf 40133852209159)) (lf 1417387) (lf 119311441748167) (lf 16980549869)) (node (node (lf 5570256915) (lf 14631485530) (lf 5570256915) (lf 5570256915)) (lf 101167352135846) (lf 6376087631) (lf 3359035)) (node (lf 50031738724379) (lf 1679561) (lf 13355938164705535475754) (lf 3342701)) (node (lf 417827) (lf 8707854109071898132620) (lf 134706483585203) (lf 95667712540696))) (node (node (node (lf 10403045515) (lf 131953073193006) (lf 10403045515) (lf 10403045515)) (lf 96218677297294) (lf 66526426767385) (lf 8658067577)) (node (node (lf 85772108734610) (lf 138553095848026) (lf 85772108734610) (lf 85772108734610)) (lf 16711622825) (lf 133056612294818) (lf 3211591)) (node (lf 120407194820755) (lf 963883583378350214) (lf 110016382146554406048989228) (lf 3252619)) (node (lf 30239724199943) (lf 1712209) (lf 139104933028083) (lf 10469269532))) (node (node (node (lf 43433863553039) (lf 138550679928886) (lf 43433863553039) (lf 43433863553039)) (lf 32439284441139) (lf 12765570287405265141786) (lf 3514795)) (node (node (lf 100615582834823) (lf 138554169589866) (lf 100615582834823) (lf 100615582834823)) (lf 12550758555) (lf 128108608643271) (lf 3359067)) (node (lf 990878240020267148) (lf 15638143177) (lf 7449960551) (lf 3539325)) (node (lf 7046766631) (lf 1080978823360118928) (lf 66528306077753) (lf 10603487262)))) (node (node (node (node (lf 4764852231) (lf 12215148598) (lf 4764852231) (lf 4764852231)) (lf 90068884478223274941366282) (lf 7852466261) (lf 1990843)) (node (node (lf 7600842263877932630150) (lf 16107044931) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 7852236853) (lf 139103053766861) (lf 3440943)) (node (lf 119307280507017) (lf 4228309039) (lf 132506789404873) (lf 3457383)) (node (lf 2080612369) (lf 1053962173398212746) (lf 65428794531939) (lf 9664462864))) (node (node (node (lf 110511187435657) (lf 16644333688) (lf 110511187435657) (lf 110511187435657)) (lf 1941677) (lf 118761685926086) (lf 1139544861982818492)) (node (node (lf 12013707411) (lf 15705227370) (lf 12013707411) (lf 12013707411)) (lf 1515577) (lf 6510321753) (lf 3506491)) (node (lf 50031738740763) (lf 1630279) (lf 15906726059) (lf 3441009)) (node (lf 1466531) (lf 100948774286038799349235726) (lf 133605898215603) (lf 113259898847256))) (node (node (node (lf 13624369291) (lf 102266795671606) (lf 13624369291) (lf 13624369291)) (lf 1433745) (lf 136903762043081) (lf 8658034785)) (node (node (lf 30238247673875) (lf 16107044960) (lf 30238247673875) (lf 30238247673875)) (lf 33539064487979) (lf 958565) (lf 3244363)) (node (lf 120409073868947) (lf 5436416071) (lf 132507057873069) (lf 3449251)) (node (lf 100617059377319) (lf 53331750412305) (lf 138554908754132) (lf 102265050841116))) (node (node (node (lf 81605370651179753903570950) (lf 119859250413626) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 63225878470707) (lf 14698569931) (lf 3162391)) (node (node (lf 118208171532435) (lf 136355683172466) (lf 118208171532435) (lf 118208171532435)) (lf 33539064438813) (lf 127558852821158) (lf 3490139)) (node (lf 990895282651824268) (lf 1663051) (lf 7449927727) (lf 3441023)) (node (lf 11342766217) (lf 63228026200147) (lf 113643749955258445145505848) (lf 102265185058846))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 10603986974) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 15637881001) (lf 133605092925651) (lf 136905574121656)) (node (node (lf 96217938927759) (lf 131953878499386) (lf 96217938927759) (lf 96217938927759)) (lf 133603213631667) (lf 1810525) (lf 3260709)) (node (lf 118209782145159) (lf 12685107357) (lf 66528037642343) (lf 3440993)) (node (lf 2080563215) (lf 99739700883462732043010058) (lf 62129856913489) (lf 85771570872336))) (node (node (node (lf 13355786375) (lf 1753251) (lf 13355786375) (lf 13355786375)) (lf 8633913991695816810658) (lf 14832836821) (lf 2072701)) (node (node (lf 9731956873) (lf 13825212494) (lf 9731956873) (lf 9731956873)) (lf 93696104730989123407855654) (lf 1135028616763703500) (lf 3424565)) (node (lf 972878684850667668) (lf 581699) (lf 1080992019110232232) (lf 3359083)) (node (lf 1946361873) (lf 14832738507) (lf 65428660052019) (lf 133050571571216))) (node (node (node (lf 2885804043) (lf 113261375242286) (lf 2885804043) (lf 2885804043)) (lf 11142328850567594852390) (lf 1777753) (lf 974959)) (node (node (lf 12013756563) (lf 14630518874) (lf 12013756563) (lf 12013756563)) (lf 11511308765289616048152) (lf 63229100089443) (lf 3178821)) (node (lf 102815008792731) (lf 12027736542807803314182) (lf 68727060930667) (lf 3359091)) (node (lf 1417379) (lf 114912858267791) (lf 66528306159669) (lf 126454038577176))) (node (node (node (lf 95118293049483) (lf 12214599734) (lf 95118293049483) (lf 95118293049483)) (lf 16174653585) (lf 1117012018962432152) (lf 3227907)) (node (node (lf 10256524826167014998022) (lf 128658296356966) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 11584834534455804051482) (lf 65427989127207) (lf 3490127)) (node (lf 1286173) (lf 99135754527527676485877768) (lf 1080994218401956012) (lf 3219847)) (node (lf 127005875298439) (lf 132505178595533) (lf 7986896999) (lf 10469810204)))) (node (node (node (node (lf 1204363) (lf 131951999451166) (lf 1204363) (lf 1204363)) (lf 58827026571307) (lf 133605092909203) (lf 1121530463204868280)) (node (node (lf 113810124955787) (lf 13825065027) (lf 113810124955787) (lf 113810124955787)) (lf 1089971177395601554) (lf 53332555816989) (lf 3326247)) (node (lf 1253401) (lf 16980091053) (lf 66527500754985) (lf 3539297)) (node (lf 87421510402190) (lf 129206509478091) (lf 13577380161132323242064) (lf 95667175669776))) (node (node (node (lf 11208417415) (lf 1335392) (lf 11208417415) (lf 11208417415)) (lf 4094009387) (lf 14832803989) (lf 14020102025498824900668)) (node (node (lf 1812127763) (lf 133054732320846) (lf 1812127763) (lf 1812127763)) (lf 101717107957911) (lf 6510338139) (lf 3473719)) (node (lf 32437673631771) (lf 630857) (lf 59930565173323) (lf 3539307)) (node (lf 1335331) (lf 15906611405) (lf 13651122102529593851954) (lf 86871619387416))) (node (node (node (lf 9597722763) (lf 11677769774) (lf 9597722763) (lf 9597722763)) (lf 11745452199) (lf 66526963769417) (lf 909375)) (node (node (lf 1220629) (lf 131956025983066) (lf 1220629) (lf 1220629)) (lf 136901614297257) (lf 133606435250403) (lf 3293509)) (node (lf 102814874558603) (lf 118211393151111) (lf 68726792478765) (lf 3539315)) (node (lf 30239724216359) (lf 114363102478478) (lf 68727597867061) (lf 136349643374616))) (node (node (node (lf 1171471) (lf 131953610063926) (lf 1171471) (lf 1171471)) (lf 1974417) (lf 12765570287955625001034) (lf 3350935)) (node (node (lf 87421443301511) (lf 138553901154406) (lf 87421443301511) (lf 87421443301511)) (lf 12685107379) (lf 108203214782563847118798886) (lf 3293523)) (node (lf 103914386137229) (lf 13490512009) (lf 7584211047) (lf 3441021)) (node (lf 8486322024707295297670) (lf 132505178595473) (lf 66528440393833) (lf 133051376877596)))) (node (node (node (node (lf 1105927) (lf 11677319203) (lf 1105927) (lf 1105927)) (lf 58827026554891) (lf 1744981) (lf 2072763)) (node (node (lf 113811198697607) (lf 827459) (lf 113811198697607) (lf 113811198697607)) (lf 7852171315) (lf 68725987057693) (lf 3326251)) (node (lf 101715094462613) (lf 4228341815) (lf 108807456308923179341512744) (lf 3359079)) (node (lf 10671538318) (lf 120410416439435) (lf 16175145169) (lf 113259361976336))) (node (node (node (lf 92919001325703) (lf 15704809578) (lf 92919001325703) (lf 92919001325703)) (lf 15906218155) (lf 119311441748119) (lf 16980484317)) (node (node (lf 5570453523) (lf 1753184) (lf 5570453523) (lf 5570453523)) (lf 101167352135830) (lf 6376087583) (lf 3391803)) (node (lf 32437673615379) (lf 1745097) (lf 13355938164705535279146) (lf 3285391)) (node (lf 811043) (lf 1695823) (lf 16309313747) (lf 100065759117336))) (node (node (node (lf 11476787339) (lf 133052584837166) (lf 11476787339) (lf 11476787339)) (lf 1433773) (lf 12691900403601361141784) (lf 8658067569)) (node (node (lf 116558434312338) (lf 827488) (lf 116558434312338) (lf 116558434312338)) (lf 16711622809) (lf 827491) (lf 3342663)) (node (lf 102815008776331) (lf 1035941177416278150) (lf 110016824868412175078228012) (lf 3375481)) (node (lf 56628540203047) (lf 53331750412365) (lf 136905641320661) (lf 10940022812))) (node (node (node (lf 25840603750411) (lf 12482797626) (lf 25840603750411) (lf 25840603750411)) (lf 63225610018867) (lf 14832853203) (lf 3547567)) (node (node (lf 118207768879239) (lf 133057014022256) (lf 118207768879239) (lf 118207768879239)) (lf 846779546229620890) (lf 128108608413863) (lf 3391835)) (node (lf 990895282651873428) (lf 14564270217) (lf 7449960527) (lf 3359103)) (node (lf 7046897705) (lf 1080978823360086160) (lf 113643749955258445950943320) (lf 10940039198)))) (node (node (node (node (lf 2617434119) (lf 12483584058) (lf 2617434119) (lf 2617434119)) (lf 96218878664843) (lf 14564368595) (lf 1925339)) (node (node (lf 7600842271574581174410) (lf 16643981379) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 93091568025198314593337364) (lf 121510733389981) (lf 3457327)) (node (lf 119309428007063) (lf 4228309023) (lf 136904835915945) (lf 3539303)) (node (lf 6509813789) (lf 1679437) (lf 65428794531923) (lf 9664503824))) (node (node (node (lf 900812294115631238) (lf 16912769148) (lf 900812294115631238) (lf 900812294115631238)) (lf 12684992653) (lf 972895731106496662) (lf 1056887)) (node (node (lf 14161191059) (lf 16107880560) (lf 14161191059) (lf 14161191059)) (lf 66524279136309) (lf 6510321745) (lf 3522875)) (node (lf 50031738707987) (lf 56630151028807) (lf 15772442827) (lf 3457393)) (node (lf 1859747) (lf 100949364644900102929465358) (lf 1099011914909499570) (lf 14362542104))) (node (node (node (lf 13624500363) (lf 12214362166) (lf 13624500363) (lf 13624500363)) (lf 1974447) (lf 119311441666201) (lf 8657969249)) (node (node (lf 30238650343447) (lf 16241279072) (lf 30238650343447) (lf 30238650343447)) (lf 33539064487963) (lf 1892455) (lf 3342667)) (node (lf 8043618172539944263826) (lf 5973286983) (lf 139104396091597) (lf 3473785)) (node (lf 127005338443943) (lf 62127843434513) (lf 138555110105300) (lf 113260167282716))) (node (node (node (lf 87420906365067) (lf 12483035194) (lf 87420906365067) (lf 87420906365067)) (lf 63225610002451) (lf 120410684874907) (lf 3490079)) (node (node (lf 118209782145171) (lf 138554706460786) (lf 118209782145171) (lf 118209782145171)) (lf 68723570860077) (lf 1044962122311188646) (lf 3539291)) (node (lf 1302559) (lf 50033081294923) (lf 7449731119) (lf 3473791)) (node (lf 15637749927) (lf 63228026183699) (lf 136905641238745) (lf 10603749406))))) (node (node (node (node (node (lf 1138823) (lf 10604027934) (lf 1138823) (lf 1138823)) (lf 15637749897) (lf 118211795902611) (lf 136905573990584)) (node (node (lf 113810124972175) (lf 133053390143546) (lf 113810124972175) (lf 113810124972175)) (lf 133602945163411) (lf 53332555817045) (lf 3309861)) (node (lf 6715326495144419672198) (lf 16980091067) (lf 62129454243913) (lf 3473761)) (node (lf 17044242358287) (lf 99740291179273090748661770) (lf 62129722695761) (lf 86871082516496))) (node (node (node (lf 10134610055) (lf 14630469667) (lf 10134610055) (lf 10134610055)) (lf 8633859947400709554314) (lf 16443449557) (lf 68727329366109)) (node (node (lf 14026940559) (lf 126457662455886) (lf 14026940559) (lf 14026940559)) (lf 93696104730989123407855638) (lf 995415378645057692) (lf 3359031)) (node (lf 972878684850667656) (lf 614467) (lf 1117020816129196200) (lf 3391851)) (node (lf 6509797401) (lf 15906480331) (lf 13651122103080490647634) (lf 136349106503696))) (node (node (node (lf 5033287691) (lf 14362722350) (lf 5033287691) (lf 5033287691)) (lf 11142328850567594852366) (lf 66526963769429) (lf 974943)) (node (node (lf 14161240211) (lf 14630559834) (lf 14161240211) (lf 14161240211)) (lf 12416639145) (lf 106993846205060452603936802) (lf 3195205)) (node (lf 120407194837147) (lf 118211393167559) (lf 62129722712141) (lf 3391859)) (node (lf 1417385) (lf 113813078204559) (lf 68727329415253) (lf 128653061865496))) (node (node (node (lf 112710479093899) (lf 12214640694) (lf 112710479093899) (lf 112710479093899)) (lf 1384593) (lf 1117012018828214424) (lf 3260675)) (node (node (lf 87421443301523) (lf 131956831289446) (lf 87421443301523) (lf 87421443301523)) (lf 11584834534455803985946) (lf 57731273252903) (lf 3539279)) (node (lf 103914386186389) (lf 14027399367) (lf 1135037413930401964) (lf 3375485)) (node (lf 6715398561535624495238) (lf 114912858316945) (lf 7986896951) (lf 126454307012636)))) (node (node (node (node (lf 1335435) (lf 133051511095326) (lf 1335435) (lf 1335435)) (lf 58827831877675) (lf 1089988771796639890) (lf 2072819)) (node (node (lf 113811198697611) (lf 1753155) (lf 113811198697611) (lf 113811198697611)) (lf 1089973376418857106) (lf 68725718605853) (lf 3162411)) (node (lf 3825410071) (lf 16980091037) (lf 66528037642313) (lf 3162467)) (node (lf 87421510402190) (lf 113813212455051) (lf 13577380161132323209296) (lf 100065222246416))) (node (node (node (lf 13355901063) (lf 1335397) (lf 13355901063) (lf 13355901063)) (lf 7315234859) (lf 16443416725) (lf 14020102025498824769596)) (node (node (lf 5570224147) (lf 136353267253326) (lf 5570224147) (lf 5570224147)) (lf 101717107859607) (lf 6510338127) (lf 3522871)) (node (lf 50029859676187) (lf 696393) (lf 59930565173291) (lf 3178861)) (node (lf 319523) (lf 14832738445) (lf 16443662547) (lf 10200834072))) (node (node (node (lf 10403029131) (lf 126455514972206) (lf 10403029131) (lf 10403029131)) (lf 11745452175) (lf 53332287234073) (lf 778303)) (node (node (lf 86321931657363) (lf 133055537627226) (lf 86321931657363) (lf 86321931657363)) (lf 136901614297241) (lf 128658297348258) (lf 3342661)) (node (lf 120407060603019) (lf 127007486173319) (lf 68727060930637) (lf 3309941)) (node (lf 56628003282983) (lf 114363102445710) (lf 112434528969722038816768052) (lf 138548666662936))) (node (node (node (lf 25840603766799) (lf 133053121708086) (lf 25840603766799) (lf 25840603766799)) (lf 1080959579624636560) (lf 12765570287955625000986) (lf 3449251)) (node (node (lf 100615985504407) (lf 131957099724906) (lf 100615985504407) (lf 100615985504407)) (lf 12685107371) (lf 108203214782563847118569510) (lf 3342675)) (node (lf 121508719730837) (lf 14564335817) (lf 7584211023) (lf 3473789)) (node (lf 1384489) (lf 132505178579089) (lf 66528440393817) (lf 136349911810076)))) (node (node (node (node (lf 1543626759) (lf 11678277678) (lf 1543626759) (lf 1543626759)) (lf 58827831861259) (lf 5973385299) (lf 1990891)) (node (node (lf 113811198828687) (lf 15435874371) (lf 113811198828687) (lf 113811198828687)) (lf 4094107701) (lf 139103053766869) (lf 3359023)) (node (lf 119307280507029) (lf 4228341807) (lf 108807751456828358694338600) (lf 3408231)) (node (lf 87421510402190) (lf 129206509461643) (lf 132506990739664) (lf 14362476560))) (node (node (node (lf 110511187370119) (lf 16107462768) (lf 110511187370119) (lf 110511187370119)) (lf 1548461) (lf 119311441649815) (lf 16980484285)) (node (node (lf 10134659219) (lf 1753189) (lf 10134659219) (lf 10134659219)) (lf 101167352037526) (lf 6375989279) (lf 3440955)) (node (lf 50029859659795) (lf 1745101) (lf 13355938164155175485482) (lf 3375473)) (node (lf 1368227) (lf 61028331806795) (lf 16309313715) (lf 102264782405656))) (node (node (node (lf 13624270987) (lf 136351119769646) (lf 13624270987) (lf 13624270987)) (lf 16174669997) (lf 136903762043093) (lf 8658067553)) (node (node (lf 116558702747794) (lf 15435874400) (lf 116558702747794) (lf 116558702747794)) (lf 1116994424628641944) (lf 860261) (lf 3424585)) (node (lf 120407194820747) (lf 1035945575462789254) (lf 110016824881924623227781164) (lf 3408249)) (node (lf 56628540137479) (lf 53331750412361) (lf 139104933028053) (lf 95667980976156))) (node (node (node (lf 25840603750407) (lf 113262180548666) (lf 25840603750407) (lf 25840603750407)) (lf 63225878454323) (lf 121510733439131) (lf 3383707)) (node (node (lf 118209782161559) (lf 136355548954736) (lf 118209782161559) (lf 118209782161559)) (lf 1548349) (lf 127008828350631) (lf 3440987)) (node (lf 990895282651873420) (lf 15638012041) (lf 7449960495) (lf 3383707)) (node (lf 1384615) (lf 1080978823225868432) (lf 113643749955258445950943288) (lf 95668115193886)))) (node (node (node (node (lf 4765048839) (lf 1335363) (lf 4765048839) (lf 4765048839)) (lf 102816082649227) (lf 14832804051) (lf 1925307)) (node (node (lf 7600842271574581174406) (lf 16912449603) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 1499191) (lf 139103053766813) (lf 3506479)) (node (lf 119309428007061) (lf 4228243487) (lf 128108608430249) (lf 3211625)) (node (lf 2080579601) (lf 5436448843) (lf 64329148555347) (lf 126453501706256))) (node (node (node (lf 900812294652502150) (lf 100067235512366) (lf 900812294652502150) (lf 900812294652502150)) (lf 1433647) (lf 118761685926038) (lf 1056879)) (node (node (lf 10403111059) (lf 16242098290) (lf 10403111059) (lf 10403111059)) (lf 66524279136297) (lf 6510288977) (lf 3277117)) (node (lf 50031738707979) (lf 43435608825863) (lf 15772246187) (lf 3482023)) (node (lf 368681) (lf 100949364644900102929432590) (lf 2007157) (lf 119856968712216))) (node (node (node (lf 7453250302387237781643) (lf 113261912113206) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 16174669969) (lf 136903762043033) (lf 3162371)) (node (node (lf 30238247673863) (lf 16643981408) (lf 30238247673863) (lf 30238247673863)) (lf 33539064422427) (lf 65427989127267) (lf 3359055)) (node (lf 8043618172539944263818) (lf 7047028807) (lf 139104396091565) (lf 3506553)) (node (lf 127005875314855) (lf 62128917192781) (lf 8121147507) (lf 14362574876))) (node (node (node (lf 113809185431691) (lf 12483076154) (lf 113809185431691) (lf 113809185431691)) (lf 63225878437907) (lf 14698569883) (lf 3522847)) (node (node (lf 100615985488007) (lf 138555109113976) (lf 100615985488007) (lf 100615985488007)) (lf 68723570860061) (lf 127558852591782) (lf 3318163)) (node (lf 2080595991) (lf 58829979623499) (lf 1974385) (lf 3506559)) (node (lf 1515689) (lf 12470404363979179180050) (lf 136905641238713) (lf 113260301500446))))) (node (node (node (node (node (lf 1204359) (lf 126454441230366) (lf 1204359) (lf 1204359)) (lf 1400875) (lf 133605361377491) (lf 1121530463204868280)) (node (node (lf 113811198713999) (lf 136351925076026) (lf 113811198713999) (lf 113811198713999)) (lf 837769598262853778) (lf 53332555817037) (lf 3326245)) (node (lf 7896026202252887867526) (lf 139100906021021) (lf 62129454243881) (lf 3490145)) (node (lf 86441664369572064459407374) (lf 99740291233316286277107722) (lf 111225898279995991999184976) (lf 9663963152))) (node (node (node (lf 11208351879) (lf 14631067738) (lf 11208351879) (lf 11208351879)) (lf 8633913990596238000266) (lf 14564368533) (lf 68727329366077)) (node (node (lf 14026940557) (lf 128656685744206) (lf 14026940557) (lf 14026940557)) (lf 93696104730989123407757334) (lf 1135028616763703452) (lf 3408183)) (node (lf 972878684850651272) (lf 680003) (lf 1117024664621220008) (lf 3441003)) (node (lf 6509797393) (lf 14832771277) (lf 13651122103080490647602) (lf 138548129792016))) (node (node (node (lf 2885902347) (lf 119858445107246) (lf 2885902347) (lf 2885902347)) (lf 11142328850567594819598) (lf 53332287332377) (lf 974911)) (node (node (lf 14161436819) (lf 126458467762266) (lf 14161436819) (lf 14161436819)) (lf 12416639129) (lf 106994141352965631956762658) (lf 3227973)) (node (lf 102814874558611) (lf 127008023060679) (lf 62129722712109) (lf 3424627)) (node (lf 11544101026) (lf 114363102478534) (lf 68727329415221) (lf 131951596797976))) (node (node (node (lf 112711552966797) (lf 126456051843126) (lf 112711552966797) (lf 112711552966797)) (lf 1974441) (lf 1794139) (lf 3293443)) (node (node (lf 100615582834835) (lf 133056342933606) (lf 100615582834835) (lf 100615582834835)) (lf 11584834533905444192282) (lf 65427854876743) (lf 3162451)) (node (lf 103914386186381) (lf 14564270279) (lf 1135039063399170220) (lf 3391869)) (node (lf 8486285992611741450374) (lf 132505178595529) (lf 7986798647) (lf 128653330300956)))) (node (node (node (node (lf 1335443) (lf 136350046027806) (lf 1335443) (lf 1335443)) (lf 32438747488267) (lf 1089990970819895442) (lf 2072811)) (node (node (lf 96217938911367) (lf 14630469699) (lf 96217938911367) (lf 96217938911367)) (lf 3825639475) (lf 68725987057749) (lf 3244331)) (node (lf 5972893719) (lf 139100905906333) (lf 66528037642281) (lf 3309923)) (node (lf 10671571094) (lf 129206375243915) (lf 16175177961) (lf 102264245534736))) (node (node (node (lf 13356032135) (lf 15435874339) (lf 13356032135) (lf 13356032135)) (lf 7315365933) (lf 9003002018649834406036) (lf 14020102025498287898684)) (node (node (lf 3422773267) (lf 138552290541646) (lf 3422773267) (lf 3422773267)) (lf 100617327796375) (lf 6510338079) (lf 3277113)) (node (lf 32437539397651) (lf 11953940565911115726914) (lf 13355938164705535475786) (lf 3244397)) (node (lf 352291) (lf 15906480269) (lf 16443662515) (lf 10939990040))) (node (node (node (lf 13624254603) (lf 128654538260526) (lf 13624254603) (lf 13624254603)) (lf 11745419407) (lf 66526963769369) (lf 14093888997944969642046)) (node (node (lf 117108525703317) (lf 136354072559706) (lf 117108525703317) (lf 117108525703317)) (lf 12416524441) (lf 133056343859362) (lf 3162439)) (node (lf 102815008776339) (lf 127008023044231) (lf 68727060930605) (lf 3342709)) (node (lf 56628540153895) (lf 113813011087502) (lf 112434676557187076642734132) (lf 86871887822876))) (node (node (node (lf 43432789811215) (lf 136351656640566) (lf 43432789811215) (lf 43432789811215)) (lf 1466419) (lf 12765570287955624935450) (lf 3482023)) (node (node (lf 118208171548823) (lf 136355146301546) (lf 118208171548823) (lf 118208171548823)) (lf 12685107355) (lf 108203214782563297027211302) (lf 3178841)) (node (lf 846763051944411276) (lf 15638077641) (lf 7584210991) (lf 3506557)) (node (lf 3825541159) (lf 941365585509941392) (lf 66528306077785) (lf 138548935098396)))) (node (node (node (node (lf 2617368583) (lf 12214255651) (lf 2617368583) (lf 2617368583)) (lf 90067113590792198824411146) (lf 7852433491) (lf 1990875)) (node (node (lf 6420178585566483398790) (lf 15704342595) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 7852204085) (lf 121510733455517) (lf 3408175)) (node (lf 101715094462601) (lf 4228341791) (lf 136905372803303) (lf 3424615)) (node (lf 2080612377) (lf 1053962173263995018) (lf 1990771) (lf 119856431841296))) (node (node (node (lf 92919001391241) (lf 16241680498) (lf 92919001391241) (lf 92919001391241)) (lf 1417357) (lf 118211661586583) (lf 16980353213)) (node (node (lf 10403094675) (lf 15436791910) (lf 10403094675) (lf 10403094675)) (lf 100617260679318) (lf 53332690018385) (lf 3473723)) (node (lf 32437673615371) (lf 14228750536) (lf 15906726115) (lf 3408241)) (node (lf 1400995) (lf 100949364644900102929465414) (lf 16309182643) (lf 10201096216))) (node (node (node (lf 11476885643) (lf 138550143057966) (lf 11476885643) (lf 11476885643)) (lf 1433769) (lf 119311441764505) (lf 8658034801)) (node (node (lf 1237015) (lf 15704342624) (lf 1237015) (lf 1237015)) (lf 1531963) (lf 893029) (lf 3162443)) (node (lf 120409073901723) (lf 1646665) (lf 132507057873101) (lf 3424633)) (node (lf 88859811120682653817520134) (lf 62128917192783) (lf 136355885498580) (lf 100066027552796))) (node (node (node (lf 43433863667727) (lf 14362820666) (lf 43433863667727) (lf 43433863667727)) (lf 32439284424723) (lf 121510733373595) (lf 3326223)) (node (node (lf 100615985488019) (lf 138554572243056) (lf 100615985488019) (lf 100615985488019)) (lf 68723570860085) (lf 127558852821190) (lf 3473755)) (node (lf 8117414155484147122316) (lf 8560262142083443769480) (lf 7449927759) (lf 3408255)) (node (lf 12416524455) (lf 1728595) (lf 113643749955258445950812216) (lf 100066161770526)))) (node (node (node (node (lf 9597689991) (lf 13825761358) (lf 9597689991) (lf 9597689991)) (lf 129205167055019) (lf 16443416787) (lf 1794235)) (node (node (lf 5435957263) (lf 14362984526) (lf 5435957263) (lf 5435957263)) (lf 31339772698647) (lf 139103053717661) (lf 3522863)) (node (lf 828746454143238280) (lf 1548473) (lf 136905372803273) (lf 3260777)) (node (lf 6509813785) (lf 6241755211) (lf 64329148424243) (lf 128652524994576))) (node (node (node (lf 1138699) (lf 102266258800686) (lf 1138699) (lf 1138699)) (lf 34637770743847) (lf 118761685827734) (lf 1056863)) (node (node (lf 12013723795) (lf 16644751480) (lf 12013723795) (lf 12013723795)) (lf 66524279136281) (lf 106390194929471084095537232) (lf 3350935)) (node (lf 87421711769747) (lf 56630151012359) (lf 1062978719843958954) (lf 3506545)) (node (lf 10773348927599370633250) (lf 100949364644899552838074382) (lf 68727597867123) (lf 10201333784))) (node (node (node (lf 86321394720907) (lf 14362787894) (lf 86321394720907) (lf 86321394720907)) (lf 1417361) (lf 136903761928345) (lf 3187075)) (node (node (lf 30238650327059) (lf 16912449632) (lf 30238650327059) (lf 30238650327059)) (lf 32439015923739) (lf 57731273482311) (lf 3408207)) (node (lf 8043618171440365453450) (lf 7047094345) (lf 139104127393965) (lf 3539321)) (node (lf 100617059360903) (lf 62128917192777) (lf 8121147495) (lf 119857237147676))) (node (node (node (lf 87420906365063) (lf 126456320278586) (lf 87420906365063) (lf 87420906365063)) (lf 92487031319405306755432466) (lf 14698504347) (lf 3178789)) (node (lf 118208171532423) (lf 11658900734476825231388) (lf 127008761233574) (lf 3375457)) (node (lf 2080595983) (lf 58829979639883) (lf 62129856946281) (lf 3539327)) (node (lf 1384585) (lf 12470512450370236071954) (lf 136904835801273) (lf 14362591262))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x154a47fc4070871 0x12b41db455389ae 0xcda480c3d70ada 0xd941e5490386da) (w 0x177c2744905879e 0x23942b7884c920f 0x15ac2bc88509213 0x1b412249099212)) (q (w 0x24363ba87129217 0x1c5c487c7590d31 0x235428188dc9223 0x236422787c69227) (w 0xf941e5491591ea 0x1d643ab4917810e 0x1d5c3ac87389233 0x247626584f69237))) (q (q (w 0x1a5248fc45b066d 0x177c2f946958eea 0x1dcc32749218a06 0x1dd43a949238cea) (w 0x249e3ba86fe924b 0x1d4a494c7750ee5 0x140c49084e9121a 0x1ac2495c5df0ad6)) (q (w 0x3bc0c946b18eea 0x202c1f08784925b 0x24c63378718925f 0x24a43a9493389de) (w 0x15ac49ac64f1253 0x1a9249bc5df1242 0xae41594925924a 0x24ee0fd85269273)))) (q (q (q (w 0x240a49ec0250799 0x25061e6893f8742 0x1dcc4a1c7750e69 0xf941f48336928b) (w 0x25261c68336928f 0x94233ec6730cf9 0x74c121421f843e 0x253634a87349297)) (q (w 0x253e465848b0fd1 0x64a3bec77d0c9d 0x3cc21f495181d6 0x22de2ef88b692a7) (w 0x25562b4857111c9 0x22fa4abc4ab1161 0x255c45948b7916e 0x22fc2f0885e92af))) (q (q (w 0x25064a083ce92b3 0x256e2ef85e110cd 0x256c43785e711d1 0x12ac257880092b7) (w 0x230c259880292bb 0x844122495d92ba 0x25863fa87f912bf 0x258e3ca83490f39)) (q (w 0x652350c7610d41 0x13cc29249658202 0xe341e3496786d2 0x18aa4b5c3e312d3) (w 0x25b632885cb05ee 0xf24b7c50f0b11 0xdb421f40218042 0x250c389497186ca))))) (q (q (q (q (w 0x17e448d85888e27 0x15c432885430a06 0xf8c19b49738bbe 0x25de186817492eb) (w 0x18224bcc41b127d 0x3bc0c7497b88ba 0x25fe3fa884512fb 0x63c07680ef10bd)) (q (w 0x260e04a81909303 0x21724c2c8230021 0x424c3c83d012a 0x20f440c89898112) (w 0x20ec4c488569317 0x19d633a87649313 0x1c1a4c6c30d1021 0x1cf4370498f8e12))) (q (q (w 0x1b8e38486e28dc3 0x19b435449918d3a 0x265618987f89327 0x1bfc4cbc7750de1) (w 0x266e18681789333 0x1aca4cec6710d71 0x267437c499f8ed2 0x209e4138010933b)) (q (w 0x424d0c9970ec9 0x20ac00849a39076 0x269e40d8010934b 0xc424d4c13f0282) (w 0x1b324d5c321046a 0x1a1c19789ad8cd6 0x26c61a483c6935f 0x71a3bcc7790c9d)))) (q (q (q (w 0x115c48f49b3859e 0x211c04a88a0923f 0x209c04588a0936b 0x26e6337869a936f) (w 0x26ee4d2808b1145 0x208c44f808b0021 0x26fe25688b2937b 0x39407789bd937a)) (q (w 0xa9a4e0c191031e 0x25442249c38572 0x2c0ad49c5913e 0x1dd4352415b82ba) (w 0x1a96077898482bb 0x271e2c686730e81 0x1dea4e4c8190021 0x193c34d89cb8e7a))) (q (q (w 0x47a4e6c2470d37 0x1a7a4e7c2c701da 0x126419b49d18ce6 0x274e3b487668933) (w 0x1812338c6710cf5 0x7ec0e3467b88ba 0x275e04a819493ab 0x206441e8257038d)) (q (w 0x22c0c849d9846a 0x277612981c693b7 0x20fa4efc83b10ae 0x21644d9831904a6) (w 0x95c42b481b9036 0x208c0e349b393be 0x277e361832e9047 0x184c41dc83b038d)))))) (q (q (q (q (q (w 0xc644d949e1859e 0x178440749e390e2 0x19ac34349e58fee 0x2240c8466b837e) (w 0x279e072818e8d0f 0x174430249e9829e 0x277612b89dc93d7 0x27560da89d50c11)) (q (w 0xada4f6c3050641 0x209a4f7c1b50372 0x27c60ab8153029e 0x23724f9c55b0b29) (w 0x1a9a4fac8630bc2 0x27de15482e3133e 0x27e63d880950f71 0x1b724fdc151031d))) (q (q (w 0x27fe37f89fd8eea 0x1da43794a01877a 0x215c12d88f68de7 0x195432888dc9407) (w 0x195c32d88dc940b 0x20ac4ee8848940f 0x213428b88509413 0x1aa648786a89417)) (q (w 0x8d43048201038d 0x6d40dc82b0921f 0x10ac0b680d4941b 0xc5c41f4a0f816a) (w 0xc543fc4a118fea 0x2772508ca11063a 0x12cc45849dd941a 0x15a44044a0d8ffe)))) (q (q (q (w 0x7841284a139016 0x285e28184ec942b 0x4250cc8150021 0x207c00849ef93de) (w 0x22cc25787fe903f 0x235425788069437 0x287e2618808943b 0x130c46b4a21901a)) (q (w 0x288651084af11b6 0x20ae41584af0fe5 0x5da511c49b02e1 0x10f2512c4a1061e) (w 0x79a513c457080a 0x15ac47641e7836a 0x16bc1464a298ae2 0x236432c88f48b5f))) (q (q (w 0x19bc39d4a07940e 0x23b42ba88508cdf 0x15bc2b4884e8e77 0x1234461473b8e76) (w 0x159a515c7e111be 0xcd41fa45678752 0x1dd43914a2d8666 0x17e2517c7530e47)) (q (w 0x8441724a319236 0x25342c44a3385fa 0x1d1e3ac8746946b 0x4251bc7750e85) (w 0x3e40c74a398122 0x21840e988c69477 0x28fe3918764947b 0x1a9a520ca370e69))))) (q (q (q (q (w 0x1d0a353c7450ed2 0xbf42d3862d0cea 0x17e233ac63f04f2 0x19b43b547438ea6) (w 0x42336c7570c5a 0x1d523abc0ff01f2 0x3e44fd4a4393a6 0x92435482a293f7)) (q (w 0x193432482790422 0x228c25888c2948b 0x29263b0865c948f 0x292e0df80030cfe) (w 0x1e62105c20b0426 0x113c2fb42138332 0x293e2df880e949b 0xa92528c7690e89))) (q (q (w 0x294e32685a70d4e 0x63a52ac2110491 0x1da438a4a5781ee 0x28c08f4a598e8a) (w 0x297621380d494b7 0x204252fc3730075 0x6a43dd4a4f949e 0x54404287951382)) (q (w 0x27060458091130a 0x197632f865d0005 0x64232fc36506a9 0x274c39b4a61828a) (w 0x29962df85a894c7 0x17e2533c1511349 0xf2a492c2a7124a 0x89a32fc3cf0cbe)))) (q (q (q (w 0x1da434b4a698462 0x2152359c6b314d7 0x22aa536c8870422 0x2172537c8db095a) (w 0x237a538c863095a 0x2282539c8af095a 0x291e52384ab095a 0x29d646c83eb0425)) (q (w 0x1f3a53bc1970f7d 0xce421d4a79834a 0x29f61f3833694f7 0x29fe326827905cd) (w 0x1aea540c1d30491 0x3fc0c946738ce6 0x293615f8a4c8d77 0x652541c0c1031d))) (q (q (w 0x6ec2674a8581ae 0x2a1e3588764899f 0xf3a544c0910325 0xe441e74a8b872a) (w 0x255c1c8889e951b 0xf842c64a8f937e 0x1b72548c6490c7e 0x12bc3fe46dd9286)) (q (w 0x12d44014943895a 0xe4425ac9431146 0x28c42c6439192ba 0x1eac25787be9287) (w 0x218c25787f69463 0x2a5613c85aa9527 0x227a24ac4950931 0x28d41224499937e))))))) (q (q (q (q (q (q (w 0x1934324863f1092 0x19343248a80946b 0x20ae41580109503 0x1f8254bc4250bad) (w 0x3a421d4a99832e 0x69c3c24a9b923e 0x96c4054a9d8f9e 0x1b9c3b0867e953f)) (q (w 0x6743cc4aa1837e 0x1d1653587449547 0x1fd2552caa31005 0x1e62553c849095e) (w 0x12bc4044aa980da 0x1cf43944aab91ae 0xb8a557c6b7155b 0x8442994ab184f2))) (q (q (w 0x2ad63b487249567 0x2ade4d284ad103d 0x2abe1728aaf0a61 0x91255cc67305c1) (w 0x6a43ca4abb929a 0x1c965358724957b 0x2064538808b1471 0x26ec25589b69033)) (q (w 0x26de52383b30122 0x53c43c84ab10f5 0x15042ca4a3982a2 0x235425588c694d7) (w 0x2b06094818e957f 0x1b0c373c7610dcd 0x1b0c3b086d69587 0x286236bc32f0706)))) (q (q (q (w 0x2542562c091012a 0x150c3174ac78122 0x2b2e2a1858a9593 0x63a38bc7590e2d) (w 0x7dc1594acd8202 0xd241e74acf83ce 0x2b4e211833695a3 0xf1a56ac0950795)) (q (w 0xbc21f4ad7868a 0xd9c21e4ad98056 0x65256ec35315b7 0x25e421f4adf82a2) (w 0x1654100852492f3 0x2b861a584408a4b 0xada571c6a90485 0x17643004ae584de))) (q (q (w 0xadc061818e95cf 0x19343248aae95d3 0x2bae0aa8190955f 0x148a576c5010c11) (w 0x2bbe30086050406 0xf3c578c0590321 0x2bd6100860895e7 0x14ca57bc22104a1)) (q (w 0x8e42b34af9955a 0x2bee04a83ce8acf 0xada34fc9c70d3d 0x424e3c0c3159e) (w 0x292436147af8f5e 0x292a361c32f0006 0x5ba524c27104ee 0x42567c0630612))))) (q (q (q (q (w 0x7f416a41c18382 0x1ec0c842d58642 0x2bfe184817895fb 0x180a580c211155d) (w 0x1acc53f4b038a02 0x2c1605e819294ff 0x26bc0df4b078322 0x243e4878320935f)) (q (w 0x9b2584c2350641 0x2c2e3018b090402 0x19243268ae30551 0xd42571c1d30c8a) (w 0xcd42544b0d86ce 0x1c2439f44a7894e 0x1cfe203843c8953 0x18124a9c91f12a5))) (q (q (w 0x1102587c6010406 0x17845264adb95b6 0x2c4627a84ce949b 0x24a632789290bed) (w 0x1dda589c5dd0b7e 0x193c2358b158de6 0x12ac32a8489162f 0xdec1c086c29633)) (q (w 0xdbc1b284fc9637 0xeae1d5856486cb 0x2c7629a82df0b55 0xf5c1dd89ff097d) (w 0x150c29749ff8ada 0xdac01e4b1f8ad2 0x8e41d5403d8046 0x1cf437b43ab8b2a)))) (q (q (q (w 0x14d423587298e52 0x1854207473d86fe 0x6643d44b218c36 0xd2422041998f02) (w 0x2c96244846e9647 0xf2a593c1f504a1 0x64a594c05900a2 0x12a43834b2b810a)) (q (w 0x14141ef85868953 0x2cb603d818a8e0f 0x1f52597c1a10f15 0x67c0d287f50282) (w 0x2cce1eb88509663 0x1f5259ac1f503cd 0xc341904b378336 0x2cee3bb864e9673))) (q (q (w 0x122c42b83070fa9 0xc0c19043078912 0x1d9c3b48776967b 0x18a45a0c64f167f) (w 0x1b36366832e9687 0x1fd25a2c31b1079 0x2d263d88b47833e 0x1c625a5c1010325)) (q (w 0x140c483864f1396 0x161a38cc8511212 0x2d1a4e5c735097a 0x249c25f4b478202) (w 0x1c4c27449278ee6 0x2cfc31747138b0e 0x19cc3bf4b3f8c9e 0x2d3e32782e7169b)))))) (q (q (q (q (q (w 0x140c490891b0b0d 0x1ab636086ac9237 0x1b0632782a50efe 0x2d4621c802d0879) (w 0x2d4e1e58029078d 0xd2c5aac025079d 0xbf41714b5795c2 0x161c25484be96b3)) (q (w 0x2d6e01683ce8953 0xf5c48086dd0b0d 0x2d7e35682a896bb 0x2d865a883530871) (w 0x1822597cb2f0fe9 0x24d44904b638596 0xacc01581e696cb 0xa0c41e4b678562))) (q (q (w 0x1fd25b4ca110636 0x5cc3ea4b6b8342 0x25164a2864e96db 0x1bc4327818108d9) (w 0x1d943b487750eee 0x140c48341818ece 0x1d9e135878a8de3 0xb1415847698342)) (q (w 0x2dbe06082b28eef 0x146c27c81f70c11 0x146c0ee84f896e3 0x1b1e363832e96e7) (w 0x18a25bac3491089 0xd425bbc58714c6 0xd4627b84f9005e 0x24ee27b893b09fd)))) (q (q (q (w 0x2d225bcc5170c01 0x2054008875701d2 0x2dee0d287b08eaf 0x67c3d882d3121d) (w 0x1dd437f84bf0886 0x2054244864f0ee6 0x1dd630688568ee7 0x11ba40ac1fb0a45)) (q (w 0x3d4232490f8272 0xcba5bec4390882 0x26b434546cb8d96 0x3a43d8468b865e) (w 0x26b6221844f087a 0xcba493c9270c9d 0x1c2437c4ac39586 0x1c265a6864e8df3))) (q (q (w 0x2d925a6c50109d1 0x1c625b2c8511212 0x2d9238cc84d0bbe 0x1fd25b2c84d0bbe) (w 0xc4c41f4b6996d2 0x1c2638482e296ff 0x11b25a2cb450fe9 0x10e258ac64f162a)) (q (w 0x2a1c3164b818692 0x2e1602881929707 0x825c3c2c90c09 0x2e406a402183f2) (w 0x7e60dd84cc8173 0x792146c1b90519 0x6d40f541e5836a 0x13360dd84d083d7))))) (q (q (q (q (w 0x88a145c1b90515 0x6dc1134223836e 0x8960db8224844f 0xa220f4c1b503d1) (w 0x6e414342898372 0x13460dc85ae850f 0x2b122d7c9b712b9 0x6dc53449b78116)) (q (w 0x8660d7821894d3 0x144a490c6571241 0xc8c1a1451389aa 0xe1e19283868687) (w 0xe0a1c2c3250709 0x135428a4383864a 0x173e26c85ce8a2b 0x9fa2e6c4d90b99))) (q (q (w 0x135c2aa427f8362 0x154626b85508aab 0xffa1fec32707f9 0x6bc10b43ff864e) (w 0x75e0d681d6842f 0x131a1a0c3230681 0x6cc26244c78366 0x13260d984c8898b)) (q (w 0x286a4e2c9c51435 0x3a451349bd937a 0x28960338a24944f 0x2a4a526c6591499) (w 0x12ac59248199032 0x25be32b896e958b 0x206a495c6571255 0xc7c4ee481b858e)))) (q (q (q (w 0x294e2f28a5293bb 0x2d724ffc65b13fd 0x28444b04b258cb6 0x27de18989f692c3) (w 0x19d2522c5e51489 0x6bc10546758bca 0x2c6e1928b1a8417 0x1c4a254c65b0951)) (q (w 0x199c00147138ad6 0x19a633480028ccf 0xa330c6610005 0x199400146638cc6) (w 0x199633f81be8007 0x6fa33fc681037d 0x1a140df46818d06 0xa6e351829a837f))) (q (q (w 0xcba341c6c5065d 0x1b541b1432f8d92 0x1a163bf864e86c7 0xa6a327c77b0c9d) (w 0x1d641b1429b8eb2 0x1a8e3b0870c86c7 0x19e2362c7610d9d 0x1d8434446798ec2)) (q (w 0x1a363b0868c8d13 0x1a0a330c7630cc1 0x1d4433146838ec6 0x19fe3a8867e8cc7) (w 0x1c7a363c7510d8d 0x1ccc00146c98e66 0x1a0639986808007 0x1baa197c733065d)))))))) (q (q (q (q (q (q (q (w 0x1bf433346cf8dfa 0x1b2e37e86ca8ccf 0x1a4a33bc6bf0ced 0x1afc33446938d7e) (w 0x6d60da80108cd3 0x420ddc1bb0021 0x6dc00841ab8356 0x6e60dc8010836f)) (q (w 0x420e1c1c30021 0x20b400846bf903a 0x1bae3f980108dab 0x4237ec8310021) (w 0x20d4008470d906e 0x1cce3e980108e3f 0x423a8c8390021 0x1e2400847599066))) (q (q (w 0x2600481c68023 0x71a006c00d038d 0xca4263400f801e 0x131619484c4838f) (w 0x71a263c3290991 0x134c26241c789a6 0x131e26984c6898b 0x2712264c1fb12cd)) (q (w 0x15bc4b74761937e 0x1dee18a8a328ec7 0x2c923bfc4ad13fd 0x9c0c947898ada) (w 0x1fce19c83c68fa7 0x159240ec6f30dbd 0xb2441e45658472 0x2d62418c313105b)))) (q (q (q (w 0x40441e48338262 0x20de5b488358626 0x6e241cca870c55 0x162a4b3c00d0012) (w 0xb74299496f928a 0x27161cb8b5a937f 0x27fe03581290321 0xf1c519c055072d)) (q (w 0x15942ca4b25879a 0x2c7c556864e96b3 0x2d7642788510e76 0x6445c4c04b02e1) (w 0x130458f4b8b8282 0x5c405a80d2971b 0xbd431740b5831e 0x2e365568b8c971f))) (q (q (w 0x210a531ca630c55 0x2e461bc837f1362 0x28625c9c6690dd9 0x345cac00f0012) (w 0xc841678261172f 0x1cec2a18b3e9733 0xeaa59fc84f10a2 0x150c4284b9b8a2e)) (q (w 0x25be2a1896e973b 0x28625cfc617108d 0x11025d0c0fb0206 0xfec58d4ba3869e) (w 0x2e9619c83b69637 0x2e5a5d3c2b90641 0x20d45084ba985a2 0x4043fa4835907e))))) (q (q (q (q (w 0x2eb637083be9757 0x11b2418c831107d 0x1bcc31688330b3e 0x248c59d8765133e) (w 0x28622cfc13105fa 0x17da419c0fd01ee 0x1c74289466d8cda 0x2ec602a8a18975f)) (q (w 0x2c7a5d9c07f0325 0x16fc2618921145e 0x2ed605e8a18945f 0x28625dbc43d16a2) (w 0x10dc07f83cf00b2 0x2ee64db81910326 0xc8413282351729 0x9841338b949777))) (q (q (w 0x153c2a689ae972b 0x2efe2f8858c977b 0x2f06190823504d9 0x1cd43a98bbf0bf1) (w 0xc825dfc7530be6 0x2f163158bc385ea 0x2f1e0aa81511431 0x161a5e4c12902e5)) (q (w 0xab421e4bcb8a86 0x2f3e3a386f4979b 0xc0c5e8c2c70641 0xc6c508883d17a7) (w 0x2dc0694bd582f6 0x11025ebc17902ea 0x14042ca4bd98052 0x1bd448c85f317b7)))) (q (q (q (w 0xd0c19683fe97bb 0x2c433486d30dda 0x11ac23780190082 0xfdc21c46ed9202) (w 0x2f86235833917bf 0x27f44cb8be39202 0x14bc116855497cb 0x8d45cb45558a6a)) (q (w 0x2b0e56183fe97cf 0x2c5e2b9837f162d 0x24041a1c0190685 0x2fa61eb856d0776) (w 0x249e2b683d7124d 0x24a42f981f30a25 0x2464261859d17d7 0x1cbc2aa85dd0ef2))) (q (q (w 0xfe434186c70e3a 0x2cec55a837f162e 0xf643b345558bba 0x1b4a5f7c4bf17db) (w 0xfec02080190cd2 0x11bc48083bb17d2 0x10f25f8c3d708d6 0x128419b4bf381de)) (q (w 0x140c2c64bf5893e 0x1fd25fcc3d717ef 0xeec5f98bfb82fe 0x1bcc37183f708de) (w 0xdfc59d877d162e 0x2ffe102812497fb 0x1102600c5dd0ef9 0x98c5cb4c0387ee)))))) (q (q (q (q (q (w 0x2c7658e8470980b 0x2c741fc83fb0d85 0x161c29a8545042a 0x213428184c30676) (w 0xeec19c80191276 0x212c42883d71202 0x21542ee88131082 0x13e2603c37f0ae6)) (q (w 0x2f242384c0983ea 0x1ec25e4c3f70842 0x4e44bf8bef089e 0x1bcc1bf846f0252) (w 0x17743be898f1676 0x2fb41db4c0b8ae6 0x2f22606c4390672 0x2a0c3fa4bc9861a))) (q (q (w 0x4a45e48139081e 0xdfc60683f708e2 0x1df43718b3b0de6 0x1f5424185730bba) (w 0x211c4298c0b0916 0x1b8c327866f180e 0x13343a38ab50efa 0x1de459d86f3108a)) (q (w 0x213c2b988550bba 0x214c309883f0c1e 0x2db2541c8470c1a 0x24a25b6c1290262) (w 0x2db4238859d174e 0x156c2978337084e 0x213c2a086350c66 0x1bcc309883f0c1e)))) (q (q (q (w 0x214c2ee8b3b156a 0x1552213c4430c1a 0x15cc25f83d507a6 0xc3454b86388aab) (w 0x1554241848b0faa 0x15f45418443084e 0x1b8c4c7866f180e 0x193c3a386f3156a)) (q (w 0xdfc3bc8b3b0efa 0x133441f85dd0ae6 0x183c3098853109e 0x210442588570c1a) (w 0x211c42188551092 0x18ce287858c884f 0x169c2fa85030989 0x18cc0df8291052a))) (q (q (w 0x153c2a686cb0e1e 0x112c22286290c5a 0x1d1c48c89d30cde 0x1de459d864f124e) (w 0xf5c2b685dd0b7e 0x15362a186288523 0x274c24485bf0522 0xa462ee856d1676)) (q (w 0xa4423383b3084d 0x212c420881310aa 0xd1c5ef85a4884f 0x140c2f7884d098a) (w 0x212c365870f0b1a 0x110c1ab85dd1082 0x2a0c1bd8be29507 0x111422183d70ada))))) (q (q (q (q (w 0x2fc2541c855108a 0x1b8c541837f17f2 0x204c3bc87470df2 0x300421383571082) (w 0x15b4327866f124e 0x213a541c8550bba 0x2f2642b8b6d8c1e 0x210440988550522)) (q (w 0x2fdc5f442919096 0x15b4327866f07ae 0x1b44148837f0bba 0x2a0c24384850d06) (w 0x3004371842706ae 0x2154420884b0ada 0x10e4060840e8523 0x2a0e1a38427887e))) (q (q (w 0x2e625f4c60f10ad 0x16fc5fcc62d05ea 0x177459d89d317d2 0x301e42a844f0f62) (w 0x18a4316822f0aa1 0x213c60388508aa3 0xeec0bf897e980f 0x13da605c12906fe)) (q (w 0x302a28cc3470a32 0x301c1bf846f097a 0x1b8c148844f0f62 0x301e42a8c010df2) (w 0x17cc314850114d5 0x1de448c8be90b7e 0xf442ee8b3b13a6 0x302e600898f097e)))) (q (q (q (w 0xa540f9854b037d 0x1b2c2f986290c5a 0x15541fc85bf1626 0xf4c605884f162e) (w 0x274c60384bf07aa 0x1de459d898f1232 0x204c420884b1802 0xa4442888550bba)) (q (w 0x152c2b98bc88a97 0x2fcc3b487f48aab 0xee25e4c5a507ee 0x10e43fa833902fe) (w 0x2b1423583f717e6 0x131438786cb06f6 0x1b8c420884b1792 0x16fc3b28a370df2))) (q (q (w 0xdee2df8bf90bba 0x16fc1bd876f17f1 0x4a41fb846c86f7 0xee63fa897f17e6) (w 0x12f42bb857306f5 0x110c14888510aaa 0x152c42284450896 0xdee42a844f0f62)) (q (w 0xac5e4c0f503c9 0x301e0d4876697f3 0x1a0c5d74c0b8f62 0x17cc2fb83f903e6) (w 0x1dac4cb891908d6 0x11aa3b5c5dd0eca 0x1cbc5ee86c707f2 0x1dac31485510a82))))))) (q (q (q (q (q (q (w 0xf441da83d507a6 0x16fc2b985770bba 0x144c1958550876b 0xa5433587210e62) (w 0x17cc2fb822f03e6 0x274c48c86290c5a 0xed425f87010e06 0x210442585550b7e)) (q (w 0x214442a85dd1026 0x152c2b985770522 0xc345cc432b86f6 0x1f54605885706f7) (w 0x214419584890916 0x3d421f42918522 0xed630a884e8657 0x1ba41ff45138a86))) (q (q (w 0x11bc19787f5026a 0xfdc37983d317e6 0xdfc58b8b3b17fa 0x4d6420884b0ae6) (w 0xed21e9c0b107fd 0x111422787b1026a 0x211442984430896 0x10fa09ac8550522)) (q (w 0x1b3c387454b81de 0x14bc05881c707fe 0x265c3918ac508d6 0x11aa2a8c6290eca) (w 0xeda1e9cac507a6 0x12f41a1c3bb0686 0xf4c37b86e10aab 0x1a0c19786d10dd2)))) (q (q (q (w 0x210442585510a92 0x213c3ba83d386fe 0x190c2ef85ed0c2a 0x214c222844b026a) (w 0x1dfa09ac8550522 0x1854427837f0dda 0x177c37f89fd132e 0x21041eb8927097e)) (q (w 0xa4442988551026 0x18544294551826a 0x263c5f745ed8522 0x213c2b986ed8efa) (w 0x154442881350bda 0xffc19683428bdb 0xc33086e90da2 0x11ac02080190162))) (q (q (w 0x265c1db83bb08de 0xe25f86ff13fa 0x1854427837f17da 0x21442f686430bbe) (w 0x204c42081350aa2 0x4d6148885310aa 0x214c09a84890ee9 0x24645f541358522)) (q (w 0xa46341871d0ef2 0xa3c0df854f0b15 0x1b2c38784c50b4e 0x2c4c31985f30a1a) (w 0x1de448c87470b7e 0xff2196c64f0cde 0x15462d385a50166 0x211c2b9861b109d))))) (q (q (q (q (w 0x32319c1350bdb 0x2e54330c26704c2 0x1cbe30b88528e3b 0xef41db8045070d) (w 0x12ec2a884df0986 0x1b1c4ef86d90dce 0x212c2df85f30a12 0x1de448c87471082)) (q (w 0x123c248877d0dc6 0x212c1ea83d70522 0x16fc24784911082 0x2484565832c8523) (w 0x16fc148871d10a2 0x1244247861710a6 0x215440988411096 0x1de448c8135108e))) (q (q (w 0xa46319864f0cde 0x1d5c07f80f31691 0xe1e3088856865b 0xa4609a88470522) (w 0x1cba26fc1031745 0x215414886338bba 0x2862148c135108e 0xce421f472f8812)) (q (w 0xa4625c82908e63 0x249c42885ed0dd9 0x215431981350522 0x211a25cc135108e) (w 0x14ac2aa45ed8c36 0x277c36886e70aa2 0x1b8c31485490d06 0x2cec3be874713a6)))) (q (q (q (w 0x17b442785730ef2 0x112c420884b09b6 0x14ae42985bf088a 0xbd42278b990f61) (w 0x2cec4e985bf0c5a 0x214c295884d0aee 0x4d442382910c2e 0x2e4a295c8550972)) (q (w 0x16942d385510166 0x13bc01f85ef03aa 0xce450c883d120e 0x10f421c8b5101ea) (w 0x110c4098841135a 0x2ce22787b1088a 0x211a2aac03f0cb9 0x18ce42b81350c22))) (q (q (w 0x4d42f6452b8a56 0x15362df854c8dcf 0x214c373884f0c66 0x21442b68b3b13a6) (w 0x185c42a82910a56 0x1cfa148c135108e 0x177441e885301ea 0x113c3d882910bc2)) (q (w 0x211c25c8443108a 0x13e209ac855026a 0x13a2148c4ff06d2 0xd3c21f44b997b6) (w 0x3cc0748a188a57 0x1b9e06182b28c67 0x11ba376c37116b1 0x283c093473f937e)))))) (q (q (q (q (q (w 0x2a0a3abc321024a 0xa0c158476b8666 0x4d609a88488507 0x241e24d8497066d) (w 0x2f1a4d6c1a70ecd 0x6a43c549bf89be 0xcb43d8807b141f 0x1fd40c7897f0322)) (q (w 0x5140c74a83908a 0x2d621080b49693 0x1f545c9c1451505 0xf5c42889ad1747) (w 0x1ac1de4baf8fea 0x13dc0a283390322 0x2f6e4d685170faa 0x2f1c5eec06b0321))) (q (q (w 0x13dc19c802f077a 0x150c2c3850109f2 0x1b843378bdb10a2 0x11f44df4bdb8ae6) (w 0x17944228a83107a 0x1fd409a8bdb0c9e 0x2e4c3fa49bf8ae6 0x26b417e8b3e9727)) (q (w 0x178c5c987d50926 0x20fc5d789bf109a 0x211c42988570c3e 0x17b442784cd1092) (w 0x13dc01781e4935b 0xa3415b49bf89f2 0x2ebe07e81e31727 0x26b642386111359)))) (q (q (q (w 0x18245edc2d30f61 0x7f460283ee97d7 0x11744224bef8b2a 0xcda5fec19f0f62) (w 0x10fa606c45908aa 0x40c2954c0f865a 0x304e2148ae69823 0x240e21183a71205)) (q (w 0x3056199851f15cd 0x2e5a60bc5570b29 0xb4c1904c1983fa 0x307616986089837) (w 0x13e44df84011799 0x2dc457383510c12 0x30721a8c517182a 0x161c3d88bcd8a02))) (q (q (w 0x307e4918735033e 0xad2397c72f0871 0x182421f8c2189e6 0x1ec41668c2381ea) (w 0x179441e8c25833e 0xf5c60f8845184f 0x4d41d9835110a2 0xd44428854310a6)) (q (w 0x4d442b85730766 0xd445fe813486a3 0x18aa1a8c84f099a 0x169c2a0853105b2) (w 0x182419a85bd17de 0x215c4298ae70c02 0x15544ef42d9982a 0x171413e839b065a))))) (q (q (q (q (w 0x10042d285ab066e 0x211421c843f07ee 0x13a419c833f0676 0x305441f82d90a02) (w 0x204c420884b0c3e 0x130c42b81350766 0x1d1c38b89230eca 0x178c59d8ab50ef2)) (q (w 0x214c4248351109a 0x2b2a13ec84f0ae6 0x248c39a885107ae 0xb6642785730bc6) (w 0x213416c8bfd04f9 0x214c09a885706a2 0x17b44d68849108e 0x2b9a13ec8470c22))) (q (q (w 0x85a16cc33306de 0x16921a8c6650d1a 0x2e5a2aac7790e8e 0x14dc2ac85ed96e2) (w 0x2b9c304833517de 0xfdc5db468d8a2e 0x2a0c094814108da 0x1df42cf86f90faa)) (q (w 0x167e3fa88450912 0x64c06280511431 0x3044080843d1506 0x1fd42cf85e5107a) (w 0x26b6422827d10a6 0xf5c4d68c270ee5 0x1dac34688510ada 0x119c09a83b3108a)))) (q (q (q (w 0x212413e885710a6 0x167a346c61d107e 0x213442985770bc6 0x2d822cfc27d10ae) (w 0xf5c1fb8851182a 0x167c09c877308da 0x15dc3be86f9108a 0x20fc346884d0bc6)) (q (w 0xecc42b84890c3a 0x2124429827d026a 0x146c5b1459f8c1e 0x15dc2b68a0a8d1b) (w 0x150c2ce8b76935b 0x15cc4288b5d07ae 0x9f42448b1706fe 0x1b0a2cec84f10a6))) (q (q (w 0xcfc19d80470a92 0x130c27485350a5e 0x2b142ce8517109a 0xfec37c8717156a) (w 0x1df43bc8b3b07f2 0x204c420884b162e 0xdfc2b98853026a 0x140413e8489109e)) (q (w 0x16763918b1e808f 0x161c5bb87350b32 0x145c42883d70a86 0x140402385e3109a) (w 0xdfc2b98853026a 0x11e13e8489109e 0x15042a18bef10a1 0xccc19a85bd0c52))))))))) (q (q (q (q (q (q (q (q (w 0x1d9457386010c12 0x15cc09a83b31246 0x11c13e8489109e 0x16662cf884910ae) (w 0x16642f2882d0c11 0x215c0238853026a 0x2e5a2ccc59f1092 0x1754213430f861e)) (q (w 0x1f54422830f0c72 0xce423384830916 0x249c1ad8bf08d87 0x24042c385410d86) (w 0x145c28d885107ae 0x4d4409884109b6 0x14042cc884906fe 0x1be437189230e6a))) (q (q (w 0x167c42785730efa 0x19a2505c85304fa 0x20fc58e821507f6 0x121c24286130d9a) (w 0x14d440988411096 0x1fd409c8216963b 0x2c745ef8b16842f 0xce419f833b108a)) (q (w 0x282c42684c309d2 0x1be438b8747156a 0x214c3be87791676 0x167c427837f0ae6) (w 0x14042cc884904fa 0x5dc03185629417 0x108420283351432 0x4a421c84271822)))) (q (q (q (w 0x1c8c29785a108e2 0x161c19c8735132e 0x15cc23385410f12 0x2134422884f06fe) (w 0x214c2f2883d0bc6 0x1342031c85107ae 0x13cc15a82b101f6 0x18e42ea85fd084e)) (q (w 0x1f5418780630c26 0x140423384830916 0x145c2f2883d108a 0x214c2f1884d0a36) (w 0x27f44cb8bf080c7 0x161c254873506b6 0xf5c1bf85730f12 0x30945d5843c82ef))) (q (q (w 0x1b7c379846b07ee 0x1a0c209842689a3 0x12fc1ad83430da2 0xce45f186f30e02) (w 0x5dc2a284d11202 0x145c42883d700c6 0x1794422884d107a 0x212c2808a0b0bc6)) (q (w 0x214c23388131082 0x167c427837f0ae6 0x4d42cc884904fa 0x5de2ae85ec80c7) (w 0x5dc42883d70b15 0xf445d241778a82 0x13ea1a1c59509ee 0x240419c86c303ee))))) (q (q (q (q (w 0x18240bb834310a2 0x169c13c882c89a3 0x20fc30086090b7a 0x134442684c30c26) (w 0x1de439a86e30e8e 0x133442989230efa 0x167c427837f0ae6 0x4d42cc884904fa)) (q (w 0x2ec51244d180c6 0xab421e840f018a 0x2e5c3b5833709f2 0x213441e85d50d1a) (w 0x17943008609108a 0x122c3ea84d10bc6 0x133413e846710a6 0x4d42cc88490b3e))) (q (q (w 0xd0c42844d180c6 0x21140bb8be30abb 0x1df439a86e30df2 0xdfc2b984cd1246) (w 0x212413e859f109e 0x166409a806309a2 0x5dc2f2882c82ef 0x18c09a88530c12)) (q (w 0xb7c309883e82ef 0x14d430085bd0b4e 0x1be43a38ab508de 0x130c3be87791676) (w 0x13440bb884d0bc6 0x214c09a859900c6 0x167c427837f0ae6 0xfe458d406384fa)))) (q (q (q (w 0x16541f68a0e82ef 0x117460543ed8aae 0x4d44938851108a 0x9f424480630886) (w 0x11040808bfa89a3 0x11022b1c3f70672 0xfdc5a385999842 0x1664063840e8b3f)) (q (w 0x4e43fa81010566 0x167c236861d107e 0x12fc37f899708ce 0x11c28b885107ae) (w 0x9f424484430bfe 0x1ec422a85e5107a 0x214c268884508ba 0x11aa023c063026a))) (q (q (w 0xedc1dd8ac50ac6 0x12fc37f89fd132e 0x20f442286430912 0x1d9c42845638bca) (w 0x167e1eb859987b2 0x158e221856310a5 0xc419e851106c5 0x1a3c33186c70cfe)) (q (w 0xb9c2a782f70432 0x168c23486290c5a 0x212c2cd83f907f6 0xe041bf88131082) (w 0x4e456687f48063 0x20f4018846d0252 0x1ec4606839b0bca 0x4d4429884508ba)))))) (q (q (q (q (q (w 0x265c38586730e06 0x12fc38089d30dfe 0x18c221827d0912 0xc41f688508063) (w 0xdfc427861d107e 0x1ec4023859f0ac6 0x13444228c0d08ba 0xc613e8063026a)) (q (w 0x14d43488101042d 0xfec2d086670882 0xce400c804107ee 0x1c8c1db846f08d6) (w 0x151c37f89fd132e 0x21043bf84a9097e 0x20f442286431026 0x1e2a020c3d70bca))) (q (q (w 0xeec0d4806b0152 0x1cd427f89fd0042 0xea43c485870672 0xc3c31c8541075e) (w 0x104241848b0faa 0xf5c307884f099a 0x17ec28b851b10a2 0x215c221827d0a02)) (q (w 0x303432188490062 0x211422e87b108b2 0x86031813510a6 0x2fc2023c03117d1) (w 0x27f44cb83b706ba 0x210425f80410dfe 0x34a020c6431026 0x5d40bc87f5027e)))) (q (q (q (w 0x2e5c1878067033e 0x122c3ea87b116e6 0x117422a8c0d0906 0x27f42ad8342842f) (w 0x12fc02086ff10a2 0x190c26d8443042e 0x211460685e5107a 0xf5c4f988508083)) (q (w 0x213c266804107a2 0x215c13e8021008e 0x211460688490062 0x8609a806310a6) (w 0x2db2020c99908dd 0x9f4010821786fe 0x86424803110ae 0x15043ea830f0c71))) (q (q (w 0x249c2c384830916 0x248c428873507ae 0x17ec4d685170a36 0x18c221827d0a02) (w 0xcf609a803110ae 0x2e5c480855f0ab9 0x303427b8b730672 0xc442b8063026a)) (q (w 0xd0e3be86e3067a 0xd7627c81f5137d 0x13342b988450686 0x85c19e8047109e) (w 0x84018885704fa 0x166425f40219092 0x18c2218489124e 0x15dc49186ff1092))))) (q (q (q (q (w 0x8442685e304fa 0x301c428403190a6 0xc45f44047924e 0x1ec40238848842f) (w 0x21342f1884508ba 0x18c42984430042 0xcec58e4047826a 0xdfc2bb85e3067e)) (q (w 0x5c58e40638986 0xedc1df84ef07aa 0xc442b804700c6 0x85c427837f0986) (w 0x1be438b8747156a 0x1df43bc8b3b0dc6 0x8442685e30aee 0x86429827d1092))) (q (q (w 0x98c3c540318c2a 0x145c599404787b2 0x204c420884d0006 0x150c25440638c86) (w 0x2eac220421787ae 0xedc23783390272 0x12fc37f89fd132e 0x20fc3218b97008e)) (q (w 0x10cc15940478c32 0x20f422180470b6e 0x842cb80630bce 0x214429085ff06fe) (w 0x110c2448501042e 0x211409a8643109e 0x21042cf8002808f 0x190c01085971026)))) (q (q (q (w 0x13742ce86fe8007 0x190c1eb8217097e 0x139c16e853480c7 0x274c1db846f0c5a) (w 0x1c044fe89970e46 0xdfc32184bf0dfe 0xb2430142178912 0x9a45cb427d826a)) (q (w 0x2fb410b426384c6 0xdfc244806310a2 0x18c30c883e80c7 0x20f4010827d0b7a) (w 0x110c24480030bce 0x215c023884f06fe 0x82023c0311092 0x11e02380638c1a))) (q (q (w 0x1cd210bcb870269 0xf5c2a1858717ca 0x79a134c48906fe 0x16c415982b10206) (w 0x20f410b85fd16c2 0x148428f884d0bce 0xecc13488510a2e 0x213c32181350042)) (q (w 0xdfc00142178a02 0xe42b8489109e 0x165c226844707a5 0xc5ed84890042) (w 0x18042de86090c86 0x4d44278857042e 0xc2f3882c8007 0x215c10b81350c12))))))) (q (q (q (q (q (q (w 0x21240238063108a 0x185c01040038062 0x5e2001c003108e 0x4a45414047846e) (w 0x1df437c819f158a 0x1854427857306fe 0x8409a845d0f62 0x2e7c42280031092)) (q (w 0xf5c5e540638042 0x18340318856842f 0xf4453540638042 0x1bfc3b284bf0c52) (w 0x15cc1da42698912 0x16f4134892304fb 0x249c428851716f2 0x18c0018021026a))) (q (q (w 0xed2134c8490912 0x248c4288735042e 0x4d428089ad0a2e 0xcf642480030042) (w 0x2b0c1ea835b076d 0x152456284150162 0x1854427837f162e 0x1be430085bd0c52)) (q (w 0x248c3be87650dc6 0x842cb88411096 0x12240318003026a 0x9f419e82691092) (w 0xfdc5b042698042 0x213a13ec84f162e 0x212442882170062 0x21342bb89230e6a)))) (q (q (q (w 0x140442b800304d2 0x147c30a827c842f 0x4d401083b3042e 0x2114424848900c6) (w 0x85e001885704d2 0x18042de85130c51 0x4d40108063042e 0x248c3b288490912)) (q (w 0x215c134884d0aee 0xd6c561427d8006 0xcf625f83b7082a 0xf643c581fd1809) (w 0x152456280b1067a 0xc4427837f162e 0x16f4314827d10a2 0x1be410b86010c12))) (q (q (w 0x1df437f87650dc6 0x9a442685771246 0x842cb88411096 0x12240318003026a) (w 0x845cf884910ae 0x16542ac8c188007 0x8430680028063 0x860188b588007)) (q (w 0x1fd4018c0850321 0xacc0638a1880c7 0x13fc5d081e31646 0x213441e834912d2) (w 0x148a09ac5e30bca 0x145c42642178402 0x9a642785710e76 0x67c0d28ba30fe9))))) (q (q (q (q (w 0x180a19ec7b104fb 0xd2427b433f8b7a 0x21419681928687 0x1fd4541878b1662) (w 0x1ec41b1c19f0352 0x210c422845d0703 0x51401843af8006 0x1fd43ea878b076b)) (q (w 0xf4e0cf81a50352 0x1ec21f6c0490dad 0xd0c42243fb8352 0xebe1d78848888f) (w 0x21341a1860f0999 0x28b2226c8530bc6 0xe541e383cf00fa 0x2de415684ff099a))) (q (q (w 0x10fc20f8ba10c0a 0x20f45c08349084e 0x178c2f28845109a 0x16f4316446990a6) (w 0xb4c190860505ea 0x248c1b187650f62 0x2f9a268c0031086 0xb4c273c3210402)) (q (w 0xc42183630f62 0x213426184e88a23 0xf1c4d885138672 0x2e0428984388a93) (w 0x24f421f451387ee 0x134442b454f8696 0x1344010890889a3 0x2b9c20f83351702)))) (q (q (q (w 0x210c28886010c12 0x144c23540218006 0x19aa268c54906f2 0xb2c3668b970452) (w 0x9e4428883d0a0a 0x18c441f859504ea 0x204c420884b0c26 0x7c41fc839b0a02)) (q (w 0x13bc2d285a7066e 0x109c2618339068a 0xd0c2de85d5109a 0x134428086010c12) (w 0x210c307884f099a 0x1be401084670006 0x1de43a387170efa 0x75441e42cb90a6))) (q (q (w 0x15c41a1884c83ab 0x9a642784cd04d2 0x210c01082cb0c1e 0x1f41e740218006) (w 0x1b1437784528597 0xd6c21383410826 0x13ac274801d0672 0x215c3b983b887f3)) (q (w 0xd8c3d8877d0df2 0x119c234802107a2 0xc4218849075e 0x10fc5fc84fe8773) (w 0x114e1a483430a36 0x21342618bcd07f1 0x183c42784cd08a6 0xd8c3d885e910a6)))))) (q (q (q (q (q (w 0x1c5c25f83b91086 0xf4449187790dfe 0x210c23384690042 0xee642483af0006) (w 0xfe6040807d1431 0xfe41e783950659 0x107c2028b79145a 0x2e041a48427087e)) (q (w 0x2faa268c4671092 0x1344484859306c6 0xc42184690042 0xee41d784671092) (w 0xc42183b904d2 0x3d419e4021908a 0x213441e8349087e 0x210c2f185e5108a))) (q (q (w 0x114c19e43b98006 0x210c422861b099a 0x211c1d788490006 0x2d645ce433d8042) (w 0x2b9c2de83350c52 0x134642b884f0c02 0x13a41c983390e5d 0x14462a784c30a92)) (q (w 0x1444280861109a1 0x1346429884f04d2 0x20f401f827b0cd1 0x3d419686d30b56) (w 0x10e421f834107ee 0x13ac19c835b003a 0x2114409884109d2 0x9f43d88bcd06b7)))) (q (q (q (w 0xf442684511897e 0x1d9438b87470a22 0x130c49187790dfe 0x211430d884f04d2) (w 0x211c1dc80031086 0x8419e884d10a6 0xf32010c3af1092 0xd244d8854f1762)) (q (w 0xcf648f838084d3 0xc42189b10716 0xee64248845075f 0xd2413480c1087d) (w 0xee442282699702 0x18a21dcc0031086 0x17742df85f30afe 0x274c48c8be909a3))) (q (q (w 0x1bfc38087031246 0x21542ee8443097e 0x14461e8885110a6 0x10141fc853b079d) (w 0x1dac213893b145a 0x14444228b810692 0x212400188430772 0xbd45d343b98042)) (q (w 0x16fc31685f5080b 0x1de448c860f10ae 0x214c2ee8b3b13a6 0xee442689090a06) (w 0xee6010885510a2 0xf2a288c3e30679 0x1c741dc451380a6 0x274c48c84d08773))))) (q (q (q (q (w 0x1bfc38087031246 0x186c1dc44d1897e 0x210c1d782688773 0x177426843af8006) (w 0x10fc31987b089a3 0x17e22a4c443089e 0x11ac37a89191272 0x2e845be83f7018e)) (q (w 0xe5c50c81e5066a 0x110c1b88055004e 0x9a44d883cd1722 0x213c01088550bba) (w 0x13fc0fd850110a6 0xee426683430692 0x156642380031086 0x841a485931275))) (q (q (w 0x13341a1855906de 0x156600188430772 0x10fc3d880051791 0x1526221844f0a92) (w 0x79420080fb1645 0xe4c01383371432 0x26c41e683710712 0x156e0fd834904d2)) (q (w 0x24642f985bf070d 0x156c1e884bf0e06 0x14040fd85490ab2 0x21241a4834309fe) (w 0x214c01088550bba 0xc42183b9099a 0x15262df862c870f 0x24ea1c3c3871089)))) (q (q (q (w 0x1b441a0455986de 0x17042758683003a 0x2d9428183df07ba 0x210442588510e32) (w 0x1de438b884d0006 0xcb4601455b8bba 0xf341bc805508d6 0x99c5cb432d878e)) (q (w 0xcb41a285250472 0x210c25f855b0abb 0x248c37f84c30006 0x21342b8877d0df2) (w 0xd6a2afc8550bba 0x130c00188510a06 0x15c43bc87470e2e 0x110c42985dd109a))) (q (q (w 0x157c2ae844f0f62 0x1be40018843108e 0x177442685710efa 0x303a2aec85310aa) (w 0xf1c1c48393123e 0x2a0a13ec27d0f62 0xd2c3b487f5178e 0x210c25f855b04fa)) (q (w 0x248c37f84c30006 0x21542ee884d0ae2 0x16942f7835a8ab7 0x113c05987b107ee) (w 0x1574233855b0886 0x1d1c38b84c30006 0x177442685710ef2 0x2daa059c85310aa)))))))) (q (q (q (q (q (q (q (w 0xfac1fb878b17e6 0x140c2f788510b4a 0x110c22787b106b6 0x210c05983d1097e) (w 0x248c37f84c30006 0x15c43bc87470e2e 0x214c42a85dd109a 0x1b42059c84f108a)) (q (w 0xe1c059435b8d06 0x8601088490772 0x1f52059c3330949 0x73c2754387834e) (w 0x290c2f941cf8a16 0x13442c085830c52 0x17321dcc5dd0b7e 0x3072252c6cb0e9a))) (q (q (w 0x1ec422e82d309ce 0xc421884506c6 0xdc0f344d190aa 0x10fc15a81250696) (w 0x1ec422e82cd01ea 0x134442444e786c6 0x156e1d18ad289a3 0x1cfc25483d11721)) (q (w 0x274c314862f0bd6 0x1c044cb87231246 0x24ea254c5430dfe 0xcb422d86f7171a) (w 0xf443d882691722 0xd2425484bf06c6 0x17a442880031086 0x248c39a8588865b)))) (q (q (q (w 0xcb442685df0a06 0x213c39d8543108a 0x185c30a883f108e 0xeba196c8510c32) (w 0xd24265891d0ab2 0x215a1d7c0031086 0x212401084d1065a 0xcb43068020865b)) (q (w 0xc8412f89e0865b 0x114c1c044a9860a 0x110c4228b810b66 0xe0642a80031086) (w 0xc8415a823513a9 0xd8c3d880f5059a 0x210c2f3883d108a 0xdf425242cd8006))) (q (q (w 0x1c1c314873f0832 0x1cd43b286f9156a 0x248c3be8b3b05ee 0x213c2a182cd167e) (w 0x185c30a883f108e 0x165c420884b0c32 0x215c42a844310a2 0xb361c08909109a)) (q (w 0x28641bec3950795 0x3ec21e438187f2 0xb3419644198816 0x8430688490042) (w 0x20f41a4832a859b 0xcae2ef85e1109a 0x18a439a85ef0b0d 0x1cec2a181811246))))) (q (q (q (q (w 0xcac42883af109e 0x9a41e88b8107ee 0x3bc3fa88ff108e 0xc4218349087e) (w 0x211422787b10886 0x820c0c7750bd2 0x248c4e543af8c2a 0x215c1d7884f0a86)) (q (w 0x211422787b10656 0x242400188430886 0xcb40c0884d0a06 0xb3442888490042) (w 0x16520c0c0210c1a 0xf8c28b89b1074a 0x248c2b8884e859b 0xe2c1e3432b8c2a))) (q (q (w 0xebe1f18a7c865b 0x10f2252c3e715ad 0x9c27f44cb8816 0x2c8c20585b31432) (w 0xd244a0896b0c66 0x1d945c74559866a 0x177c2a0832b1732 0x11942ac884d0a4a)) (q (w 0x210c0c08331066a 0x8426885e90006 0x26c451983cc8657 0xcac19e44d18692) (w 0xcae00188431092 0xcf64db83f9165d 0x2124288832b10ad 0x211400188430302)))) (q (q (q (w 0x2fcc0628bb88657 0x1ec43b487f51506 0xd1459243f986c6 0xe961d285648a23) (w 0xfe600183f91085 0xf3a1d2c3a50a49 0xfe4422455986f2 0x18340c088490656)) (q (w 0xdec3ea40218042 0x60660387b1034e 0xfb2195c25f172d 0x2ad433785310e0e) (w 0x130c59d864f16ba 0xc420884b0bc6 0x213c42885430e76 0x13a42808b5886f7))) (q (q (w 0xf341e583390712 0xfe61a683ce87db 0x4d22aec08b1729 0xc3c26686390752) (w 0x17fc2fd851b0c1e 0x2134234844d181a 0x214c2ee85e310aa 0xc3e20d840e826b)) (q (w 0x15450c80251646 0xd244d88269079a 0x10fc0608b8084d3 0x2f459143a98692) (w 0xdc449d444d818a 0x7d40f2446989ee 0x211422e84528abf 0x111a229c5dd10aa)))))) (q (q (q (q (q (w 0x248c39a85870a02 0x12ec428873b0a86 0x186c2668453109e 0x211c1e987b110a6) (w 0x212401088570912 0x9f2223c0031086 0x18c034427d8692 0x5c40b9823b0ed2)) (q (w 0xe4c1c48337019e 0x18e1e987b10902 0x1224423827d1089 0x210c424802110ae) (w 0x3044db427d8006 0x5140c8818f00c6 0xf9c3c581a10fea 0x120c223827d07d6))) (q (q (w 0x122442384930faa 0x210c424802110ae 0x15743fa40638006 0x29843fa427d8ed2) (w 0xfb41f5878b0342 0x15c43bc871704fa 0x21342f1837b0986 0x123c30d884f00c6)) (q (w 0x211c24987d50922 0x210c42480210912 0x185c42b88530006 0x8442b8489108e) (w 0x9a442240639092 0x2eec0fe832a84d3 0xc3409f817284fb 0x6843d887f5019a)))) (q (q (q (w 0x2c13e878b0352 0x1f54031848304d2 0x212442380210916 0x2112134c0031086) (w 0x17c0b04135826a 0x33c186817302f2 0x17e0bd819f0f62 0x50450c839707f1)) (q (w 0xcf402f87f50062 0xf3a195c6130c1e 0x2c1cb80a516ea 0xf941f483370656) (w 0x8e431c40a58c1e 0xb4c16785d7172e 0x6a43d8830d0642 0x120c052878b145a))) (q (q (w 0x211c24587d504d2 0x210c42480630042 0x247c2a540a58006 0x4fc0c642698692) (w 0x2c7427381d4831b 0x13bc42a8505108a 0xde419c871909d2 0x1be442883cb079a)) (q (w 0x1de43a387170efa 0x130c4848b3b156a 0x84426860f109e 0xc421884900c6) (w 0x9f603e827c83ab 0x64c0a089c51431 0x17e02f87f50062 0xd541b18a270f61))))) (q (q (q (q (w 0x1c0058397079e 0xf941f4833700be 0x183c309827d03aa 0x122c3ea813510a6) (w 0x120c0318849108e 0x29400188430042 0xb4c5fb885480bf 0x6a43d8830d0642)) (q (w 0x248c39a805f0f16 0x4d4052884d1212 0x12ec24180031086 0x211c24587d500c6) (w 0xe42888490042 0xe001860d00c5 0xc0c0878b04c6 0x18c30880631092))) (q (q (w 0x8616783208007 0xac202fc99d05c9 0x1a8413f406384de 0x196c38e8850814b) (w 0xb92001c0031092 0x1ab415341358ce6 0x75630b8ae68303 0x1d32131c2d10c11)) (q (w 0x804293427d8cce 0x10942ec427f86e2 0x20f219ec6030657 0x1fd45b4831b0562) (w 0xad407b828c86ab 0x2844189883d0562 0xc0c1c34363907e 0x7d4132878b06c6)))) (q (q (q (w 0x21121b1cbe70006 0x20f415882b5106e 0x1f54181883f0626 0x7d4132878b034e) (w 0xc841b18235172e 0x283a1bdc8490006 0x2ea416987b104be 0xdee424837b070f)) (q (w 0xf4e41e80ed0325 0xf9e3c58265172d 0xfea1b1c61506c5 0x20f415a878b01da) (w 0x2e5c18981f504ca 0xc181883f1422 0x2ca45da43f9846a 0xf340c88193069a))) (q (q (w 0x210c3c587f5010a 0xf5c1f0819b109a 0x16242c5850307a2 0x124c317876d0cde) (w 0x213c2a183f90faa 0xc325864106c6 0x2154424832105ea 0x97c3c5436390a2)) (q (w 0x1ec40d483f9972e 0xfee0fe800317aa 0x1ec4241811d02f1 0x1e2c1f081a9097e) (w 0x111e5cb825f046e 0xc0fe84430c82 0xfec1da87f488a7 0x211c3ea88430f16))))))) (q (q (q (q (w 0x122424983d707c2 0x192c2a1854d0b16 0x1d6c337875513a6 0x191c32085bf0bee) (w 0xe021dac2b90006 0x1ec442189e9158e 0xf5c41f878b0fea 0x69c0cd81a507a2)) (q (w 0x124c31684bf05fa 0xed442784530faa 0x1d543ae89d3131e 0x191c32085bf0bee) (w 0xe0600182b90886 0x1864298820d107d 0x1b34351866b038e 0xf742e585c913be))) (q (q (w 0x162c2fb850f0a1a 0x1c8c33789190b12 0x212c37f87050e06 0x191c32088131082) (w 0x214c4b985430c96 0x18544278447076b 0x7f415c84430c82 0xe061c088530006)) (q (w 0x1ec4042811b0325 0x694421878b0fea 0x111e1eb83e10336 0xe043ea81a707f1) (w 0xb1441e438183fa 0xc2441f8b970626 0x16fc33644538606 0x12fa273c6470c82)))) (q (q (q (w 0x18bc3b7898f088e 0x214c30a884f0a86 0x114c3ea849309ce 0xc320838105ea) (w 0x21541b182b90886 0x212442b885106f6 0x172c2e48bbc86c7 0x2141e987b086f7)) (q (w 0x210c3c582c1057a 0xf5c1ef83e1177a 0x212c2c685890bf2 0x191c32088131082) (w 0x214a160c50f0c96 0x182c42a85bf06aa 0x8d45cb820103ea 0xd562de80030642))) (q (q (w 0x19041ef850d0b19 0xb041bd43818c96 0x21542e585c90702 0x18bc2de83550c0a) (w 0x19bc4e989190c5a 0x212c38287010e06 0xbd432088131082 0xf9a160c0030642)) (q (w 0x190416084bf07c2 0xb060018321046a 0x15406984210901 0x3b40128a191716) (w 0x51441e818f14ae 0x20fc508831314c2 0x124c42387d50606 0x1aac4830912))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,95663820357678),(4,11544100999),(6,11544101003),(7,11544101011),(8,657604719695413264),(16,12617851033),(24,113810125045905),(30,109412682498185),(32,13023824704987558658074),(35,990895283725639828),(47,12802319643320634392602),(49,101167352037427),(82,14352080331592878678034),(89,995415378108162204),(90,544757393989323757898312097932),(92,116560246309013),(154,15975159623998677270554),(173,981886983952629915),(174,3383607),(187,2332724719933924086383570313297926),(192,130870573684138970529972246),(198,716158662482223246),(204,702645114417438744),(213,80273610948643),(218,91819019944070),(219,94018043199622),(220,98416089710726),(221,124804368777350),(223,14905419600110310195234),(224,92918531571846),(225,95117554827398),(227,194621209362531),(231,886401642488302673346198691881),(234,9298280537014876700884),(235,10847144912192706764806),(242,819750800968704134),(243,1035923583082487942),(244,1035927981128999046),(245,1035927981531652230),(252,15705358563),(261,2170465435547780508135207559380998),(265,79171279904797),(267,131957033582792),(268,10994736874783114616842),(271,1058448728514674830),(273,1053944579064430763),(274,1053937981860438154),(275,1053944578930204810),(305,136904768684201),(308,8523364149786842488985),(318,13761568335255637671942),(319,136355549880537),(321,1094477526137757862),(323,102266796662930),(324,133053390700723),(325,133053122240658),(326,133053390676114),(328,127008761258150),(333,127243722429311588778786836),(352,35892888280400717248337151253845573678),(357,932356186828841099),(358,9187564043225576104141),(362,136352059801752),(364,9298280542512233455817),(387,57128644842754463595454510),(391,1089990971155439762),(405,138554908754137),(406,1058460275534569670),(407,14794739153262386675778),(414,9298280542513307263160),(415,136904768422005),(416,1468216364308684806),(417,1044962122311327951),(424,2028384577127457100133599765872650),(426,57128165006732165405728814),(429,12064621030353373036610),(430,1044962122311057582),(433,9298239996368872259630),(434,127007620407462),(445,20771641895413477735266988153133924386),(446,1058460275534053515),(449,12175256455500821782538),(450,12175328513094859710474),(451,1121498023718559790),(456,129206240657503),(466,623996742093032377856596467912),(468,1040450275608486035),(469,9298244509318241820880),(471,132505379938511),(474,3936318384839673845637462209603436522391404590),(476,174245343505410955010899697949711190917182),(502,3992176435210577847454518801722882943984918626),(508,95668786282512),(509,55919239331232724373848095),(510,1522266157712302098),(511,1522279351851835410),(514,499769),(524,1094493471136735379),(531,8929206035155875692742),(550,1040449725315375251),(564,9150666051479267909830),(586,139103053766856),(588,14362984543),(594,1085485721589465289),(595,138553297944732),(596,1139513520330776700),(602,13825720415),(604,7261699396540531299348637901668422),(610,194620672491619),(611,194621209395299),(612,136355079839911),(613,1094493471136465043),(614,16242262243),(615,16242229475),(616,70730683825120790760251596),(623,1040449725516931207),(627,309521584070553927758970847288),(648,70730204196260227071967433),(649,936862535503929483),(650,13282196222757367775272),(652,1085494518957662409),(658,9150670557827942711496),(661,1040450275608019079),(676,114852675792889122835365948),(678,940873120095347694268727517276),(679,972895730972352647),(680,916177787656892921771339759700),(681,13429788191944845393964),(682,2596440618179777179421165010698302),(684,113812742193227),(685,121510599155912),(687,100067236438150),(691,138554573168849),(727,119856566493279),(743,13724936103172250435636),(807,15643415500136571977790),(814,14351864145614343323654),(815,8486466158039661658246),(816,1974411),(818,14315123789751604543522),(819,14942159955973048975366),(820,15089733908562725388294),(821,15089887040847405711394),(823,3481969),(824,3514655),(825,3547451),(826,2535588437305806314868764947439645),(827,3350799),(828,3186967),(829,1121530462063755417),(830,3547423),(831,14647165183078376472610),(832,14794739135668052885538),(834,15938563405315924803646),(835,96217939001483),(836,3186983),(837,10884029409635961733186),(841,3350827),(842,3383599),(845,11179303434298860486718),(847,11179303431550081499216),(849,3187043),(850,5866753749205552021638),(851,3039543),(852,2548015),(854,3547447),(856,3383611),(857,2580783),(861,118208171458695),(863,80273610948675),(864,2596440616365613470552250971996182),(866,3187015),(868,3285353),(869,14942313105852063088706),(871,3318099),(874,80273610948709),(878,3023183),(880,3481935),(881,3514703),(883,828762947153215635),(885,711649014735487006),(886,76171219020326789786992841),(888,108203325476542386793103430),(889,3416411),(892,3514715),(894,1035908187906162790),(900,2596440616365613470554450263687194),(902,1089951383434608754),(905,2596440617272824533274312479211590),(907,3449191),(911,1080944184179867760),(913,3383659),(914,2973999),(916,2974043),(920,118761685434439),(921,702641815480746012),(925,131957100232815),(926,2231330005192241800838497230774314),(929,124524082331790107717861432),(930,3039535),(931,3449203),(936,1116972981198831736),(939,995414277253963912),(940,1053922586415644778),(944,117657341517870),(945,13577348635934796931113),(949,8929264583050610270409),(955,100617260703910),(956,15495841547546895564862),(957,94905289007684416478355482),(958,15790989452726248390718),(959,34155733486843123370377230),(983,684627416971264024),(1001,91819892457607),(1017,114363102478407),(1034,1080992019110232231),(1036,819735406127603766),(1037,837771245784653882),(1038,2842959),(1039,927821796849270862),(1041,14362706088),(1043,981864992377716826),(1045,711649014735487071),(1048,9187316319954550644782),(1049,6752292044734167334958),(1050,7932937716893443678254),(1052,11622025295916583190588),(1053,138550009200764),(1115,136354878636151),(1153,14832836817),(1154,113813011112078),(1155,121510733349021),(1156,131956831797359),(1157,91277957943849737030721553),(1158,3383655),(1159,104575551798932479471476767),(1160,2941231),(1161,1117019159009239136),(1162,1117024659184681049),(1163,932357836364963985),(1164,3449209),(1165,2596448045819939104732017729405008),(1166,1094503917638443206),(1167,119311441690777),(1168,13872496542763753201752),(1169,15237587130514961842238),(1170,21270102396305980408148146756421730326),(1171,2596440617272418659862646610321470),(1172,2596448046424512694996076985827384),(1173,36574286196931022469922886),(1174,118208171548814),(1175,8855148803293056737310),(1176,3481959),(1177,128452722261108335703539750),(1178,13909421557207874125886),(1179,316949224343254281396377288766),(1181,9150666051479267770566),(1183,119311240405195),(1184,977397681265098894),(1185,2596448046424402014537132286804024),(1186,13614273652028521300030),(1187,116562259992721),(1188,954876934080757899),(1189,91277958128505568962666538),(1190,3023151),(1191,8855419025868775497821),(1192,87421443227783),(1193,968386083359498375),(1194,131956831281259),(1195,14631485535),(1196,136353804632183),(1197,136354878374007),(1198,14631026783),(1199,91277958146519967740583950),(1200,747772005199160333168063791118),(1201,932354533937168400),(1202,968374535870169230),(1203,98417834786962),(1204,936862535705477259),(1205,1085481323408703627),(1206,14020088512500382261301),(1207,2596457949944716297580981149892670),(1208,118211527385238),(1209,37783396483988588098945080),(1210,1085484072456282312),(1211,1139531662541144204),(1212,7933050326129072193686),(1213,1121523864993988761),(1214,118208171557017),(1215,783711007825838110),(1216,87421510426678),(1217,113811198828698),(1218,117657543196806),(1219,6715330993791345016878),(1220,76168193357941247314985006),(1221,55011991514685236757053486),(1222,851267201528725534),(1223,3514721),(1224,2744623),(1225,3449143),(1226,837756396337815582),(1227,3383643),(1229,1139531662541095052),(1230,2842939),(1231,3416379),(1232,3121499),(1233,1134987379708313724),(1234,80273610948704),(1235,837749804301860922),(1236,6862904954082770862138),(1237,138550948855964),(1239,2028448957264014187371642338213922),(1240,1040449725382910154),(1241,16912449582),(1242,8043496567099238236206),(1243,932332543839166510),(1244,3481903),(1245,5866722219609308266574),(1246,963850594203779167),(1247,8560329705972183711912),(1248,66196584762697038640717919),(1249,93698576846899878155304982),(1251,69519986919883712622649478),(1252,819735405792378934),(1254,316948317427443050603918704654),(1255,824246153252077704),(1256,3547439),(1257,3416445),(1259,932341340804694166),(1260,103916063080494),(1261,113810125045899),(1262,12685074607),(1263,14315123807345938333762),(1264,842274846687830140),(1265,138550679928895),(1266,1116992773750186014),(1267,87421510426771),(1268,102815008759955),(1269,1139547611231617208),(1270,16980074680),(1271,824241204979908742),(1272,842260551895662682),(1274,136351656632416),(1275,292171985335607490481387421718),(1276,5866749241203313983512),(1277,120410952949907),(1278,3383631),(1279,10670530575),(1280,106691762288069591509286926),(1281,138546787516462),(1282,16644055165),(1283,16644964481),(1284,786478),(1286,119861130018911),(1288,102266259619903),(1289,1080992564033478686),(1290,1040432130981970062),(1291,886401642488316187993707167782),(1292,783706608773414958),(1293,14362591327),(1294,126454441230431),(1295,8633787858466026315806),(1296,8929278060856559296607),(1297,8080597228530393317516),(1299,118211795427475),(1300,131957099716711),(1301,1135026963334561885),(1302,131955691233424),(1303,309521584070648513799190675530),(1304,86871619919896),(1306,430837289810681596004524179470),(1307,3383667),(1308,716157562768842810),(1309,118208171557011),(1310,8486484158686758821927),(1311,3121515),(1312,3039601),(1314,2332742052302514354012721793777678),(1315,14631419999),(1316,16616688732438838669006218255830958086),(1317,2028404384168011861222355525255174),(1318,13872496542762679066649),(1319,9298275992726473170974),(1320,3416435),(1321,287236849347511855567058911254),(1322,747749033136291575730863915022),(1323,100615985512595),(1324,3039591),(1325,6789090952341408063631),(1326,119307481817234),(1327,977373487780929670),(1328,120407194837134),(1329,13614273655877214765116),(1330,111830250545372059864285234),(1331,8080390061846948790368),(1332,128655344099466),(1334,9150422825756194070571),(1335,133054732320863),(1336,113261912252470),(1337,138552290541663),(1338,7711671329512552128541),(1339,83569326415901),(1340,711654509541310489),(1341,972895731106103367),(1343,91580374014819517065412634),(1344,91277699838055891182370830),(1346,87421510336535),(1347,3121467),(1348,113810125013127),(1349,1058459725174259851),(1350,1058466322848465038),(1351,129206979223647),(1352,13577312602189237837841),(1353,100066162106422),(1354,111829992263922432835280951),(1355,136355885498585),(1356,85768349671449),(1357,7933045819780329840787),(1358,711654512695975966),(1359,96217871548446),(1360,12507342870528068485154),(1361,79171279904793),(1362,86871083057177),(1363,95668115595310),(1364,648571126053855247),(1365,128653464518751),(1366,3481963),(1367,267427390867306544109615136794),(1368,94904919870141509616984090),(1369,109411845445267745006903343),(1370,3416427),(1371,927821796849270879),(1372,15975159623998677336106),(1373,13614192556444674768910),(1374,117657408643097),(1375,126458467762271),(1376,10671538203),(1378,12765709902292852490266),(1379,113810125037703),(1380,114852675792884724251983932),(1381,111225898334040836929314896),(1383,779209057533853835),(1384,1040449725315760270),(1385,121510599164104),(1386,936862535503962271),(1387,968388282987135177),(1388,118761685573767),(1389,118211594494102),(1390,69521167673662057454157958),(1391,986375739636080782),(1392,968389382498336903),(1393,31133344984176176514023446),(1394,100616455241779),(1396,824250001945444499),(1397,120407194714251),(1398,136903694680169),(1399,9187577558973267247304),(1400,111611101692043),(1401,932353985188315275),(1402,136903694680233),(1403,1058442130840731787),(1404,15680227917992938782762),(1405,932356186829086879),(1406,87421510361227),(1407,990887036314615948),(1408,267427390867306544109615177754),(1409,136905573728361),(1410,87421577486478),(1411,10671513742),(1412,1507501),(1413,9187577558970179895440),(1414,977398780709625990),(1415,136905573990569),(1416,133056142303399),(1417,2596457950851484449261100640747576),(1418,2596440616365613605679483058634778),(1419,2596440615458919240968511177744446),(1420,309520677191744295698673778750),(1423,13356005721448725102666),(1424,129206845071506),(1425,1040449725517127830),(1426,8634058125577939419334),(1427,96218677321870),(1428,114363102093451),(1429,113810125013137),(1430,716157013214765195),(1434,126455515504774),(1435,783712103579369503),(1436,16980050077),(1437,15348267594957219151934),(1438,12550865053),(1440,14056995509797550538814),(1441,2596457949944826978045973163114558),(1442,819750800296763438),(1444,120407194837142),(1445,118209782210702),(1446,108207457569732895869517894),(1447,2596440616365613470553899903827994),(1448,118761685926023),(1449,114363102478471),(1450,932356186828890247),(1451,968389382498762887),(1452,9298244509318241714380),(1453,932356183674699911),(1455,130870573684138420438614038),(1456,8486475169637500305608),(1459,8486331036855090659496),(1463,950360688727310483),(1467,2596457949340253387774216989540432),(1469,783709904556113949),(1471,837765192430837806),(1472,1040450275608510671),(1473,11622025295916583059516),(1474,87421577511051),(1475,136905573990583),(1476,8117274542246028501131),(1477,990879339733221515),(1481,8929061901822569136274),(1483,95669055717422),(1484,1085470875967496238),(1485,76171514199766513923891408),(1491,1540153),(1492,1121498023719174190),(1494,128452427041132366562639886),(1495,73148535320217265558929543),(1497,87421241925767),(1502,20771479616325677961960456857401491490),(1503,8356669705928905255927807707119696),(1504,1080965077316993168),(1505,1507389),(1506,14020354228727829135468),(1511,3039579),(1512,12617965721),(1513,102816619405465),(1515,8117522258917835604108),(1516,968389378673074311),(1518,10671570959),(1520,856719797112265680849350508615),(1529,972895731106177177),(1530,139103053611165),(1535,8597155617034575487126),(1536,129359785610246975551946814),(1540,127558852821161),(1542,136903762043084),(1545,76171514217785310546993368),(1547,1085496718383513805),(1549,16711647385),(1550,136904768684185),(1553,75264155639668449299849369)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2242575,get4 s2242575 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2242575 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fd45088303166d 0x2e5a1c0c0030642 0xf4e190823515ea 0x7fc051c0a31781) (w 0x1ec407781250326 0xf4c42a8845089e 0xc841aa82c10702 0x11b2160c8510006)) (q (w 0xb0442b43818262 0x213a160c3631092 0x16fc4298615076a 0x190438189190bee) (w 0xfe21dac0030c8e 0x21541da84bf07c2 0xc32081fd070e 0x28413643b58572))) (q (q (w 0x5145308175046e 0x1f540fe83fb0fea 0x12242498355108e 0x214400183b50906) (w 0x48421080d486ab 0x2864014801f0876 0x27a40c9814302a6 0x20fc3fa80ef12fe)) (q (w 0xb1c41e83130636 0x2154422844f0f62 0xb040018355070e 0xb061b1884910ae) (w 0xd5601580c10369 0x262c045857b10b9 0x4fc4e443639392 0x261a1dac051070f)))) (q (q (q (w 0x12fa1e9c56d0ade 0x940c743e79402 0xfee07787b287f3 0xfea223c1a70fad) (w 0xfee437885f089e 0xe1a229c5691595 0x178c49143878282 0x3c00689c88a97)) (q (w 0x21ac29b85948abb 0x14642b988690ada 0x15b4435857710ce 0x169229bc37106da) (w 0x14dc42f45638b7e 0x15960d0878c8a6f 0x15fe4c380870fee 0x1606013824f0abd))) (q (q (w 0xdb41e6886709fa 0xd9c1b8853710ba 0xccc2bf894086db 0x20f429b885d06ce) (w 0xdb6431836d0af2 0x218a29bc40b1645 0x160e3fb857f8342 0xf34043878d130e)) (q (w 0x15cc42e8575107a 0x185c592459990d2 0x242ae459b866a 0x1e322cec2cf0abb) (w 0x16860d0859f84d6 0x217c28b8c171819 0x167a2d1c57710ce 0x217c48f87b30352))))) (q (q (q (q (w 0x16642ab88630b9b 0x17b624488628bab 0x2174134838b1361 0x1fdc0d483d90f66) (w 0x12fc13585a10f1a 0x1d744c785ed10c6 0x165429285010be6 0x110c2f485d50b7e)) (q (w 0xdb432486430c7a 0x1664307887110da 0x168c196885c84d3 0x1664134886f181a) (w 0x186c430426990be 0x166430a859904d2 0x24ec22a885e84d3 0xf1c1c5853b066e))) (q (q (w 0x15ac2b6886710ba 0x16641b6826910d6 0xcb60d087f684d3 0x20f42b6825b10d5) (w 0xd8c54545258af6 0x110407f80f91392 0xf8c19b841b10be 0x149442e836d04d2)) (q (w 0xdb412c83f486c7 0xcd42b7883d04d2 0xd8c43583d31282 0x12fa1b1c52510ba) (w 0x1224020c1390082 0x183c30e887110b2 0x110c1bc86490c7a 0xfac2b243d387a2)))) (q (q (q (w 0x21c41e459590ba 0x165443583f50ade 0x9a41b683d3079e 0xd8c3fb852510ba) (w 0x15921e9c33510c6 0x9a41b6833707ca 0xd8c3fb852510ba 0x186c430886307a6)) (q (w 0xfac2bf878c86c7 0x2174134856910d6 0xf4e1b188690ae6 0x261c57d8af1072d) (w 0x20f423383d30fee 0x15a443583e30aea 0xd8c434857310ba 0x3e44e443d384d2))) (q (q (w 0x6522b2c44101fe 0x27222bfc15101ca 0x13322bfc57f12a2 0x145c27b85958c2e) (w 0xe4c2b2857f08c6 0x15d441e898715f6 0xcdc20d857110ce 0x9a42b4886b07c6)) (q (w 0x21741e9886106da 0xcb41b188690ae6 0x217443183eb0f1a 0x21a42b4886b0ae6) (w 0xf3a134c26906c6 0xd2442f432d811a 0xdb6433826906c7 0xf4e59381e904a1)))))) (q (q (q (q (q (w 0x219a231c1a90f65 0xd8e434857106c6 0xdb42b585cd10d5 0x93429f456590c6) (w 0xe2c1f185570796 0x133c435883d0aca 0xdb426d856b0af2 0x29a4128436d8c2a)) (q (w 0x9a41b683628717 0x9a4292885c84d3 0xd8e1d0839684d3 0xdb60a9814f1391) (w 0xf605481ff0079 0x7a2292c3090ab9 0xa421f41e983f6 0x68c3c645578326))) (q (q (w 0x15fe180855c8acb 0x1a22ccc08510b9 0x8ee0b881730476 0x2a9a2d0c1310ef5) (w 0x11f45ab45a384a2 0xd241e780511056 0x257425a8a1b089a 0x17560d387ce8b9b)) (q (w 0x2a4a2f6cae51525 0x74c2f645ef856e 0x274451b82470b56 0x192432687410e6a) (w 0x28bc50e45f98c8a 0x110c606880f1276 0x12d41bc83c10872 0x286c19b84011016)))) (q (q (q (w 0x203455586111022 0x257430d8617099a 0x173448d8a1c8bf7 0x3034240880f149e) (w 0x192431f84431206 0x182e1e8895d1436 0x124c33a82c91525 0x2f4415814d0f9e)) (q (w 0x18242de84290902 0x1404281880f15de 0xce450e8a210e26 0x182c21c843d1702) (w 0x20342a185fb16ae 0x185c40887f91556 0x1004308861f0c36 0xfa41f583371016))) (q (q (w 0x191431f83d107ca 0x200c4ae84b51436 0x120405e882a87cb 0xf2c214807d0bf7) (w 0x12d44d8895d15de 0x182e50d843d16a2 0x293c49584b70e25 0x140c322863f0986)) (q (w 0x185c40644b7901e 0x188c2a184b70c5f 0x18c430d8aaa8c63 0x26c450e880312ba) (w 0x202c50d83e5096a 0x286c21c860b0672 0x2574308881107ca 0x1fcc318460b866e))))) (q (q (q (q (w 0x182c606861b1556 0x12d44d88a1d1006 0x20444058a1b07ca 0x1f3a305c95d0c22) (w 0x20ac557814905fa 0x1fe451085430422 0x2aac0948b531652 0x186c240861f0c2e)) (q (w 0x12d44d88a1d12ba 0x28fc29846319436 0xbf42a182111592 0x185c3fc8aab1442) (w 0x192431f861f0c36 0xbf4580463392ba 0x1dec5438ac88cc7 0x18cc3e7466d85fa))) (q (q (w 0x2a9c3188483120e 0x1844408860b122e 0x202c4d88a1d12ba 0x2b5c50d84b507ca) (w 0x182e1f284b51436 0xf9425a807d0795 0xd2c04083c88c63 0x19d64e882448c67)) (q (w 0x140410884e90e36 0xeac3fc8aab1442 0x185c240861f0c36 0x287432286490c9a) (w 0xf2c03583391362 0x286c25a83c70c22 0x24c425c468392ba 0x1dec33186b70a82)))) (q (q (q (w 0x186c30b8aab1442 0x12e64ae86450c92 0x5640a487f90f9e 0x2a9c40886830252) (w 0xf2c19c80870c22 0x2574204860b078e 0xf9425a89b1143a 0x18c441541599436)) (q (w 0x12d450d863302b2 0x2041e6415987ca 0x8442d1460b8696 0x3ec29a81e9040e) (w 0x115438a843d156a 0xe945ac83ed0ff2 0x185c51086110c3e 0xd241a28a1d066e))) (q (q (w 0xde43228649079a 0x10241c88aab0712 0xe4c1f2860b1056 0x286c4ae84b502b2) (w 0x29140e484fe83d3 0x133430f87f9074a 0xe2419b859b101a 0x1ac1c88aab0dda)) (q (w 0x203c15f8087154e 0x2a6c5188439181a 0x110407d8a930712 0x20ac20481e9078a) (w 0xe4c50d83e50c16 0x184425a895d02b2 0x40c41541e992ba 0x25721f6ca1b01f6))))))) (q (q (q (q (q (q (w 0x29a41e9459b8c22 0x2a4c0e98aa70c3e 0x10f438b83ed09de 0x12dc58f84550e4e) (w 0x102430b880d1442 0xf1450e882b066e 0xce41a4834b068a 0x200c50d86450c92)) (q (w 0x25741c9838906f2 0x166c4088543096a 0xe4455581e91016 0x28bc31744b782b2) (w 0x10e42218c0d101e 0x182c41545a38812 0xde41f28a1b0b46 0x12d44ae83930712))) (q (q (w 0x202c0ac83911556 0x12dc2cd881103d2 0x30342ca84688b47 0x286c305882b0752) (w 0x2872317c95d096a 0x7a425b862f0b46 0x5641c883890726 0x5664ae84b507ca)) (q (w 0x247c0f4c1a91461 0x5643c28a1b0872 0x2d5c2fd43e59006 0x12de4ae84b51436) (w 0xf3c48180510901 0x12da2d1c393078e 0xf1c2d184b79206 0x10e422083e50712)))) (q (q (q (w 0xf964ae84b51436 0x257424081491539 0xd2c41581591006 0x17ee50d83e5096a) (w 0x17ec317c9070ba9 0x5643c2880312ba 0x12d450d83e5068a 0x18c660986008bf7)) (q (w 0x12d41f283450c5d 0x1e14401895d1436 0x5342ea462f82b2 0x25742fd862f0902) (w 0x17560ac87851006 0xe2419b8a2703d1 0x17541c9882b068a 0x286c1f2834b12ba))) (q (q (w 0x200c0ac8785096a 0xf9613c85a683d3 0x161a2eac5d915dd 0x293c28185a51482) (w 0x1914324863f101e 0x9bc13c85ee8bf7 0x28dc27585ab0392 0x18fc2c38735121a)) (q (w 0x26ba2c3c6450c92 0x169410685c70b8a 0x19243918a370a62 0x24c41545c58c8a) (w 0x1cd422945ef811a 0x161c28385050b8a 0xcdc1cd85d50866 0x20143fd87f10c7e))))) (q (q (q (q (w 0x187c3fc840109b6 0x2aac40885430bf6 0x200c0ac878507c2 0x101c4068a211016) (w 0x7a41fb8a1b12ba 0x116416c83c68b8b 0x150c2fd85c5068a 0x200c25a880b07c2)) (q (w 0x2aac40881590f0a 0x101c510880d07ee 0x7a44ae84791436 0x1cac4e8896085b3) (w 0x150429844598c92 0x2a9c1d8821108b2 0x1ac415808d0096 0xcdc1f183cb16a6))) (q (q (w 0x11e43fc82d9094a 0x12d4324861f08e6 0x288420084091556 0x286c4ae81e9080e) (w 0xb662de860683d3 0x7a222cc61b12b9 0x1b620f4c95d0c36 0x151c1c182930cfe)) (q (w 0x16942d581cd0a8a 0x28dc12185310a6a 0x1d0439a89d10e46 0x73632286490c9a) (w 0xae42d286a7054d 0xa4e30086090b7a 0x7a64ae861103d1 0x303419b851908d1)))) (q (q (q (w 0xd241c88389099a 0x101c25a81e9100e 0xe0e4ae8a1b0802 0x146621c8355087d) (w 0x2a4c3af82bf0301 0x28c406b83ed0be6 0x247c591880f149e 0x14642218383181a)) (q (w 0x13dc27f85010392 0x193431f880d099a 0x7a440383490c8a 0xe241c8859b1436) (w 0x185c25a895d0726 0x1024240418192ba 0x146401389031056 0xd241e789b112ba))) (q (q (w 0x6042e684b51436 0x13321c1c1e9100e 0xe0c1c8c4ff0c36 0x201c30b84b50692) (w 0xe0e50d895d03d2 0xd244ae86170721 0x12d40f488071436 0x25ac548880a8a8b)) (q (w 0xdbc34a83370e6a 0x84427b82490a02 0x186c3fc8aab099a 0x1e14324864d0c3e) (w 0x185c03589b102b2 0x234553895d1006 0xd240c083cf0706 0x12d40f488071436)))))) (q (q (q (q (q (w 0x2e020acc5450392 0xe0c0ac84010b46 0x286c0f488070692 0x24920acc95d096a) (w 0x13dc27f85010392 0x28c446e82bf0b2a 0x193431f845708aa 0x110c06b861b0c8a)) (q (w 0x2e042d183ed1526 0x25740ac84af0692 0x60625a8a1b1646 0x26c20f4c61712b9) (w 0xdc419b8389096e 0x6040f484cd09ee 0x2c8c5c0861b0b46 0x257425a8a1b0692))) (q (q (w 0x110425b83c68303 0x257450d84390b46 0x187c43d4383896a 0x193415284b784f2) (w 0x237415f80d70c8a 0x168c1f68a93181a 0xe2448f8a310882 0x12bc4ae84b50706)) (q (w 0x151650d843902b2 0x17dc2df861111bd 0x191431f815d0ea6 0x110c0ac84af12ba) (w 0x303446e82bf0a8a 0x11042d183ed1526 0xe0c1c4891f1462 0x56425788db0872)))) (q (q (q (w 0x185c50d84b512ba 0x52454c415d92ba 0xe961e083a48707 0x23641d283830901) (w 0x108c46e85bf1256 0xce421e8443181a 0x288419a88db068a 0x28c40c08a1d03d2)) (q (w 0x5741a5882b144e 0x184446f8a1b096a 0xe0e0ac84af12ba 0xe962df82bf14a5) (w 0x1aac30089311699 0x193452982a50b7a 0x169a1e0c6450c92 0x14042de84e914b2))) (q (q (w 0xf0415c86090c0a 0x2a4c13c83a511ba 0xe0c06b843507da 0x184430f88df10f6) (w 0x19244158a271462 0xd2c19c895d0c8a 0x236c25a8a1b02ba 0x7a45108159095e)) (q (w 0x1f821c1c181143a 0x120c24b862d05fa 0xac42c98814874b 0x2a4c1d284811652) (w 0x18fc2d3826f04f2 0xe4c30888df11b6 0x286c25a83450706 0x29440ac84af12ba))))) (q (q (q (q (w 0x1404274871513a6 0x57419c81e91442 0x60450e86450c92 0xf042de86048783) (w 0xf0650d84550c12 0x4ac24084970fc1 0x189c17243ed8252 0x19cc324864d0a62)) (q (w 0x151638a8ab50e36 0x2a9c04685930795 0x13a457785450422 0x287432286490a02) (w 0x16f425a895d0726 0x1db433784528a8b 0xbf431f85430c56 0x2ca43f083d114ea))) (q (q (w 0x16f42cac481029a 0x237c0f486010c62 0x12d41c9861108aa 0x25740ac84af1436) (w 0x3422cdcaab0706 0x1204217814d0226 0x13a438a89d3074a 0x166c28085fd0a8a)) (q (w 0x192431f83c107da 0x288455583390c8a 0x2c0c08a1d03d2 0xe0c1c9861111be) (w 0x257425a815d068a 0x115421e8159095e 0x142c55040d19436 0x13a42a8820d04ea)))) (q (q (q (w 0x243451b82e505c6 0x1dc43b282fd0ce6 0x18fc24b83a50fc2 0x119c32286490c9a) (w 0x12bc41488d312ba 0x16542df841302b2 0xfb406888dd0b7e 0x184446f861f10f6)) (q (w 0x2aac51083830726 0xce40c08a1d12ba 0x7a446d84b502ba 0x257430d8159095e) (w 0x83648b821281a3 0xd1406883370712 0x12d44ae8a1b02ba 0x20aa1c1c159095e))) (q (q (w 0x241c240814d0292 0x34419b83890696 0x12d450d815d068a 0xe0c55343a592ba) (w 0x2aac46c85430cc6 0x28740f4861b1442 0xe943f0812b0302 0x184446f861f10f6)) (q (w 0x7a60ac84af12ba 0xf8c25c820d154d 0xe943f0812b03d2 0x184446f861f10f6) (w 0xd1406883370712 0x12d450d815d0672 0x28740ac84af12ba 0x1a7c12340d18302)))))))) (q (q (q (q (q (q (q (w 0x1924326863f02bb 0x6040468aa68303 0x20ac1c483c707a2 0x14040e48027181a) (w 0x1ac27b84ff08d2 0x100420484b51282 0x34450d843112ba 0x17bc4a041818afa)) (q (w 0x25742008409096a 0x7a60688a1b0862 0x21ec22982110399 0x184430f83d111be) (w 0x18fc01f8393078e 0x234c23384b50766 0x10c446d83f71052 0x288455581e9154e))) (q (q (w 0x12bc2668181143a 0x2574068840702b2 0x114a01fc4591436 0x18fc30888df0bf2) (w 0x2a9c21988db07ee 0x60450e8a211556 0x25740688407099a 0x12bc0f484591436)) (q (w 0x674518418182b2 0xf441e38389123e 0x9c04087990302 0x102425a803f1056) (w 0x3440ac84af0862 0x25040358a1b12ba 0x10c44ae8401096a 0x2a8a01fc0d11436)))) (q (q (q (w 0xe4c415893f0c16 0xe2448f8a310812 0x5642578401096a 0x60650d895d01a2) (w 0x6041e384a512e9 0x12d4218803f11b2 0x3442008159095e 0x2aea01fc95d1436)) (q (w 0x21ec0c0c4530422 0x2a9c555861f11be 0x20ac04684590c22 0x10fc1e7806b004a) (w 0x1024324864d0c7e 0xfc50d895d01a2 0x12d41f188d907a2 0x161a0e6c159095e))) (q (q (w 0x237c43d89130a86 0xfdc308861f0baa 0x34420388db0802 0x12bc46c8a1b12ba) (w 0x2aac5108a1d02b2 0xd2421b8a1d08b2 0x12d41e883e3039a 0x100419b803f080e)) (q (w 0x7364ae8a1b01a2 0x2a042d581c90bd9 0x1c9c4e887470492 0x21ec10885310e56) (w 0x2aac510861f0a82 0x12c22c8aa70762 0x10dc50e806b011a 0xf1c4d883cb1056))))) (q (q (q (q (w 0x193419b81cd0a9e 0xfdc25a86450c92 0x101c46d84010812 0x12bc50d895d01a2) (w 0x28d20e6c03f02b2 0x21ec48985430422 0x187c0ea834311be 0x2a9c55584cd0c22)) (q (w 0xdbc415808d08b2 0xf1c46c806b004a 0xd14252843f079e 0x56425784b5039a) (w 0x34420084070812 0x73601f895d1436 0x254c51883e91545 0xcdc1a284091056))) (q (q (w 0x12bc06884010712 0x7341c98a1b02b2 0x20ac2a784b512ba 0x12d401f81cd0726) (w 0x286c4ae80d10812 0xfe4ae80d108e6 0x1d8455b89fb148d 0x8f4044808f012a)) (q (w 0x3e456f40d1807e 0x55435d8ab682b3 0x344523849902b2 0xbf453941cd807e) (w 0x291c48384950fc2 0x3440e6819083ab 0x64401f41cd807e 0xc3c21f41e981a2)))) (q (q (q (w 0xe0e07f89a4841b 0x55c51c815312ae 0x21ec01f81930322 0xe9605f81b88713) (w 0x26921e0c0d10711 0xf8e068803f15d6 0xac57d8a8f0715 0xfc00280ff005a)) (q (w 0xfb607c88b287d3 0x34401f83e907c6 0x64c1e082d7039a 0xf321f1c0d1007e) (w 0x15c1c5436386c6 0x10be4bc83cc8827 0x11661a58ae115f6 0x11ce0688193007d))) (q (q (w 0x15c57d834907a5 0x269424bc19100b2 0x11cc1f4810101f2 0xf0416b83e312ae) (w 0x34601f80d1039a 0x64407f8155156d 0x291c01f81590326 0xd9c1a941598932)) (q (w 0xf8e56e84408783 0x2ada257c22b1495 0x291c01f815502a2 0x6dc0da8250896b) (w 0x12e41f481928973 0x7a40ab815502a2 0x7a601f81cd012a 0xfa604a80ff08b1)))))) (q (q (q (q (q (w 0xf2c1a4805b07a5 0x125c4134459879a 0xfa4239810101f2 0x73404a81e91162) (w 0x34601f80d10956 0x209a0e6c08b15e5 0x16ba0f4c0ff01f2 0x7a40c9818f089a)) (q (w 0x291c1a4803f039a 0x7ec0f2447392ae 0x271a0f2c4f709fe 0x64c0c785af0122) (w 0x34401f84978202 0x142e2398957148e 0x63c09f81a70fbd 0x16bc04281e90f2e))) (q (q (w 0x255c523803f0116 0x16442b345459186 0x232429fc53f0c1e 0x192432682430422) (w 0xce427784c110f2 0x26e44988b29039a 0x193415c82a70d56 0x211c0e986450c92)) (q (w 0x16402b819301ae 0x1acc17245518322 0x23242b3c2110486 0x27dc13c88cd0c2a) (w 0x21e42a8832105ea 0x3fc0f4812913e2 0x15140c9819101ae 0x2afc285886103a6)))) (q (q (q (w 0x1924326884708e6 0x291c068803f0c8a 0x159c46b447392ae 0x27dc13c88db0c2a) (w 0x1924326832105ea 0xe2406888490c8a 0x64409484730956 0x133c29f450b807e)) (q (w 0x16402b86151652 0x15161088242899f 0x1aac4dc84cf11ae 0xe2428582b9054e) (w 0x3e44dd89a50322 0x1914324864d01fe 0xfc52383b312ae 0x12ac42481d309b6))) (q (q (w 0x91a1c4c0d108e6 0x2124324864d1372 0x84446b44cf81a2 0xbd430a82e509b7) (w 0xae413c832111b6 0x1aac35b82a70552 0x16bc0948a39099e 0xe240c9818f00d6)) (q (w 0x74c01f86450c9a 0x34423984ab1092 0x142e30a88d68713 0x9e4108855191b6) (w 0x212432682e305ca 0x9e446d456781a2 0x237c15c860d0546 0x159c17a82fd0642))))) (q (q (q (q (w 0x1f8426786ab0d6e 0x16bc0948a39027e 0x35c0c9818f00d6 0x191432681d30712) (w 0x34423984ab1092 0x11340c74389807e 0x1aec4d244cf81f2 0xd240e684cf0b5e)) (q (w 0x12ac4ab8a47007e 0x34424b44cf88e6 0xfc2678957148e 0x125c1c48862892f) (w 0x11cc25584cf157e 0x11ce0aa8a668713 0x186c24bc4db10f5 0x2e9c15244ab8c3e))) (q (q (w 0xb840ea8480899f 0x7944cf8437068e 0x2b8c12288d50d2e 0x34442486490c9a) (w 0x40453880ff01ae 0x12ac2668499007e 0x12dc30f887b0c36 0x2adc02a861714de)) (q (w 0x40407f80f914e2 0x3444248389031e 0xfc0ac806b0932 0x193453f824483ab) (w 0x11f422044ab8c92 0x12d625a81890052 0xe2424c815903aa 0xb41e78159807e)))) (q (q (q (w 0x64c1c4819108e6 0xe240c8847f007e 0x1c9429941d5807e 0x11cc1f6818e896f) (w 0x24404589a50712 0x56601f815903aa 0x74c54086a90551 0x1e4a0eac6450c9a)) (q (w 0x1ee403d83ed8352 0x269a239c0ef103e 0x6a400844db84f2 0x1eec07c87ae8acf) (w 0x40452b89bc8b0f 0x13fa2c8c03f0312 0x69439945958692 0x16962c38a610b37))) (q (q (w 0xcda2d7c9930551 0x2d6c4c245c5868e 0x64c0aa815108fe 0xfc24c89c10322) (w 0x79223fc38902b2 0x75437e84998692 0x35c2c8881904f2 0x1c340dd806b01a2)) (q (w 0x186c3ac82110c2e 0x24404589a7136e 0xe2423f89fb0c3e 0x12ac40c40d1807e) (w 0x3440c789ef0252 0x269c3ac870d0422 0x187c4db808b0122 0x11fc4fd86170c36))))))) (q (q (q (q (q (q (w 0x346035803f0712 0x11fc1c484b5007d 0x9423941d581a2 0x12b406881d5031e) (w 0xe2423f89fb02b2 0x3fc2d240d1807e 0x6440c9815501de 0x56423f89fb01a2)) (q (w 0xaca01fc03f0712 0x2e4c0f381f7051a 0x16f4531858881a3 0x56630486050a02) (w 0x756191835b0681 0x90a1adc3a707e9 0x9e4151438993a2 0x2b442178b2287eb))) (q (q (w 0x10c44a0442f8692 0xe341e544318836 0xca42698a4a88e7 0x12ae1a484fc88ff) (w 0x12d61b88369087d 0x91a2c8c1d30989 0xa41e045a580e2 0x2e4a1e0c441087a)) (q (w 0x1cc22e6c0d1004e 0xa427f45d58886 0xf6c4dd45ed804e 0x25c428845ef87c2) (w 0x2c08345118662 0x72403145f7800a 0x2744339824305c2 0xac407e83a480c7)))) (q (q (q (w 0x74c46a45f9856a 0x17f628b84f88bf7 0xb82313c1c90485 0x18be189827105ee) (w 0x18aa29dc53b072d 0x130c2d346318a86 0x1c403b87848c67 0x1ff403687928c7f)) (q (w 0xf6c2c6463f8c7e 0xc7418c87f68c8b 0x17ee2fd88628cc7 0x1a1233fc0d302f1) (w 0x13941db46839572 0x190433786e10b1a 0x1c32272c64d0c96 0x22346c00d0012))) (q (q (w 0x259a347c25704a6 0x269a348c25704a6 0x269a34fc00d0012 0x23c0c946a18626) (w 0x1a844e446a781d6 0x1aa64ca87f68d43 0xeea359c31916fd 0x1934325846f103a)) (q (w 0x1b1e1bf83db0d87 0x1b3600881a70e65 0x15fc1808319172d 0xc6c18b88588aff) (w 0x1b4e0d3878e8da3 0x20f234fc00f0d3d 0xc4c18a859d04a6 0x6e417946d7858e))))) (q (q (q (q (w 0x1a9c0c8824d0112 0x1b1c40f424d93d2 0x12e43ac806b012a 0x44399848d0c3a) (w 0x54c09489f10e3e 0x27a412686a70286 0x1baa126c25904b6 0x934347800d001e)) (q (w 0x94c2ae89e10636 0x206c18f82cf058e 0x198c5a2424d8dae 0xbcc30c828a8cc7) (w 0x123436388428517 0x26cc427806b136e 0x3ac309861d0326 0x50c4238a190faa))) (q (q (w 0xa2c094815702a6 0x27a45cc88510cc6 0x2e5c118825f0f16 0x139427546c78cc6) (w 0xdfc48685030986 0x1d943b6886707b6 0x12342a685ed10ba 0x21a443684cd0122)) (q (w 0x187430c819313c6 0x192c32386410c26 0xdb443087d701d6 0x27a414581570286) (w 0x98412f886b0f1a 0xc642ce886f0462 0x206c12686630d8e 0xb4c163831f0dae)))) (q (q (q (w 0x69c3ec424d859e 0x1b44354431f8f1e 0x11d420e840e89cb 0x2400686ea88eb) (w 0x114c36e83ba8a9b 0x1532354c3db06fe 0x1904354454d801e 0x652354c64d0c96)) (q (w 0x63a363c0e5029e 0x2540f346d781da 0x104c12846d9804e 0xd601a81208827) (w 0x1bb61ec83e11151 0x1bbe244848b0fdd 0x21ec0a9814f1349 0x1c0626f83c08deb))) (q (q (w 0x1bd2381c40702bd 0x1b62383c849062a 0x2dec3ea46d99646 0x1ed40d287d88e27) (w 0x1c1c38983150e2b 0xf040f0824d027e 0xadc5a581f70db2 0x4044f780c50186)) (q (w 0x1fb422787a88783 0x4045c283c08db3 0x21ea1e0c101031e 0x1ed43c787078352) (w 0x64c2db87008e33 0x1c15b8b931512 0x4043e981010782 0x22435043c18782)))))) (q (q (q (q (q (w 0x122c3ec471b811e 0x68c3eb471d90f6 0xed63c6818f076a 0x1f5a392c02b0325) (w 0x3fc1c382590aca 0x9343d981930322 0xc4c1e08315107a 0x20c07c83b48acb)) (q (w 0x1ecc2b2808f1316 0xf0418a883d049a 0x1c440e343b58626 0xdfc1db45658cd6) (w 0x1cbe09f8a3a8e4f 0xed412687070f69 0x1cc612c878e8e0f 0xed442c86b30e0e))) (q (q (w 0x96400843b58782 0x64407c80ff02a6 0x28ea383c3b50326 0x224008473f829e) (w 0x1c1c3a6c08f0106 0x1bda383c3b50e7e 0x1d562358339175a 0x223adc10113dd)) (q (w 0x68c399475d85a2 0x1eba3b0c1430ebf 0x3fc0a981430ebe 0x1c1c12681930322) (w 0x1c1a3b3c3b50e7e 0x23c12687af0ec2 0xed439f87670112 0x96c354871e8ec3)))) (q (q (q (w 0x187c4d1875903d2 0x1ac38386130c3a 0x2240478095103e 0x63c1da873f0ece) (w 0xc1c27341e98ec2 0x211c4298849089e 0xae442a87b110ae 0x27ba183c2f5049a)) (q (w 0x1c1e080807b00fe 0x244014820d0e01 0x1d860a9815713de 0xb242ae83191751) (w 0x1864207476785a2 0x1da6220843f0836 0x1cfc07f81930052 0xc6450c476f8c3e))) (q (q (w 0xa2c0a9876f06da 0xc04164873f0462 0x1d9e1da81e90ece 0x1dce423831910c1) (w 0x1dd650c83191391 0x1dee424831910c5 0x1bbc3ef849311a1 0x1e9c2df87a28ddf)) (q (w 0x1d6e3ad87748f13 0x139a3e9c6130769 0x215442984e7891a 0xed23eac7d510ae) (w 0x139c436476f8ede 0xc643eb886f10e2 0xfec3bd44e78faa 0xfec18c830687f7))))) (q (q (q (q (w 0xae417a830309ce 0x1dcc30c87670fa6 0x54c0c781010c3e 0xed439f876f0eb6) (w 0x404029828b03d2 0x1d6c0a9818f0322 0xed40f4873f0ede 0x21ac18c885083d3)) (q (w 0x217c18c8844860f 0xbcc05f828a87f7 0x198c0f483fa85e7 0x1dd439f83fa89cf) (w 0x63c331475b8cc6 0xfee07f83fa8ecf 0x1eca3b3c6630ece 0x198c3eb89810346))) (q (q (w 0x15fc13283030f1a 0x1aa430e884e8edf 0x1dbc18c878b1086 0xc1c0c8806b0116) (w 0x198c4f1826704ca 0x1d9c3ad861f0ee6 0x139c190857f060a 0x5dc30a886c8eb7)) (q (w 0x1d9e42e8865102e 0xdec3b7cb0b10dd 0x1d942c5862d0b7a 0x11b437b89970cde) (w 0x193432586410ece 0x21a4432881710b6 0x1e341ed86c30d52 0x64c035885d060e)))) (q (q (q (w 0x13f4433437b8cc6 0x14343b7433b8676 0x1cd4316858d0b7a 0xef436f89fd13a6) (w 0x12341ed837b0676 0x19043eb878d10ba 0x1ac183864d0c96 0xb02183c6630326)) (q (w 0x2a2401483070632 0x1dcc331864d0326 0x8041fd89e30026 0x139c0fa826704ca) (w 0x53c3ba81430252 0xbd4331815702a6 0x15fc0f6875b060a 0x49452e811e83db))) (q (q (w 0xc82183c0eb0066 0x1e020f6c4e703da 0xbc4128433b834e 0x9344ec832085e3) (w 0x1a3c0f6437b8f66 0x95c129854c87f7 0xdea2bfc1ed09cf 0x7b411e857f0636)) (q (w 0x198e0ff811e86f7 0x12e4361c1530321 0x1b1e363875b83da 0x187c3ac86a9104d) (w 0x1ac18289890c3a 0x8f412d871f0642 0x22404a881f0e9a 0x224352818e8ecf))))))))) (q (q (q (q (q (q (q (q (w 0x1aa44f689888d4b 0x96c38f861d0eb2 0x1d3440f86a513e2 0x224035824d047a) (w 0x1b1c4f481ed012a 0x1aa639f87ba8d4b 0x1b1e1298257001d 0x7b404486a90f5d)) (q (w 0x1aa61fd837b0d4a 0x1eba3b7c14f0321 0xfec1bd86a50d86 0xdec354876f0d52) (w 0xfee047876686f7 0xfec0f48107031d 0x7b40a18191011e 0x1d32083c37b0216))) (q (q (w 0x7b404780890ebe 0xfee0c8810706f6 0xfec0c9802b05e1 0x1d32178c1ed011e) (w 0xbc4399875b0346 0x7b408383fb02a6 0x1bbc515410786f6 0x41c36381ec85e3)) (q (w 0xfee2a18808820f 0x7b412c819d0f19 0x15fa0f6c31b06f6 0x13e2083c1ed020e) (w 0xdee30e8619099a 0x180c30283711029 0xccc40a86088aff 0x1a962bf85d9084a)))) (q (q (q (w 0xfca354c56f0b19 0xfba1f8c3f10662 0x20437543ef866a 0x140c2c4408180fa) (w 0x300437183ba87e7 0x16aa361c4b106fe 0x6a43d546c78e8e 0x1d7e53c87aa8eb7)) (q (w 0x149a3b3c37f08dd 0x17fe2ff820306e2 0x20023b7c2110a61 0x146c27c47738912) (w 0x237c32c88fc8eeb 0x24cc327477b940a 0x934091478b8986 0x80411a855c8fa7))) (q (q (w 0x217c1da86090642 0xc4c16b84e50886 0x1f561b78526876b 0xed4437844f10c5) (w 0xad21dac3130f66 0x4041e08193049e 0x1fc616486088783 0x3c3f9c1b50bf1)) (q (w 0x8d4347854d001a 0x22fa3fac2c90642 0x1eea409c80f0782 0x1eaa40cc8b3089e) (w 0xf04401881b889e 0xb5c3fa88131032 0xf0612b83b5062e 0xa323fac0f715d1))))) (q (q (q (q (w 0x20ae2d88813818e 0xaca40cc819117d 0x10f2416c43d1056 0xda45b04837818a) (w 0x2fc14648478872 0x64a47fc2b50562 0x40441649018112 0x21544228831170e)) (q (w 0x28443d88849089e 0xb5c22183b50782 0x7fc5cb43b5862a 0x3b40928321046a) (w 0xf061268443107a 0x2dc0b2833301a9 0x1f4c092818f0076 0x964353855d01da))) (q (q (w 0xf04190825704a6 0x93418983150886 0xc5c27343b5876a 0xed616b83b51422) (w 0x11621e0c3090a99 0x3cc0924459811a 0x9842a647d38066 0xb442a6482d84ce)) (q (w 0x245e30a880c9063 0x246e47f82eb0561 0x25940a9814f13dd 0x3c3ac49258202) (w 0x24ae168875d001a 0x1b6a499c14f1309 0xb4c59e46938d26 0x24e61b5803a8db7)))) (q (q (q (w 0x24f621f8125005e 0x24fe13382610ab9 0x254612f82650ab9 0x27224abc57512bd) (w 0x1b424aec0e501d6 0x31423a41ed83da 0x1676163859c88eb 0x2572040c0850101)) (q (w 0x12cc48746d181da 0x114e32984528967 0x1522487c00f12cd 0x194c56445498ca2) (w 0x257e0758bb292bb 0x73a38dc71b09c9 0xfc16041cf8bc2 0x6ce0d9847e8583))) (q (q (w 0x2eba23fc56d0c89 0x1422c4645800e 0x19b6329866c88b3 0x24da380c0250e01) (w 0x194458949378cae 0x1cf6258873c92c3 0x249a4b3c65316ed 0x135c5de49278cb6)) (q (w 0x1b0e2b986c289af 0x6023c5c5710f15 0x19241dc41818aea 0x192632b8bbe8773) (w 0x18a0acc65302b1 0x17941494063862a 0x26c002809c8527 0x27630f87688137)))))) (q (q (q (q (q (w 0xc1a3b4c5750edd 0x15cc39e4307800e 0x1dbe25689268e7b 0x1e2a493c4b1162d) (w 0x194c0c0478b8bc6 0xee631e83b88303 0x11de02c8477072d 0x25ae46f819b0fdd)) (q (w 0x111a4b8c02517b1 0x1e3412683210a4a 0xc5441e825704b2 0x9643c684630626) (w 0x218c1898315107a 0x1ac54243138626 0x118e26184ea888f 0x25d645783d90f4d))) (q (q (w 0x25e63c183d90fb5 0x2e5a4bfc711098d 0x1c0f34987858a 0x2112146c91b051a) (w 0xd4c21f498b83d2 0x266601282b4932b 0x6d24d6c13f14ad 0xa4429349af801a)) (q (w 0x140c47e49bb89f2 0x1b9c52b49bd91d6 0x5040c849c181ee 0xcea4e3c089138b) (w 0x20d4422433b834a 0x261e4c38320906b 0x20d60fa88350569 0xc4a48dc1f51235)))) (q (q (q (w 0x20d618a82d7106a 0xc5441a8b09172d 0xc5416b8a111316 0x16407e87f2862b) (w 0x6d23f9c1910326 0x94241ac5f903be 0x2ca402d89d7055a 0x3f425c498b95aa)) (q (w 0x3c3f949cb81ee 0x25412b82530626 0xc5412c87850f26 0x272c0c947f3862e) (w 0x2b543f9898b13ab 0x9643c28793012a 0xc4c18b83e107ae 0x27523f9c3d1062a))) (q (q (w 0x3f4008498b812a 0x1fd24eac193160e 0x27564ea874d049e 0x25412787f5103d) (w 0x3f440f49d9811e 0x27644c58193160e 0xc5418989d507b6 0x22ca4c5c31504b2)) (q (w 0xf6c4518b2912ca 0x262c04482590f32 0x1fcc1e883150626 0x1e641ed88a29317) (w 0x2766041819293ab 0x2786049808d0dd5 0xc5c3f9898b1005 0x262e1e083208fe7))))) (q (q (q (q (w 0x278e18b84e70629 0x27b6473850311f1 0x1a3c006800f0971 0x208a4f9c25304ae) (w 0x1bf24fbc25304ae 0x94c347800d001e 0x250a502c2571403 0xed432586470c82)) (q (w 0x3c3a843b58fe6 0xb243f9c009001a 0xc4c4a1c1fd04a6 0x3dc3734a0b862a) (w 0xc4c00788348dcf 0x95c1298a0b13c6 0x94c0064a0b862a 0x282e505831504ae))) (q (q (w 0x283e4f189010629 0x28140f0890f056d 0xc4c15c83b50a06 0xc5412b82531416) (w 0x93c373818a876b 0xc4c1da82b5106a 0xed6507831513c6 0xc4c1da81011045)) (q (w 0xc5412b825313c6 0x22f42df88c0876b 0x282e0f482b293c7 0x23c507c00f0e3d) (w 0x27cc12d825704a6 0xc5448083b5062a 0x240408088ba9203 0xed418a831304b6)))) (q (q (q (w 0xc5c18a83b5153e 0xc5620f843c8627 0x2e5a18bc9a10c59 0xaca1dac82d063a) (w 0x99c1da490181ea 0x1a321dac25b04c2 0x3c3a889a30b7e 0x27ca50cc009001a)) (q (w 0x3c0dd424f849e 0x26ea50dc009001a 0x3c0da4a1d83c2 0x23ca512c00d1443) (w 0xd42515c8f70b7e 0x41c2724a2f8456 0x28ce132854c9463 0x1e1451ac3210602))) (q (q (w 0x93418987f9034e 0x1fe251bc8030f56 0x1eac1268313167a 0x28ca51bca370f9e) (w 0x200c0d4878504be 0xb241904a37946e 0x11041b38ad29473 0x184c4084a3b887a)) (q (w 0x26660138998947f 0x29063288b410a91 0x290219ec33d0fe1 0xcac3044a418bba) (w 0x290e168851b0c06 0xefa522c2790549 0x1ed2523cc010dc6 0x161a529c313020e))))))) (q (q (q (q (q (q (w 0x3f43d7458781fe 0x15b44fc4a5981ee 0x3c3d749f98ade 0x1d6252ec009001a) (w 0x299e007800d0012 0x6de0078009036d 0x3c0068009103d 0x22940e9885c94d3)) (q (w 0x15e42ba88e294d7 0xc189883e94df 0x29ce09587de94e3 0x15d410884b712ad) (w 0x145c4df44b78626 0x169c3a2824294eb 0x29e64e889568e8b 0x13ac2d38501067d))) (q (q (w 0x130c0e989310e8e 0xb8437e86b70d6a 0x8f42ba821114ea 0x9e42f2829d0626) (w 0x29f612d8b96867f 0xbd43078a67067e 0x183434683050d3e 0x3c00680091436)) (q (w 0x157219fc3210616 0x240da833f0562 0xc2c006890f001e 0x1744301433f8642) (w 0x29fe26188c68ba3 0x2a06451837f1185 0x2a0e189831910b1 0xcfa539c13914e5)))) (q (q (q (w 0x15e42a2433f84ce 0x9e415186ab1372 0x151618c85e703a6 0x1a7c2a2860f1255) (w 0x1bf4306868d0c26 0xb44164855d0572 0xcfc1688009067e 0x3c19f82d1001a)) (q (w 0x8f453a833f05a2 0xcfc1688a1b0592 0x98419f82d114fa 0x1aae2f388e6867f) (w 0x29f642c821110d1 0x3400780091349 0x3c00486cc950b 0xc4c1fa4a8b801a))) (q (q (w 0x4c409c87ce87eb 0x1c9e2b98726951f 0x2a460ce819f0f31 0x12fa549c00d0021) (w 0x1bf254fc44f0cb2 0x2a86006800f0012 0xeea346c00f0d19 0xc824c8c2451322)) (q (w 0x2a12146cb67051a 0x18a551c26104ce 0xe243424aa79786 0x1e7c0d387e68713) (w 0x29e653c86849557 0x2abe18986530c9d 0x91c1218043095d 0x12be18987088087))))) (q (q (q (q (w 0xaa2384c4250bb5 0x2ade18980ab04ee 0x138e27181f10a29 0x13640f78297037d) (w 0x2ae616482b0852f 0x91a55dc51b04c5 0xc7451b4abf8396 0x17d427083f49587)) (q (w 0x248c34287530d5a 0x18444584ac98626 0x2b362f288bc9597 0x255c43481d311c5) (w 0x15d44534ad7848e 0x150c3b44add8af6 0xc4c08388748ed3 0x194c1ed896e95bf))) (q (q (w 0x17e02f846e95c3 0x1b2a49ac9350be9 0x5044c2448f891e 0x12ec4ae46cb8322) (w 0x123e248848e95c7 0x75a0e3c70f038d 0x5e1218245002e 0x16241ee822d0aa5)) (q (w 0x26ea0ebc56f0d52 0x19aa116c4f90402 0x18a2248c2bd0576 0x50c0184553891e) (w 0x18a609f89e68063 0x1a263328689002d 0x2b96244861b1161 0xf9645e89e307c9)))) (q (q (q (w 0x14c2573c0830321 0x15a44b74ae9955a 0x2bce0a08afc92df 0x1972580c39306a9) (w 0x76c3ba4b07826e 0x150c5748aae8eeb 0x4d43424b0b8ad2 0x283409c84ae826b)) (q (w 0x275a506c7ff1162 0x3940c649d78252 0x2c4e1848822831b 0x2aba58bc6151171) (w 0x38432e4b1b8cde 0x4e430b88b0963b 0xc4c16d86c0964f 0x2cbe20b85ce85b7))) (q (q (w 0x2d3a598c60f1171 0xc4c5584b33827a 0x24141ad83ca9563 0x2416185882286b7) (w 0xc4c12182a105c1 0x9dc55b84ae8543 0x2ade18986850d5a 0xa8634a86b10541)) (q (w 0x1e52358c575162d 0x22cc1358b378342 0x21143ff856f1176 0x72c1514b3f93ee) (w 0x2c9c1724b45857a 0x22e41088313164f 0xc4c32a8a78968f 0x2d5e1898242969b)))))) (q (q (q (q (q (w 0x9dc5a74b598422 0x2d625adc3130266 0x1d432e86650396 0xbec5ad8b4d00e6) (w 0x22e4108862f168e 0x208445a888d0c2a 0x27444fb884510be 0x19544ac86850ce6)) (q (w 0xc4c01f88c11166 0x6141544b4790ee 0x72c0d94b4d8492 0x4dc17d8b4d03a2) (w 0x18bc5ad8b4f05c2 0x1a1433986ad13a2 0x186c5064b5b8626 0x37c07081b2941b))) (q (q (w 0x74c56482a9057a 0x9e418986850d5a 0x19ac0e583f4857b 0xaf426287110922) (w 0x22d42948a0d05ee 0xc4c34286ad1042 0x9e45ad8209041e 0x84445c42bd8ffe)) (q (w 0xf9413c8b5b057a 0x1d1c5a388bd13c6 0xc4c45f89590ef2 0x21dc4fb884510be) (w 0x22cc32a803f0ffe 0x2c9a15ecb3f1182 0x9141898697133e 0x97c4114b278626)))) (q (q (q (w 0x1e545adc265168f 0x27dc4228b2700da 0x4cc5834b2790ee 0x67c60d87ba960f) (w 0x1992593cb2705ea 0x37c070865d157e 0x22d44468187157f 0x84458b4b5d9042)) (q (w 0x211443b8b27162f 0x1992593c8b313ee 0xbec0e881cb160e 0x2d3c170862f169a) (w 0x1a1433986ad13a2 0x283445c4b638626 0x195413c8b630422 0x223445a88210ffe))) (q (q (w 0x2d965d383f4941b 0xbdc16e8b5d0482 0x83c1048a0d05ea 0x19c44e886ad16c6) (w 0x2b3413c877d0d0a 0x2cfc15e8b27117a 0x223401f88b30caa 0x217c1898821116a)) (q (w 0x21dc46089f7108a 0x37c58e42bd8ffe 0x7440e58a48941b 0x91258ec209041e) (w 0x12fa593c6b10626 0x1145244b3f8896 0x22c40e881cb158a 0xbec3ee8a610486))))) (q (q (q (q (w 0x27fc17382e505fa 0x22d44468b2700d6 0x267c3be86f91042 0x1ac434289d11676) (w 0xc4c4598655007e 0x211458b8876808b 0x211442f804513ee 0x230415e887713ee)) (q (w 0x208a58bc959008b 0x2d761338b2784c2 0x2dae2b78b699176 0x90c36081d101c5) (w 0xc8433282b90cf2 0x18bc17082f505f6 0x1a144e88b3b133e 0x2b9452040e38626))) (q (q (w 0x38c10882dd1172 0x5ec41088b50162 0xfc34286ad168a 0xc4c13c88b30caa) (w 0x1a8c56484c481c7 0xbdc19086650572 0x2ac4108820905ea 0x2d1452680e3169e)) (q (w 0x1ab43a983e50b52 0x1a14491899f14a2 0x278c13c8b6b1676 0x22fc4ac8b17117a) (w 0x217c1898821116a 0xaf443b89f7108a 0x23044598655007e 0x12244ae8b6881c7)))) (q (q (q (w 0xa843b243e59162 0x1ac445c861707ca 0x97c55e42a190be 0xb4c16887bb1046) (w 0xa841f2c2f50642 0x21dc30a88b90422 0x230445989f7108a 0x1a0a022c04501c6)) (q (w 0xa8618985750422 0x18be4cf8b6b1675 0x111e12384470551 0x111c0e881cb1495) (w 0x274c356862d0b8e 0x2abc59d86851372 0x8245ae88bb0ade 0x4f409d862f05c2))) (q (q (w 0x22d444688b10912 0x9e432a83131042 0xa8445c861b0252 0x195456688bd04f2) (w 0x2ac209dc03f1166 0xfc189813b0c5e 0x22f456688b30caa 0x22cc071804507ca)) (q (w 0x27dc422885f10ee 0x73a022c2bd1182 0x9dc524866912fe 0x4ee306804481c7) (w 0x16aa09ec13d1595 0x13140e7c5a7165e 0x19ac35182bd8e9e 0xa8459843e58cca)))))))) (q (q (q (q (q (q (w 0x4ec45e8acd04f2 0x2cc2223c85f10ee 0x83c59945c78aea 0x170405683fd0cce) (w 0x2cec52885a70b56 0x1ffa317c6cf0626 0x4a406b81850316 0x15e45ab418b80d6)) (q (w 0x54123467983a6 0x6412346838af2 0x124438884c709de 0x8240718683054e) (w 0x22d44468679041e 0x74c2bc83131042 0xaec3418a4a81c7 0xa8c154820f0412))) (q (q (w 0x22d444682e1168a 0x12460e983131042 0x2d64248827901c5 0x267c4e886ad0e2e) (w 0x2cec3428779156e 0x38e189857903a6 0x1144fb85c71089 0xaa40c582468923)) (q (w 0x169a263c31304f2 0x1c3c0df84c50b86 0x1a0e15c8b388cf3 0x4bc05587dd0d82) (w 0x131c0e886790cce 0xb845a2820f0412 0x22f413c8ab10542 0x29444e886ad0c1a)))) (q (q (q (w 0x124459d8685133e 0x208445a888d01c6 0x211442f88770626 0x256401f804513ee) (w 0x2ae45988bf0cb2 0x27dc422803f088d 0x2ac19f88bb0cb6 0x199a055c8b3008a)) (q (w 0x90a039c07500e6 0x92203ac3130412 0x1a144e88b4f0316 0x1ab45b240e38626) (w 0xc4c45f86590d0a 0x1b141a0424385ea 0x75c1eb83df0e5a 0x196c2bc84ed0d52))) (q (q (w 0x1abc06c82c28683 0xd0428386810086 0x15e42f38247002a 0x38c108829503a6) (w 0x1cd403a83f50552 0x248c4e886ad0e2e 0x22ec32d86850ef2 0x9e412185e9067e)) (q (w 0x15e40e9813b117a 0x208445a888d0bce 0x211442f88770626 0xfc022862313ee) (w 0x22f2021c0ab1166 0x124412182c38c1a 0xfc45980ab12b2 0x90e022887710be))))) (q (q (q (q (w 0x4be35e812f05fd 0x27440c5c18b0489 0xc4c13c8b4f0d0a 0x101416d42ff8cb2) (w 0xc4c13c8b4f05fe 0x19aa17fc8bd0cb2 0x13142d487110b86 0x294433c862f015a)) (q (w 0x1b021a0c3131676 0x19e43338341174e 0xbfc108820f0412 0x72c30688bd04f2) (w 0x2cec528824303a2 0x22fc4ac86590922 0xc4c41088b5111a 0x27dc422885f10ee))) (q (q (w 0xbd4459803f008a 0xb0a121c0430156 0xaf2161c85f04f2 0x283403c42bd8e22) (w 0xf5c1f0872d002a 0x7cc12386a903ae 0x83c15e86770cd6 0xaa414a80e30422)) (q (w 0x22d444680750546 0x274459d8a511042 0x248c39a86850d5a 0x62a00ac65b0626) (w 0x2ce43ee40758626 0x208445a866b05f2 0x16241af851480f3 0x6ca071c22f0b16)))) (q (q (q (w 0x4f40718681025e 0x1e4390874f039e 0x1d416d82b9052a 0x217c41088b5169e) (w 0xcfc45d85e90c46 0x1cd434289d114a2 0x171c59d82c31246 0x2b452240758626)) (q (w 0x13143888669052a 0xf9414c85a70b52 0x1d4108820f0412 0x22f400a81d10396) (w 0x294435682c30276 0x22d44468b3b0d0a 0x217c43b83131042 0x17a4055803f0c46))) (q (q (w 0x27dc42280430b8e 0x90c19f88bb0cb6 0x2b3200ac8b3008a 0x11442f80150c1a) (w 0x10e10882e0802b 0x22f2022c4c31615 0xdc410b40758bba 0x2ae4f585d100f3)) (q (w 0x38e0bc842d0bad 0x4be28189450d51 0xc4c4ab806b0325 0xdfc559413b93a2) (w 0x76447f413d8af6 0x6ce26e85888317 0x73e00a82c5168d 0x73c19082651625)))))) (q (q (q (q (q (w 0xc84132890483af 0x28a447141cf839e 0x122446741f392aa 0x24c128421791fa) (w 0x90e2b488ca845f 0xaf62b985691151 0x1e82161c3750075 0xb6e376879307ae)) (q (w 0x6da17cc65311b1 0x74c4e641b7801a 0x1a1217fc5e70af2 0x15bc45443418bba) (w 0x6d4158435f8af6 0x1e9c244879686e3 0xf963b9881086eb 0x17ca216c1dd11fd))) (q (q (w 0x1fb2223c4d909aa 0x1822248c7d70bc2 0x3c54944c78a2e 0x1c0b044d58012) (w 0x33c0b84515800a 0xdc60dc83708b53 0x26922e3ca6d11dd 0x12ba0a3c14b028e)) (q (w 0x207a257c5e504f2 0x1d445f462f81d6 0xf561ea8b3e80eb 0x5de237817708d9) (w 0x19a6211842b0241 0x34004800f0e65 0x19de0a08b2c8cd7 0x1a060068009141d)))) (q (q (q (w 0x6da351c13d1011 0x179438642318462 0x1574004800d001e 0x20342f287f68d5f) (w 0x17942f188668d63 0x1af4355886c8d7b 0x1b160e984628d57 0x23c4476833f11dd)) (q (w 0x1bb61308a1a8d9f 0xb3c2ce85e10fe5 0x233c2f088608e23 0x66c0d087828e43) (w 0x1d3e0d0879e8e5b 0x23da3b9c1a10f1d 0x2042410c65b0caa 0x844476485f92d6))) (q (q (w 0x178447e48b59106 0x1c40c048bf90e2 0x2416451879913aa 0x1fe24a2c72d1539) (w 0x20424aac87500ee 0x604405496b88a6 0x25124bfc7f91022 0x178c471499f967a)) (q (w 0x41c5418a70939b 0x200c10987e093c7 0x6843c94213928a 0x15bc38f49eb8ffa) (w 0x21ac2f088f4941f 0x1ecc2f387c29453 0x3400488269493 0x97c52e4a4b801e))))) (q (q (w 0x67c0cd87a894db 0x1eea3afc75f1507 0x6a43c147bb957a 0x19aa19dc33b0f52) (w 0x1e3a549ca5d034a 0x9ac3404a9d8352 0xa0c19e4ab384be 0xa0e16281f50402)) (q (w 0x1e023adc1a10eb5 0x2ade3ad8785033e 0x16863ee85a11171 0x228645080710f2d) (w 0x22c446085a110ed 0x1ee40d287da8b43 0x1ef424487cc9163 0x55ec3750352)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,95663820357678),(4,11544100999),(6,11544101003),(7,11544101011),(8,657604719695413264),(10,14362820790),(11,6126015642295127726079916491751464),(16,12617851033),(24,932347937874485393),(26,7969898747490334834823),(30,7674741834561635860620),(31,95),(32,21269615559050744215698446167692501023),(33,94904624722236330264117295),(34,2535593389066516912761321021726762),(35,990895283725639828),(47,1906774311216278323433512003518490),(49,1072111691360845350930693349418),(57,122406174417886809864421391),(58,136355683942519),(60,131957033582809),(64,932325396946477086),(77,927837191354318991),(78,968382784086392978),(81,8855265913380808024201),(82,14352080331592878678034),(85,9335174031211019157688),(89,995415378108162204),(90,544757393989323757898312097932),(92,116560246309013),(104,599232499111764944048062873734),(113,74962440810695195232542860),(131,12550848575),(151,21270102396308701303083687392406126639),(154,2596440616365613470554450263621658),(157,15975596522643776823343),(158,109411771653779054783848495),(163,842259452384034912),(172,616559428347343398083524132924),(173,981886983952629915),(174,2596428236965589632699067462369294),(187,470969905499491962500187657180306317983750),(192,309519165923712735831820460046),(197,8929061902373466005673),(198,716158662683549838),(204,702645114417438744),(213,80273610948643),(217,911162558931101607240500306019),(218,91819019944070),(219,11544125608),(220,98416089710726),(221,124804368777350),(223,14905419600110310195234),(224,92918531571846),(225,95117554827398),(227,222109000056931),(230,113812742332555),(231,139102583734417),(234,30226244894692669781499910),(235,117660227707025),(242,8523413684433464967302),(243,1035923583082487942),(244,118209916428351),(245,1035927981531652230),(246,12214329375),(249,131957100691567),(252,15705358563),(261,2170465435547780508135207559380998),(262,73148055835491134084399250),(265,10604478608),(267,9298276025712023183453),(268,10994736874783114616842),(271,1058448728514674830),(273,1053944579064430763),(274,1053937981860438154),(275,1053944578930204810),(278,1117024664487215270),(279,932341341542989959),(280,1401000),(285,66498447057536491931697290),(289,1080983764786307162),(294,12416393279),(295,1433767),(305,136904768684201),(308,119309226336310),(318,13761568335255637671942),(319,136355549880537),(321,1135044007845879977),(323,102266796662930),(324,133053390700723),(325,6936818044912077586578),(326,73148498426729669506482344),(328,127008761258150),(329,41376927422658410936198717563786805270),(331,14905496164052754554914),(333,127243722429311588778786836),(336,316948317316762585062955171887),(350,131955220668523),(352,138554572652590),(353,1049431081818857606),(357,932356186828841099),(358,9187564043225576104141),(362,136352059801752),(364,1121523865061097589),(365,1080977169931051089),(376,138553096110173),(377,6936818044912077586583),(380,131950053400672),(383,38689426680319771282890766),(387,6789163014883785252999),(391,1089990971155439762),(393,516155),(394,1103500670391722134),(395,12802616916633994362940),(399,837755302262349882),(405,138554908754137),(406,932356186829086859),(407,14794739153262386675778),(413,85772108693601),(414,9298280542513306992823),(415,16980582641),(416,130568711429861604726652990),(417,1044962122311327951),(424,2028384577127457100133599765872650),(426,116009685147786),(429,8855432564711244300430),(430,1044962122311057582),(431,131955220668463),(433,70730204160228680669446282),(434,127007620407462),(438,6899902026121131114550),(440,828762946549137542),(442,9298140877039728304144),(445,127558852501670),(446,1058460275534053515),(448,104575551798932480008347677),(449,7932816107058786025568),(450,12175328513094859710474),(451,6715331001493094449206),(452,316948317427443050603918737446),(453,8633913992245169733770),(456,1089998118115131558),(466,98416425255046),(468,1040450275608486035),(469,9298244509318241820880),(471,132505379938511),(474,16174530623),(476,2535600816706752643054070257090622),(480,851272699154243614),(489,8486322025257252274310),(490,871548477747684348347361648713),(497,8486470663288824971398),(498,9298140884736309698590),(499,21269879237803836422929534593696055310),(500,968387731083485319),(502,927820694585720857),(503,959381633421082768),(504,131955422773392),(505,111225898316026438419841127),(506,93696104969681552993083430),(508,87421510344839),(509,8633787863964255625246),(510,1522266157712302098),(511,1522279351851835410),(514,499769),(521,8633913992245169840270),(524,1094493471136735379),(531,8929206035155875692742),(534,8929264565456276480169),(535,1040449725315334286),(536,977399330801049742),(547,13872528070710259392600),(550,1040449725315375251),(553,1657393389933256784),(556,7933036814229268979851),(561,886400735683257500131486654502),(564,9150666051479267909830),(569,936862535705018507),(570,133055739748507),(571,1053963822531436699),(575,13577380161131920351249),(583,122408351372412926619615298),(584,1116992773615968284),(586,139103053766856),(587,1053944573828915243),(588,69823804979453883109982342),(594,1085485721589465289),(595,138553297944732),(596,1139513520330776700),(597,1044962121573064870),(599,316947410733078338533331492890),(601,12765561280205473407007),(602,128107534688406),(603,3984978645767281827854),(604,788210208669253766),(610,194620672491619),(611,1121528813870317752),(612,136355079839911),(613,1094493471136465043),(614,16242262243),(615,93698687527364320412712982),(616,70730683825120790760251596),(618,94569275457552),(619,2535581007851665260734022372622370),(621,56220437682920203387068467),(623,1040449725516931207),(625,13282196230454150496295),(626,102266796490815),(627,11745345566),(645,16308322400),(648,8634058129426230091926),(649,936862535503929483),(650,981886983952621703),(652,972895730300936330),(658,851280396406726710),(661,1040450275608019079),(667,8966158069548157419667),(669,1022436975872401546),(671,1058470171273412778),(674,34760565381055563587575855),(676,14020088512500852293692),(677,124826313759667769133744190),(678,94569275572254),(679,972895730972352647),(680,7651278944),(681,67299874919211186969567708760530026562),(682,2596440618179777179421165010698302),(683,972895727683551367),(684,113812742193227),(685,121510599155912),(686,100067102228534),(687,100067236438150),(689,111830250545372059864416338),(690,282281160255261575416230772770),(691,5387097863744826122265),(703,9187577558973266985127),(704,12215181455),(705,100066161770513),(707,7932816107608877383704),(712,13060772240176380764199),(714,1040455773166624934),(716,6715330994895218917430),(717,5756041752418271895577),(718,101716369547318),(719,132503365402640),(720,777502515631912663149721124911),(721,8080651300866537078923),(722,91277958020419177368829969),(724,8117526745474831425676),(727,127243796225294532914495510),(738,1040449725651321031),(739,9150639005139001606187),(742,599232499111764944048062873743),(743,13724936103172250435636),(744,1139547611231748280),(746,118207567044679),(758,127008760782983),(759,48060188423039454460649489),(763,963870386017198219),(764,828762947891486858),(765,1035927976296177703),(766,1121528813870399654),(767,131957033476281),(773,968388282986668167),(787,11142585582135640711210),(788,87421711753363),(791,62265546463902608049389646),(792,114852675792886373922201660),(793,111829992268435379989569586),(799,927828394320977935),(802,8929264565456209174663),(804,1020099166731137257682879840336),(807,15643415500136571977790),(814,14351864145614343323654),(815,8486466158039661658246),(816,1974411),(817,828755250437603476),(818,14315123789751604543522),(819,14942159955973048975366),(820,995412625906122888),(821,94569275555868),(822,309519165923766777377276010522),(823,3481969),(824,3514655),(825,3547451),(826,15975375797879497375758),(827,716158662482206859),(828,4505254168113195908854473693717504993710637090),(829,1121530462063755417),(830,3547423),(831,66498742345054909268902028),(832,131952939434096),(833,16979828793),(834,15938563405315924803646),(835,96217939001483),(836,3367562266169254648034747179188135930823508002),(837,10884029409635961733186),(838,133052451061874),(839,1433735),(840,12013920402),(841,2711851),(842,3383599),(845,11179303434298860486718),(847,102266125484090),(848,6863008530825745580095),(849,7342811680216845032806332179537950),(850,76171514204273412018733223),(851,96217938993287),(852,13577380161131920359471),(853,133056343490679),(854,3547447),(855,1089971176925888631),(856,1089971175985963038),(857,102266258841655),(861,118208171458695),(862,126456051982451),(863,80273610948675),(864,2596440616365613470552250971996182),(865,2596448045517486203315688227454990),(866,7261394826717245441077138673819695),(867,15532689998047968116786),(868,3285353),(869,7895922622209901838470),(870,5756041755717075517537),(871,1053910490579599466),(872,716156463526002742),(873,837748702038147101),(874,80273610948709),(875,100615985512601),(876,9150287705671201398812),(877,136901748301977),(878,3023183),(880,3481935),(881,3514703),(883,828762947421692051),(885,711649014735487006),(886,16175095976),(887,1135026963334570077),(888,108203325476542386793103430),(889,3416411),(890,716157561896435770),(892,3514715),(894,1035908187906162790),(896,7933045820878834753671),(897,601703846640862854327546560650),(899,7932924197847889485967),(900,138555110105305),(902,1089951383434608754),(904,1116994423957430391),(905,783712107270774830),(906,837755302799220794),(907,3449191),(908,102264783110202),(909,6863008546769201127487),(910,837755298839748666),(911,1080944184179867760),(912,1117012566570098778),(913,3383659),(914,91819892392071),(915,100949253964441708053258310),(916,2974043),(918,85771571437599),(919,118208171581587),(920,102266325909520),(921,702641815480746012),(925,131957100232815),(926,32342381650910976496230442),(927,118210050646163),(929,124524082331790107717861432),(930,19608465982100990830618286664301494310),(931,3449203),(934,788217355763310608),(935,1053921484756230175),(936,1116972981198831736),(938,4036471886348476569751980345999374),(939,995414277253963912),(940,1053922586415644778),(941,86871619936273),(942,136901614207111),(943,86871888822369),(944,4908875494824631247585896018624655),(945,13577348635934796931113),(947,104576031423286146071388186),(948,109412398870107956040917039),(949,8929264583050610270409),(951,35667481079691966308540478),(953,837748702038147103),(954,1121523315976298665),(955,100617260703910),(956,15495841547546895564862),(957,16913465473),(958,15790989452726248390718),(959,34155733486843123370377230),(964,9298248963432396005392),(965,316947410622438425180156444710),(983,684627416971264024),(989,117657945899105),(1001,7969961814928823361671),(1002,1117024664621293736),(1016,136904768684215),(1017,136350985945208),(1018,100616455315603),(1033,133055068455091),(1034,1080992019110232231),(1036,136353804386393),(1037,5829855740962542395422),(1038,2842959),(1039,927821796849270862),(1040,138554572284001),(1041,14362706088),(1043,981864992377716826),(1045,134704335896755),(1046,16174530590),(1048,1121498023584841758),(1049,6752292044734167334958),(1050,6789226074074862731402),(1051,972895727415115923),(1052,11622025295916583190588),(1053,138550009200764),(1059,8597218685024632193230),(1071,138549069578364),(1104,8043708236831480209423),(1112,927827295346630734),(1114,8855491099955487432747),(1115,136354878636151),(1119,1135043457754038391),(1151,1089973376754573478),(1152,968375087236792473),(1153,14832836817),(1154,4178532942866659605908065628938287),(1155,121510733349021),(1156,131956831797359),(1157,91277957943849737030721553),(1158,3383655),(1159,12013895848),(1160,2941231),(1161,1117019159009239136),(1162,1117024659184681049),(1163,129203220398110),(1164,3449209),(1165,1089975026022015145),(1166,1094503917638443206),(1167,119311441690777),(1168,13872496542763753201752),(1169,15237587130514961842238),(1170,7932942225441410891910),(1171,316948317316753594907674402878),(1172,2596448046424512694996076985827384),(1173,1121524962492252266),(1174,118208171548814),(1175,8855148803293056737310),(1176,3481959),(1177,7896048724099583787142),(1178,2596448046424512695001574946619448),(1179,36574286196931022201487422),(1180,896308694488260742),(1181,9150666051479267770566),(1182,534855083523247080756565164176),(1183,16174727222),(1184,977397681265098894),(1185,101717107925112),(1186,86871888756833),(1187,116562259992721),(1188,954876934080757899),(1189,91277958128505568962666538),(1190,3023151),(1191,8855419025868775497821),(1192,12215001142),(1193,968386083359498375),(1194,7600896314764337471503),(1195,11142315339769518088206),(1196,136353804632183),(1197,136354878374007),(1198,14020088508102268911676),(1199,87421443252359),(1200,309521584070634995852476137528),(1201,932354533937168400),(1202,968374535870169230),(1203,309520072839573508968824930384),(1204,936862535705477259),(1205,111230473275189904399794206),(1206,14020088512500382261301),(1207,316950433342860874519413391422),(1208,118211594018951),(1209,37783396483988588098945080),(1210,9298086833846011830353),(1211,1139531662541144204),(1212,7600761199081552486428),(1213,1121523864993988761),(1214,118208171557017),(1215,41875550106091177529371463686063112206),(1216,87421510426678),(1217,113811198828698),(1218,117657543196806),(1219,846777346937946158),(1220,76168193357941247314985006),(1221,828754701017391134),(1222,851267201528725534),(1223,3514721),(1224,2231297813310500709282568720433166),(1225,3449143),(1226,69521204589668203077222534),(1227,3383643),(1228,101167351849095),(1229,1139531662541095052),(1230,2842939),(1231,842274295992418401),(1232,3121499),(1233,1134987379708313724),(1234,80273610948704),(1235,837749804301860922),(1236,6862904954082770862138),(1237,138550948855964),(1238,100615985537171),(1239,774711506092834950),(1240,1040449725382910154),(1241,16912449582),(1242,8043496567099238236206),(1243,932332543839166510),(1244,3481903),(1245,9150666051479267508390),(1246,9298276032309361516649),(1247,8560329705972183711912),(1248,101167351980179),(1249,93698576846899878155304982),(1250,87421711663243),(1251,96217939026059),(1252,819735405792378934),(1253,6752296548333794738314),(1254,1053968764628787306),(1255,824246153252077704),(1256,3547439),(1257,3416445),(1258,927820695659610193),(1259,932341340804661275),(1260,96217938968721),(1261,113810125045899),(1262,12685074607),(1263,14315123807345938333762),(1264,7637740263321761865758),(1265,100067235840063),(1266,1116992773750186014),(1267,87421510426771),(1268,102815008759955),(1269,927828394321387598),(1270,9150675058121249792105),(1271,824241204979908742),(1272,842260551895662682),(1273,1433742),(1274,136351656632416),(1275,1753263),(1276,5866749241205663326232),(1277,120410952949907),(1278,3383631),(1279,10670530575),(1280,126455582621798),(1281,138546787516462),(1282,15436472422),(1283,16644964481),(1284,786478),(1285,7932924208294122405951),(1286,117570471175457090184601610),(1287,8855094756801476681775),(1288,102266259619903),(1289,1080992564033478686),(1290,1040432130981970062),(1291,886401642488316187993707167782),(1292,9298276038909652959349),(1293,15235121320),(1294,74962256293718160435437736),(1295,8633787858466026315806),(1296,774711506092769414),(1297,8080597228530393317516),(1298,94569275646086),(1299,118211795427475),(1300,1117024661198004336),(1301,9298249016208954138736),(1302,131955691233424),(1303,2028392006581302911773276692037642),(1304,12215107647),(1305,94568604377118),(1306,842274295992426526),(1307,10603716638),(1308,16711647415),(1309,995413729243398294),(1310,8486484158686758821927),(1311,102814941413406),(1312,309521584070634995852744572988),(1313,1135044011537260713),(1314,767558491911644794567556259862),(1315,21270102388880153782602787025580441614),(1316,1035927980054863896),(1317,119858311528538),(1318,13872496542762679066649),(1319,9298275992726473170974),(1320,3416435),(1321,100065759191064),(1322,747749033136291575730863915022),(1323,100615985512595),(1324,6752224486891466080280),(1325,6789090952341408063631),(1326,94569275523096),(1327,977373487780929670),(1328,120407194837134),(1329,13614273655877214765116),(1330,111830250545372059864285234),(1331,128654404550762),(1332,113261241761870),(1333,8486430115490425069607),(1334,92369178468376),(1335,128658296397871),(1336,102266259095598),(1337,981870484633411611),(1338,75264524642109965081100456),(1339,83569326415901),(1340,2596440616366093230016654299488270),(1341,972895731106103367),(1342,8633913996085943459883),(1343,8486484121854260568154),(1344,981897975645864011),(1345,85772108308511),(1346,11544100960),(1347,3121467),(1348,113810125013127),(1349,774711505354621025),(1350,1058466322848465038),(1351,711654509138894875),(1352,9663930393),(1353,774711505354686561),(1354,111829992263922432835280951),(1355,136355885498585),(1356,85768349671449),(1357,7933045819780329840787),(1358,837748702038147097),(1359,106389936675054052161749017),(1360,126455381295206),(1361,1974368),(1362,86871083057177),(1363,130873009199321942185074730),(1364,648571126053855247),(1365,1053928084376207457),(1366,3481963),(1367,128150749096656005726191675),(1368,11585073225236054728730),(1369,11275477104),(1370,3416427),(1371,86871620321377),(1372,136901480038566),(1373,136904701575337),(1374,9298140881440928964701),(1375,225993278109537287555920127359557159010279326218305546),(1376,10671538203),(1377,10603716655),(1378,12765709902292852490266),(1379,113810125037703),(1382,133055269232695),(1383,779209057533853835),(1384,1040449725315760270),(1385,121510599164104),(1386,936862535503962271),(1387,6125867125761139764114778331930638),(1388,118761685573767),(1389,118211594494102),(1390,128656685785135),(1391,113261912113215),(1392,2535593388461943322484615368130577),(1393,114852565058373787260166204),(1395,96217939001489),(1396,15680227917992938979370),(1397,120407194714251),(1398,136903694680169),(1399,9187577558973267247304),(1400,111611101692043),(1401,87421711687819),(1402,136903694680233),(1403,1058442130840731787),(1404,15680227917992938782762),(1405,932356186829086879),(1406,87421510361227),(1407,990887036314615948),(1408,8080624277619236724887),(1409,136905573728361),(1410,87421577486478),(1411,117570471193471488694116358),(1412,1507501),(1413,309520677302469799986300674090),(1414,977398780709625990),(1415,136905573990569),(1416,133056142303399),(1417,117660429123741),(1418,2596440616365613605679483058634778),(1420,309520677191744295698673778750),(1421,111528019076954854573981755),(1422,2028404386284037923464322595741730),(1423,13356005721448725102666),(1424,129206845071506),(1425,1040449725517127830),(1426,8634058125577939419334),(1427,16174989480),(1428,114363102093451),(1429,113810125013137),(1434,126455515504774),(1435,117657408643103),(1436,16980050077),(1437,15348267594957219151934),(1438,12550865053),(1440,14056995509797550538814),(1441,2596457949944826978045973163114558),(1444,120407194837142),(1445,118209782210702),(1446,3457026586479831237007000344157016830582710299),(1447,2596440616365613470553899903827994),(1448,118761685926023),(1449,114363102478471),(1450,932356186828890247),(1453,1753233),(1454,1974486),(1455,130870573684138420438614038),(1456,8486475169637500305608),(1457,95792390601553408898453790999291722044790856873164831),(1459,8486331036855090659496),(1463,950360688727310483),(1472,1040450275608510671),(1473,11622025295916583059516),(1475,136905573990583),(1476,8117274542246028501131),(1477,990879339733221515),(1481,8929061901822569136274),(1483,95669055717422),(1485,76171514199766513923891408),(1497,87421241925767),(1504,1080965077316993168),(1505,1507389),(1506,14020354228727829135468),(1511,3039579),(1512,12617965721),(1513,102816619405465),(1515,8117522258917835604108),(1518,10671570959),(1520,856719797112265680849350508615),(1529,972895731106177177),(1530,139103053611165),(1535,8597155617034575487126),(1536,129359785610246975551946814),(1540,127558852821161),(1542,136903762043084),(1549,16711647385),(1550,136904768684185),(1553,75264155639668449299849369)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2242575 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22ea564c9610d19 0x1ae44c784bf07ae 0x1ae617886150b42 0x2b2e3e381a50fd1) (w 0x34a1f6c3ed0f71 0x10ae0b781750856 0x24645a185850be5 0xc2452545f38ef2)) (q (w 0x2c5e28b833c95cb 0x2cb603683e10301 0x3ec2d181bb08d1 0x137c59183491702) (w 0x168e1d1805c89bf 0x26ba212c4250b75 0x16dc59149af84be 0x2cc6234843e965f))) (q (q (w 0xd2428885b31275 0x19b2288c6151646 0x1fca599c4930256 0x239a564c83b1592) (w 0x3259fc5dd0bbe 0x178c47c4b458612 0x1162f18044968f 0xcf2240c14d0901)) (q (w 0xf643d14b578592 0x25844794b599156 0x25844574b6591ee 0xd245984b699156) (w 0x222410888f09663 0xb2e1ca82ca96d7 0x2e043b58b011361 0xd0c234893b0faa)))) (q (q (q (w 0x23d2234c9bb0692 0x23a447785c7008a 0x11644388fd11f2 0x24ee5c981e313dd) (w 0x2c0659f8b4711d1 0x23d259fcb691159 0x2d1e59f83d716ca 0x2d9645285e31155)) (q (w 0x28825b4c349087d 0x1d0a510c00d0012 0xd9c23247439246 0x1d0a1b3c43d0882) (w 0xd244a04b6d8a06 0x1c7638e887896e3 0xc5654b83150bad 0x2a5e19082650781))) (q (q (w 0x97c2a64b73833e 0x1e140cf8b73058a 0x67c085875f0eb6 0x137e20384de8eb7) (w 0x1df44c785f3097d 0x2dce18486808be7 0x2ae25bac30914cd 0x243c004800f036a)) (q (w 0x2de61848b77801a 0x2c3601684351619 0x1e045bdc26514b9 0x13525bec321046a) (w 0x2b8c2294b7f8342 0x84403187410ee2 0x2dd45b9869f1076 0x9ac190823505ea))))) (q (q (q (q (w 0x2b8e190823516fe 0x99415a80f50f29 0x2df41888ae303ba 0x1d6c0d08321046a) (w 0x9ac3cf4ae38c2a 0x2b8c2ba873b0342 0x9b2571c23d0c2a 0x8d43354b758472)) (q (w 0x10b40cd8a3916f2 0xc241904b7d95c6 0x9ac3968b7f170b 0x17ca5c6cae3085a) (w 0x1a342b784890bba 0x2b9450c87f31076 0x15bc52045f396e6 0xbc43f687e90fd6))) (q (q (w 0xbd411a85f310be 0x2df45c6819b0642 0x2b8c2168ac30c36 0x189e31384f88be7) (w 0x15d410885dd0711 0x299c34687f30392 0xc8418488ff0d3e 0x9ac58b8945171f)) (q (w 0x17cc571842d1586 0x2e465368780962f 0x1f343e387c5165a 0x2de41904b938f6a) (w 0x56422e87dc96f3 0x1fa43f3854305ea 0x2de40cd885f0642 0x2c5c5c9823d0e76)))) (q (q (q (w 0x1d6c571842d0be6 0x12ec4b741599586 0x1fac17a8a410bba 0xc843f487ed0fce) (w 0x5645c7819b10be 0x8f42f98b170e76 0x566571842d1586 0x24f22f9c2750cf1)) (q (w 0xc8447f8b1301ea 0x6843c046798886 0x6845c8485f8eb6 0x1d6c30a842d127b) (w 0x15bc2448a409627 0x2b94346883b0fe6 0xc8430d82f516e6 0x10b45bc867904be))) (q (q (w 0x2e233cc9ab0c2a 0x240421e81230842 0x19e458940b981ea 0x19e65c681591586) (w 0x2b964608b2d10ed 0x1f1c3e28b2d0f01 0x22ea589c7b50f9a 0x2b9645c879515ca)) (q (w 0x2c5e56182651725 0x1f744608b3310ed 0x2e605c88b91176 0x3d448088130879) (w 0x204e2218b1315ca 0x2c5c05c842d171d 0x19e45be8ae31026 0x2b0c0ac8443171a)))))) (q (q (q (q (q (w 0x8045bc40b98eb6 0xf843544159867a 0x99c5bf433d8a06 0x34233cc3210612) (w 0x10f415a802f018e 0x34607a8901087e 0x2cda33cc6791289 0x2f040fa82b501ea)) (q (w 0x19e633c885f047a 0x4ba017c02f03cd 0x243c5b3412f8bbe 0x8f412f82651027) (w 0x75a05cc6790172 0x18c2068c44301a2 0xf8422946318b7e 0x18c40587850e82))) (q (q (w 0xbd41e0882d04ca 0x204410885750642 0x2e43fc86151012 0x3d459789008cf3) (w 0x17c1bf87ff0ffa 0x202430b8801151e 0x1f3c24982fd0c2a 0x185440482110cf2)) (q (w 0x20443ad87ab1586 0x262a02fc0b90ff2 0x217e02f842d0172 0x21de3ff845d1845) (w 0x15bc405826b1289 0xbf443b880f1482 0x203442f87cf0926 0x1d6c3d58ac300be)))) (q (q (q (w 0x17e05c87f91022 0x1e1233cc6791355 0x202c19e893701a2 0x5644078a4f105a) (w 0x1cd43ad87ab047a 0x2b0c33c880d0a96 0x2e402f88070af2 0x9ac132852281a3)) (q (w 0x2e1c301845f128a 0x2904316880f0b7a 0x3443e7849305fa 0x19e4406854b0eca) (w 0x204402f88070af2 0x2b0c05c87ab0ff2 0x98452e405f8eb6 0x1d6c02f82c7058a))) (q (q (w 0x185412f8b128173 0xb1452e87ab1586 0x1d6c02f82c70172 0x123c2f984d681a3) (w 0x1d942df8a410c56 0x177459d8a511246 0x6fc26b855282b3 0x25b42a18158837f)) (q (w 0x140c28781bf05ee 0x112c3a987650bea 0x15bc4b08923088a 0x17742df80b90f8e) (w 0xae456180d10f92 0x1f2c3db87ad0f82 0xb1452e82290592 0x17c16387b50f9a))))) (q (q (q (q (w 0xb1449e405f8eb6 0x2e459c805e8173 0x1d6c1868bd10f56 0x2a0c3d540b980be) (w 0x19aa068c0b90eb6 0xc84185815984ca 0x2e402f819b0e5a 0x28ca0dfc0d1058e)) (q (w 0x6fc4a283210616 0x17c05c80d1058e 0x2e61628a6c80bf 0x1e0405c8b3d00bd) (w 0x2e63ad81a11506 0x3460ee820109f1 0x2e40dfc2c7133d 0xc040ac444580be))) (q (q (w 0x66c5e981598642 0x17c05c82c7088a 0x56659e81588173 0xf441f08b530021) (w 0x1d6c0df87aa888b 0x28d20dfc0b900be 0x2e43d581bf058e 0xaca02fc75b00be)) (q (w 0xc243dd8101121e 0xcec133805f0642 0x3462da80d08173 0x1eea0dfca9d0f69) (w 0x7d415a844b8202 0x8f405c805f1782 0x117e0a089da8173 0x504247c99906e1)))) (q (q (q (w 0x26b4080818f0326 0x1c2c33985a089af 0x57c59483d1097e 0x1ae445880850322) (w 0x1c522a5c2f11032 0x97c18845538626 0x1ec57545a18642 0xdc40f185f88b6b)) (q (w 0x18b603d8af08be7 0x75a33cc0fd1765 0x168402f80b909ae 0x1c1c5a540b98172) (w 0x2b2c3b788b083af 0x64c028848e89af 0x26ac4d680ed031e 0x1eba05cc05f0172))) (q (q (w 0x2e4163848f8ace 0x63a2d0c05f135a 0x112e16381410896 0x1c1e05c82c70f75) (w 0x24023c309008d 0x119406983310946 0x1c1c21f89710806 0x26b416282c9058e)) (q (w 0x64c014818f028a 0x2e422585a101fa 0x13d4212444b80be 0x13ea1b3c44106ce) (w 0x112c19d44258b72 0x27ba225c0b9058e 0x13ee0288099089a 0x79e00381e70fe9))))))) (q (q (q (q (q (q (w 0x112a2d0c2c70675 0x6d44dd45b984d6 0xb244d68af30376 0x22c2383c679058a) (w 0x26ea35cc8190d72 0x1c2e07b82ad0376 0x1c2c0c980850d71 0x112c38386170cf2)) (q (w 0xb1c16285b900be 0x152a35cc0b90592 0x185c16386b90016 0x185402f844b0e0e) (w 0x152e05c82c90b72 0x102c20c83670fe9 0x152c08081d7050a 0x112c05c82c9058e))) (q (q (w 0xc4c3a1436780be 0x1d444d3871f0a06 0x97c549454b8dfa 0x16e4484854b15e6) (w 0x79c0eb8819116e 0x8f4225867906ce 0xb2416382b900be 0x25821b3c0b9058a)) (q (w 0x1d444d389a30626 0x5040c7444b8e1a 0x98441181011276 0x2e22a5c2c5135a) (w 0x13ec0c945a18b42 0x16822dcc101031e 0x17c1b380b90a96 0x112e507844a8a97)))) (q (q (q (w 0xc2434f83131591 0x12c045842b06be 0x26b422581410322 0x20642a5833b0897) (w 0x17c11e86450b72 0xb1416482c70572 0x64a2a5c3670172 0x79e08081e70b9a)) (q (w 0x17c11e854b0f76 0xd9c05c82c5058e 0x20622d0c26b0a97 0x19e44d6844b03ae) (w 0x2acc2b78ac88897 0x112c2a9881904be 0x17c162854b0b42 0xae416382c906ce))) (q (q (w 0x2d1c1f345b98172 0xd7c19c8443167e 0x3142268441087a 0x27ec03582f103ce) (w 0x4040eb818f0326 0x168422585530b72 0xb2416283670a96 0x8f405c82b9058e)) (q (w 0x1c445640b980be 0xe8c23b43678f4a 0xf9e04a89e08747 0x161a225c1011415) (w 0x3b452c447781de 0x6b60d682968a97 0x2aca14bc2d30e21 0xc4c171458784ca))))) (q (q (q (q (w 0xb9618982e485c7 0xb82173c31305cd 0xc4c4ab42e18626 0xfd62f283f48b43) (w 0x29122dcc4b10e4d 0x195c1f946b98bca 0xf5632c83d487e7 0xd4219ec6570679)) (q (w 0x6bc5174351835e 0x60618981808e0f 0xbfa0d8c1b11639 0xc4c5a742ff8632) (w 0xee632583b88e17 0x2b5a388c57b1321 0xc4c09a47158626 0x1c9e2b98ae0826b))) (q (q (w 0x2412396c4b1148d 0x28dc4bf475b8626 0x208e18e8b4c8f9f 0x1bc2326c64d13c5) (w 0xc4c35c46f18ad6 0xfce2b583f28d73 0x1d9a1eac4ad07a9 0xc4c02144ad8962)) (q (w 0x1c5653787148087 0x5da3b3c65312dd 0xccc1f741778962 0x63c3b0819287df) (w 0x2d7408084b18e7e 0x1d8605c805f0c32 0x295c03d859b0a95 0x152e33c8191031e)))) (q (q (q (w 0x166e2a581531265 0x2f022f9c00d0be5 0x63c0a986cd060e 0x8f419d80ed13d2) (w 0x17c05c8761167a 0x217c33c859a90bf 0x166e05c805f167a 0x26b4215823704d9)) (q (w 0xb1c16281430606 0xb1c3b0823d0676 0x1d8602f80b90b36 0x53c39981a50f5d) (w 0x152e33c854b02a6 0x644050c0a10855 0x152c0a18303135a 0xb1c05c805f0ec2))) (q (q (w 0xa4106454b8b36 0x12c405c420d92e2 0x186402f854b0202 0x12c630980b98172) (w 0x1a122a5c91b0641 0x299c07683130276 0xc2c2a58a930d3e 0x2e402f8b390642)) (q (w 0x8f439d84b100ea 0x38e071863881db 0xb6c2228b530e3d 0x120c1d184bf07a2) (w 0xc4c49186ff01c6 0x8dc2158141037e 0xc344d6826d16ea 0x20640e7873b0676)))))) (q (q (q (q (q (w 0x8f407682c5058e 0x1d425880b900be 0x1682071c0b90c1e 0x4d44e8812917ba) (w 0xc4c2ba82110d0a 0xbd4133869f14ce 0x2c9a076c32104c2 0x38c30780ed058a)) (q (w 0x12c405c805f00ea 0xa3400785f280eb 0x28e418588ff03ea 0x8f425880750592) (w 0x2e430680b900be 0x1bec33982e280eb 0x173416289c081c7 0x3b6080819303ce))) (q (q (w 0x13ec12f8265001d 0x184c07686451276 0x4040c7819300a2 0x27044cc89ee8277) (w 0x4040c7819300a2 0x4ee306813a839f 0x8f402f80b900ea 0x1d62a188d680bf)) (q (w 0x13aa0f3c60f11ad 0x8fe2618531047e 0x248a136c60f0e75 0x1cd44868723047e) (w 0x8fe2b7854307e6 0x2a121d1caf31349 0x17c459444584c2 0x152e2168bc08963)))) (q (q (q (w 0x166e3a189611379 0x1cea2e6c19d101d 0x6743c145f38c3a 0x237c1788a408cf3) (w 0x1eaa3b0c8dd11b6 0xc043f941998332 0x6640cb86788f07 0x8d41418b76832f)) (q (w 0xe74194868a8333 0x114c3b48533002e 0x5e18985430422 0x143c281850d0b92) (w 0x1d0c4948447137a 0x2ad449187530e6a 0xa0e32789b91676 0x15921cec54307e5))) (q (q (w 0x1da43b1896d09a6 0xf6c0c044d38a86 0x7d406887768a1b 0x14ce1ce8a0481a3) (w 0x15963a1859b13d9 0xc065388301172d 0x94c12b8a1b1439 0x12c44fb82c08b37)) (q (w 0x150c53183f28b93 0xbd4502861d14ce 0x19e611a82570d02 0x99c12d8301130d) (w 0x12c42e482610603 0x1a2e0ce880a8b93 0x299a3b1c56b16d9 0x14ce12b82530a66))))) (q (q (q (q (w 0x1dde12b82530fe5 0x206612b82530d01 0x237c46b8913047d 0x236c46c88d511ba) (w 0x1c1a11fc05f1602 0x17d40f78049052a 0x13ac29785310c56 0x243439189d31232)) (q (w 0x162439a87370e72 0x140c2a184c30b7e 0x215c4268853109e 0x2c04428884b10aa) (w 0x18ae2f982d7047e 0x236446f863111ad 0x740ea463191b6 0x2b0a00ec6f109d6))) (q (q (w 0x244c49a44eb83d2 0x236446e88df0b7e 0x18aa383cb0111b6 0x2492315c6190c3a) (w 0xad441a81df0112 0x40422581e90502 0x1e0c50c867883bf 0x94c19082571366)) (q (w 0x25ca140c62b047a 0x1a0452e8a85089e 0x28144a189b314ce 0xb1415c823d04a6) (w 0x19e60cf87ca8897 0xa06315844b0501 0x2814533839d0d01 0xa02225c25304ae)))) (q (q (q (w 0x243a140c61d0c32 0xad4315825303b2 0xa04163890101ea 0x7d414642818b92) (w 0x2c6c225428d91fe 0x7cc34f89b30d02 0x112e1298257047a 0x1fcc140828d1602)) (q (w 0xa04146825704a6 0x112c11f8a708c57 0x11211fcb010502 0x18ac140823f1286) (w 0x8fe0f48a10808b 0xa0422581cf1421 0x2dac553462b8b92 0x17c46b47239112))) (q (q (w 0x1cd43428723073a 0xa1cec1f31246 0xa04315839d0896 0x134c17d8062873b) (w 0x281400142fb8422 0xc4c417859705f6 0x248c3378aad0eca 0x238c1898aaf0d0a)) (q (w 0x7cc1ce88eb10fe 0x2f1217dc0450502 0x844031439d8bd6 0x28142f5ca7100c7) (w 0x16243a0832105ea 0x150c2ef887f073a 0x17ae17a85ea873b 0x1db433783210a66)))))))) (q (q (q (q (q (q (q (w 0x238c43f839d0ee2 0xbec2ef88eb0bbe 0x112a17dc28103e6 0x18a1cec8e50bbe) (w 0x23b41ce8a711786 0x177c44183130d0a 0xa0417d81f311ca 0xfcc03a88de85f7)) (q (w 0x5a1cec9230e6a 0x134c2288449037a 0x21fc47187c30506 0xe7441788e111d6) (w 0x274439a8765156a 0x17c34289231676 0xa742258a71047e 0x165c14081f30b92))) (q (q (w 0xbec16382b9008a 0x29c402f88d4802f 0xa0400b85df140a 0x1161848aa0802f) (w 0x1ac0368b4b1015 0x1e841298a710b42 0xc4c34289d104be 0x239444186810bbe)) (q (w 0xbec162801711da 0x5e14081f30b92 0x1a1419087770bd5 0xe220dec8870626) (w 0x29c42e3876909c2 0xb143f982530b12 0x2abc3378aad037a 0x23bc2a188870626)))) (q (q (q (w 0x1da20dec8fd11ea 0x250c2c48a7109ba 0x6cc3b442838a86 0x29c4031872b0e82) (w 0x221c190877705ea 0x18e47e88f50a86 0x1ac0368b4b101d 0x2ad439a82828367)) (q (w 0x6cc2d086970d2a 0x97c3d2894314e2 0x6f403182c50fe6 0x23d4474888711de) (w 0x17240f9801711fa 0x100c5b040178502 0x23fc127828c80c7 0x97c34f41b38502))) (q (q (w 0x94c52e41bd837e 0x6f41898565089e 0x6f6580805f14e2 0x6f443d83130e0d) (w 0xb1416382b90502 0x15ac50041bd8366 0x6cc16281bd1212 0xa0440c828c8367)) (q (w 0x94c076868a837b 0x1a043e3825f0f42 0x6cc0de82c7058a 0x1e820d9c2810b92) (w 0x1e9a0dec7c7033a 0x6ca0cec7cd033a 0xa320d9c0170c2a 0x3b42e641bf8eee))))) (q (q (q (q (w 0x1f2c12f82530f4a 0x6fc16382c50fe6 0x18540d982810b92 0x7ec2344017802e) (w 0x6ce1a185951662 0x20243c287270ff9 0x17745a08630837f 0x1f8446d887b05fa)) (q (w 0xbf43b041fb91be 0x186c46f87e110f6 0xb1421641fb83f6 0x19b430b82f08503) (w 0x21ec40188d70256 0xf6c3e7412b8fc2 0x18fc40487850ffa 0x17c30f87608507))) (q (q (w 0x73c2f982c11586 0xc4419082f50b92 0x14aa17dc321046a 0x55c27d8701061e) (w 0x1cfc0c7819303ae 0x17740df41d78202 0x6fe4058811101a 0xb0427582c7032e)) (q (w 0x13340d981d705f6 0x65e2e480170c3a 0x65c187c25f1509 0xbec16282c100be) (w 0x7ec2b788d8832f 0x65c538823f00be 0x23620cbc5c905f6 0x25c2095c8df0256)))) (q (q (q (w 0x7ee02880070e06 0x110427a87090b75 0x102c3fa8419050a 0x64c02881fb13de) (w 0x14420fdc101031e 0xd2426f84fd055a 0x17c0fd812a847f 0x65c30a861914e2)) (q (w 0x5c2cd80170b92 0x1e642ee87268257 0x236c46b88a311b2 0x2b0c5e881bf033a) (w 0x1874160805f03ae 0xb0402f830f0606 0x13340d98321058a 0x172430e86190606))) (q (q (w 0x27ba0cbc12b002e 0x4044d6818f0282 0x27442d041b38c8a 0xb1c54887be837f) (w 0x17c0d9854b1006 0x5c095819714e2 0x17c54241b38b92 0x65c53880170502)) (q (w 0xada0d9c1b304be 0x78c1a785ff084a 0x64c4f789710a56 0x73c4d6818f0282) (w 0xa0c40541cf8202 0x21ec3ad88d683af 0x3460688bc083f7 0x149c3ea833109a1)))))) (q (q (q (q (q (w 0x8fe30a84df047e 0x17c06882c503f6 0x29c400b86150b92 0x8fc0eb82c7033a) (w 0x17240e780d1058a 0x6f453880170c2a 0xb1c162823f03ae 0x73c30a8a7101a2)) (q (w 0xac2068c5c9002e 0x40c07d89af121e 0x99426f823f0a22 0xdfc25b40fb84be) (w 0x29a4525854300ee 0x1a7c340883b14ce 0x97c2a680fb0c2e 0x18540e780d104ca))) (q (q (w 0x17240cb8a710366 0x5a068c12b002e 0x2372068c0d10b36 0x166c068885500be) (w 0x17c5514017802e 0x5e00b82610602 0x84a068c05f0889 0x34453840fb84d6)) (q (w 0x40e2b988a481a3 0x5a095c2c50315 0x97c55441978c26 0x2a1446b88030b42) (w 0x67634289d110f6 0x3b41468a11058a 0x12c402f801704da 0x183c0cb8b0114e2)))) (q (q (q (w 0x3b600b860d002e 0x170400e41b393ee 0x299c28189210986 0xf743068aa10d1a) (w 0x1c5c32483d707be 0x1de449184d91232 0xc4c2ef8503126e 0x282455087f30d02)) (q (w 0x65c12982570d3e 0x3b430781f3047a 0x72450b401d802e 0xb1c21f82b50672) (w 0x183447941bd81ea 0xad419c81c90f16 0xc4c07a82c7087e 0x23944768883122a))) (q (q (w 0x1c5c0de40f58886 0xc4c2ef8a5d0ef2 0x1a7c55087f3089e 0x3d412982571412) (w 0x8f40cb801d0886 0x3b40d9860f03e6 0x17c551801d802e 0xc02076c19714e2)) (q (w 0x74076823d04aa 0x236c2ee819c803b 0x17c43d83130502 0x12c446e813b0c1a) (w 0x183c3098a7100be 0x3b600b826d003a 0x287207ac37f0e21 0x183430984cd0256))))) (q (q (q (q (w 0x5c00e860f01da 0x99c30980d0803b 0x7412d801d002e 0x1ed40cf87f8802f) (w 0x3460d487c6803b 0x1cca076caf30e3d 0xdf2095c14f0286 0x297c08f413b80fa)) (q (w 0xe405441978246 0x2a604489648073 0x6762dd860d0e11 0x26520d9caf30ea1) (w 0x6f620783330836 0x1d620e7c05b0a25 0xf8a0ebc6fd0ae2 0xd6427641bd837a))) (q (q (w 0x31e0638b6e847f 0xf1a081c10311c5 0x15dc453426d875e 0x2022081c1030ae2) (w 0x197a141c8070ae2 0x4ea146c05900a2 0x24c1c5413b87d6 0x836003820c8563)) (q (w 0xf3217dc0950971 0x6ec2ca435980aa 0xdf61a483a90a32 0x2eca1c5c0710a19) (w 0x3bc4ec439d81fe 0xf1e07c84ca8753 0xf7e53a85171811 0xfce20e84290b75)))) (q (q (q (w 0x10660a781530e3d 0x155a20dc21d07a5 0x1784434442581fe 0x2dac03880f4885b) (w 0x23c43d388af11a2 0x194447b40f5807e 0x6ec1f944458cae 0x15b44764449874a)) (q (w 0x9421f444b857a 0x132415b44518052 0x11a621e843f0b6e 0x12c6328865311e9) (w 0x12de01f813908d9 0x11a225cc5e1124d 0x11441a944698202 0xd4e0808965087e))) (q (q (w 0x1d6441384b90ea1 0x102c2288141070e 0x2fcc0c9818f07ee 0x6d225cc61501de) (w 0xd4c15b814115b2 0xfb445141b58202 0xfcc2ed85ba856f 0x211c27880f9050e)) (q (w 0x18643068439087a 0x17843c6435388d2 0x27442d0807106ce 0xdfc493846b0df6) (w 0x1f121b3c03f0626 0x235c3cf83ed8352 0x1c844508a7887e7 0xc4c15b83f306ce))))))) (q (q (q (q (q (q (w 0x29a215bc03f15ba 0xd4c1fb82b70972 0x1854241877b08d2 0xade189860d094e) (w 0x24fc32a85e7124d 0x29a45428a4b1542 0x16b40da86051256 0x211c1fb840b0b6e)) (q (w 0x29c415b8b9b0a3e 0x120c130826704b6 0xeac18984a70c32 0x9ac01f86150c1a) (w 0x10f407c8448836b 0x128c1f7841d15e6 0x129c21281b5074e 0x2f842dc41b58c1a))) (q (q (w 0xfc1bf89fd132e 0x25d407a8a02856f 0x268a1a9c8df0afa 0xd4c5798425078e) (w 0x129c30c8615036a 0x228a0dac3130c1a 0x2a943df435393d6 0x2dfc5424367956e)) (q (w 0x99c1f9c82d07df 0x9ac0da844984c2 0x29c40358180836b 0x2bcc34389c505b6) (w 0x229c454881f0282 0x1432234c03f1146 0x1e6425cca7100d6 0x5045798687138a)))) (q (q (q (w 0xfc46c88d7134a 0xf5c07682da8993 0xf1c212846881db 0x1d5a265c6190c2a) (w 0x29a401bc037059e 0x6843dc879304be 0x228c26587fd033e 0x1e8407780d08997)) (q (w 0x1c7c0a08af3031e 0x150c39a858a81a3 0x1a1c25c879689a3 0x209c0a08af3138a) (w 0xfc21284d1056e 0x1e7c07783ec8973 0x1d640a08af3031e 0x195407680d10972))) (q (q (w 0x18641e384250992 0x29c2068c6150896 0x134409e89d504b2 0x4f637b8997155a) (w 0x200c32985430966 0x236446188d71502 0x1e821f6c03f0896 0x12ce40581a10b0e)) (q (w 0xade1eb82b709a1 0x292a25cc6550966 0x6843cb825f04ca 0x299a25cc4b91002) (w 0x1f143cf825f006e 0x12e4404819f0342 0x132c22580d107da 0x129c30c86150906))))) (q (q (q (q (w 0x3d44c440378c1a 0x10944d18af3138a 0x186430a860d078e 0x97c132883a81a3) (w 0x204407ac1a10f4e 0x22bc47b83d701a2 0xc4c0da803711be 0x1a7a01bc60d094e)) (q (w 0x186401b826104ce 0x34415b888281a3 0x220444486550ae6 0xdc43d887910ea) (w 0x186430a860d0906 0xeec4ff84ac806f 0xdfc2b989fd132e 0x4f445140d1807e))) (q (q (w 0x4f601f85430ca6 0x63c07c80ff0991 0x112c09e84ad0252 0x230c45188d711b2) (w 0x120c55184a711be 0x4f630c86150c1a 0x228a0dac26b0891 0x4f40da88df07da)) (q (w 0x186430a860d0906 0xdfc1eb8040827b 0x23c446888f71022 0xf6403887108083) (w 0x341bf82110022 0x292c5338009001e 0x80412d8a7114d2 0x185413583ab04c2)))) (q (q (q (w 0x128c1d383130c32 0xade01f860d0846 0x1d9c234895f05b5 0x21740c785e1027e) (w 0x119400b88ad01de 0xfc45488a70626 0x97c1328a68874f 0x1ee40d483ed8f26)) (q (w 0x108c45783a708ba 0x3e407643a79042 0xb6c0c7819100fe 0x265c25680d10252) (w 0x97c132868081db 0x232a212c3d705b6 0x23ba232c0ed08a6 0x10b601f8017085a))) (q (q (w 0x1e7c12f826514cd 0x10b422e87c50352 0x112c37f892308ca 0x12fc382866f0626) (w 0x119601f8443084a 0x119447880ed11a1 0xe9c21284bf0dfe 0x185424182b71042)) (q (w 0xcc425384430c32 0x108c306813d0946 0x6d4076c03f006e 0x1ff40d083ec856f) (w 0x1c143378452874f 0xfc25983d7097e 0x1f1422e842c87db 0x2024476819f0ede)))))) (q (q (q (q (q (w 0xc4c221848307da 0xadc41083a70082 0x1834241813d01da 0xfc01b84430c2a) (w 0x804130869e8083 0x240c30a860d0756 0x34426840ed8c32 0x21ec1eb86530ae6)) (q (w 0x21e424180ed1106 0x1864440860d1112 0x21d40da80d18c2a 0x3b60208619006e) (w 0x2554037873114e1 0x3b4441887b0efe 0x22041bf80d10ff2 0x110c020887910ea))) (q (q (w 0x186430a8483006e 0xccc2514037807e 0x1a6c12440418662 0x1be01f81d30bce) (w 0x4e425b899d05c9 0xfc05c830081a3 0x179c135879c8173 0x2e613080b90b3e)) (q (w 0x229a076c5e710c1 0x21a209ec2bd0896 0x12b20dac8e30bce 0x202a124c95d1342) (w 0x179c43542b787f6 0xb4457a42bd91ca 0xe9e2f3878c8603 0x23f21d5c1a90f99)))) (q (q (q (w 0x1d446c43ed888a 0x99412f8aa080eb 0x231a212c79d07f7 0x15cc46b40ed81da) (w 0x3a4090442d9146 0xcc40594445819a 0x1ff41eb880a8167 0x11a62f3886288cb)) (q (w 0x1fca251c2110e79 0x2a12259ca850cb2 0x196446b44b98336 0xb5c53882110b8e) (w 0x29dc40144c9807e 0xd9a265c75f0fc2 0x9ac1b344d384b2 0xfb625883ec89b3))) (q (q (w 0x12c63ce81d30f19 0x10f421f83f70ea9 0x137e22184dd807e 0x2352275c14312f9) (w 0xf5c476446988d2 0xfc1df83bd06fe 0x1d603a88de89e3 0xbe641082f911bd)) (q (w 0x2aa27ac03f1629 0x179447c40ab83fa 0x177443744fb8bc2 0x1522286c4fb10da) (w 0x61a288c2e3150e 0xfc2374187807e 0x11b601f846c88df 0x12fa235c03f08d5))))) (q (q (q (q (w 0xfc23844bf807e 0xeee01f83ba88e3 0xeda1dec03f0779 0xfc1df43b7807e) (w 0x144e01f8960877f 0x248a28fc03f0d81 0xfc4944527807e 0x152601f86848a67)) (q (w 0x2cea2a5c03f0ef1 0xfc3be4557807e 0x15de01f864e8acb 0x30022cdc03f0e15) (w 0xfc00145b7807e 0xe0601f83808007 0x2d0a2aac03f0aa9 0xfc53845c1807e))) (q (q (w 0x173601f8a408b93 0x2c2a2f5c03f153d 0xfc15045f3807e 0x17fe01f87668543) (w 0xe22315c03f16c5 0xfc1a04389807e 0xbfe01f82fe8683 0x12ba09ac03f0269)) (q (w 0xfc02f44af807e 0x18c601f876280bf 0x5a322c03f0e85 0xfc0974017807e) (w 0x4be37c8564807f 0x21fa131c52104c5 0x832324c7e505fa 0x11441be420d804a)))) (q (q (q (w 0x24b405181248c9f 0x28e169845d01de 0x2aec32fc25f0d5d 0x2b3422e829d0d56) (w 0x2aec11e8bc109f6 0x2b3422e82d3098e 0x1a1614e86ab09f6 0x1aac55d82530d5d)) (q (w 0x13ec566845d053a 0x13ee32386850006 0x13ec3e4819f11b5 0x1c32342c29d0d62) (w 0x27140c980ff01f2 0x1e8c132865e8d17 0x1f2414e88db0352 0x1dc1de44fb89f6))) (q (q (w 0x1a564ee8a388cbf 0x236c31d805f0006 0x1a5e27d886d0c8e 0x13ec436863b002d) (w 0x12d429144fb8d2e 0x63c09f870c896b 0x1c32291c67712be 0x22f203fc07f00f6)) (q (w 0x263c25f467781de 0x19dc3e446978aca 0x2bcc3d181a90cef 0x3ac072870c8d37) (w 0x1abe132868c8d57 0x1e8c03f868b1179 0x1a6c35587c90352 0x1a2c07c88bc8d17))))))))) (q (q (q (q (q (q (q (q (w 0x1fac0d286768d17 0x97c35746778d16 0xb3c346468b8f46 0x5c448181268d1b) (w 0x1a2e0d0868a8d37 0x19de33b86ab901a 0x1aae33b818f0d55 0x110c32a84890d2d)) (q (w 0x13ec59c812511f6 0x239c28084fc8d2f 0x149c39a82ff08fe 0x23e4130865911e6) (w 0xb1c169868d10da 0x22ac5ac857b0d2e 0x9c00f831310a6 0x1e8c04780910052))) (q (q (w 0x148c3868885119a 0x13ec09f8143028a 0x9e0c9805100d6 0x48c47984430edd) (w 0x122c12f868d04d6 0x54444288cd0626 0x1fc455814f016e 0x1fac0d387a3010a)) (q (w 0x1a2c4068193004e 0x9e33b84fb0d56 0x63c09f807f0325 0x69440687a30fd6) (w 0x9c3e4819f0352 0x29c0bc40278cee 0x61c33e854880ff 0x9e01388da814f)))) (q (q (q (w 0x242a163c2110b35 0x148e0bd8ac30ade 0xeea33bc48908d5 0xd8c1e7467d903a) (w 0x1a2e36e83ba86c7 0x1d12346c6f90959 0x18f431d81d304f2 0x9e415446978c82)) (q (w 0x21fc17f88588d57 0x19bc2bb46af8e2a 0xe1434982188d63 0x11c41158049073e) (w 0x1be417382e3096e 0x16ac3a587490ce6 0x96400140498272 0xb8e57c85768433))) (q (q (w 0x6843ff818d0d95 0x1eec3ca81a70fba 0xa2a1c2cb5b1166 0x1b5c00a839f8606) (w 0xe144c2805100a6 0x1f740d087ff0c52 0x22cc3dd8795034e 0x5945e8438596b6)) (q (w 0x50c00f8015139e 0xe14075818f0326 0x1eec0d087dd0ffe 0x2d6c3ca88b3034e) (w 0x3ae1678b3c802b 0x26fa1c2caad0aed 0x18741bd84cd03ee 0xdee371856483ef))))) (q (q (q (q (w 0xb8a349c5810799 0x252a171c57306fe 0x41c42c46c18af2 0x7f411846cb8626) (w 0x3fc00a42318642 0x1bde0d287b28daf 0x1702380c08f0d75 0x18640fb45c18b7e)) (q (w 0x1c0e55c801683ef 0x15221c2c3850a69 0x9e42cd453596be 0x66451c459b8bca) (w 0xca429788968333 0x178c27d452f864a 0xc6e18d8a368bc7 0xdda345c68b0b15))) (q (q (w 0xdcc569451d8a3a 0xefa091c11f0246 0x184c0cc437380ee 0x202c32d88028333) (w 0x23540cf87c28e0b 0x17c4594707900e 0x233431988c88e17 0x1c3608080148c67)) (q (w 0x103a1a8c54706a1 0xf94401441f883e 0xb6c4ea88d88e23 0xbac15583208e2b) (w 0x2b441ca84cc8557 0x1c4c42442eb8b2a 0x7d405588fe8e27 0x1c8e0bd83668157)))) (q (q (q (w 0x21ea393ca990f7d 0x13262e384c90cb2 0x29a1edc3db0779 0x41a053c17b0636) (w 0x2c144c145c7853a 0x2544f9472b812a 0x1cc614e8adf146e 0xc643988107107d)) (q (w 0x64a398c313053a 0x54c0a78833136e 0x28dc189883f107a 0x20f408088448e6f) (w 0x28dc4218737031e 0xba44d347378e62 0xc4c4cc80511472 0xacc0c982c90dce))) (q (q (w 0xba632080170592 0xc4c17480fd0de9 0x21d44ed89a685d3 0xc4c07e80f70332) (w 0x63c1748641002e 0x1b2c320805f05d2 0xba63988a370e6e 0xa32373c7310d95)) (q (w 0x272c4c18057142a 0x64c04a80fd0202 0x1b9c1748a37012a 0x21d40ef889e81fb) (w 0x28dc17486e701fa 0x78416040fd8626 0x184c30c80170d4a 0x5ec1da831d0c82)))))) (q (q (q (q (q (w 0x1c0a0efc2ad01fa 0xaac0ef828d8c82 0xa3405f869083bf 0x3f40bd81df1422) (w 0x764129869e851b 0x2844189828d055b 0x28c407e817b03be 0x3f20efc0fd02f6)) (q (w 0x190400b428d83da 0xba61468199051a 0x5c16482ad0569 0x77c14682e91422) (w 0xc4c32080fd02f6 0x77e34a801681fb 0xa361e783a10799 0x2f02156c02b1669))) (q (q (w 0xab615682c903ba 0x28e413282351449 0x5c01582ad05d3 0x99412f890e855b) (w 0x10c285431d9572 0xe8643d82f511fe 0x20e21dac31d002d 0x17c1d088df00ea)) (q (w 0x185417a8ab904de 0x16f400b82c911fe 0x23fc10086030ba2 0xab41da8a391782) (w 0xab600180170592 0x7d41d0c235121d 0xb2415982b51472 0x2f02156c2ad002e)))) (q (q (q (w 0x9941d043b583ea 0x77c15643a19472 0xac17441df81fa 0xab61648ab90566) (w 0x97c34086570fe5 0xe8415646e784ca 0xed2156c1df0dce 0xe8616282ad03b2)) (q (w 0xe8447f82010ba1 0xe860ef82f9058a 0x62e162860d0315 0x62c1da860d11fd) (w 0x77c16283a107da 0x281c0ef418b855a 0x62c1568bc0858b 0x23fa156c2c50592))) (q (q (w 0x94c3068009144a 0xb14164818b055a 0x243a0c5c1df05f2 0x1dec1648ab91612) (w 0x2ae4130890e83bf 0x77e0c581df002e 0x62c0ef82611441 0x12ca0efc18b04ce)) (q (w 0xcfc156c26704c2 0x77c19f8017058b 0x984534418b8316 0x5c30983ec83bf) (w 0x20521d0c18b0332 0xaac15a43ed89e6 0x62a155c2c91572 0xab400b418b8332))))) (q (q (q (q (w 0x62e0c583a1055b 0x1a121d0c3b30895 0x54c095444b8bca 0x12ce2bd865e8257) (w 0xdca279c3190d81 0x15b41ed43738af6 0x197e2b58a1687b7 0x18c2342c5dd14c9)) (q (w 0x15e403746318bbe 0xe861d084f080df 0x1702278c5710d89 0x15b434545c18bba) (w 0xfe32b803e8d17 0x13420aec56f02b9 0x18ec05c44d18ca6 0x194e2ef865e8173))) (q (q (w 0x1ba318c6570c61 0x179c278406f8632 0x170632885c089e3 0x18ca01fc56f007d) (w 0x15a426845e38bc6 0x2e619f80b889a3 0x1462319c2cf0011 0x17b41a4800516e2)) (q (w 0x1f82328c4990b2a 0xab450346578262 0x19f42374017802e 0x197e025842a855b) (w 0x2ae00b82c90155 0xb2428d85d10501 0x2ddc00b4281802e 0x2ae14080aa8ba3)))) (q (q (q (w 0xda41f642818ba2 0x2c2414082f886d3 0xa0600b82c90332 0x1e621f6c199002d) (w 0xc2c51c45a58b4a 0x184c00b80ab0ba2 0x19f622088b28157 0x2d9c01785b1055e)) (q (w 0xb0402f81c50d4a 0xb242bf82810156 0xb24409402f802e 0xbe01781f5002e) (w 0xe94078831d06cd 0xbc55c82b50bf2 0x1e62017c0170592 0x185446b838b063a))) (q (q (w 0x62c155887b11fe 0x237c46c80170592 0x2ac14082c100be 0x2d5c1b4867c81e3) (w 0xb0402f82af050a 0xb2406380ab0502 0xba400b40c7802e 0x39c07b88030e46)) (q (w 0x78c4d280c70566 0xb0402f802f01e2 0x2ac14080170592 0x2fc1b8868f005f) (w 0x5c1648ab9056a 0x76412985d0817f 0x15fa017c02f017e 0xacc15a83e31056))))))) (q (q (q (q (q (q (w 0xb240c583b30202 0x2fe0178005002e 0x504343870b0581 0x2fc01780ab0502) (w 0x141278b34817f 0xd9c22e88b2818f 0xb04180805f017e 0xc7418886910ba2)) (q (w 0x28e411a80c71572 0x2ac14080170332 0x3c205fc02f0016 0xcaa063c0170d2a) (w 0x180c3f88339123a 0x5743718501077a 0x7ec2d280710d3a 0xb241d9879913aa))) (q (q (w 0x62c2bd81c9002e 0x21ec18988df11b2 0x31c0f082c100be 0x26bc14080ab017e) (w 0xbc005800503ba 0x5e1f680bf018e 0x5c13082670ba1 0xbe3af8726802f)) (q (w 0x28c202fc75f1005 0x1340bc4071802e 0x14ca055c16102b6 0x1e7205fc5e1057e) (w 0x1541cc40c7874e 0x3c618682d481cf 0x21fa07bc01709c9 0x1112080c8590bce)))) (q (q (q (w 0x19e4407415b923e 0x32607480c882bb 0xb1a055c0ab02e5 0xd6425241618aea) (w 0x12b20c5c345075e 0x2a3c3ec412f825e 0x4b65398879025a 0x3c209ac2110269)) (q (w 0xe6c19740f1802e 0x76600b81068333 0x26c41e6805506f9 0x115c21e40558a9e) (w 0x99c37641dd8806 0x78e5c182e483c3 0x1eca0fdc40712e1 0xb0a127c0171836))) (q (q (w 0xfe45304205840a 0x4e42384281828a 0x15bc35886a8850b 0x1e84036880a8557) (w 0x196432a86ce855f 0x14046841a8567 0x1840e7805c8583 0x18603e8b29071a)) (q (w 0x73e27c82031375 0x5c18981070fb1 0x13cc03981c6820f 0x1ce3b482110b42) (w 0x71e07f80f90ea1 0x80e2f2861709f5 0xb0e2f2861509f5 0xa7424881a513e9))))) (q (q (q (q (w 0x3bc0e387cb138a 0xb1e2f080150326 0xb262f2860d09f5 0x22c0e385370ea1) (w 0x16cc4b842e58122 0x179427d82c70bda 0xba614e895b002a 0xab43e5812912f9)) (q (w 0x27d410b83d90352 0x22b41bf806b0c86 0x13ec4ad82c705ca 0xb0c47780150bca) (w 0xa7410187210bc2 0x2b0456242178592 0xce41df86df0de6 0x71c3a8840b0882))) (q (q (w 0x85c3d2807b13ea 0xdfc035864305d2 0x256c16382e5115a 0x23bc00a85e509f6) (w 0x80c39085e10586 0x71e14e82c9117e 0x1dfa10bc5e1101e 0x54321848909be)) (q (w 0x1c5422988d68587 0x27f439a83b30afa 0xecc2be87150776 0x13ec30a82c30c86) (w 0x183446f42c38bca 0x2af2163c5e509f6 0x110c22e877f0c1a 0xb9600a85e509f6)))) (q (q (q (w 0xec430a80e70329 0x4a4032868b0a82 0xd1c19b84711346 0x1bbc1fb8403069e) (w 0x137421e843f11d6 0xfc417283c70c1a 0x179c31d82c3058e 0x1c541dd86df0de6)) (q (w 0x13ec23380370afa 0x5410b83b30bca 0x138c12340e78c86 0x190c323863b0d52) (w 0x18341d587a68587 0xb1e16385e509f6 0x179427d84530a15 0x1c541dd89fd0e6a))) (q (q (w 0xb9632183b30afa 0x3e407f856708ed 0xb0c1b086a885d3 0xba434380030c76) (w 0x2c41ff86e90d92 0x1dfc2358129082a 0xb1c1728489158a 0x1bcc39a80e701de)) (q (w 0x1b9436f89fd13a2 0x191c2be87150776 0x541d985e10c86 0x2c340c940b18bca) (w 0x78427c84f70b02 0x71c14e83b30a2e 0x77e13381de81cf 0x77a161c2cd1819)))))) (q (q (q (q (q (w 0x71c00a82c301ce 0xf7c12a8a2081cf 0x131c0fe81e109f2 0x71c07382558a2e) (w 0x286c2fe40e7853a 0x7841ae41c79442 0xd9a0f0c29d0a2e 0x95422e81e104ba)) (q (w 0x786073829d002a 0x1e9412ac1a113e9 0x1e9414e825484bb 0x17840f0880f04d6) (w 0x164c34940e781ce 0x7861a483430b2a 0x2fca12ac28d066d 0x6944038a4908ba))) (q (q (w 0x256c00a85e70336 0x6a4212428d853a 0xb0e52485e711aa 0x6a405c42c7853a) (w 0x2e614e895b1492 0x18e199845500c5 0x2a82166c1a111a9 0x256c2f3826304c2)) (q (w 0x2e2172c0e7053a 0x179c46a82e508ba 0xa7400a80e712b6 0x123418b83808173) (w 0xb5c31d87e50c92 0x201c0d0842481cf 0x8dc33f42e591aa 0xc041908aa105a6)))) (q (q (q (w 0xc5c1808044862f 0xdc03182e5078e 0x13ec2f380150406 0x11614e895b0bca) (w 0x1f9407383f70519 0x3b446a85bd008a 0x13ec101860d11d6 0x1162f3829d0bca)) (q (w 0x69452482d30cf5 0x256c00a85e70fca 0x102c18b40e7853a 0x180455088470612) (w 0x1140738063161e 0x54101803711aa 0xa744ad85e509f6 0x117416140458bce))) (q (q (w 0x18e14e801512b6 0xdbc5924045808a 0x2bbc3008331068a 0x13ec00a861500c6) (w 0xa744ad80b90bca 0x11ca073c0450406 0xa361e386fd0116 0x8442c4894d0a45)) (q (w 0x11640308003018e 0x5432186470c76 0xb244758543008a 0xa7405c82bd0bce) (w 0x1bf407482c680c3 0x10f4146880700c2 0xcdc30a81b516a2 0x14042f3895b0ba6))))) (q (q (q (q (w 0x39c2d68439068a 0x5402285e509f6 0x122446a4045853a 0x140402283d112ce) (w 0x16f410180ed0c86 0x18540da854301ce 0xb2447585e509f6 0xa7405c82bd0bce)) (q (w 0x256c16982c6808b 0x256c0228609053a 0x2c8a022c063053a 0x19c57f406181f2) (w 0x6ec205806080c7 0x1865b880910116 0x100c073c34904a9 0xc2400740ed9702))) (q (q (w 0x1a1c04789a6836b 0x1acc36542038322 0xa3600b864c84ab 0x58c2a983a90da5) (w 0x764146831300e2 0x3fc35042bd802a 0x80c38d81410326 0x540ec87d90e5e)) (q (w 0x5c0388313057a 0x1b7423f4071851a 0x1c40ec887a8407 0x10b409740718626) (w 0x147a097c8d71146 0x16c1b1428d880a 0x2c4429f405b879e 0xf6a15ecafb15aa)))) (q (q (q (w 0x197c0c842038406 0xb1e30a80268587 0x62a164c617004d 0xd2402a418b8666) (w 0x15cc1bd85b885cb 0x114441b87ae862f 0xcae30c8026863b 0xcbe242848713bd)) (q (w 0x2bcc1ce872f0f5d 0xcce24e89768663 0xd3e2ba82110c55 0x2ab413c827700e5) (w 0x15242bb834f13a2 0xcfc3e340738aea 0x9de32c865b0f96 0xd3c1acc2590f61))) (q (q (w 0x112c3da87c504f2 0x185c30f861b004e 0x1eac30887cd0caa 0x1f043db87ad0662) (w 0xd3e00b87b30f7e 0x74c19c83910f85 0x1b8c15483bd0392 0x15242b282790d5a)) (q (w 0x187c32a85e50f6a 0xf642bd87cd004e 0x35c3d883330c2e 0x63c343804b0f72) (w 0x5143d7806b0116 0x1e0414089fb14c2 0x1ecc3df834f06ce 0x1eba045c01714a6)))))))) (q (q (q (q (q (q (q (w 0xcec2da839d13f6 0x22e3df808b0ebe 0x9de32a82770f99 0x1bcc3e380b90aad) (w 0x4d2124c4ad0492 0x96456887b11492 0x1f3417e82490f72 0x1ecc30a860d0f8a)) (q (w 0x12ba09ac07b002e 0x9c2f28279051a 0x5c52987b3026a 0x1f1409d87c6826b) (w 0x15ec2ba856f0f72 0x35c3da813506b2 0x6440c9812902a6 0x9dc3d7807b0c5a))) (q (q (w 0xe743df87bd0916 0x1dfc1bf87c4826b 0x2e401387c70c2a 0x9ac26b413b8bca) (w 0x1ecc18e84430276 0x1ea4245801714a6 0x63c04287b900d6 0x4d400580f90326)) (q (w 0x1ef43df87a90ebe 0x185422541358116 0x12ca09dc0170f66 0x1b8c22180d714f6) (w 0x15943b780a707ee 0xdfc3e2813b09ea 0x1ecc03b83d7055a 0x1de3d58277002e)))) (q (q (q (w 0x35c59182ff0f85 0x2bb43e5413b814e 0x12fc32984ed0886 0xf2c1e783d10672) (w 0x74c15382b904ee 0x1ac0c18ad10f86 0x1be423783790276 0x1ab438b83f70dfe)) (q (w 0x152c27a85270aca 0x5c52987b30a92 0x1ef409c87bf04ee 0x1efc03b87b90116) (w 0x1ef409c801714a6 0x218a03bc7ab0116 0x237209dc86b0cb6 0x92640787a50342))) (q (q (w 0x9de465865b1185 0xcfc45a865b092d 0x9a146c5c90992 0x196c15942ad8c1a) (w 0x19545b542b391ae 0x84411e828d10f6 0x165c310428d8566 0x2a1432a883a863b)) (q (w 0x98419f8267069f 0xd64309877a86b3 0xd6430982f886b3 0x2444278428d851a) (w 0xd3a1accb0309e6 0xb14133835d84c2 0x220c32d887a858b 0x264c31d84ce86c3))))) (q (q (q (q (w 0x5c162813b0d32 0x18f41468641048a 0x1a0432d8a8486d3 0x1e6432d82ae86e3) (w 0xdc21bdc70500da 0xd621bec25f04ca 0x151434b82b90b7a 0x196c47243598986)) (q (w 0x35c1b4438191aa 0x1c140c8818f00d6 0x4a430882770272 0x9c309836104f2) (w 0xdea13bc2c50c1a 0xa941be80d70326 0x1ac320863b0572 0x184c1b082790642))) (q (q (w 0x914162860d004e 0x1adc35a89b91326 0xd8413c827705ce 0x9c14686410c7a) (w 0x9de30982c50c1a 0x4ee00b82c50275 0x146c313427784ee 0xb9e14686410c7a)) (q (w 0xa3417383590701 0x1adc4dc82b3058a 0xd841b8827905c2 0xa343068027099a) (w 0xc1418582f5058a 0xb14503813b04ee 0xd7209dc2c505f2 0x98e19f8c0d04c6)))) (q (q (q (w 0x5213bc2d1069d 0x18542ec426384c6 0x4ec1318335067e 0x98c13b860284c7) (w 0x14841a74263867e 0x98e130833f04c6 0xbe213bc2d106e1 0x98e09d82630c1e)) (q (w 0x98c09d860f0ef5 0xc12d8a068277 0xa131c6410276 0xa36320813b04a6) (w 0xcfc14682770641 0x95c1b8426384c6 0x190409d800304b6 0xbe209dc2630616))) (q (q (w 0x153209dc13b058a 0x1ac42c6426396fe 0x2f5a13bc13b0ada 0x1202146c237046a) (w 0x52159c393120e 0x90429a42c5925a 0xc642cd85e504f2 0x206c40742418276)) (q (w 0xb9e203802685a3 0x175a17cc5bb004d 0x165c26643058b2e 0xd3e2d98026867f) (w 0x17d21acc597081d 0x100c013435d8276 0xda62cb840c86c3 0x9a1b8c5970821)))))) (q (q (q (q (q (w 0x16b4013437b8816 0xe0609d858a86fb 0x12fa1c8c13b0b11 0x165c14443938276) (w 0xe6609d851e8513 0x149a1cdc597084d 0x4ec29943a58276 0xea609d8548874f)) (q (w 0x155a1d5c13b0a95 0x4ec2b243cb8276 0xf7e09d857687b7 0x1daa1f1c13b0b6d) (w 0x165c23a43ed8b2e 0xffe09d86c287f3 0x1552201c13b0d51 0x165c3c444078276))) (q (q (w 0x10362cb8a2a8817 0x290a207c5971431 0x4ec39644118b2e 0xa8609d82a0882b) (w 0xd021c4c13b0711 0x4ec22343418276 0xbfe09d82fe8837 0xc52212c13b095d)) (q (w 0x165c5b243158b2e 0x10b609d8644884f 0x8320cec19d004d 0x165c0de420d8b2e) (w 0x11162cb850c837b 0x1ba01bc037004d 0x4ec27a406f8276 0xf1e1e38026888f)))) (q (q (q (w 0x166a225c13b0d5d 0x4ec1c244538276 0xb8e09d82e2870b 0x178a053c13b014d) (w 0x165c17544598b2e 0x107e2cb841e85d7 0x2fa0b0c13b02c1 0x18401340bf8276)) (q (w 0x4be09d812e80c3 0xaaa0f1c13b03c5 0x3b401342ab8276 0x7760ee802681db) (w 0xaf2013c1fb004d 0x4ec10141fb8b2e 0xaf609d83168407 0x11da039c13b00e5))) (q (q (w 0x4ee00889a50352 0x1a1c39f818f15ce 0x1a341ed43178e02 0x119e2b98071091a) (w 0x179423386131345 0x5c1b6812b0252 0x207c30e875913e2 0x53c380815305f6)) (q (w 0xf4a0a7c32b062e 0x54e00280890442 0x229c1ef84c315d1 0x88608180fd114a) (w 0x2ab41718a7f0a61 0x109c11042e387be 0x150403882e28443 0x96c2b042e3840e))))) (q (q (q (q (w 0xdb63088223062f 0x8cc29c82e30c3e 0xb8c00b86bc85c7 0x81c29c82210206) (w 0xbb411842218a82 0x114c00b886885c7 0xdb2176c8090272 0xdb629c82e30466)) (q (w 0x4c415c8b390fcd 0x2a443484530d72 0xc740de80d705da 0x1ab400a836d1192) (w 0x2c02b83130752 0x89c1118881000a 0x40c11089cd05c6 0x2a61198539040e))) (q (q (w 0x40e2c7824b09f1 0x88c054833f0ac2 0x13e2098c5390466 0x18d411841bd8b1e) (w 0x157c0de41318262 0x87400280a9067e 0x14e409886130ac2 0xa098c0170466)) (q (w 0x8920dec64b0aea 0x1584054833f0206 0x14e409882270c26 0xab418b40a98466) (w 0xcac29c82330446 0x10fc00a40a98152 0x4c612188c88207 0x202c401892f0701)))) (q (q (q (w 0x21a42b4886a843b 0xcfc1168a3c8443 0x72430882ad0c1e 0x94c12b8a4a844b) (w 0x9e415482250006 0xd0435685dd10c2 0xab43078131119e 0x184430988790626)) (q (w 0x89e06b8017044b 0x1bc422183390205 0x231c081c4c30c62 0x232c464833f039e) (w 0x233c2ee83df1262 0xc4c3078131055a 0x89c308861310f2 0x140c23142338572))) (q (q (w 0x92e00b88608487 0xae411981c907ea 0xab446783410d5a 0x21e4189860f0262) (w 0x90a119c6110c26 0x63c40042438bba 0x8440b088230252 0x94c0ed8a2085c7)) (q (w 0x218413c82e30006 0x72412188c7002e 0x1ab44e888cb1192 0x17741ef89310682) (w 0x183c09882ad119e 0x184430988790626 0x8b446341db844e 0x232419f8243045b))))))) (q (q (q (q (w 0x17741ef89311196 0xc4c3078131119e 0x184c43c82ad03b6 0x40c15642e38c22) (w 0x894171829f045a 0x8cc0ed82b510c2 0x17741ef8931044e 0x2324156833f119e)) (q (w 0xc4c30781311196 0x40e308861310f2 0x1ac0c281951001 0x16840c2c12901ae) (w 0xc4c1d489d102c2 0x20c101879683b7 0x20020cac195136a 0x4a40c2819502fa))) (q (q (w 0xc4c001833901ae 0x1844465861310f2 0x2b413e85ce832b 0x169c2d584170532) (w 0x114c212852d042a 0x14040ed8391032a 0x72400d84f909fe 0xcfc31183f5054a)) (q (w 0x232c4648825111e 0x1ab413c81030bd2 0x29441ef866f0752 0x4c415685e50796) (w 0x184c43c83130c1e 0x94c525401b8c22 0xab419f8775032b 0x5820edc6110c1e)))) (q (q (w 0x76c2e48a55030a 0x9e430788c9053e 0xab42f283a913a2 0x184430988790626) (w 0x2c1c0c88800830b 0x1ac1c885470cca 0x19bc4628825111e 0x1684094831307be)) (w 0x7440b08043052a 0xaa40f7867313a2 0x10e18983a90d5a 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,11677450286),(4,11544100999),(6,11544101003),(7,11544101011),(8,657604719695413264),(10,214),(11,183),(13,9335133492207235301431),(14,837756402310848570),(16,12617851033),(19,986406525491798130),(23,86871888822303),(24,932347937874485393),(26,7969898747490334834823),(27,995415378846400626),(28,7674750842310646415500),(30,7674741834561635860620),(31,4464621029225822404655),(32,138553297944777),(33,19914275706426174470972130853743200627186769190934),(34,126451823632439),(35,120957890175124),(36,160632386989300444661250819980686965194783),(42,8523368657784785199302),(45,8634058125027579355278),(47,86871888822302),(48,571996912696964135681015406706),(49,990904629574475924),(55,463901001343385614),(56,63),(57,1393957206962866535198221959118571589997969439),(58,1135039063197065312),(59,35726207383806430472110640739589152792),(60,131957033582809),(63,8117508748118953459857),(64,932325396946477086),(69,120410952892440),(77,927837191354318991),(78,968382784086392978),(80,56825306493164631308247183),(81,75264487676535635382100121),(82,14352080331592878678034),(83,35667370210042800435806222),(84,15906488491),(85,544759510679549846363074363538),(88,26421327377872013676492078898756173838),(89,121510666248348),(90,544757393989323757898312097932),(92,16174211127),(95,36574286183411974834413593),(99,1035927979517992976),(100,64987511238522682488291475),(104,27808651527886044909617183),(113,1562782060006227994),(115,8523364152535823220878),(117,102815679881369),(118,69823436044572410126647410),(120,139104865198232),(122,138546787393567),(123,12483543103),(125,16174530716),(126,639039),(128,1035930181091385402),(129,139104865878106),(131,10469498908),(145,8154379716068944035988),(149,842260551895662620),(150,8043618172539943247899),(151,579418202419132119598611546138),(152,1080992568060010586),(154,968359691993358360),(157,64985629549025575524450438),(158,131957100494959),(163,842259452384034912),(167,118210050777247),(169,8671005642625087955083),(172,102816686415900),(173,7933018772341022417032),(174,1116979579208007777),(176,4353913518994531672090),(187,57491443542417847953778846112267059206),(192,37783101309046964621795342),(194,626472924033564637259754823703),(195,10551816850382935736334),(197,1085485721589457035),(198,716158662683549838),(202,119858512855130),(203,55616786497414924738887814),(204,14795212040019890470978),(206,9150602993386829267058),(213,80273610948643),(214,1819518574713471015),(216,247607957310063223079140941863),(217,74959267587867864047075448),(218,103915124400275),(219,11544125608),(220,98416089710726),(221,124804368777350),(222,11677851755),(223,1950117466483318798),(224,92918531571846),(225,95117554827398),(227,1121528813869957288),(230,113812742332555),(231,9150666051479267647654),(234,30226244894692669781499910),(235,8634112134683976319087),(236,1531967),(238,968391028141899890),(239,16174923854),(240,8892371099301170503862),(241,37783211921946417352228890),(242,8523413684433464967302),(243,16979411040),(244,118209916428351),(245,1035927981531652230),(246,12214329375),(249,131957100691567),(251,8560329684531908362414),(252,15705358563),(253,581894387828566615445524963443),(258,128102769434758),(261,2170465435547780508135207559380998),(262,981902925864427635),(265,10604478608),(267,136347428249630),(268,9731293230),(270,111230030553349178002341918),(271,1058448728514674830),(272,1080992565644091446),(273,1053944579064430763),(279,932341341542989959),(280,1540267),(285,66498447057536491931697290),(287,886400735498763035596059910182),(288,284759456672640390046603722767),(289,886401642377635723551718563878),(292,136350046224504),(293,14630469686),(294,12416393279),(295,136901814566936),(298,102266796621887),(302,9150404794865010270239),(305,774711505488838753),(308,119309226336310),(310,1085484072322023622),(315,4353940565333321048126),(319,136355549880537),(320,120407194837127),(321,1053968767246000158),(322,12765556771658043711519),(323,102266796662930),(324,102266796662899),(325,6936818044912077586578),(326,990908477865173144),(328,127008761258150),(329,41376927422658410936198717563786805270),(331,101716369547383),(333,127243722429311588778786836),(336,4353913519544891490351),(341,4353940565333320908847),(342,2072690),(343,8855148803294063091727),(344,70729798237268071574225031),(345,8080619774019407945867),(347,8855491084563197567006),(350,35667259691734886355877950),(352,8486434621845811880075),(353,56825380293652824942854283),(354,10671562894),(355,1925234),(356,1794162),(357,1058459725174284427),(358,126450682552337),(360,9150296712870456139806),(362,136352059801752),(364,1121523865061097589),(365,1080977169931051089),(368,1414163272303001642),(370,1040450275608494287),(371,120410953375858),(372,7932816107058651807841),(373,69823399115032921807872115),(376,138553096110173),(377,6936818044912077586583),(380,1099002567986659442),(381,7637740263871517638790),(383,56628540203022),(384,16711876777),(386,136355885252723),(387,6789163014883785252999),(391,11275477088),(393,516155),(394,1117027412191920243),(397,10603716663),(399,837755302262349882),(405,1532018),(406,932356186829086859),(407,117269494288334069109948482),(408,7932816110357723619352),(409,1139531112785330316),(413,85772108693601),(414,111225640025575111036100625),(415,15705333875),(417,1044962122311327951),(423,15235440754),(424,18777556488058128429460754557214982154),(425,113260302041166),(426,116009685147786),(428,981901281160478835),(429,8855432564711244300430),(430,13872496543863466164280),(431,131955220668463),(432,118211795902578),(433,8634058125027579117706),(434,127007620407462),(435,10604445840),(436,963886882650996851),(440,981902380672106611),(441,12322780866295170981919),(442,9298140877039728304144),(445,118211661160562),(446,16443400306),(449,7932816107058786025568),(450,35667370444266817920155690),(451,6715331001493094449206),(452,4353927031442479857702),(453,37783101309046414865981457),(456,1657386792662171752),(457,1585320401323098192),(460,35667370241581743669133334),(461,8043753311868605218931),(462,118208171483271),(463,6899902032168579448978),(464,827016490425324027076103684110),(465,5866771760855215292512),(466,227057070882878),(467,36574359997421963809636408),(468,237502431346750),(469,230905361580094),(471,132505379938511),(474,1080965077316984976),(475,12322920481182758551622),(476,309521584070648515997811310680),(477,12322920481182758551566),(478,12322920481182758518798),(479,12322920480632667160590),(480,851272699154243614),(483,972895727683526770),(485,228706338324542),(489,8486322025257252274310),(490,12987052816778924777545),(493,235303408091198),(495,233104384835646),(497,1927607168686473278),(498,9298140884736309698590),(499,932341339932188702),(500,968387731083485319),(502,8523377665534265466995),(503,94569275457567),(504,131955422773392),(505,1085462079471861904),(506,11437499272096421175334),(508,121510196109427),(509,15436226662),(510,1522266157712302098),(511,299616250072389050440062844942),(513,1657386792259289135),(514,499769),(515,35667591841231098134282302),(517,9297807598024261525520),(518,9298239943588489093232),(519,9298276000426477133939),(520,1135044010798555251),(521,8633913992245169840270),(522,2454456321499705461409618837618702),(524,8855279415932480438384),(525,1693419988264460376),(527,1103501769634365555),(530,4243246565901516333082),(533,6936682921528885657740),(534,36574359970397067510530104),(535,1040449725315334286),(536,977399330801049742),(546,136351656632435),(547,35667370376708975755771930),(548,16174530704),(549,91282533493061179851268110),(550,1040449725315375251),(552,118761685377159),(553,4243246565351491977242),(556,916146359274931756155043266610),(559,113810125070475),(562,8855364983771751915550),(563,37783285776493750373294106),(564,126456051982432),(565,1558296054712647754),(566,1558296054712647706),(568,1558295504352788506),(583,5608467803127399104609),(586,139103053766856),(588,69823804979453883109982342),(593,264948790484262719457119920175),(595,138553297944732),(596,1139513520330776700),(597,1044962121573064870),(598,12765628834750780792858),(600,8486322008206566809616),(602,8855486620552029077654),(603,12765561280206010277919),(604,94569274531869),(610,194620672491619),(613,10604478616),(616,1855551773537558608),(617,11745345688),(618,94569275457552),(619,4868288383326301785067632783458366),(620,16174530712),(621,56220437682920203387068467),(627,11745345566),(629,968376734893449369),(632,108203104088588605979025455),(648,309521584070553912365539541018),(649,37783396492997435614281784),(650,981886983952621703),(652,972895730300936330),(654,69823436013043914066174088),(657,11142342353119804121105),(658,851280396406726710),(661,1040450275608019079),(663,1630431715351429187),(669,1022436975872401546),(678,94569275572254),(679,972895730972352647),(680,7651278944),(684,113812742193227),(685,121510599155912),(686,100067102228534),(689,111830250545372059864416338),(705,100066161770513),(707,1187952),(712,13060772240176380764199),(714,1040455773166624934),(716,6715330994895218917430),(718,101716369547318),(719,132503365402640),(721,66800715464475091397607563),(724,8117526745474831425676),(727,127243796225294532914495510),(730,120407194738827),(736,37783396492997436956704830),(738,1040449725651321031),(739,12549873719),(740,12483674158),(742,37783396492997435882717244),(746,118207567044679),(757,12987052816778924785689),(759,48060188423039454460649489),(761,37783285803524145505853482),(763,963870386017198219),(765,1035927976296177703),(767,4612217505313005895742),(773,968388282986668167),(788,87421711753363),(790,111611101716619),(791,62265546463902608049389646),(792,4464621029226359275576),(793,101716369547399),(799,927828394320977935),(806,12215238719),(807,8523368657784717566090),(808,69823804979456633566838958),(809,13208413754460270542886),(811,702614324535320603),(814,14351864145614343323654),(816,1974411),(817,828755250437603476),(818,14315123789751604543522),(819,14942159955973048975366),(820,995412625906122888),(821,94569275555868),(822,309519165923766777377276010522),(823,3481969),(824,3514655),(825,3547451),(826,15975375797879497375758),(827,12765709902292852555850),(832,131952939434096),(833,16979828793),(834,13651153631026661179442),(836,3367562266169254648034747179188135930823508002),(839,1433735),(845,517514552801962505459857457288),(847,102266125484090),(849,7342811680216845032806332179537950),(851,96217938993287),(853,767558491911644794567489011734),(854,3547447),(860,11437499272096421175318),(861,118208171458695),(862,126456051982451),(863,80273610948675),(867,15532689998047968116786),(869,12214329398),(870,5756041755717075517537),(872,716156463526002742),(874,80273610948709),(875,10671546503),(876,9150287705671201398812),(877,136901748301977),(880,3481935),(881,3514703),(885,711649014735487006),(889,3416411),(890,716157561896435770),(891,819738701575143453),(892,3514715),(894,1035908187906162790),(899,126454441640038),(900,138555110105305),(902,12282224791),(904,1135026963468754974),(905,95667981844526),(906,131955220938833),(907,3449191),(908,102264783110202),(910,981886983817895994),(911,1080944184179867760),(914,91819892392071),(916,2974043),(917,113811198828691),(919,118208171581587),(921,702641815480746012),(925,131957100232815),(927,118210050646163),(931,3449203),(934,788217355763310608),(935,1053921484756230175),(936,1116972981198831736),(940,1053922586415644778),(942,136901614207111),(943,86871888822369),(951,35667481079691966308540478),(953,837748702038147103),(983,684627416971264024),(1001,7969961814928823361671),(1017,136350985945208),(1039,927821796849270862),(1043,981864992377716826),(1046,16174530590),(1048,1121498023584841758),(1053,138550009200764),(1153,14832836817),(1155,121510733349021),(1156,131956831797359),(1163,129203220398110),(1164,3449209),(1167,119311441690777),(1168,13872496542763753201752),(1174,118208171548814),(1175,8855148803293056737310),(1176,3481959),(1180,896308694488260742),(1183,16174727222),(1184,977397681265098894),(1186,86871888756833),(1187,116562259992721),(1188,954876934080757899),(1191,8855419025868775497821),(1192,12215001142),(1193,968386083359498375),(1196,136353804632183),(1197,136354878374007),(1199,87421443252359),(1201,932354533937168400),(1204,936862535705477259),(1205,111230473275189904399794206),(1208,118211594018951),(1212,7600761199081552486428),(1213,1121523864993988761),(1214,118208171557017),(1216,87421510426678),(1217,113811198828698),(1222,851267201528725534),(1223,3514721),(1225,3449143),(1227,3383643),(1229,1139531662541095052),(1233,1134987379708313724),(1234,80273610948704),(1235,837749804301860922),(1236,6862904954082770862138),(1240,1040449725382910154),(1247,8560329705972183711912),(1249,93698576846899878155304982),(1250,87421711663243),(1251,96217939026059),(1252,819735405792378934),(1256,3547439),(1259,932341340804661275),(1260,96217938968721),(1261,113810125045899),(1266,1116992773750186014),(1267,87421510426771),(1269,927828394321387598),(1273,1433742),(1276,5866749241205663326232),(1277,120410952949907),(1279,10670530575),(1284,786478),(1286,117570471175457090184601610),(1289,1080992564033478686),(1293,15235121320),(1295,8633787858466026315806),(1296,11544101031),(1297,8080597228530393317516),(1299,118211795427475),(1300,1117024661198004336),(1302,131955691233424),(1309,995413729243398294),(1311,102814941413406),(1317,119858311528538),(1318,13872496542762679066649),(1319,9298275992726473170974),(1320,3416435),(1322,747749033136291575730863915022),(1325,6789090952341408063631),(1326,94569275523096),(1331,128654404550762),(1332,113261241761870),(1333,8486430115490425069607),(1335,128658296397871),(1338,75264524642109965081100456),(1342,8633913996085943459883),(1346,11544100960),(1348,113810125013127),(1349,774711505354621025),(1350,1058466322848465038),(1353,774711505354686561),(1354,111829992263922432835280951),(1355,828749203392045086),(1357,7933045819780329840787),(1360,126455381295206),(1361,1974368),(1365,1053928084376207457),(1366,3481963),(1368,11585073225236054728730),(1373,136904701575337),(1374,9298140881440928964701),(1375,225993278109537287555920127359557159010279326218305546),(1376,10671538203),(1379,113810125037703),(1381,1080949682677350497),(1383,779209057533853835),(1384,1040449725315760270),(1389,118211594494102),(1390,128656685785135),(1395,96217939001489),(1401,87421711687819),(1403,1058442130840731787),(1405,932356186829086879),(1406,87421510361227),(1411,117570471193471488694116358),(1412,1507501),(1414,119310837670039),(1420,309520677191744295698673778750),(1423,13356005721448725102666),(1424,129206845071506),(1425,1040449725517127830),(1426,8634058125577939419334),(1428,114363102093451),(1429,113810125013137),(1436,16980050077),(1438,12550865053),(1442,103915124400267),(1444,120407194837142),(1450,932356186828890247),(1460,1040450275608486038),(1461,9298212957725321977899),(1466,1080994214375129232),(1469,94568201723928),(1471,774711504548929567),(1472,1040450275608510671),(1474,12349448349),(1476,8117274542246028501131),(1477,990879339733221515),(1504,1080965077316993168),(1511,3039579),(1530,139103053611165),(1535,8597155617034575487126),(1542,136903762043084),(1550,136904768684185)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2242575 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x146c02181950005 0xaa40e484f90a02 0x232419f801b030a 0x1ab413c81031196) (w 0x4c415685e50752 0x184c43c83130c1e 0x1e4302401b8c22 0x11642de81030c06)) (q (w 0x294413c801b118e 0x183c09885e50796 0x184430988790626 0x12d400a4043855a) (w 0x110400a407981ae 0x61606b83f70672 0xff460681990dd1 0x6142748505002a))) (q (q (w 0x2b40fe80790c02 0x105c02182b9054a 0x130c22c85ab0b7a 0x24c4528801b118e) (w 0xea41ef83cb0d5a 0x223c15685e504f2 0x4c446588c9118a 0x184c43c83130c1e)) (q (w 0x184412581030c22 0x10e1ce83a28037 0x86203cc2790731 0xc4c0c8812902c2) (w 0x3e45608160815b 0x1ec04187330b92 0x1f9c13c85e5015a 0x4d40d287d90fae)))) (q (q (q (w 0x184c3af833b073a 0x2b600b860f055a 0x27643ed89790579 0x9e40b08003012a) (w 0x184c3ef81070fb2 0x63c0948611055a 0x94c12b8a8a8207 0xc4c13c81610006)) (q (w 0x41e15686130f1e 0x1052098c27902c1 0x21e4443887506fe 0x17240de82550262) (w 0x69c08389d9010a 0x1844094806b0206 0xab4222818f0c26 0x12b42cc4103802e))) (q (q (w 0xf6c0d386f90f1a 0x1b2c13487d70916 0xce4222810310c2 0x31421e844108ba) (w 0x63c094805102be 0xab4309892d01de 0x5405680170c22 0x2b63eb819b0fee)) (q (w 0x2722081c50f0d11 0x1e343978af3073a 0x41e0cf81a90fee 0x100c01f82750205) (w 0x29f40b089d10cde 0x17241d483df07c2 0x94c43582210f1a 0x21bc49f89510452))))) (q (q (q (q (w 0x1ecc127859d088a 0x205c432860f055a 0xc3430988590626 0x40c08380148207) (w 0x2b6056830d0642 0x1e32081c2530ab9 0x2cc0d48387073a 0x6943eb40b390c6)) (q (w 0x218c3d980b3028a 0x117437b40b388b6 0xbf42e6886f020f 0x21c43eb885910c6) (w 0x120c24a814502ae 0x167c435418584d2 0x41c222876f034e 0x110c241885d10c6))) (q (q (w 0xf540bb41078fae 0x5de1f186f9131e 0x83401e81a90f19 0x21bc22e87b30882) (w 0x41c1c3801302ee 0xeb40c2886110c6 0x1b2c40b8865066e 0x9a4241885d0252)) (q (w 0xfe421e84231206 0x541fc843d0166 0xf64a8878c8027 0x2ce3d988630352) (w 0x1e34083c1a710c5 0x14ac1c3417792a2 0x260443380ef08b6 0x21ac1f0803f002a)))) (q (q (q (w 0x40c4378261107a 0x2ce416982cf0b3a 0x2cc36581a10fee 0x5dc3eb886317ea) (w 0x3bc00a403d807a 0x5de18282ac8207 0x21a40ba81290159 0x1ecc2ce860f046e)) (q (w 0xc3459c88630352 0xf64a8878d007a 0x1e3401e81070fad 0x97c3c6403d92a2) (w 0x296a056c7d7034e 0x64c05b80ad0b3a 0x257c36889c9031e 0x69c3c681a50f66))) (q (q (w 0x1f5c431819b0fee 0x2b403d82c4815b 0x69c3c6819b0fee 0x1f5c43181a50f66) (w 0x7fc368811e815b 0xc8429285831716 0x41e4a8878d015a 0x2b408380470b39)) (q (w 0xe1c4ed89c8808f 0x1fdc3148107958e 0x25443c688630342 0x5044c04185815a) (w 0x218c0d087f7032b 0x6664a8878d015a 0xb4c009803708c1 0x10408f81210cd2)))))) (q (q (q (q (q (w 0x63c0c98b49003e 0x6140cc86d11392 0x218c0d087f70c52 0x1e34056803d008e) (w 0x14ac00a401392a2 0x21ac38a803f10ce 0xb4c08e893f10de 0x20f44a886cb0642)) (q (w 0x59406689c90d4e 0x2b4368818f0026 0x1e342c180ad032a 0x41c3fb404192a2) (w 0x33402088630342 0x2b44a8878d0026 0x111401b40138166 0x1b417f404192b2))) (q (q (w 0x2b632b88c2808f 0x2f409182cf001d 0xd9c03480cd02de 0x1284186826104d6) (w 0x32034c0fb0016 0x66c39940b3859e 0x68400840bd934a 0x99c0044107934a)) (q (w 0x984034826b020e 0x616059832080d3 0x98407d830d00d2 0x4c2034c82d09b2) (w 0x1a7c53380fb8272 0x9645bf41958bca 0xf418d81950006 0xc3419081fd002e)))) (q (q (q (w 0x1e3c07d8002832b 0x65412f82530f3e 0xf42f2831b0342 0xfdc51d40fb802e) (w 0x201c26180150b56 0xe640e480d70522 0x9e435687470546 0x20241d483ab066e)) (q (w 0xae407d8a130ff2 0x6c190833f0bca 0x1a430982ad0c1e 0x127c00b803d0636) (w 0x79200dc30d0942 0x29a07dc0050b8a 0xc0cac56f0482 0x21ec46c813909a6))) (q (q (w 0x179424e80691186 0x5ec017419982f6 0x67c309819883b7 0x5c0f6803d01b6) (w 0x1dc3da40db83b6 0x36c3e3856f0c26 0xf42f280690906 0x5c0f684d30006)) (q (w 0x28ea034c01502f6 0x269c13c839901ae 0xc38f86130ade 0x964579839d04d6) (w 0x1cbc1ac85e50942 0x7a415c849d093e 0x4ec0c940779672 0x25c409d40db8d76))))) (q (q (q (q (w 0xd6425080db1476 0x1dc24e849f0e5e 0x1de00a8017007a 0x1cbc03b81410585) (w 0x200a03bc30d002a 0x1de03480770036 0x2a4a09dc0f90705 0x1dc0ccc25f04ca)) (q (w 0x16d44fd89a483b7 0x183c09741e5873a 0x63c09486f50626 0x230c1ce813b1656) (w 0x4c40f3412f83ca 0xf42f287130263 0x1bd412c81e9802e 0x4bc03d81910252))) (q (q (w 0x120c0ed8015073a 0x17c00b803d0bca 0x1f8202fc06900ee 0xcec3cc87bf0346) (w 0x1bd202fc07700be 0x3bc0c7892d12e2 0x17940988a0880d3 0x63c09483f900d2)) (q (w 0xf402f801501de 0x18dc1904069802e 0x72c0e8820a80ef 0x9cc13d887d1102) (w 0x1ae4153888d048a 0x35c077806b0732 0x1ab44e8818f0322 0x2aaa03dc5e50752)))) (q (q (q (w 0x4a418f827902c2 0x184c2e4873b00f6 0x2a2c13082530c1e 0x1dc15c82cf049a) (w 0x5c01e85e500d2 0x230a01ec05f0426 0x12a2034c7df0336 0x17940ca40778c46)) (q (w 0x4be12b8a8480f7 0x4c62b78183157d 0x169a0cac2dd0489 0xa8410484c5035a) (w 0x199c387819505c2 0x5fc09981d303a2 0x1ec1cc82a9026e 0x19cc35689d104f2))) (q (q (w 0x15bc1d587470752 0x16442d341338bca 0x1c3c14a829907ea 0x82410786670262) (w 0x5f40b0842508a6 0x1d1c09980e101be 0xea41d589d10d5a 0x37e13c85e50ade)) (q (w 0x1d62070c6510d79 0x1d1c1d5413188ce 0xce019811e8267 0xf2a09bc21b0019) (w 0x5544d3417d8de6 0x1b841ef415582a2 0x62c4a4826c832b 0x1f44a383c88317))))))) (q (q (q (q (q (q (w 0x29bc1ca86fc835b 0xd9407641db8af2 0x1641e740ed85d6 0x13c02c817083db) (w 0x7f621b801483df 0x1e343ce84f10f3d 0xcd420e823a8407 0x85608386ea8417)) (q (w 0xe541e780511711 0xd9c0798213042a 0xe6c20e84210182 0x542198437058e) (w 0x12dc17a80e28433 0x269c055813904f2 0x2f44d184890c3a 0x3cc37589a5104e))) (q (q (w 0x183c009842107ee 0x10cc21b839b083a 0x30400b8015058e 0x222433b887a81c7) (w 0x1ab4154827910f2 0x74c1ed83a90df2 0x165400189090e0e 0x187429d853d045e)) (q (w 0xde42f283b301fa 0x1fe181807e8437 0xfac012821b079d 0x183c07181050c16) (w 0x5c00980c10432 0x10dc1cd833506aa 0xfdc00a82c70866 0x10dc10c82cb01ae)))) (q (q (q (w 0x136a071c61b002a 0x1bf426185ab0c3e 0xfdc01287591392 0xd9a10cc6bd0182) (w 0x8641e7421b81e6 0x1af40f983ab0e8e 0xecc07e83550b2a 0x38c173833f002e)) (q (w 0x5421b840104da 0x203c28082928433 0xcf415584c303a6 0x200c405892f100e) (w 0x8863fb88090f0a 0x140420382d90f49 0x1e7c10184c30486 0x74c1d58717008e))) (q (q (w 0x1e840d088d88407 0x74c4e18202844b 0x1e72101c3a90d5a 0x80c0094227859a) (w 0x1cd41108225044e 0x1cec24c80e1074a 0x140d6832d0006 0xecc07e826d0432)) (q (w 0x10cc00b83f701ae 0xb9c19f8401086e 0x38623c80e3002a 0x304375802506c5) (w 0x38c00a80e1086e 0x86602d82508407 0xf94110c55908d5 0x200c21b83f7055a))))) (q (q (q (q (w 0x179c1ed86f91002 0x38400b87f7100e 0xecc07e80e30506 0xbfc0014229802a) (w 0xecc07e806b011a 0xae4303880e845b 0xa9c12185010467 0xb0400181d309e2)) (q (w 0x287c2d582790ff2 0x80c1168229083e 0x3041fb80d71016 0xea435688090866) (w 0x179c1d587470e2e 0xa0c00b87f7100e 0x3f4071801501c2 0x2c6451f42038766))) (q (q (w 0x14042f882328453 0xc0e984f1054e 0x8a41bc83cf07ce 0x101c2d582790ff2) (w 0x20241fb841f143e 0x1c5c1d486ad1002 0x3f42f383ab0e8e 0x153c37542298766)) (q (w 0x8a41b0818b075e 0x35c14188070406 0x5421b84330182 0x5c3fb80e101c6) (w 0xd9407342039006 0x10cc02a83550c9e 0xb7c0524229886e 0xaa4057832f051e)))) (q (q (q (w 0x1ab4238846b054e 0xf6c1d483850df2 0x29460e8216814b 0xd5c1b783430982) (w 0x2b4407381c906f2 0xfdc1d980fd01da 0x200440187fb100a 0xd3c24c40a586c2)) (q (w 0x1408280a507ce 0xd841d78a130452 0x1fdc07080c101ae 0x1540718809002e) (w 0x5410184370866 0x12641f389f280ab 0x15419f85950056 0x5400b80c10406))) (q (q (w 0xcfc0f0405581c6 0x23402d83d2814b 0x16e28c80a503d6 0x28b412c849903d5) (w 0x5c0158b2500b6 0xe6c19a80e3067e 0x38400a8433086e 0x296046821880b7)) (q (w 0x5c40f7804b079d 0x11b4120871c815f 0x2bc0968069030e 0x39e1d980fd0026) (w 0x1be4073805103d9 0xc53783db0ce2 0x35c1d980fd014a 0x1074210805507ee)))))) (q (q (q (q (q (w 0x38421984370736 0x5402d85950d7a 0x29600b80e3067e 0x130c1d582790d8d) (w 0x1d640eb86fd134e 0xecc07e801316aa 0x16c2ca86bd07ee 0xcd41cb8017067e)) (q (w 0x5421984370736 0x38406080a501c6 0xd9c03f802e814b 0xbe01280f30792) (w 0x101c30986db081d 0x75c37e80bd0986 0x4143ac81c10386 0xecc07e8397005e))) (q (q (w 0xcd4060805507ee 0x10dc1cd841d0842 0x165435e80e10866 0x38c19f801500b6) (w 0x2ba017c0a5002e 0x1f4110407f8296 0x1fc109806905e2 0x3f41ed86f90c26)) (q (w 0xb040018a6f0766 0x165435e80a5005e 0xcfc210841d00b6 0xfdc1d980fd0736) (w 0x38421b8433002e 0xbe02a80e3002a 0x16e47b8b6b0a45 0x1e1c3cf80730f4d)))) (q (q (q (w 0x1a63c787910f36 0x16c46b818110f5 0x89403481a100da 0x27ca02dc3a913a2) (w 0x1cec02d407f811a 0x251c156807f0006 0x38c1d980fd07a2 0xbc1b0818b00aa)) (q (w 0x5c0098015086e 0xa9c341806880b7 0x89c11281d3008e 0x1ab4109807f0006) (w 0xecc07e81f30752 0x13c01c8336808f 0xe603e81ad071a 0x35c02d82e5008e))) (q (q (w 0x62c02a80e30866 0x5421b802f06c2 0x4c0608005020a 0x44c1904047802e) (w 0x251c01c405b82de 0x1f602281008073 0x924169837d0c09 0xe419580470bc2)) (q (w 0x30400281050026 0xd8421b8433002e 0x41a01cc015005e 0xe402a80c10436) (w 0x10dc1e64047802a 0xbc1b08047128e 0xcac4d34055802a 0x1d6437e806f0422))))) (q (q (q (q (w 0xc02a806b004a 0x38c06083b301fa 0xbc1b080390452 0x9600b8013002a) (w 0x11c012808706c5 0x10dc07180e10072 0x10dc0e64025802a 0xe63868024805f)) (q (w 0x2a2c1b484210415 0x94042818905d2 0x3040e081c3134a 0xeac13c85ae808f) (w 0x1561d980fd134e 0xdc40a180ef1525 0x11c02a861f0322 0x7040e189a501ae))) (q (q (w 0xe400981d30af2 0x9406082fb0006 0x209a023c3b301fa 0xf3c1bc847b08e2) (w 0x3041fb81290312 0xb1c3ac4055804a 0x6440358a5500df 0x1be44e881fd00aa)) (q (w 0xcac4d383db0752 0xe400981d30af2 0x9406082fb0006 0x11e02383b301fa) (w 0x5202ac2e90029 0x11c37e807f8932 0x6ec01282fb0072 0xd8432840478182)))) (q (q (q (w 0x17942f380150dfa 0x30417d81bb008e 0x1b5c01c8013004a 0xbc2fb4047804a) (w 0x40c01280470072 0x97c0064025804a 0xc0c118828a805f 0xf4c12b81368073)) (q (w 0x9400280171702 0x115c4a04047811a 0x23402380a5886a 0xd1422d8438808f) (w 0x9421c40af8566 0x3061138806817b 0xaa413c877310f5 0x264c113801303a6))) (q (q (w 0x1aaa070c6bd0756 0x201c3fb87f903a6 0x1af41d5899301c2 0x21fc09c807a81c3) (w 0x201c43388c711ca 0x220c329888680f7 0xaa42808279183a 0x1ec00981d309da)) (q (w 0x1af41d587171326 0x1441ad40e3802e 0x97c0b7817904c2 0xc8408980b3046e) (w 0xb1c0fc82f881cf 0x5c14380e301db 0x33c2ed830301c7 0x99c0ff8909024e)))))))) (q (q (q (q (q (q (q (w 0xc24059800d0602 0x2f419c80e7061a 0x3f4023800301ae 0x2e0408280af0766) (w 0x5c0028109004a 0xcdc21485a8817b 0x10e419c834501c6 0xecc07e80170072)) (q (w 0x16405780d71702 0xc0ed804f071a 0xecc07e8105008e 0x4240128b81017a) (w 0xe63308017000a 0x11e032869b12d1 0x247c02380510149 0x10d408a811b0232))) (q (q (w 0x1408281090072 0x9940064039802e 0xc242b0404784be 0x2be05583b1061a) (w 0xd7c27e80e1058d 0x5a400183b5015e 0xfc4190827f13e6 0x5340a580f7008e)) (q (w 0x117400b805100b2 0x19d2023c91f00ca 0x18fc02e83a9040e 0x3dc001809b06be) (w 0x5c22e804104ae 0x288c0b8845b0ab6 0x5bc184800d0606 0x34132891f00ca)))) (q (q (q (w 0x194023816f0612 0x2c3408a811b123e 0x14082810901ae 0x49a023c039002e) (w 0xef44f540af83fe 0x3865a28320817b 0x41408b80e383fe 0x2ca073c017000a)) (q (w 0x39c0938101959e 0x11c00b8005020a 0x1ec17f801281cf 0x27441d4407b87da) (w 0xcfc07d86bd0896 0x13c02d40fb8006 0x19430d80fa809f 0x17430d822280b7))) (q (q (w 0xb2430f804f00b6 0x1934001835f019e 0x13e00b800d04ae 0x16e00b8c1d0889) (w 0x5d207dc01705e5 0xcda081c0650b46 0x81c07d810300f6 0x16c1d489d1048a)) (q (w 0x91a02dc0d7002e 0x1b8c4e883bd14d6 0x256c03dc3db0752 0xcdc1bb8339068e) (w 0x307403283f10e2a 0x13c02d803702ea 0xc04d835f0c7e 0x99410082570c9a))))) (q (q (q (q (w 0xe40848b09001a 0x33c0888113008e 0x5c002810501ce 0x256c19c807a809f) (w 0x5c100897b06ee 0xc31f835f168a 0x1c541f8830301ee 0x16c1a3851c80b7)) (q (w 0x97202dc3f1168a 0xd4a032c9e50bc2 0x1941ed86e30776 0x26c111805d06f2) (w 0x3dc001863f06be 0x2a41d840658e2a 0x2aec032838f00ba 0x5c00983f10136))) (q (q (w 0x17417f80c080bb 0x18fc02d83370026 0x2d1418480170006 0x42412b830301ee) (w 0x44408980470072 0x5c0028105019e 0x13c0b5816d168a 0x13c5a2826501ce)) (q (w 0x59405980ae809f 0x1fe202dc309168a 0xdc053839904f2 0x35c15c81130156) (w 0x16c094832101ee 0x11c027814d0296 0x1408481050072 0x27cc001405d802e)))) (q (q (q (w 0x174009406586be 0x1440a580f700ca 0x17600b8039009e 0x172032c2530309) (w 0x19407b80030c7e 0x13c0a5803900b6 0x5c0028105008e 0x13c02d8021005e)) (q (w 0x5c0028105008e 0xb4c02080aa8043 0x16c0a5814d0226 0x41401c8047009e) (w 0xc840108017000a 0x414023804f00b6 0x2ca010c017000a 0x8413380e104c2))) (q (q (w 0x1600b8005020a 0x4ba010c0f30385 0xca42b1402f84a6 0x844439832b064e) (w 0xc941d583850e8e 0x6f42f083190652 0x96c4204039847a 0xe6309889d0072)) (q (w 0xcac19f825b14e9 0x226c2948267053a 0x8441c240398072 0xca419285c9037a) (w 0x2da2020c8730626 0x102023cb81004a 0xe601c80b904b6 0x2a52027c19f0f6d)))))) (q (q (q (q (q (w 0xdca02dc3270652 0xa1202ec57b032a 0x172032c327064a 0x225a02ec3250646) (w 0x26e01c807b858e 0x11ac054c4891121 0x183c30d889d111e 0xc9402d87490df2)) (q (w 0x179401c8897064e 0x1874439409b8136 0xe444b809b0157 0xc9c19286768073) (w 0x11c44eb87fa8137 0x2be193832500ca 0x74c277893107bd 0x96c42085790167))) (q (q (w 0x22542f383290646 0xc4c05540c18072 0xc6405940c18182 0x225c2b8825b1082) (w 0xe444a85e70182 0x227201cc3290646 0x2ab4059cb1f0c26 0xcac2f280c187be)) (q (w 0x15bc18c8329064a 0x225a070c0391132 0x38642080e10c3a 0x1fec1df89ff08e1) (w 0xf6c02e86e10df2 0xc9c192832307be 0x128a02ec56f111e 0x227444b888f0152)))) (q (q (q (w 0xca415682c70592 0x3842f28873064e 0xb2402e40a99082 0xe444c88410632) (w 0x4cc02d405d8152 0xc64054805d01cf 0xe444c88410ade 0x39a02ec0e110e6)) (q (w 0x2264420856f0632 0x2a607088730072 0x186c44e8b19111d 0xc641938325055a) (w 0xe444c88410ade 0x38402088970152 0x18432840f79122 0x85c446804708aa))) (q (q (w 0x5ec07b807d0bca 0x17444580e1053a 0x1174027889081ef 0x178444d888d008e) (w 0x222c070829d00fa 0x13e07b87fb00ba 0x13c02080a900f5 0x5f4032404181c2)) (q (w 0xcac43982c9111e 0xe444c88950ad6 0x1afa027c3b301fa 0x225c057815301f2) (w 0x223c1ed83850df2 0xf4c43982070592 0x1fec04a814f07d2 0xa741948325009e))))) (q (q (q (q (w 0x226444a856b0082 0x22341d980fd0072 0x14bc1a88384809f 0x141c139861d112e) (w 0x1d1c55684e90b56 0xb5c1d583df0e2e 0x224c19483250646 0x10411e83270002)) (q (w 0x3f401c88990ad6 0x39c43940018766 0xecc07e804f0002 0xe444c88950ad6) (w 0x13e18980e68003 0xedc2c282c70a5d 0x1c5c3708aad09d2 0xc9419183ab07be))) (q (q (w 0xc4c000888b0652 0x226444a856b009e 0x14ba02ec8730072 0x7240358585043e) (w 0x13a427783bf076e 0xf7c38b86e1155a 0xca419283230756 0x226444a856b0082)) (q (w 0x174000888b0072 0x174020814f0636 0x171c4394001911a 0x16c163405d8626) (w 0xf6c2b488970e92 0x2ac01c889900ba 0x22641ed8569112e 0x30202dc05d0072)))) (q (q (q (w 0xc9430e88970ad2 0x17401c88990652 0xe54568888c80cb 0x1ee0208001011a) (w 0x2bc3fd80ff1119 0xd34546888f0092 0x8f419383290126 0x1afa024c8970766)) (q (w 0x15a444b804900f6 0x194439804f04f2 0x402080391132 0x1fea024c05b0df2) (w 0x3e43db8891033e 0x2234023842f014a 0x68444840018002 0x25404387fb0f22))) (q (q (w 0x602480410002 0x2ab419480b3112d 0x13c439805d07be 0x2264000888b0ada) (w 0x21cc30e83250072 0x4445856d009e 0xb1c000c0391132 0x2c7c156889c8083)) (q (w 0x225c2b483df155a 0xca419280010082 0x602e80391132 0x223c58f87290135) (w 0xab41648897113a 0x22641948325058e 0x224400085e50072 0x11c48189b08003))))))) (q (q (q (q (q (q (w 0x400b885a8073 0x293c52687f68003 0xe943a9805f002e 0x10640787ab0bba) (w 0x126397839d0365 0x13e408819f11bd 0xeac18981d91105 0x1f1c0cf88d880b7)) (q (w 0x684405405d9016 0x14040fb88e480cb 0x24641ae82af05fe 0x1cec02d840d0006) (w 0x184c30e832b04a6 0x2cf407582b90d02 0x1b6c43588f51452 0x16e03884eb002e))) (q (q (w 0x1fa4405819b11b1 0x1f60a8814900f7 0xa22043cacb11b1 0x23630f82c9002e) (w 0x1ea049c2cf0d01 0x1f402e80c9019a 0x17645d8409011a 0x17602e89fb1175)) (q (w 0x85c2f2845d078d 0x253c46c407b82f6 0x1f64f3813f00ba 0x1fa40d38b2b0f41) (w 0x279c09f80e511b2 0x26e163813c811b 0xf6c19c86e30741 0x232c04d8441058e)))) (q (q (q (w 0x1c4454805d018a 0x23dc30788ec8137 0x109437c82fd095a 0x1e82052c07107b6) (w 0xd7c00189d9034e 0x22ec03d809b014a 0x394465819300d6 0x1c20c88830252)) (q (w 0x279c09f87e900ba 0x236403e801710d6 0x176038808d1152 0x174043872f1175) (w 0x1ee250899a80bb 0x91203ec071048d 0x1c4153408780e2 0x26e03882a8811b))) (q (q (w 0xe62052c0710a25 0x1c41d240a980e2 0x2be03883a68157 0xea2059c0710edd) (w 0x1c41d540c180e2 0x38603883da8193 0x1972072c07107bd 0x1c400140e78002)) (q (w 0x3ae03883fe8007 0x17fa07bc0710b99 0x450640fb80e2 0x3fe0008b0681fb) (w 0xe22081c0010361 0x1c4318410580e2 0x426038842c820f 0xfa088c07109ad))))) (q (q (q (q (w 0x1c4223403f80e2 0x45603885c08227 0x1ca05fc071017d 0x9da039c00100e2) (w 0x1c403c411780e2 0x403880de80f3 0x1a603880688003 0x12020c0710081)) (q (w 0x5c16a40058016 0x2c60bd80b080e3 0x1e12005c00b0585 0x203a034c7a100d2) (w 0x202c3c28807067a 0x2024497896a81bf 0x8fa08cc1a11016 0x237a08dc5df0a12))) (q (q (w 0x194a07ac81101ea 0xe42093c1070baa 0x2ac082873509c2 0x4b61638adc820b) (w 0x4be2bd825b0005 0x1e02073c0e70cc9 0x263c1c983d904d6 0x2cc3e3812f01c2)) (q (w 0x122400987cb0bc2 0x1e4a099c7cd0f7a 0xbea09bc083012a 0x1e4c395845f0e4a) (w 0x96c3d0413d826e 0xcec09e813f8ada 0x4f612c81a90216 0xb40a5c53d15f5)))) (q (q (q (w 0xbec0c981430826 0x944395845f1306 0xcec0d481370f26 0x4fc085813d04b2) (w 0x42c26981a904b2 0x4fe135880a827b 0xc2b7810b06ce 0x2cac36b871e82a3)) (q (w 0x9ac454805d08be 0x176001856f0af6 0x42c02e826b1595 0x4f40a880030ade) (w 0x1540c9405d833e 0x156085833b08be 0x440a9c72f0029 0x1e4c22f80550122))) (q (q (w 0x15ec0a8805d0676 0x6a40cf813d0006 0x54c3d740558216 0x1fa02ec45f00aa) (w 0x17431486fd0376 0xc2bc845f002e 0x17436b8a8880bb 0xb40a582b080bb)) (q (w 0xbec0a1802b045e 0x25439589830326 0x1f1a015c45f00ba 0x15ec2b6800304b6) (w 0x18bc0c9402d8f72 0x634001857b138a 0x1c7a016c02d13e6 0x23c314881f0ada)))))) (q (q (q (q (q (w 0xd7a02ec25b0112 0x174001857b03be 0x1ee409787c680bb 0xac016805d13f2) (w 0x99c131402b80aa 0x1943d0402d84c2 0x94c12b84d480bb 0x1742b780030342)) (q (w 0xc273802b005a 0xac016805d0ade 0xb618484d48057 0xac13382611515) (w 0x2bdc0fd82c680cb 0x260c366805900ae 0x1e4c09b8ac70e56 0x15a42b680030f3e))) (q (q (w 0x251419d87a10ade 0xb1202bc0650056 0x15b400187db012a 0x15c0d387e90ade) (w 0xac4a2833b00ca 0x94c5bf84e68057 0x200202bc25704b2 0x184430785410d46)) (q (w 0x16f43098639003a 0x15407280bf155a 0x17c2698003033e 0x154052804f131a) (w 0x4c15f875f033e 0xb44156801d802e 0x4c0cf821702ba 0x9ac232404f802e)))) (q (q (q (w 0x1bfc16487110bd6 0xd9c02a804f0156 0x1ff40ae82d1003a 0x5c009819f042e) (w 0x99c135802c803b 0x166135833a809f 0x6a402c804f00e1 0x1b641788110809f)) (q (w 0x207c059871e80b3 0xe4c16d8af3073a 0x1224413405f8e5e 0xdd4579839d1346) (w 0x1243d240658e5e 0x164032805f089e 0x740d281a9009e 0x85c02a80ab0dfe))) (q (q (w 0xb2400b8013033e 0x113c05f404f855a 0x2fa02cc7a50816 0x1244d1844f0b7e) (w 0x3c402c839d15e6 0x15400b80130e5e 0x166027801d0352 0x114c115820f01cd)) (q (w 0x20c0948003084a 0x3640f88193031e 0x1ae41fa80d701ba 0x1ab42e186130fb2) (w 0x30405781090fde 0x1f8c3f682bf014a 0x16419d86d90fa2 0x69402a801d009e))))) (q (q (q (q (w 0x5c009819f042e 0x1ab40e9808c803b 0xc56880c10fca 0x3e439982590c5a) (w 0xe7459582bf01ae 0x132c19d87ed010a 0x67c10b81a500aa 0x13e00e80170026)) (q (w 0x12642de826f01d9 0xafc03c80af0152 0x6ec06b8025089e 0x2cac02489a705f6) (w 0x1cbc00b8031073a 0xba4544402588be 0x117c01280118022 0x85c0d480550e5e))) (q (q (w 0x9600b8013033e 0x294020898d02e5 0x2c8c226837b0176 0x9ac40581070e0e) (w 0x67c168836700aa 0x13c012815d057e 0xc600b8013003a 0x201c020c107027d)) (q (w 0xd9c0188081085e 0x57415f819f05a2 0x4c00e804f004a 0x7242554031802e) (w 0x1ab42808707011a 0x35c06081090082 0xd9c10b80550062 0x57415f819f05a2)))) (q (q (q (w 0x4c00e804f004a 0x97c418401d802e 0x43404d402586ce 0xc613c85e507ea) (w 0xd9c3af8025152d 0x10600e819f004b 0x11437e81050be5 0x20ec24c82110a86)) (q (w 0x286c2c3800d14ce 0x964001825f002e 0x2a2022c2c7055a 0x179413c8425080a) (w 0x4a413280450093 0x2cac0c880d701f2 0x42022c085073a 0x4619d872f08be))) (q (q (w 0x64409589a90fb1 0x44042839d008a 0x15400b80130082 0xe7a008c1a50352) (w 0x97c0db869f0286 0x99400b81990e5e 0x179428081168083 0x6043ac82c7137e)) (q (w 0x161c17f83d707f6 0x97c50d8af3002e 0x179403c40458006 0xc3402289a2809f) (w 0x644573806b0142 0xe743978af304ca 0x12b44cb84d0808b 0x268c032875907ae))))))))) (q (q (q (q (q (q (q (w 0x2e415682c70d02 0x16639788270bca 0x124087826b00bd 0x4c2568759058e) (w 0x2bcc397839d002e 0x38437c80ab0dfe 0x183c3ac404980aa 0xc03cc16100bf)) (q (w 0x194156825904f2 0x51441380590092 0x2bcc53480450252 0x5c009872f04be) (w 0x9941ce80110352 0x97c33540418082 0x10602081a504ca 0x1160c989c505d1))) (q (q (w 0x1e841308267038d 0x1e5c3cf837f0162 0x179406382c9058e 0x99c26a4049802e) (w 0x62421e405984c2 0xa34215836108aa 0x1cbc01684d5046e 0xab41ba80b280cb)) (q (w 0xdc03283010886 0x16602c87a10f26 0x1c6420884b10061 0x2c181830d005a) (w 0x30424786ad00a2 0xc02a8059041a 0x1ac024872f0e9a 0xcec0088793008a)))) (q (q (q (w 0x4c0d4801d0082 0x1ab404d4059802e 0x104406082790962 0x187c199802d0e32) (w 0x123c06b804b0016 0x51414082c9031e 0x1d34001804900b2 0x1e4c397804500d6)) (q (w 0x5c00980410676 0x4400e81a900aa 0x460cf801d004a 0x7600b80010025) (w 0x97c0088b7b06cd 0x105c089402586ce 0x640ea817f1242 0x12f425d83d707ba))) (q (q (w 0xfc27682ff0236 0x2ac3a981d30a06 0x15bc2f080c90e2e 0xb61fb81128033) (w 0x1c201fc1350675 0x1f3455e80f705ea 0x10601587cb01e2 0x2af418084430725)) (q (w 0x2c1ec830d168a 0x123c22f80510f72 0x2ac37f8041041a 0x22c00b80130bca) (w 0x1143c0802b0e5e 0x94008803f0662 0xc24028800a8083 0xc042288a5d091e))))) (q (q (q (q (w 0xfc19880450e5e 0x123a024c011004a 0x11b202ac45f0122 0x2af41c986ff132e) (w 0x4a40b3807b0f7a 0x1d740c783f70642 0x18c24782e912e2 0x115460680d31716)) (q (w 0x10401b80490886 0x1543dc83d90116 0xcc43c0872f008a 0x1260088025007e) (w 0x1445c580b50871 0xef424783390096 0x38422186e308a2 0x12410b82ad0266))) (q (q (w 0x1543dc803707b2 0x1e04022806b0082 0xfc39783310056 0x44045802502f6) (w 0x10a008c0170026 0x2a244d240258e5e 0xfe397845f0276 0xc340c7800b0275)) (q (w 0x10610682ac8017 0x235c551838b11b1 0x834163404390f6 0x1ab401882c6808b) (w 0xc623485fb0182 0x10446f80450085 0x269406d808f0006 0x1cbc0a181450282)))) (q (q (q (w 0xfc45180250f32 0xc400940418022 0x2f02018c003002e 0xafc46e8aa30822) (w 0xc4163804f0572 0x5c009887b0086 0x35c01287990f7e 0xc2bd800b11be)) (q (w 0x1040c7813b138e 0xe7c008803f1146 0x63c0c8813b00a6 0x4400b872f0082) (w 0x1bd457e89a48017 0x961ce82d70e7e 0x1234212866d0aa1 0x2b446187e105fa))) (q (q (w 0xab2018c56f10f6 0x4c01888df03d2 0x236443d80ad002e 0x1f840d1879904d6) (w 0x96400180110f7e 0x1efc3f081a30f32 0x1e6401281e50022 0x1efc00587e10346)) (q (w 0x1794098400b8022 0x2352012c32b0c3a 0x15ec2bc88a30956 0x44132830e8063) (w 0x702005c00b06ce 0x29a008c0f3000a 0xc2441d403f81fa 0x299c10880028083)))))) (q (q (q (q (q (w 0x19cc55882c704b2 0x4e425b80d10df6 0x73c0ac40438d3e 0x1fcc36a80191542) (w 0x245108a4b150a 0x161c2a68a1b001a 0x97c13580170026 0x58c30f82590006)) (q (w 0x3c00586db04ca 0xb2200cc25f04ca 0x1a7c00b80130002 0x3c00681ab0daa) (w 0xa5c03940018012 0x20ec163832114ce 0x3c00681ab0daa 0x6ac00e82ad0012))) (q (q (w 0x34004800f0daa 0x6434f85870a9a 0x99400b80130016 0x6612c800304be) (w 0x16f4533821103c5 0x10c1fb82f9058e 0x292c09c8489003a 0x2a1400086d50356)) (q (w 0x1a7c2c38a1b0012 0x2d140da82870082 0xbd4181830d0782 0x96412f80030032) (w 0x600b801304ca 0x6633584b90a99 0x74c09380d70119 0x99412f80188083)))) (q (q (q (w 0x3fc01f40018002 0x8240e581d10cca 0x2744043807d041e 0xcc00440198182) (w 0x852019c0f30c66 0x84c00580e9000a 0xfbc1e0403f8002 0x10e1098309059e)) (q (w 0x198a022c2370065 0x24e454d4049859e 0x124007806702b6 0x11401f8215018a) (w 0x2c0b98179009a 0xc2022c0010426 0x7fc0da40318056 0x12e0008213008a))) (q (q (w 0x12c10a81ff1689 0x84c02283090066 0x47a025c00b0002 0xcc01f804b0086) (w 0x84c00580450612 0x52410a40458002 0xd2025c213029a 0x85201ac45b01e6)) (q (w 0xdac21d84090202 0xfc02581230242 0x241c24d845b006a 0x11400082130016) (w 0x116c1b5843e8097 0x1340ff803a809b 0xee01f80010016 0x1361ad8b29012d))))) (q (q (q (q (w 0xda027c26107e5 0xc00e88d51362 0x2364129887b020e 0x234c4018a85028e) (w 0x110c15c804b1052 0x92422d855b1206 0x247c1d6816f05a6 0x10c10980450242)) (q (w 0xec08f82cf009e 0x76000800b007e 0xdc05280b3115d 0xac02b805d009a) (w 0x17840b7804f003a 0x156c1248bf5075a 0x110c22d891f1206 0xae416782d30086))) (q (q (w 0xfc01d811f0242 0x84c00580170026 0x12c02284830002 0x3ec3a782b6803b) (w 0xdc38a81150c3a 0xee00985e10906 0xae40838113118d 0x120c1e6801f023e)) (q (w 0xd2c21f84430252 0x11041fb890301e6 0xd2c21f855b0072 0x1d200fc03501e6) (w 0xdc01d81150c3a 0x9242b785e1003e 0xc28a86db00b6 0x8dc347826102de)))) (q (q (q (w 0x12c24180170026 0x2fd407a80330612 0x41098045006a 0x85200ec00b003a) (w 0x1122006c009001a 0x684408401f8002 0x2ffa01ac8df0f4e 0x117460e82d30022)) (q (w 0x10fc01182048023 0x140104023824a 0x3074008800d0046 0x74066845d05a6) (w 0x1600082130016 0x4600580f3007d 0x7406680e30429 0x4409280010426))) (q (q (w 0x2e1400640218016 0x33401087d30047 0x4109800b003a 0x172c17b829a8043) (w 0x32415d82710073 0x236443d856f0032 0x178441488d31006 0x7406680228077)) (q (w 0x8e00580010426 0x1a201dc06d0075 0xec3cc403f8232 0x9043c7403b9006) (w 0x6840c1817f01da 0x18fc25580df0862 0xaec01c404380d6 0x1e143c780190206))))))) (q (q (q (q (q (q (w 0x21c0d7807d0192 0x662f080c113a2 0x18942d384c109f1 0x8741c98103122e) (w 0x6841f087f9100e 0xbfc043807d0032 0xec02e803f0086 0x1d4c4e887470836)) (q (w 0x30406486ff0e6a 0x8040fa80310156 0x188c22182490bc2 0x33c2ed80cd050e) (w 0x8400b80130c46 0x2cf400e80cb000a 0x95c00180010426 0x6600f800b0046))) (q (q (w 0x2f2010c1a101bd 0x258a011c7150c7e 0x10401180470042 0x1cd437186ad0e2e) (w 0x2ac07080c10192 0xce402e82490bc2 0x1400b8013087e 0xac08e82b90022)) (q (w 0x341298003003e 0x740668019059e 0x8600082130016 0x33c07d8b2111ad) (w 0x4c00282490bc2 0x8421e88d9002e 0x4109801f019a 0x2c00e8019023a)))) (q (q (q (w 0x94c00140118022 0x27c02388d505fe 0x1e6400b80130e2a 0x334167800d0042) (w 0x4740008213003e 0x44005801d0032 0x462b481e6801b 0x4006860f0069)) (q (w 0x21ec0df80c08033 0xbc001806d11ae 0x200c00880190f32 0x178400680350c26) (w 0x400b80130492 0x46002801f11b2 0x2dd400d81770c71 0x740678321059e))) (q (q (w 0x4402b8005003e 0x3401a8213061a 0xda000c00b0002 0x1bf2002c099004e) (w 0x5c0dd849905fe 0x124007400d8006 0x2b1c0064011816e 0x25f4496805100d6)) (q (w 0x2459c8306801b 0x4400680990c66 0x25f4496805101de 0xc545ba86388013) (w 0x71418582610146 0x28ea004c0ef0012 0x241fc803d0942 0x3bc4be80170026))))) (q (q (q (q (w 0x26156800b0002 0x1fcc2f780eb00bd 0x96c52582d30126 0x13540358b491672) (w 0x25440f825304ae 0x34308815e801b 0x53c12986a70022 0x14407782ad0012)) (q (w 0x2c000897d125a 0x179413c80788013 0xc00889a7055a 0x27641ce807704be) (w 0x3bc00b80130012 0x25f4094892d00a2 0x1ba004c00b0002 0x3607086f9095a))) (q (q (w 0x85c37e8a750145 0x292c244800d0bce 0x268c0e089a50592 0x5c00881bb103e) (w 0x25f4094805102f6 0x24b4042812d073a 0x97c07789d90006 0x44c1c988c2801b)) (q (w 0x2f0408e806305e2 0x1bfc0e284430e2a 0x9c09482610156 0x34002802912a6) (w 0x2a24096897d00a2 0xfdc047800301de 0x114422e821712e2 0xc82002c17b125a)))) (q (q (q (w 0xcc31980d502ca 0x7744be8007000a 0x5940cb400581de 0xb417c40078642) (w 0x1c16985db052e 0x292c0158a8b0912 0x6e40e089a50592 0x14400881bb1346)) (q (w 0x7744be8129125a 0x2400280ef001a 0x5c009800b0002 0x18412980988023) (w 0x1174384819d01da 0x70c1bd80c3078e 0x4c00680050022 0x25f44968051002e))) (q (q (w 0x407781dd0012 0x2dc02440058016 0x24b402880ef0382 0xbbc188400d92fa) (w 0x59452d401192fa 0x24b40068011000e 0x25f40778321046a 0xf141e183b0800f)) (q (w 0x8e411b82530132 0x110419b84a704be 0x3c0628a2715b6 0x24b402889fb0c52) (w 0x2400382cf12fa 0x36005800101de 0xbfc40f83490df9 0x53c001809d004a)))))) (q (q (q (w 0x1ccc094882702be 0x144424989a48007 0x55c0aa827905fa 0x4a407787330006) (w 0x11b45e786848007 0xee42c3802a801f 0xfdc21e8443014a 0x9e44d28489001e)) (q (w 0x2d242758827134e 0xae4094806b0006 0x1c16987511346 0x5c0098009000a) (w 0x25f44968051001a 0xe005800101de 0x24b44be847d12e1 0x24b40028003041a))) (w 0xa800b0002 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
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
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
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
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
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
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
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
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h16 h43 h88 h90 h95 h96 h97 h111 h112 h114 h123 h125 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u18 := Z883
  have u82 := Z884
  have u24 := (R u88 Z1182 88)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2242575 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z3971,(R u1 Z14 1),(R u1 Z14 1)⟩,(R u88 (R u82 Z1009 82) 88),Z2091,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z333,Z4060,Z333,Z333⟩,Z1273,(R Z2324 u111 111),Z3491⟩,⟨Z557,(R u96 Z1528 96),Z2647,Z3759⟩,⟨(R u16 Z727 16),Z1867,Z2862,Z3895⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3995 u43 43),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1065,(R u98 Z2152 98),(R u125 Z3175 125)⟩,⟨⟨(R u88 Z382 88),Z4104,(R u88 Z382 88),(R u88 Z382 88)⟩,Z1356,Z2375,Z3553⟩,⟨(R Z613 u80 80),(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128),Z2691,Z3800⟩,⟨(R u16 Z786 16),(R u98 Z1932 98),Z2926,Z3914⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4020,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1141,(R (R Z2222 u111 111) u123 123),(R u63 Z3236 63)⟩,⟨⟨(R u65 Z447 65),(R Z4123 u43 43),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1414,Z2488,Z3620⟩,⟨Z646,(R Z1768 u43 43),Z2753,Z3832⟩,⟨(R u82 Z901 82),Z1985,Z2968,Z3932⟩⟩,⟨⟨⟨Z277,Z4040,Z277,Z277⟩,(R u96 (R u88 Z1223 88) 96),(R Z2270 u112 112),Z3319⟩,⟨⟨Z529,Z4141,Z529,Z529⟩,(R Z1469 u61 61),Z2598,Z3684⟩,⟨Z670,(R u34 Z1813 34),(R Z2801 u114 114),Z3866⟩,⟨Z961,Z2031,(R u63 Z3025 63),(R Z3952 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3976,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1025,Z2103,(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z340,Z4064,Z340,Z340⟩,(R Z1283 u90 90),Z2332,Z3498⟩,⟨Z564,(R u96 Z1540 96),Z2655,Z3763⟩,⟨Z761,Z1880,(R Z2881 u24 24),Z3899⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3999 u112 112),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1076,(R u98 Z2160 98),(R Z3198 u61 61)⟩,⟨⟨(R Z401 u80 80),Z4110,(R Z401 u80 80),(R Z401 u80 80)⟩,Z1367,(R Z2379 u112 112),Z3575⟩,⟨Z618,(R u34 (R u1 Z1669 1) 34),Z2700,Z3806⟩,⟨(R u16 Z795 16),(R u98 Z1943 98),(R Z2935 u61 61),Z3918⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4025 u112 112),(R u1 Z213 1),(R u1 Z213 1)⟩,Z1155,Z2239,(R u63 Z3244 63)⟩,⟨⟨Z455,Z4128,Z455,Z455⟩,(R u96 Z1427 96),Z2513,Z3637⟩,⟨Z651,Z1789,Z2761,Z3840⟩,⟨Z917,(R Z2006 u111 111),Z2977,Z3937⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4045,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u88 Z1227 88),Z2294,Z3327⟩,⟨⟨Z542,Z4156,Z542,Z542⟩,Z1479,Z2615,Z3703⟩,⟨Z707,(R u98 Z1828 98),(R u63 Z2808 63),Z3875⟩,⟨Z967,Z2044,Z3071,Z3957⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3980,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1038,(R Z2116 u97 97),(R u127 (R u125 Z3153 125) 127)⟩,⟨⟨Z344,(R Z4085 u112 112),Z344,Z344⟩,(R u18 Z1293 18),Z2343,Z3524⟩,⟨Z593,(R Z1551 u90 90),Z2666,Z3774⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),Z1892,(R u88 Z2901 88),Z3904⟩⟩,⟨⟨⟨Z150,Z4006,Z150,Z150⟩,(R u88 (R u82 Z1103 82) 88),Z2198,(R u125 Z3208 125)⟩,⟨⟨(R u1 Z424 1),(R Z4114 u43 43),(R u1 Z424 1),(R u1 Z424 1)⟩,(R (R Z1389 u95 95) u123 123),(R u63 Z2396 63),Z3589⟩,⟨Z628,(R u98 Z1735 98),(R Z2722 u61 61),Z3817⟩,⟨(R u18 (R u1 Z838 1) 18),Z1955,Z2948,Z3922⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4030,(R u65 Z231 65),(R u65 Z231 65)⟩,(R (R Z1181 u95 95) u119 119),Z2243,(R u63 Z3265 63)⟩,⟨⟨(R (R Z506 u66 66) u90 90),Z4132,(R (R Z506 u66 66) u90 90),(R (R Z506 u66 66) u90 90)⟩,(R u96 Z1438 96),(R (R Z2539 u97 97) u114 114),Z3644⟩,⟨Z657,(R Z1794 u97 97),Z2776,Z3854⟩,⟨Z934,Z2011,Z2992,Z3941⟩⟩,⟨⟨⟨Z310,Z4049,Z310,Z310⟩,Z1236,(R Z2302 u61 61),Z3337⟩,⟨⟨Z546,Z4161,Z546,Z546⟩,(R u125 Z1493 125),Z2623,Z3733⟩,⟨(R Z719 u80 80),(R u98 Z1839 98),(R u63 Z2817 63),Z3879⟩,⟨(R u18 Z974 18),(R Z2061 u112 112),Z3086,Z3961⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3984,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1046,(R u34 Z2131 34),(R u127 (R u125 Z3163 125) 127)⟩,⟨⟨Z349,Z4095,Z349,Z349⟩,(R u18 Z1306 18),Z2363,Z3539⟩,⟨Z600,(R u63 Z1571 63),Z2679,Z3789⟩,⟨(R u16 Z779 16),(R Z1904 u97 97),Z2914,(R Z3909 u112 112)⟩⟩,⟨⟨⟨Z185,Z4014,Z185,Z185⟩,(R u88 (R u82 Z1115 82) 88),(R (R Z2217 u111 111) u123 123),(R Z3229 u128 128)⟩,⟨⟨(R u65 Z440 65),(R Z4119 u43 43),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1394,(R u16 Z2448 16),Z3595⟩,⟨Z634,Z1746,(R u125 Z2735 125),Z3828⟩,⟨(R u82 (R u65 Z864 65) 82),Z1980,Z2958,Z3928⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4034,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u96 (R u88 Z1216 88) 96),Z2257,(R u63 Z3270 63)⟩,⟨⟨Z515,(R Z4137 u112 112),Z515,Z515⟩,Z1452,(R u34 (R u18 Z2561 18) 34),Z3665⟩,⟨Z663,(R u34 Z1800 34),Z2783,Z3861⟩,⟨Z948,Z2020,(R (R Z3016 u90 90) u114 114),Z3945⟩⟩,⟨⟨⟨Z322,Z4055,Z322,Z322⟩,Z1248,(R u125 Z2319 125),Z3422⟩,⟨⟨Z551,Z4165,Z551,Z551⟩,Z1508,(R (R Z2642 u119 119) u123 123),Z3739⟩,⟨(R Z723 u80 80),Z1852,(R u63 Z2824 63),Z3883⟩,⟨(R u82 Z999 82),Z2070,Z3096,Z3965⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z3972 u112 112),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1011 82),Z2093,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z334,Z4061,Z334,Z334⟩,Z1274,Z2329,Z3493⟩,⟨Z558,(R u96 Z1529 96),Z2652,Z3760⟩,⟨(R u16 Z729 16),Z1874,Z2865,Z3896⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3996 u43 43),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1071,(R u98 Z2154 98),Z3177⟩,⟨⟨(R u88 Z385 88),(R Z4105 u112 112),(R u88 Z385 88),(R u88 Z385 88)⟩,Z1363,(R Z2376 u112 112),Z3566⟩,⟨(R Z614 u80 80),(R u34 (R u1 Z1663 1) 34),(R Z2696 u114 114),Z3801⟩,⟨(R u16 Z788 16),(R u98 Z1936 98),Z2928,Z3915⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4022,(R u1 Z206 1),(R u1 Z206 1)⟩,(R Z1151 u24 24),Z2223,(R u63 Z3241 63)⟩,⟨⟨(R u65 Z449 65),(R Z4124 u112 112),(R u65 Z449 65),(R u65 Z449 65)⟩,(R Z1420 u32 32),Z2499,Z3632⟩,⟨Z647,(R Z1770 u43 43),Z2755,Z3833⟩,⟨(R u82 Z902 82),Z1991,Z2969,Z3934⟩⟩,⟨⟨⟨Z281,(R Z4041 u112 112),Z281,Z281⟩,(R u88 Z1224 88),(R Z2274 u112 112),Z3321⟩,⟨⟨(R Z534 u43 43),Z4153,(R Z534 u43 43),(R Z534 u43 43)⟩,(R Z1470 u61 61),Z2603,Z3686⟩,⟨Z671,Z1824,(R Z2802 u114 114),Z3868⟩,⟨Z963,Z2040,(R u63 Z3029 63),Z3953⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3977,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1027,Z2106,(R Z3123 u128 128)⟩,⟨⟨Z341,Z4079,Z341,Z341⟩,(R Z1285 u90 90),Z2333,Z3506⟩,⟨Z565,(R u96 Z1541 96),Z2656,Z3764⟩,⟨(R (R Z771 u80 80) u95 95),Z1881,(R Z2883 u24 24),Z3900⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4000 u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z1081 18),(R u98 Z2161 98),(R Z3199 u61 61)⟩,⟨⟨(R u1 Z417 1),Z4111,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1370,(R u63 Z2385 63),Z3577⟩,⟨Z621,(R u34 Z1719 34),Z2706,Z3809⟩,⟨Z830,(R u98 Z1948 98),(R Z2938 u61 61),Z3919⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4026,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u88 Z1156 88),Z2240,(R u63 Z3245 63)⟩,⟨⟨Z459,Z4129,Z459,Z459⟩,Z1429,Z2525,Z3639⟩,⟨Z652,Z1790,Z2762,Z3841⟩,⟨Z922,(R (R Z2008 u111 111) u119 119),Z2978,Z3938⟩⟩,⟨⟨⟨Z300,Z4046,Z300,Z300⟩,(R u96 (R u88 Z1228 88) 96),(R Z2297 u61 61),Z3328⟩,⟨⟨Z543,Z4157,Z543,Z543⟩,(R u125 Z1480 125),Z2616,Z3704⟩,⟨Z714,(R u98 Z1829 98),(R u63 Z2811 63),Z3876⟩,⟨Z969,Z2047,Z3073,Z3958⟩⟩⟩,⟨⟨⟨⟨Z88,Z3981,Z88,Z88⟩,Z1039,Z2117,(R u127 (R u125 Z3154 125) 127)⟩,⟨⟨Z345,Z4087,Z345,Z345⟩,(R u18 Z1297 18),Z2345,Z3525⟩,⟨Z594,(R u63 Z1566 63),Z2670,Z3784⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),Z1893,(R u88 Z2904 88),Z3906⟩⟩,⟨⟨⟨Z175,Z4008,Z175,Z175⟩,(R u82 Z1109 82),Z2200,(R u125 Z3211 125)⟩,⟨⟨(R u1 Z426 1),(R (R Z4115 u43 43) u112 112),(R u1 Z426 1),(R u1 Z426 1)⟩,(R (R Z1390 u95 95) u123 123),(R u63 Z2398 63),Z3591⟩,⟨Z630,(R u98 Z1736 98),(R Z2724 u61 61),Z3823⟩,⟨(R u18 (R u1 Z840 1) 18),Z1958,(R u125 Z2955 125),Z3923⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4031,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u96 (R u88 Z1210 88) 96),(R Z2247 u43 43),(R u63 Z3266 63)⟩,⟨⟨(R (R Z509 u66 66) u90 90),(R Z4133 u112 112),(R (R Z509 u66 66) u90 90),(R (R Z509 u66 66) u90 90)⟩,(R u96 Z1439 96),(R u34 (R u18 Z2551 18) 34),Z3651⟩,⟨Z658,(R Z1795 u97 97),Z2778,Z3858⟩,⟨Z935,Z2013,Z2994,Z3942⟩⟩,⟨⟨⟨Z314,Z4051,Z314,Z314⟩,Z1239,(R u125 Z2308 125),Z3339⟩,⟨⟨Z547,Z4162,Z547,Z547⟩,(R Z1494 u95 95),Z2630,Z3735⟩,⟨(R Z720 u80 80),(R u98 Z1840 98),(R u63 Z2820 63),Z3880⟩,⟨(R u18 Z985 18),(R Z2062 u112 112),Z3092,Z3962⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3986,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1052,(R u98 Z2145 98),(R u127 (R u125 Z3164 125) 127)⟩,⟨⟨Z350,Z4099,Z350,Z350⟩,Z1311,Z2364,Z3540⟩,⟨Z601,(R u63 Z1572 63),Z2682,Z3792⟩,⟨(R u16 Z781 16),Z1905,Z2915,Z3910⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4016,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z1119 82),(R Z2218 u111 111),(R u63 Z3233 63)⟩,⟨⟨(R u65 Z441 65),(R Z4120 u43 43),(R u65 Z441 65),(R u65 Z441 65)⟩,Z1398,(R u16 Z2450 16),Z3596⟩,⟨Z637,Z1752,(R u125 Z2743 125),Z3829⟩,⟨(R u82 (R u65 Z866 65) 82),Z1982,(R Z2962 u123 123),(R Z3929 u43 43)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4036,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u96 (R u88 Z1217 88) 96),Z2258,(R u63 Z3272 63)⟩,⟨⟨Z518,(R Z4138 u112 112),Z518,Z518⟩,Z1453,Z2594,Z3670⟩,⟨Z667,(R u34 Z1801 34),Z2793,Z3862⟩,⟨Z950,Z2021,(R (R Z3017 u90 90) u114 114),Z3949⟩⟩,⟨⟨⟨Z328,(R Z4056 u112 112),Z328,Z328⟩,Z1251,Z2320,Z3465⟩,⟨⟨Z554,Z4166,Z554,Z554⟩,Z1509,(R Z2644 u123 123),Z3741⟩,⟨Z724,Z1854,(R u63 Z2826 63),Z3884⟩,⟨(R u82 Z1000 82),Z2083,Z3111,Z3967⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3973,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1012 82),Z2094,(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z335,Z4062,Z335,Z335⟩,Z1277,Z2330,Z3495⟩,⟨Z559,(R u96 Z1530 96),Z2653,Z3761⟩,⟨Z735,Z1875,Z2871,Z3897⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3997,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1072,(R u98 Z2157 98),Z3194⟩,⟨⟨(R u88 Z389 88),Z4108,(R u88 Z389 88),(R u88 Z389 88)⟩,Z1364,(R Z2377 u112 112),Z3572⟩,⟨(R Z616 u80 80),(R u34 (R u1 Z1666 1) 34),(R Z2697 u114 114),Z3803⟩,⟨(R u16 Z790 16),(R u98 Z1937 98),(R Z2933 u61 61),Z3916⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4023 u43 43),(R u1 Z207 1),(R u1 Z207 1)⟩,(R Z1153 u24 24),Z2235,(R u63 Z3242 63)⟩,⟨⟨(R u65 Z450 65),Z4125,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u96 Z1425 96),Z2511,Z3633⟩,⟨Z648,Z1777,Z2756,Z3835⟩,⟨(R u82 Z906 82),Z1997,Z2971,Z3935⟩⟩,⟨⟨⟨Z282,Z4042,Z282,Z282⟩,(R u96 (R u88 Z1225 88) 96),(R Z2275 u112 112),Z3323⟩,⟨⟨Z539,Z4154,Z539,Z539⟩,(R Z1471 u61 61),Z2604,Z3688⟩,⟨Z703,(R u98 Z1826 98),(R Z2804 u114 114),Z3873⟩,⟨Z964,Z2041,(R u63 Z3031 63),Z3955⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3978,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1032,(R Z2114 u97 97),(R u127 (R u125 Z3151 125) 127)⟩,⟨⟨Z342,(R Z4081 u43 43),Z342,Z342⟩,(R Z1286 u90 90),Z2339,Z3517⟩,⟨(R u16 Z571 16),(R u96 Z1542 96),Z2664,Z3765⟩,⟨(R (R Z772 u80 80) u111 111),Z1882,(R Z2884 u24 24),Z3901⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4003,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z1083 18),(R u98 Z2163 98),(R Z3200 u61 61)⟩,⟨⟨(R u1 Z421 1),Z4112,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1375,(R u63 Z2390 63),Z3579⟩,⟨Z622,(R u34 Z1720 34),Z2707,Z3810⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1949 98),(R u125 Z2944 125),Z3920⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4028,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u88 Z1158 88),Z2241,(R u63 Z3246 63)⟩,⟨⟨Z486,Z4130,Z486,Z486⟩,Z1430,(R (R Z2537 u97 97) u114 114),Z3641⟩,⟨Z653,Z1791,Z2767,Z3848⟩,⟨Z924,(R (R Z2009 u111 111) u119 119),Z2989,Z3939⟩⟩,⟨⟨⟨Z308,Z4047,Z308,Z308⟩,(R u88 Z1231 88),(R Z2299 u61 61),Z3333⟩,⟨⟨Z544,Z4158,Z544,Z544⟩,(R u125 Z1482 125),Z2619,Z3706⟩,⟨Z716,(R u98 Z1836 98),(R u63 Z2814 63),Z3877⟩,⟨Z970,Z2053,Z3074,Z3959⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3982,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1043,(R u34 Z2119 34),(R u127 (R u125 Z3161 125) 127)⟩,⟨⟨Z346,Z4091,Z346,Z346⟩,(R u18 Z1299 18),Z2361,Z3536⟩,⟨Z595,(R u63 Z1568 63),Z2671,Z3786⟩,⟨(R (R Z776 u95 95) u111 111),Z1894,(R (R Z2906 u119 119) u128 128),(R Z3907 u43 43)⟩⟩,⟨⟨⟨Z176,Z4010,Z176,Z176⟩,(R u88 (R u82 Z1113 82) 88),Z2205,(R u125 Z3212 125)⟩,⟨⟨(R u65 Z434 65),(R Z4116 u43 43),(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R Z1392 u95 95) u123 123),(R u63 Z2402 63),Z3593⟩,⟨Z631,(R u98 Z1739 98),(R Z2726 u61 61),Z3826⟩,⟨(R u82 (R u65 Z859 65) 82),Z1961,(R u125 Z2956 125),Z3924⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4032,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u88 Z1212 88),Z2252,(R u63 Z3267 63)⟩,⟨⟨(R (R Z510 u66 66) u90 90),(R Z4135 u112 112),(R (R Z510 u66 66) u90 90),(R (R Z510 u66 66) u90 90)⟩,(R Z1444 u90 90),(R u34 (R u18 Z2557 18) 34),Z3654⟩,⟨Z659,(R Z1796 u97 97),Z2779,Z3859⟩,⟨Z937,Z2016,Z3003,Z3943⟩⟩,⟨⟨⟨Z317,Z4053,Z317,Z317⟩,Z1242,Z2309,Z3341⟩,⟨⟨Z548,Z4163,Z548,Z548⟩,Z1500,Z2636,Z3737⟩,⟨(R Z721 u80 80),(R u98 Z1841 98),(R u63 Z2821 63),Z3881⟩,⟨(R u88 (R u82 Z997 82) 88),(R Z2063 u112 112),Z3093,Z3963⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3991,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1063,(R u98 Z2148 98),(R u127 (R u125 Z3165 125) 127)⟩,⟨⟨Z351,Z4101,Z351,Z351⟩,Z1341,Z2365,Z3542⟩,⟨Z607,(R u63 Z1573 63),Z2683,Z3794⟩,⟨(R u16 Z782 16),(R u34 Z1906 34),Z2920,Z3912⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4017,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1129,(R (R Z2219 u111 111) u123 123),(R u63 Z3234 63)⟩,⟨⟨(R u65 Z443 65),(R Z4121 u43 43),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1403,(R u16 Z2453 16),Z3602⟩,⟨Z638,Z1753,(R u125 Z2746 125),Z3830⟩,⟨(R u18 Z890 18),Z1983,Z2965,Z3930⟩⟩,⟨⟨⟨Z244,Z4038,Z244,Z244⟩,(R u88 Z1218 88),Z2259,Z3317⟩,⟨⟨Z520,(R Z4139 u112 112),Z520,Z520⟩,Z1455,Z2596,Z3680⟩,⟨Z668,(R u34 Z1802 34),Z2794,Z3863⟩,⟨Z952,Z2025,(R u63 Z3019 63),(R Z3950 u43 43)⟩⟩,⟨⟨⟨Z330,Z4057,Z330,Z330⟩,Z1254,(R u125 Z2321 125),Z3467⟩,⟨⟨Z555,Z4167,Z555,Z555⟩,Z1510,(R (R Z2645 u119 119) u123 123),Z3756⟩,⟨(R u16 Z725 16),Z1860,Z2859,Z3885⟩,⟨(R u88 (R u82 Z1007 82) 88),(R Z2086 u43 43),Z3112,Z3969⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3975,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1023,Z2102,(R Z3121 u123 123)⟩,⟨⟨Z336,Z4063,Z336,Z336⟩,(R Z1282 u90 90),Z2331,Z3496⟩,⟨Z562,Z1536,Z2654,Z3762⟩,⟨Z750,Z1877,Z2880,Z3898⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3998,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1074,(R u98 Z2158 98),Z3195⟩,⟨⟨(R u88 Z395 88),Z4109,(R u88 Z395 88),(R u88 Z395 88)⟩,Z1366,(R Z2378 u112 112),Z3574⟩,⟨(R Z617 u80 80),(R u34 (R u1 Z1668 1) 34),(R Z2699 u114 114),Z3805⟩,⟨(R u16 Z792 16),(R u98 Z1942 98),(R Z2934 u61 61),Z3917⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4024,(R u1 Z211 1),(R u1 Z211 1)⟩,(R Z1154 u24 24),Z2236,(R u63 Z3243 63)⟩,⟨⟨(R u65 Z452 65),Z4127,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u96 Z1426 96),Z2512,Z3635⟩,⟨Z650,Z1780,Z2757,Z3837⟩,⟨(R (R (R u82 (R Z916 u66 66) 82) u90 90) u114 114),(R (R Z2005 u111 111) u119 119),Z2972,Z3936⟩⟩,⟨⟨⟨Z293,Z4044,Z293,Z293⟩,(R u96 (R u88 Z1226 88) 96),Z2276,Z3325⟩,⟨⟨Z541,Z4155,Z541,Z541⟩,(R Z1473 u61 61),Z2608,Z3697⟩,⟨Z705,(R u98 Z1827 98),(R Z2805 u114 114),Z3874⟩,⟨Z966,Z2043,(R u63 Z3036 63),Z3956⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3979,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1037,(R Z2115 u97 97),(R u127 (R u125 Z3152 125) 127)⟩,⟨⟨Z343,Z4083,Z343,Z343⟩,(R u18 Z1290 18),Z2341,Z3521⟩,⟨(R u16 Z572 16),Z1546,Z2665,Z3773⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),Z1888,(R u88 Z2898 88),Z3902⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4005,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z1094 18),Z2166,(R Z3201 u61 61)⟩,⟨⟨(R u1 Z423 1),Z4113,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1381,(R u63 Z2392 63),Z3585⟩,⟨Z624,(R u34 (R Z1729 u2 2) 34),(R Z2721 u61 61),Z3813⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1950 98),(R u125 Z2945 125),Z3921⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4029,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u88 Z1161 88),Z2242,(R u63 (R Z3247 u61 61) 63)⟩,⟨⟨Z498,Z4131,Z498,Z498⟩,(R u96 Z1437 96),(R (R Z2538 u97 97) u114 114),Z3642⟩,⟨Z656,Z1792,Z2768,Z3849⟩,⟨Z926,(R (R Z2010 u111 111) u119 119),Z2991,Z3940⟩⟩,⟨⟨⟨Z309,Z4048,Z309,Z309⟩,Z1235,(R Z2300 u61 61),Z3335⟩,⟨⟨Z545,Z4160,Z545,Z545⟩,(R u125 Z1483 125),Z2620,Z3725⟩,⟨(R Z718 u80 80),(R u98 Z1837 98),(R u63 Z2815 63),Z3878⟩,⟨(R u18 Z972 18),(R Z2059 u112 112),Z3085,Z3960⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3983,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1044,(R u34 Z2125 34),(R u127 (R u125 Z3162 125) 127)⟩,⟨⟨Z347,Z4093,Z347,Z347⟩,(R u18 Z1303 18),Z2362,Z3538⟩,⟨Z599,(R u63 Z1569 63),Z2678,Z3787⟩,⟨(R u16 Z778 16),(R Z1903 u97 97),Z2912,Z3908⟩⟩,⟨⟨⟨Z184,Z4012,Z184,Z184⟩,(R u88 (R u82 Z1114 82) 88),Z2211,(R u125 Z3213 125)⟩,⟨⟨(R u65 Z437 65),(R Z4118 u43 43),(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R Z1393 u95 95) u123 123),Z2440,Z3594⟩,⟨Z632,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u125 Z2731 125),Z3827⟩,⟨(R u82 (R u65 Z862 65) 82),Z1979,(R u125 Z2957 125),Z3926⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4033,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u96 (R u88 Z1213 88) 96),Z2253,(R u63 Z3269 63)⟩,⟨⟨Z512,(R Z4136 u112 112),Z512,Z512⟩,Z1447,(R u34 (R u18 Z2560 18) 34),Z3661⟩,⟨Z660,Z1799,Z2782,Z3860⟩,⟨Z941,Z2019,(R (R Z3015 u90 90) u114 114),Z3944⟩⟩,⟨⟨⟨Z320,(R Z4054 u43 43),Z320,Z320⟩,Z1247,Z2311,Z3390⟩,⟨⟨Z550,Z4164,Z550,Z550⟩,Z1507,(R (R Z2641 u119 119) u123 123),Z3738⟩,⟨Z722,Z1850,(R u63 Z2823 63),Z3882⟩,⟨(R u82 Z998 82),Z2064,Z3094,Z3964⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3994,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1064,(R u98 Z2151 98),(R u127 (R u125 Z3166 125) 127)⟩,⟨⟨(R u16 Z362 16),(R Z4103 u43 43),(R u16 Z362 16),(R u16 Z362 16)⟩,Z1349,Z2374,Z3543⟩,⟨(R Z612 u80 80),(R u96 (R u88 Z1643 88) 96),Z2690,Z3797⟩,⟨(R u16 Z784 16),(R u34 Z1910 34),Z2922,Z3913⟩⟩,⟨⟨⟨Z194,Z4018,Z194,Z194⟩,Z1140,(R (R Z2221 u111 111) u123 123),(R u63 Z3235 63)⟩,⟨⟨(R u65 Z446 65),(R Z4122 u43 43),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1404,Z2456,Z3613⟩,⟨Z645,Z1765,(R Z2749 u119 119),Z3831⟩,⟨(R u18 (R Z900 u2 2) 18),Z1984,Z2966,(R Z3931 u112 112)⟩⟩,⟨⟨⟨Z275,(R Z4039 u43 43),Z275,Z275⟩,(R u96 (R u88 Z1222 88) 96),Z2269,Z3318⟩,⟨⟨Z524,(R Z4140 u112 112),Z524,Z524⟩,Z1464,Z2597,Z3682⟩,⟨Z669,(R u34 Z1811 34),Z2799,Z3864⟩,⟨Z960,Z2028,(R u63 Z3023 63),Z3951⟩⟩,⟨⟨⟨Z331,Z4059,Z331,Z331⟩,Z1260,(R u125 Z2322 125),Z3488⟩,⟨Z556,(R Z1526 u32 32),(R (R Z2646 u119 119) u123 123),Z3758⟩,⟨(R u16 Z726 16),Z1866,Z2860,Z3886⟩,⟨(R u88 (R u82 Z1008 82) 88),(R Z2088 u43 43),Z3117,(R Z3970 u43 43)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
